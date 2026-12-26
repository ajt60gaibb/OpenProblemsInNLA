"""Generate and kernel-check layers of the indexed AC-12 replay.

Build NLA.AC12.IndexedReplay first and run in the pinned Lake environment.
Generation is untrusted. The final theorem for each pair of layers checks
closure for every member of the input index, against the exact next index.
"""

import argparse
from math import comb, factorial
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from replay_early_layers import ORDER, TARGET, layer_transition


def encode_row(values):
    word_bits = 24
    limit = 1 << (word_bits - 1)
    result = 0
    for index, value in enumerate(values):
        if not -limit <= value < limit:
            raise ValueError(f"coordinate {index} does not fit in a signed {word_bits}-bit word")
        result |= (value % (2 * limit)) << (word_bits * index)
    return f"{result:#x}"


def write_index(source, name, rows, path=1, depth=0):
    if len(rows) == 1:
        row_name = f"{name}Row{path}"
        source.append(f"def {row_name} : Nat := {encode_row(rows[0])}")
        source.append(f"def {name}{path} : ReplayIndex Nat := .leaf {row_name}")
        return [path]
    middle = len(rows) // 2
    zero = path + (1 << depth)
    one = path + (1 << (depth + 1))
    left = write_index(source, name, rows[:middle], zero, depth + 1)
    right = write_index(source, name, rows[middle:], one, depth + 1)
    source.append(f"def {name}{path} : ReplayIndex Nat := .branch {name}{zero} {name}{one}")
    return left + right


def prefix_tree(parent, choices, size, paths):
    common = ORDER - size
    coordinates = []
    magnitudes = [0] * size
    for mask in range(1 << size):
        missing = size - mask.bit_count()
        if missing > common:
            continue
        old_mask = mask % (1 << (size - 1))
        weight = comb(common, missing)
        coefficients = []
        for bit in range(size):
            value = 0
            if mask & (1 << bit):
                previous = old_mask ^ (1 << bit) if bit < size - 1 else old_mask
                value = parent[previous]
            coefficients.append(value)
            magnitudes[bit] += weight * abs(value)
        coordinates.append((weight, missing * parent[old_mask], coefficients))
    order = sorted(range(size), key=lambda bit: (-magnitudes[bit], bit))

    def descend(depth, row):
        fixed = order[:depth]
        free = order[depth:]
        bound = factorial(common) * sum(
            weight * (abs(constant + sum(coeff[bit] * (-1 if row & (1 << bit) else 1) for bit in fixed))
                      + sum(abs(coeff[bit]) for bit in free))
            for weight, constant, coeff in coordinates
        )
        if bound < TARGET:
            return ".leaf .pruned"
        if depth == size:
            index, swaps = choices[row]
            terms = ", ".join(f"({i}, {j})" for i, j in swaps)
            return f".leaf (.successor {paths[index]} [{terms}])"
        bit = order[depth]
        positive = descend(depth + 1, row)
        negative = descend(depth + 1, row + (1 << bit))
        return f".split {bit} ({positive}) ({negative})"

    return descend(0, 0)


def parent_checks(source, size, parents, choices, paths, outputs):
    rank = size - 1
    common = ORDER - size
    table = f"layer{size}_1"
    if len(parents) == 1:
        parent = paths[0]
        name = f"checked{rank}_{parent}"
        entry = f"layer{rank}_Row{parent}"
        tree_name = f"tree{rank}_{parent}"
        tree = prefix_tree(parents[0], choices[0], size, outputs)
        source.append(f"def {tree_name} : SignTree (IndexedLeaf {rank}) := {tree}")
        source.append(
            f"theorem {name} : (layer{rank}_{parent}).All (fun entry => IndexParentClosed {rank} "
            f"{common} {TARGET} packedValue entry {table}) :=\n"
            f"  checkIndexedParent_sound {rank} {common} {TARGET} packedValue {entry} "
            f"{table} {tree_name} (by decide +kernel)"
        )
        return name
    middle = len(parents) // 2
    left = parent_checks(source, size, parents[:middle], choices[:middle], paths[:middle], outputs)
    right = parent_checks(source, size, parents[middle:], choices[middle:], paths[middle:], outputs)
    return f"⟨{left}, {right}⟩"


def write_probe(directory, through):
    source = [
        "import NLA.AC12.IndexedReplay", "open NLA.AC12", "set_option maxHeartbeats 0",
        "set_option maxRecDepth 20000",
    ]
    parents = [(1, 1)]
    paths = write_index(source, "layer1_", parents)
    counts = []
    for size in range(2, through + 1):
        output, choices = layer_transition(parents, size)
        outputs = write_index(source, f"layer{size}_", output)
        proof = parent_checks(source, size, parents, choices, paths, outputs)
        source.append(
            f"theorem closed{size} : layer{size - 1}_1.All (fun entry => "
            f"IndexParentClosed {size - 1} {ORDER - size} {TARGET} packedValue entry layer{size}_1) := {proof}"
        )
        counts.append((size, len(parents), len(output)))
        parents, paths = output, outputs

    tables = "\n".join(f"  | {rank} => layer{rank}_1" for rank in range(1, through + 1))
    rank_cases = " ∨ ".join(f"rank = {rank}" for rank in range(1, through))
    rank_patterns = " | ".join("rfl" for _ in range(1, through))
    source.extend([
        f"def replayTable : Nat → ReplayIndex Nat\n{tables}\n  | _ => .empty",
        "def replayLayer (rank : Nat) := represented (indexLayer rank packedValue (replayTable rank))",
        f"theorem replayClosed : TransitionClosed replayLayer {TARGET} {through} := by",
        "  apply transitionClosed_represented",
        "  intro rank low high q member signs allowed keep",
        f"  have rankCases : {rank_cases} := by omega",
        f"  rcases rankCases with {rank_patterns}",
    ])
    for size in range(2, through + 1):
        source.append(f"  · exact closed_of_indexed_parents _ _ _ packedValue _ _ closed{size} member signs allowed keep")
    source.extend([
        "theorem checkedInitial : (fun _ => 1) ∈ replayLayer 1 := by",
        "  apply represented_of_mem",
        "  refine ⟨1, layer1_Row1, rfl, funext fun s => ?_⟩",
        "  have base : ∀ i : Fin 2, packedValue layer1_Row1 i.val = 1 := by decide +kernel",
        "  exact (base ⟨subsetMask s, subsetMask_lt s⟩).symm",
        "theorem reachesCheckedLayer (matrix : Matrix (Fin 11) (Fin 11) Int)",
        "    (sign : IsSign matrix) (shape : PositiveBelowDiagonal matrix)",
        "    (bottom : ∀ j, matrix (Fin.last 10) j = 1)",
        f"    (hit : matrix.permanent.natAbs = {TARGET}) :",
        f"    suffixState matrix (by decide : {through} ≤ 11) ∈ replayLayer {through} :=",
        "  suffixState_mem_of_transitionClosure _ _ _ (by decide) checkedInitial replayClosed",
        "    matrix sign shape bottom hit (by decide) (by decide)",
        "#assert_trust kernel reachesCheckedLayer",
        "#print axioms reachesCheckedLayer",
    ])
    file = directory / f"IndexedThrough{through}.lean"
    file.write_text("\n".join(source) + "\n", encoding="utf-8")
    return file, counts


def replay(args, directory):
    path, counts = write_probe(directory, args.through)
    if not args.generate_only:
        subprocess.run([args.lean, str(path)], check=True)
    action = "GENERATED" if args.generate_only else "PASS"
    for size, parents, output in counts:
        print(f"{action} {size - 1} to {size}: {parents} parents, {output} representatives, "
              f"covering {parents << size} sign transitions", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, choices=range(2, 7), default=5)
    parser.add_argument("--lean", default="lean", help="path to the pinned Lean executable")
    parser.add_argument("--output", type=Path, help="retain generated Lean inputs in this directory")
    parser.add_argument("--generate-only", action="store_true", help="write Lean inputs without checking them")
    args = parser.parse_args()
    if args.output is not None:
        args.output.mkdir(parents=True, exist_ok=True)
        replay(args, args.output)
    elif args.generate_only:
        parser.error("--generate-only requires --output")
    else:
        with TemporaryDirectory(prefix="ac12-indexed-replay-") as scratch:
            replay(args, Path(scratch))


if __name__ == "__main__":
    main()
