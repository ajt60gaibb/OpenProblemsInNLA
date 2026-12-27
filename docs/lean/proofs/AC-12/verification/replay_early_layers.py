"""Generate and kernel-check the first layers of the AC-12 replay.

Build NLA.AC12.DenseCertificate and then run this script in its Lake environment.
Python supplies candidate tables and witnesses. Lean checks every transition.
"""

import argparse
from itertools import permutations
from math import comb, factorial
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ORDER = 11
TARGET = 2_029_568
BATCH_SIZE = 4


def extend(parent, size, sign_mask):
    coordinates = []
    for mask in range(1 << size):
        missing = size - mask.bit_count()
        if missing > ORDER - size:
            coordinates.append(0)
            continue
        old_mask = mask % (1 << (size - 1))
        value = missing * parent[old_mask]
        for bit in range(size):
            if mask & (1 << bit):
                previous = old_mask ^ (1 << bit) if bit < size - 1 else old_mask
                sign = -1 if sign_mask & (1 << bit) else 1
                value += sign * parent[previous]
        coordinates.append(value)
    return tuple(coordinates)


def pruning_bound(profile, size):
    common = ORDER - size
    return factorial(common) * sum(
        comb(common, size - mask.bit_count()) * abs(value)
        for mask, value in enumerate(profile)
    )


def permutation_data(size):
    for permutation in permutations(range(size)):
        inverse = [permutation.index(i) for i in range(size)]
        transform = tuple(
            sum(1 << inverse[bit] for bit in range(size) if mask & (1 << bit))
            for mask in range(1 << size)
        )
        current = list(range(size))
        swaps = []
        for index, target in enumerate(permutation):
            source = current[index]
            if source != target:
                swaps.append((source, target))
                current = [target if x == source else source if x == target else x for x in current]
        assert tuple(current) == permutation
        yield transform, swaps


def layer_transition(parents, size):
    permutations_at_size = tuple(permutation_data(size))
    pending = []
    successors = set()
    for parent in parents:
        choices = []
        for signs in range(1 << size):
            profile = extend(parent, size, signs)
            if pruning_bound(profile, size) < TARGET:
                choices.append(None)
                continue
            representative, swaps = min(
                (tuple(profile[mask] for mask in transform), swaps)
                for transform, swaps in permutations_at_size
            )
            choices.append((representative, swaps))
            successors.add(representative)
        pending.append(choices)
    output = sorted(successors)
    index_of = {row: i for i, row in enumerate(output)}
    return output, [
        [None if choice is None else (index_of[choice[0]], choice[1]) for choice in row]
        for row in pending
    ]


def lean_array(terms):
    return "#[" + ", ".join(terms) + "]"


def lean_rows(rows):
    return lean_array(lean_array(map(str, row)) for row in rows)


def lean_witness(witness):
    if witness is None:
        return "none"
    index, swaps = witness
    transpositions = ", ".join(f"({i}, {j})" for i, j in swaps)
    return f"some ⟨{index}, [{transpositions}]⟩"


def write_probe(directory, size, inputs, outputs, choices):
    source = [
        "import NLA.AC12.DenseCertificate",
        "open NLA.AC12",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 200000",
        f"def outputs : Array (Array Int) := {lean_rows(outputs)}",
    ]
    if size == 2:
        source.extend([
            "theorem rejectsMissingSuccessor :",
            "    checkWitness 1 9 2029568 0 #[1, 1] outputs none = false := by decide +kernel",
            "#assert_trust kernel rejectsMissingSuccessor",
        ])
    for start in range(0, len(inputs), BATCH_SIZE):
        stop = start + BATCH_SIZE
        selected = lean_array(lean_array(map(lean_witness, row)) for row in choices[start:stop])
        source.extend([
            f"def input{start} : Array (Array Int) := {lean_rows(inputs[start:stop])}",
            f"def choices{start} : Array (Array (Option (SuccessorWitness {size}))) := {selected}",
            f"theorem checked{start} :",
            f"    checkLayer {size - 1} {ORDER - size} {TARGET} input{start} outputs choices{start} = true :=",
            "  by decide +kernel",
            f"#assert_trust kernel checked{start}",
        ])
    probe = directory / f"Layer{size}.lean"
    probe.write_text("\n".join(source) + "\n", encoding="utf-8")
    return probe


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, choices=range(2, 6), default=4)
    parser.add_argument("--lean", default="lean", help="path to the pinned Lean executable")
    args = parser.parse_args()
    inputs = [(1, 1)]
    with TemporaryDirectory(prefix="ac12-early-replay-") as scratch:
        for size in range(2, args.through + 1):
            outputs, choices = layer_transition(inputs, size)
            probe = write_probe(Path(scratch), size, inputs, outputs, choices)
            subprocess.run([args.lean, str(probe)], check=True)
            print(f"PASS {size - 1} to {size}: {len(inputs)} parents, {len(outputs)} representatives, "
                  f"{len(inputs) << size} sign transitions", flush=True)
            inputs = outputs


if __name__ == "__main__":
    main()
