# TR-28 Lean development

The [original statement](ORIGINAL.md#problem-statement) asks for the exact
entropy rate of the subrank of Dicke tensor powers. The [coordinate
specification](NUMERICAL_TARGETS.md) and [Challenge](Challenge.lean) preserve
arbitrary independent complex restriction maps, the unit-diagonal target,
and all positive Dicke multiplicities. Two independent
[statement reviews](reviews/STATEMENT_BOUNDARY.md) approved the frozen
boundary before the proof development.

[Solution.lean](Solution.lean) proves the complete target. Every positive
grouped power has a greatest admissible natural subrank. A marginal type
bound gives the asymptotic upper bound for arbitrary maps. The finite-field
lower bound uses balanced candidates, counts collisions against the entire
Dicke support, and restricts to a complex unit diagonal on the isolated
edges. The resulting lower estimates attain the entropy rate. The proof
handles the two-mode case explicitly.

The mathematical proof is due to Wenqi Zhu, Chunlin Liu, Kai Zou, and Ping
Nie. The six files under [TR28/](TR28) are byte-identical to their sources at
the pinned revision. Their MIT notice covers those files.
[Written proof and upstream Lean core](https://github.com/erenup/dicke-tensor-subrank/tree/e344c05618a8a76941fc6dc166b22ed54384f6cf).
[Upstream license](TR28/LICENSE).

To build the proof with the pinned toolchain and manifest, run the following
from this directory.

```sh
lake exe cache get
lake build Solution
```

[reproduce.py](reproduce.py) accepts an explicit pinned Lean binary and
dependency-cache directory. It builds each source into a fresh output
directory, checks the Solution with LeanCert, and checks that LeanCert rejects
the Challenge because of its intentional `sorryAx`.

```sh
python3 reproduce.py --lean "$(lean --print-prefix)/bin/lean" \
  --packages .lake/packages --output /tmp/tr28-replay
```

The catalog status is `Lean verified`. A fresh pinned source build and
separate LeanCert check passed. The isolated Linux Comparator and default
kernel accepted `NLA.TR28.target` with only `propext`, `Classical.choice`, and
`Quot.sound`. [Independent source reviews](reviews/FULL_SOURCE.md) ·
[Local replay receipt](verification/local-full-2026-12-07/result.json) ·
[Isolated Linux receipt](verification/linux-2026-12-07/README.md).
