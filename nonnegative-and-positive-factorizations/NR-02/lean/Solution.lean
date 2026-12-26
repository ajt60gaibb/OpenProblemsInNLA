import NLA.NR02.BaseGeometry
import NLA.NR02.BaseTransfer

namespace NLA.NR02

/-- The same full-dimensional polytope in both factors refutes rank additivity. -/
theorem counterexample_exists : Target := by
  obtain ⟨L, hlarge, _, hsolo, hpair⟩ := LiuGraph.exists_exact_ranks 24
  obtain ⟨P, V, rows, cols, hP, hentries⟩ := LiuBase.exists_base L hlarge
  exact target_of_base (by decide) hP rows cols hentries hsolo hpair

end NLA.NR02
