import NLA.TR21.Proof

namespace NLA.Statements.TR21

/-- The full comparison for arbitrary iid integrable centered real entries. -/
theorem seginer_comparison : Target :=
  target_of_boundedSymmetricComparison boundedSymmetricComparison

/-- The lower comparison holds with coefficient one. -/
theorem seginer_comparison_coefficient_one : ManuscriptQuantitativeBound :=
  manuscriptQuantitativeBound_of_boundedSymmetricComparison boundedSymmetricComparison

#print axioms seginer_comparison
#print axioms seginer_comparison_coefficient_one

end NLA.Statements.TR21
