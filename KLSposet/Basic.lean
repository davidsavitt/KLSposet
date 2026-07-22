import Mathlib

set_option autoImplicit false

namespace KLSposet

/-- The odd base and nontrivial residue degree assumed throughout the
combinatorial part of the manuscript. -/
structure StandingParameters where
  p : Nat
  f : Nat
  pOdd : Odd p
  f_gt_one : 1 < f

/-- The manuscript's notation `q = p ^ f` for its standing parameters. -/
def StandingParameters.residueCardinality (params : StandingParameters) : Nat :=
  params.p ^ params.f

/-- The cyclic index set used for the `f` residue-field embeddings. -/
abbrev CyclicIndex (f : Nat) := ZMod f

end KLSposet
