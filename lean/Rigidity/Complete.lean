import Rigidity.Final
import Rigidity.SmallStrain
import Rigidity.IncompressibleSharp
/-! # List of the results of the paper, with the axioms they use

`W0 p Ω φ G` means `φ ∈ W₀^{1,p}(Ω)` with weak gradient `G`; `Fixed Ω u` means that `u` is `C¹` and
`u − id` has compact support in `Ω`. -/
open Rigidity

-- Theorem 1.1: inequality and equality, `u − x ∈ W₀^{1,n}(Ω)`; the same for `C¹` maps
#print axioms sobolev_upper
#print axioms sobolev_equality
#print axioms rigidity_upper_on
#print axioms equality_only_id
-- Theorem 1.2, and both theorems together
#print axioms rigidity_sharp
#print axioms rigidity_constant
-- Corollary 1.3
#print axioms const_ge_on
#print axioms const_ge_space
-- Introduction: `n = 2` without a condition on the determinant; `C ≥ 8/3` for `n = 3`
#print axioms sobolev_plane
#print axioms sobolev_plane_equality
#print axioms const_ge_on_three
#print axioms const_ge_space_three
-- Lemma 2.1 (zeros of `h` for `n ≥ 3`), Lemma 2.2 (identity for `det F > 0`)
#print axioms h_nonneg
#print axioms h_eq_zero
#print axioms lemma_identity
-- Remark 2.3
#print axioms sobolev_upper_two
-- Theorem 1.4 (volume-preserving deformations): (a) for `n ≥ 3` (for `n = 2` see `sobolev_plane`), (b), (c)
#print axioms sobolev_incompressible
#print axioms incompressible_sharp
#print axioms incConst_two
#print axioms two_lt_incConst
#print axioms incConst_lt
#print axioms incConst_three
-- Proposition 3.9
#print axioms nodet_three
-- Proposition 4.1
#print axioms sobolev_small_strain
