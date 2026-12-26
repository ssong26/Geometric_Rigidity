# Lean formalization

Lean 4.36.0, Mathlib v4.36.0 (commit `fc4f59e5`). Build with `lake exe cache get` and then `lake build`.
There is no `sorry`, no additional axiom and no `native_decide`. `Rigidity/Complete.lean` lists the results and prints the axioms
they use: only `propext`, `Classical.choice` and `Quot.sound`.

`W0 p Ω φ G` means that φ ∈ W₀^{1,p}(Ω) has the weak gradient G, where W₀^{1,p}(Ω) is the closure of the smooth functions with
compact support in Ω. `Fixed Ω u` means that u is C¹ and u − x has compact support in Ω. `distSq F` is dist²(F, SO(n)) and `frobSq`
is the square of the Frobenius norm.

## Correspondence with the paper

| Paper | Lean |
|---|---|
| Theorem 1.1, inequality | `sobolev_upper`; for C¹ maps `rigidity_upper_on` |
| Theorem 1.1, equality | `sobolev_equality`; for C¹ maps `equality_only_id` |
| Theorem 1.2 | `rigidity_sharp` |
| Theorems 1.1 and 1.2 together, for smooth diffeomorphisms | `rigidity_constant` |
| Corollary 1.3 | `const_ge_on`, `const_ge_space` |
| Theorem 1.4 (a) | `sobolev_incompressible` for n ≥ 3; `sobolev_plane` for n = 2 |
| Theorem 1.4 (b) | `incompressible_sharp` |
| Theorem 1.4 (c) | `incConst_two`, `two_lt_incConst`, `incConst_lt`, `incConst_three` |
| Introduction, n = 2 without a condition on the determinant | `sobolev_plane`, `sobolev_plane_equality` |
| Introduction, C ≥ 8/3 for n = 3 | `const_ge_on_three`, `const_ge_space_three` |
| Lemma 2.1 | `h_nonneg`, `h_eq_zero` |
| Lemma 2.2 for det F > 0 | `lemma_identity` |
| Remark 2.3 | `sobolev_upper_two` |
| Lemmas 3.1, 3.2 (in an equivalent integral form) | `Attains.step` |
| Lemmas 3.5, 3.6 (in an equivalent integral form) | `exists_volPres`, `VReach.step` |
| Lemma 3.7 | `HasStretch.split`, `VReach.tree` |
| Proposition 3.9 | `nodet_three` |
| Proposition 4.1 | `sobolev_small_strain` |

## Not formalized

- Remark 3.8 (equality for M_n is attained); it rests on theorems from the literature.
- The identity of Lemma 2.2 for det F = 0. Only the inequality that follows from it is proved here. `lean_second/` has the identity.
- The unproved numerical value 2.87 mentioned in the introduction.

## Files

| Files | Content |
|---|---|
| Scalar, ScalarEq, Matrix, ExactStretches, Maclaurin, PointwiseMore | pointwise inequalities and identities |
| NullLagrangian, Upper, Abstract, Smooth | the null Lagrangians and the integral estimates |
| SobolevLimit, Sobolev, SmallStrain | the statements in Sobolev spaces |
| Profile, Averaging, Step, StepFree, Laminate, Diffeo, Final, Corollaries | the laminates and their smooth realization |
| Incompressible, IncompressibleLower, IncValue | the numbers M_n |
| ShearMap, ShearWave, VolumeStep, IncompressibleSharp | volume-preserving maps and the sharpness of M_n |

`AuditTests.lean` is not part of the library. Gemini Neon Medium wrote these nine tests of the definitions when it audited the ten
files Scalar, Matrix, NullLagrangian, Upper, Profile, Averaging, Step, Laminate, Diffeo and Final. The other files were written later
and have not been audited by a second AI system. Check the tests with `lake env lean AuditTests.lean`.
