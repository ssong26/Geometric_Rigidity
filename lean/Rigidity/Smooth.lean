import Rigidity.Abstract
import Rigidity.Corollaries
/-! # The remaining statements for `C¹` maps that equal the identity near `∂Ω` -/
open Finset Matrix MeasureTheory

namespace Rigidity
variable {n : ℕ} {Ω : Set (Sp n)} {u : Sp n → Sp n}

/-- `u` is `C¹` and `u − id` has compact support in `Ω`. -/
structure Fixed (Ω : Set (Sp n)) (u : Sp n → Sp n) : Prop where
  smooth : ContDiff ℝ 1 u
  compact : HasCompactSupport fun x => u x - x
  inside : tsupport (fun x => u x - x) ⊆ Ω

theorem Fixed.out (h : Fixed Ω u) {x : Sp n} (hx : x ∉ Ω) : grad u x = 1 :=
  grad_out h.smooth fun h' => hx (h.inside h')

theorem Fixed.admissible (h : Fixed Ω u) : Admissible volume fun x => grad u x - 1 := by
  have cg : Continuous fun x => grad u x - 1 := (continuous_grad h.smooth).sub continuous_const
  have e : ∀ x, grad u x - 1 = grad (fun y => u y - y) x := fun x => by
    rw [grad_sub_id h.smooth, add_sub_cancel_left]
  have hφ : ContDiff ℝ 1 fun y => u y - y := h.smooth.sub contDiff_id
  have cm : AEStronglyMeasurable (fun x => grad u x - 1) volume :=
    Continuous.aestronglyMeasurable (β := Fin n → Fin n → ℝ) cg
  refine ⟨cm, integrable_frob h.smooth h.compact, ?_, ?_⟩
  · refine cg.matrix_trace.integrable_of_hasCompactSupport
      (HasCompactSupport.intro h.compact.isCompact fun x hx => ?_)
    rw [grad_out h.smooth hx]; simp
  · simp_rw [e]; exact integral_trace_grad hφ h.compact

theorem Fixed.det (h : Fixed Ω u) : Integrable (fun x => (1 + (grad u x - 1)).det - 1) ∧
    ∫ x, ((1 + (grad u x - 1)).det - 1) = 0 := by
  have e : ∀ x, 1 + (grad u x - 1) = 1 + grad (fun y => u y - y) x := fun x => by
    rw [grad_sub_id h.smooth, add_sub_cancel_left]
  have hφ : ContDiff ℝ 1 fun y => u y - y := h.smooth.sub contDiff_id
  constructor
  · simp only [add_sub_cancel]
    have cd : Continuous fun x => (grad u x).det - 1 := (continuous_grad h.smooth).matrix_det.sub continuous_const
    refine cd.integrable_of_hasCompactSupport
      (HasCompactSupport.intro h.compact.isCompact fun x hx => ?_)
    rw [grad_out h.smooth hx]; simp
  · simp_rw [e]; exact integral_det_grad hφ h.compact

theorem Fixed.int_frob (h : Fixed Ω u) :
    ∫ x in Ω, frobSq (grad u x - 1) = ∫ x, frobSq (grad u x - 1) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [h.out hx]; simp [frobSq]

theorem Fixed.int_dist (h : Fixed Ω u) :
    ∫ x in Ω, distSq (grad u x) = ∫ x, distSq (1 + (grad u x - 1)) := by
  simp only [add_sub_cancel]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [h.out hx, distSq_one]

/-- If `∇u = I` almost everywhere then `u = id`. -/
theorem Fixed.eq_id (hn : 1 ≤ n) (h : Fixed Ω u) (hG : ∀ᵐ x, grad u x - 1 = 0) : ∀ x, u x = x := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : NoncompactSpace (Sp n) := NormedSpace.noncompactSpace ℝ (Sp n)
  have hφ : ContDiff ℝ 1 fun y => u y - y := h.smooth.sub contDiff_id
  have h1 : (fun x => grad u x - 1) = fun _ => 0 :=
    (Continuous.ae_eq_iff_eq volume ((continuous_grad h.smooth).sub continuous_const) continuous_const).1 hG
  have h2 : ∀ x, fderiv ℝ (fun y => u y - y) x = 0 := fun x => by
    have h3 : grad (fun y => u y - y) x = 0 := by
      rw [← add_sub_cancel_left 1 (grad (fun y => u y - y) x), ← grad_sub_id h.smooth]; exact congrFun h1 x
    have h4 := (LinearMap.toMatrix' (R := ℝ) (m := Fin n) (n := Fin n)).map_eq_zero_iff.1 h3
    ext v i
    exact congrFun (LinearMap.congr_fun h4 v) i
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 ∉ tsupport fun y => u y - y := by
    by_contra hcon
    push Not at hcon
    exact noncompact_univ (Sp n) (by rw [← Set.eq_univ_of_forall hcon]; exact h.compact.isCompact)
  intro x
  have h5 := is_const_of_fderiv_eq_zero (hφ.differentiable (by norm_num)) h2 x x0
  rw [image_eq_zero_of_notMem_tsupport (f := fun y => u y - y) hx0] at h5
  exact sub_eq_zero.1 h5

/-- **Theorem 1.1, equality**, all `n ≥ 2`: only the identity. -/
theorem equality_only_id (hn : 2 ≤ n) (h : Fixed Ω u) (hdet : ∀ x, 0 ≤ (grad u x).det)
    (he : ∫ x in Ω, frobSq (grad u x - 1) = (1 + √((n : ℝ) - 1)) * ∫ x in Ω, distSq (grad u x)) :
    ∀ x, u x = x := by
  rw [h.int_frob, h.int_dist] at he
  exact h.eq_id (by omega) (h.admissible.eq hn h.det.1 h.det.2.le
    (Filter.Eventually.of_forall fun x => by simpa using hdet x) he)

/-- **`n = 2`**: no condition on the determinant is needed. -/
theorem plane_upper {Ω : Set (Sp 2)} {u : Sp 2 → Sp 2} (h : Fixed Ω u) :
    ∫ x in Ω, frobSq (grad u x - 1) ≤ 2 * ∫ x in Ω, distSq (grad u x) := by
  rw [h.int_frob, h.int_dist]
  exact h.admissible.plane h.det.1 h.det.2.le

theorem plane_equality {Ω : Set (Sp 2)} {u : Sp 2 → Sp 2} (h : Fixed Ω u)
    (he : ∫ x in Ω, frobSq (grad u x - 1) = 2 * ∫ x in Ω, distSq (grad u x)) : ∀ x, u x = x := by
  rw [h.int_frob, h.int_dist] at he
  exact h.eq_id (by norm_num) (h.admissible.plane_eq h.det.1 h.det.2.le he)

/-- **Theorem 1.4**, upper bound: for `det ∇u = 1` and `n ≥ 3` the constant is at most
`incConst n`, which is smaller than `1 + √(n-1)` by `incConst_lt`. -/
theorem incompressible_upper (hn : 3 ≤ n) (h : Fixed Ω u) (hdet : ∀ x, (grad u x).det = 1) :
    ∫ x in Ω, frobSq (grad u x - 1) ≤ incConst n * ∫ x in Ω, distSq (grad u x) := by
  rw [h.int_frob, h.int_dist]
  exact h.admissible.incompressible hn (Filter.Eventually.of_forall fun x => by simpa using hdet x)

/-- **Proposition 4.1** for `C¹` maps. -/
theorem small_strain (hn : 1 ≤ n) (h : Fixed Ω u) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hs : ∀ x, distSq (grad u x) ≤ ε ^ 2) :
    ∫ x in Ω, frobSq (grad u x - 1) ≤ 2 * (1 + cConst n * ε) * ∫ x in Ω, distSq (grad u x) := by
  rw [h.int_frob, h.int_dist]
  exact h.admissible.small hn h.det.1 h.det.2.le hε hε1
    (Filter.Eventually.of_forall fun x => by simpa using hs x)

end Rigidity
