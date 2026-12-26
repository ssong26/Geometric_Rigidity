import Rigidity.Incompressible
/-! # The estimates for an abstract gradient field

All upper bounds use only four facts on the field `G = ∇u − I`: measurability, square integrability,
`∫ tr G = 0`, and (where a determinant occurs) `∫ (det (I+G) − 1) ≤ 0`. -/
open Finset Matrix MeasureTheory

namespace Rigidity
variable {n : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : X → Mat n}

structure Admissible (μ : Measure X) (G : X → Mat n) : Prop where
  meas : AEStronglyMeasurable G μ
  sq : Integrable (fun x => frobSq (G x)) μ
  tr : Integrable (fun x => (G x).trace) μ
  tr0 : ∫ x, (G x).trace ∂μ = 0

theorem continuous_distSq_one_add : Continuous fun A : Mat n => distSq (1 + A) := by
  have h : Continuous fun A : Mat n => 1 + A := by fun_prop
  exact continuous_distSq.comp h

theorem distSq_one_add_le (A : Mat n) : distSq (1 + A) ≤ frobSq A := by
  have := distSq_le (1 + A)
  rwa [add_sub_cancel_left] at this

theorem Admissible.dist (h : Admissible μ G) : Integrable (fun x => distSq (1 + G x)) μ := by
  have hm : AEStronglyMeasurable (fun x => distSq (1 + G x)) μ :=
    continuous_distSq_one_add.comp_aestronglyMeasurable h.meas
  refine Integrable.mono' h.sq hm (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (distSq_nonneg _)]
  exact distSq_one_add_le (G x)

/-- Integration of a pointwise inequality with the determinant. -/
theorem Admissible.integrate (h : Admissible μ G) {κ : ℝ}
    (hd : Integrable (fun x => (1 + G x).det - 1) μ) (hd0 : ∫ x, ((1 + G x).det - 1) ∂μ ≤ 0)
    (hp : ∀ᵐ x ∂μ, frobSq (G x) + 2 * (G x).trace - 2 * ((1 + G x).det - 1) ≤ κ * distSq (1 + G x)) :
    ∫ x, frobSq (G x) ∂μ ≤ κ * ∫ x, distSq (1 + G x) ∂μ := by
  have h1 := integral_mono_ae ((h.sq.add (h.tr.const_mul 2)).sub (hd.const_mul 2)) (h.dist.const_mul κ) hp
  have e1 := integral_sub (h.sq.add (h.tr.const_mul 2)) (hd.const_mul 2)
  have e2 := integral_add h.sq (h.tr.const_mul 2)
  simp only [Pi.add_apply, Pi.sub_apply] at e1 h1
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul, h.tr0] at h1
  linarith

/-- Theorem 1.1 and Remark 2.3, inequality. -/
theorem Admissible.upper (hn : 2 ≤ n) (h : Admissible μ G)
    (hd : Integrable (fun x => (1 + G x).det - 1) μ) (hd0 : ∫ x, ((1 + G x).det - 1) ∂μ ≤ 0)
    (hdet : ∀ᵐ x ∂μ, 0 ≤ (1 + G x).det) :
    ∫ x, frobSq (G x) ∂μ ≤ (1 + √((n : ℝ) - 1)) * ∫ x, distSq (1 + G x) ∂μ := by
  refine h.integrate hd hd0 ?_
  filter_upwards [hdet] with x hx
  simpa using pointwise_distSq hn _ hx

/-- Theorem 1.1, equality for `n ≥ 3`. -/
theorem Admissible.eq_three (hn : 3 ≤ n) (h : Admissible μ G)
    (hd : Integrable (fun x => (1 + G x).det - 1) μ) (hd0 : ∫ x, ((1 + G x).det - 1) ∂μ ≤ 0)
    (hdet : ∀ᵐ x ∂μ, 0 ≤ (1 + G x).det)
    (he : ∫ x, frobSq (G x) ∂μ = (1 + √((n : ℝ) - 1)) * ∫ x, distSq (1 + G x) ∂μ) :
    ∀ᵐ x ∂μ, G x = 0 := by
  set κ := 1 + √((n : ℝ) - 1)
  -- the deficit is nonnegative and has integral `≤ 0`
  set D : X → ℝ := fun x => κ * distSq (1 + G x) - (frobSq (G x) + 2 * (G x).trace - 2 * ((1 + G x).det - 1)) with hD
  have hDi : Integrable D μ := (h.dist.const_mul κ).sub ((h.sq.add (h.tr.const_mul 2)).sub (hd.const_mul 2))
  have hD0 : 0 ≤ᵐ[μ] D := by
    filter_upwards [hdet] with x hx
    have := pointwise_distSq (by omega : 2 ≤ n) _ hx
    simp only [add_sub_cancel_left] at this
    simp only [hD, Pi.zero_apply]; linarith
  have hDint : ∫ x, D x ∂μ = 2 * ∫ x, ((1 + G x).det - 1) ∂μ := by
    have e0 := integral_sub (h.dist.const_mul κ) ((h.sq.add (h.tr.const_mul 2)).sub (hd.const_mul 2))
    have e1 := integral_sub (h.sq.add (h.tr.const_mul 2)) (hd.const_mul 2)
    have e2 := integral_add h.sq (h.tr.const_mul 2)
    simp only [Pi.add_apply, Pi.sub_apply] at e0 e1
    simp only [hD]
    rw [e0, e1, e2, integral_const_mul, integral_const_mul, integral_const_mul, h.tr0, he]; ring
  have hD1 := integral_nonneg_of_ae hD0
  have hdz : ∫ x, ((1 + G x).det - 1) ∂μ = 0 := by linarith
  have hDz : D =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hD0 hDi).1 (by rw [hDint, hdz, mul_zero])
  have key : ∀ᵐ x ∂μ, (1 + G x).det ≤ 1 ∧ ((1 + G x).det = 1 → distSq (1 + G x) = 0) := by
    filter_upwards [hdet, hDz] with x hx hx0
    refine pointwise_eq hn _ hx ?_
    simp only [hD, Pi.zero_apply] at hx0
    rw [add_sub_cancel_left]; linarith
  have hone : (fun x => 1 - (1 + G x).det) =ᵐ[μ] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ ?_).1 ?_
    · filter_upwards [key] with x hx
      simp only [Pi.zero_apply]; linarith [hx.1]
    · exact hd.neg.congr (Filter.Eventually.of_forall fun x => by simp)
    · have : ∫ x, (1 - (1 + G x).det) ∂μ = -∫ x, ((1 + G x).det - 1) ∂μ := by
        rw [← integral_neg]; exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp)
      rw [this, hdz, neg_zero]
  have hdistz : ∫ x, distSq (1 + G x) ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [key, hone] with x hx hx1
    simp only [Pi.zero_apply] at hx1 ⊢
    exact hx.2 (by linarith)
  rw [hdistz, mul_zero] at he
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x => frobSq_nonneg _) h.sq).1 he]
    with x hx
  exact frobSq_eq_zero hx

/-- `n = 2` without a condition on the determinant: inequality. -/
theorem Admissible.plane {G : X → Mat 2} (h : Admissible μ G)
    (hd : Integrable (fun x => (1 + G x).det - 1) μ) (hd0 : ∫ x, ((1 + G x).det - 1) ∂μ ≤ 0) :
    ∫ x, frobSq (G x) ∂μ ≤ 2 * ∫ x, distSq (1 + G x) ∂μ := by
  refine h.integrate hd hd0 (Filter.Eventually.of_forall fun x => ?_)
  have := plane_identity (1 + G x)
  rw [add_sub_cancel_left] at this
  nlinarith [sq_nonneg (√(frobSq (1 + G x) + 2 * (1 + G x).det) - 2)]

/-- `n = 2` without a condition on the determinant: equality. -/
theorem Admissible.plane_eq {G : X → Mat 2} (h : Admissible μ G)
    (hd : Integrable (fun x => (1 + G x).det - 1) μ) (hd0 : ∫ x, ((1 + G x).det - 1) ∂μ ≤ 0)
    (he : ∫ x, frobSq (G x) ∂μ = 2 * ∫ x, distSq (1 + G x) ∂μ) :
    ∀ᵐ x ∂μ, G x = 0 := by
  set D : X → ℝ := fun x => 2 * distSq (1 + G x) - (frobSq (G x) + 2 * (G x).trace - 2 * ((1 + G x).det - 1)) with hD
  have hDs : ∀ x, D x = (√(frobSq (1 + G x) + 2 * (1 + G x).det) - 2) ^ 2 := fun x => by
    have := plane_identity (1 + G x)
    rw [add_sub_cancel_left] at this
    simp only [hD]; linarith
  have hDi : Integrable D μ := (h.dist.const_mul 2).sub ((h.sq.add (h.tr.const_mul 2)).sub (hd.const_mul 2))
  have hD0 : 0 ≤ᵐ[μ] D := Filter.Eventually.of_forall fun x => by rw [hDs]; exact sq_nonneg _
  have hDint : ∫ x, D x ∂μ = 2 * ∫ x, ((1 + G x).det - 1) ∂μ := by
    have e0 := integral_sub (h.dist.const_mul 2) ((h.sq.add (h.tr.const_mul 2)).sub (hd.const_mul 2))
    have e1 := integral_sub (h.sq.add (h.tr.const_mul 2)) (hd.const_mul 2)
    have e2 := integral_add h.sq (h.tr.const_mul 2)
    simp only [Pi.add_apply, Pi.sub_apply] at e0 e1
    simp only [hD]
    rw [e0, e1, e2, integral_const_mul, integral_const_mul, integral_const_mul, h.tr0, he]; ring
  have hD1 := integral_nonneg_of_ae hD0
  have hdz : ∫ x, ((1 + G x).det - 1) ∂μ = 0 := by linarith
  have hDz : D =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hD0 hDi).1 (by rw [hDint, hdz, mul_zero])
  -- `ϑ² + ω² = -4 ϑ`
  have hθ : ∀ᵐ x ∂μ, (G x).trace ^ 2 + (G x 1 0 - G x 0 1) ^ 2 = -4 * (G x).trace := by
    filter_upwards [hDz] with x hx
    rw [hDs, Pi.zero_apply] at hx
    have h1 : √(frobSq (1 + G x) + 2 * (1 + G x).det) = 2 := by
      have := pow_eq_zero_iff (two_ne_zero) |>.1 hx; linarith
    have h2 : frobSq (1 + G x) + 2 * (1 + G x).det = 4 := by
      have h3 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).1 h1; linarith
    rw [frobSq, Matrix.det_fin_two] at h2
    simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply_eq, ne_eq, one_ne_zero, zero_ne_one,
      not_false_eq_true, Matrix.one_apply_ne] at h2
    rw [Matrix.trace_fin_two]; nlinarith
  have htr : (fun x => -(G x).trace) =ᵐ[μ] 0 := by
    have hi : Integrable (fun x => -(G x).trace) μ := h.tr.neg
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hi).1 (by rw [integral_neg, h.tr0, neg_zero])
    filter_upwards [hθ] with x hx
    simp only [Pi.zero_apply]
    nlinarith [sq_nonneg (G x).trace, sq_nonneg (G x 1 0 - G x 0 1)]
  have hfr : ∫ x, frobSq (G x) ∂μ = 0 := by
    have : ∫ x, frobSq (G x) ∂μ = ∫ x, -2 * ((1 + G x).det - 1) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hθ, htr] with x hx hx1
      simp only [Pi.zero_apply] at hx1
      have h1 : (G x).trace = 0 := by linarith
      rw [h1] at hx
      rw [Matrix.trace_fin_two] at h1
      have h2 : G x 1 0 - G x 0 1 = 0 := by nlinarith [sq_nonneg (G x 1 0 - G x 0 1)]
      have h3 : G x 1 1 = -G x 0 0 := by linarith
      have h4 : G x 1 0 = G x 0 1 := by linarith
      rw [frobSq, Matrix.det_fin_two]
      simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply_eq, ne_eq, one_ne_zero, zero_ne_one,
        not_false_eq_true, Matrix.one_apply_ne]
      rw [h3, h4]; ring
    rw [this, integral_const_mul, hdz, mul_zero]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x => frobSq_nonneg _) h.sq).1 hfr]
    with x hx
  exact frobSq_eq_zero hx

/-- Theorem 1.1, equality for every `n ≥ 2`. -/
theorem Admissible.eq (hn : 2 ≤ n) (h : Admissible μ G)
    (hd : Integrable (fun x => (1 + G x).det - 1) μ) (hd0 : ∫ x, ((1 + G x).det - 1) ∂μ ≤ 0)
    (hdet : ∀ᵐ x ∂μ, 0 ≤ (1 + G x).det)
    (he : ∫ x, frobSq (G x) ∂μ = (1 + √((n : ℝ) - 1)) * ∫ x, distSq (1 + G x) ∂μ) :
    ∀ᵐ x ∂μ, G x = 0 := by
  rcases Nat.lt_or_ge 2 n with h3 | h3
  · exact h.eq_three h3 hd hd0 hdet he
  · obtain rfl : n = 2 := le_antisymm h3 hn
    refine h.plane_eq hd hd0 ?_
    rw [he]; norm_num

/-- Incompressible fields, `n ≥ 3`. -/
theorem Admissible.incompressible (hn : 3 ≤ n) (h : Admissible μ G)
    (hdet : ∀ᵐ x ∂μ, (1 + G x).det = 1) :
    ∫ x, frobSq (G x) ∂μ ≤ incConst n * ∫ x, distSq (1 + G x) ∂μ := by
  have hz : (fun x => (1 + G x).det - 1) =ᵐ[μ] 0 := by
    filter_upwards [hdet] with x hx; simp [hx]
  refine h.integrate ((integrable_zero _ _ _).congr hz.symm) (by rw [integral_eq_zero_of_ae hz]) ?_
  filter_upwards [hdet] with x hx
  have := pointwise_inc hn hx
  rw [add_sub_cancel_left] at this
  rw [hx]; linarith

/-- Small strain. -/
theorem Admissible.small (hn : 1 ≤ n) (h : Admissible μ G)
    (hd : Integrable (fun x => (1 + G x).det - 1) μ) (hd0 : ∫ x, ((1 + G x).det - 1) ∂μ ≤ 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) (hs : ∀ᵐ x ∂μ, distSq (1 + G x) ≤ ε ^ 2) :
    ∫ x, frobSq (G x) ∂μ ≤ 2 * (1 + cConst n * ε) * ∫ x, distSq (1 + G x) ∂μ := by
  refine h.integrate hd hd0 ?_
  filter_upwards [hs] with x hx
  simpa using pointwise_small hn hε hε1 hx

end Rigidity
