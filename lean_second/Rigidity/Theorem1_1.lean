import Rigidity.Lemma2_1
import Rigidity.Lemma2_2
import Rigidity.NullLagrangian
import Mathlib.Analysis.Calculus.MeanValue

open scoped Matrix BigOperators Topology
open MeasureTheory

namespace Rigidity

/-! ### Continuity of `frobNorm`, `distSO`, and `distSOSq` -/

lemma continuous_frobNormSq {n : ℕ} : Continuous (frobNormSq (n := n)) := by
  unfold frobNormSq
  fun_prop

lemma continuous_frobNorm {n : ℕ} : Continuous (frobNorm (n := n)) :=
  continuous_frobNormSq.sqrt

lemma frobNorm_triangle {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  -- Use Mathlib's frobeniusNormedAddCommGroup triangle inequality or Cauchy-Schwarz directly
  have hsq : frobNormSq (A + B) ≤ (frobNorm A + frobNorm B) ^ 2 := by
    have hAB : frobNormSq (A + B) = frobNormSq A + 2 * (Aᵀ * B).trace + frobNormSq B := by
      have h := frobNormSq_sub_eq A (-B)
      simp only [sub_neg_eq_add, Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg,
        frobNormSq_eq_trace_transpose_mul (-B), Matrix.mul_neg, neg_neg] at h
      have htr : (Bᵀ * A).trace = (Aᵀ * B).trace := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [← frobNormSq_eq_trace_transpose_mul B, htr] at h
      linarith
    have hcs : ((Aᵀ * B).trace) ^ 2 ≤ frobNormSq A * frobNormSq B := by
      -- Cauchy-Schwarz on Fin n × Fin n
      have htr : (Aᵀ * B).trace = ∑ p : Fin n × Fin n, A p.1 p.2 * B p.1 p.2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          Fintype.sum_prod_type]
        rw [Finset.sum_comm]
      have hA : frobNormSq A = ∑ p : Fin n × Fin n, (A p.1 p.2) ^ 2 := by
        simp only [frobNormSq, Fintype.sum_prod_type]
      have hB : frobNormSq B = ∑ p : Fin n × Fin n, (B p.1 p.2) ^ 2 := by
        simp only [frobNormSq, Fintype.sum_prod_type]
      rw [htr, hA, hB]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p : Fin n × Fin n => A p.1 p.2) (fun p : Fin n × Fin n => B p.1 p.2)
    have htr_le : (Aᵀ * B).trace ≤ frobNorm A * frobNorm B := by
      have hnn : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
      have hsq' : ((Aᵀ * B).trace) ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
        rw [mul_pow, frobNorm_sq, frobNorm_sq]; exact hcs
      nlinarith [sq_nonneg ((Aᵀ * B).trace - frobNorm A * frobNorm B)]
    rw [hAB]
    have hsqA : (frobNorm A) ^ 2 = frobNormSq A := frobNorm_sq A
    have hsqB : (frobNorm B) ^ 2 = frobNormSq B := frobNorm_sq B
    nlinarith
  have hnn : 0 ≤ frobNorm A + frobNorm B := add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  unfold frobNorm
  exact (Real.sqrt_le_left hnn).mpr hsq

lemma distSO_sub_le_frobNorm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    distSO A - distSO B ≤ frobNorm (A - B) := by
  have hne : { d : ℝ | ∃ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, d = frobNorm (B - R.1) }.Nonempty :=
    ⟨frobNorm (B - 1), ⟨1, rfl⟩⟩
  have hle : distSO A - frobNorm (A - B) ≤ distSO B := by
    change distSO A - frobNorm (A - B) ≤ sInf _
    apply le_csInf hne
    rintro d ⟨R, rfl⟩
    have h1 : distSO A ≤ frobNorm (A - R.1) := distSO_le_frobNorm A R
    have h2 : frobNorm (A - R.1) ≤ frobNorm (A - B) + frobNorm (B - R.1) := by
      have : A - R.1 = (A - B) + (B - R.1) := by abel
      rw [this]
      exact frobNorm_triangle (A - B) (B - R.1)
    linarith
  linarith

lemma continuous_distSO {n : ℕ} : Continuous (distSO (n := n)) := by
  rw [continuous_iff_continuousAt]
  intro A
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hcont : Continuous (fun B => frobNorm (A - B)) :=
    continuous_frobNorm.comp (continuous_const.sub continuous_id)
  have hopen : IsOpen { B : Matrix (Fin n) (Fin n) ℝ | frobNorm (A - B) < ε } :=
    isOpen_lt hcont continuous_const
  have hmem : A ∈ { B : Matrix (Fin n) (Fin n) ℝ | frobNorm (A - B) < ε } := by
    simp [frobNorm, frobNormSq, hε]
  filter_upwards [hopen.mem_nhds hmem] with B hB
  have hsymm : frobNorm (B - A) = frobNorm (A - B) := by
    unfold frobNorm frobNormSq
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply]; ring
  rw [Real.dist_eq, abs_lt]
  have h1 := distSO_sub_le_frobNorm B A
  have h2 := distSO_sub_le_frobNorm A B
  rw [hsymm] at h1
  constructor <;> linarith

lemma continuous_distSOSq {n : ℕ} : Continuous (distSOSq (n := n)) :=
  continuous_distSO.pow 2

lemma distSOSq_one {n : ℕ} : distSOSq (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  have hle : distSOSq (1 : Matrix (Fin n) (Fin n) ℝ) ≤
      frobNormSq (1 - (1 : Matrix.specialOrthogonalGroup (Fin n) ℝ).1) :=
    distSOSq_le_frobNormSq 1 1
  exact le_antisymm (by simpa [frobNormSq] using hle) (sq_nonneg _)

/-! ### Main Theorem 1.1 (`C¹` compactly supported case) -/

/-- **Theorem 1.1 (`C¹` compactly supported case)**:
For `n ≥ 2`, open `Ω ⊆ ℝ^n`, and `u ∈ C¹(ℝ^n; ℝ^n)` with `u - id` compactly supported in `Ω`
and `det(∇u) ≥ 0` on `Ω`,
`∫_Ω |∇u - I|² ≤ K_n ∫_Ω dist²(∇u, SO(n))`. -/
theorem theorem_1_1_c1 {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Fin n → ℝ)} (_hΩ : IsOpen Ω)
    (u : (Fin n → ℝ) → (Fin n → ℝ))
    (hu : ContDiff ℝ 1 u)
    (hsupp : HasCompactSupport (fun x => u x - x))
    (hsub : tsupport (fun x => u x - x) ⊆ Ω)
    (hdet : ∀ x ∈ Ω, 0 ≤ (jac u x).det) :
    ∫ x in Ω, frobNormSq (jac u x - 1) ≤
      KConst n * ∫ x in Ω, distSOSq (jac u x) := by
  let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x => u x - x
  have hφ_diff : ContDiff ℝ 1 φ := hu.sub contDiff_id
  -- det(jac u x) ≥ 0 everywhere (outside tsupport φ ⊆ Ω, jac u x = 1 so det = 1 ≥ 0)
  have hdet_all : ∀ x, 0 ≤ (jac u x).det := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact hdet x (hsub hx)
    · rw [jac_eq_one_of_notMem_tsupport hx, Matrix.det_one]; exact zero_le_one
  -- Pointwise Lemma 2.2 everywhere
  have hpw : ∀ x, KConst n * distSOSq (jac u x) - frobNormSq (jac u x - 1) =
      hScalar (singularValues (jac u x)) + 2 * ((jac φ x).trace - ((jac u x).det - 1)) := by
    intro x
    have hjacφ : jac φ x = jac u x - 1 := by
      have := jac_sub (u := u) (v := fun y => y) ((hu.differentiable one_ne_zero) x)
        (differentiableAt_id (x := x))
      rwa [jac_id] at this
    rw [hjacφ]
    exact lemma_2_2 hn (jac u x) (hdet_all x)
  -- Compact support and integrability of all terms
  have hcont_jac : Continuous (jac u) := continuous_jac hu
  have hcont_dist : Continuous (fun x => distSOSq (jac u x)) := continuous_distSOSq.comp hcont_jac
  have hcont_frob : Continuous (fun x => frobNormSq (jac u x - 1)) :=
    continuous_frobNormSq.comp (hcont_jac.sub continuous_const)
  have hcont_tr : Continuous (fun x => (jac φ x).trace) := by
    have h : Continuous (jac φ) := continuous_jac hφ_diff
    simp only [Matrix.trace, Matrix.diag]
    fun_prop
  have hcont_det : Continuous (fun x => (jac u x).det - 1) :=
    hcont_jac.matrix_det.sub continuous_const
  have hsupp_dist : HasCompactSupport (fun x => distSOSq (jac u x)) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => by
      by_contra hnot
      apply hx
      dsimp only
      rw [jac_eq_one_of_notMem_tsupport hnot, distSOSq_one]
  have hsupp_frob : HasCompactSupport (fun x => frobNormSq (jac u x - 1)) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => by
      by_contra hnot
      apply hx
      dsimp only
      rw [jac_eq_one_of_notMem_tsupport hnot, sub_self]; simp [frobNormSq]
  have hsupp_tr : HasCompactSupport (fun x => (jac φ x).trace) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => by
      by_contra hnot
      have hjacφ : jac φ x = 0 := by
        have := jac_sub (u := u) (v := fun y => y) ((hu.differentiable one_ne_zero) x)
          (differentiableAt_id (x := x))
        rw [jac_id, jac_eq_one_of_notMem_tsupport hnot, sub_self] at this
        exact this
      apply hx
      dsimp only
      rw [hjacφ, Matrix.trace_zero]
  have hsupp_det : HasCompactSupport (fun x => (jac u x).det - 1) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => by
      by_contra hnot
      apply hx
      dsimp only
      rw [jac_eq_one_of_notMem_tsupport hnot, Matrix.det_one, sub_self]
  have hint_dist : Integrable (fun x => distSOSq (jac u x)) :=
    hcont_dist.integrable_of_hasCompactSupport hsupp_dist
  have hint_frob : Integrable (fun x => frobNormSq (jac u x - 1)) :=
    hcont_frob.integrable_of_hasCompactSupport hsupp_frob
  have hint_tr : Integrable (fun x => (jac φ x).trace) :=
    hcont_tr.integrable_of_hasCompactSupport hsupp_tr
  have hint_det : Integrable (fun x => (jac u x).det - 1) :=
    hcont_det.integrable_of_hasCompactSupport hsupp_det
  -- Set integrals on Ω equal full integrals on ℝ^n
  have hΩ_frob : ∫ x in Ω, frobNormSq (jac u x - 1) = ∫ x, frobNormSq (jac u x - 1) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hnot : x ∉ tsupport φ := fun h => hx (hsub h)
      rw [jac_eq_one_of_notMem_tsupport hnot, sub_self]; simp [frobNormSq]
  have hΩ_dist : ∫ x in Ω, distSOSq (jac u x) = ∫ x, distSOSq (jac u x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hnot : x ∉ tsupport φ := fun h => hx (hsub h)
      rw [jac_eq_one_of_notMem_tsupport hnot, distSOSq_one]
  rw [hΩ_frob, hΩ_dist]
  -- Integrate the pointwise identity
  have hint_h : Integrable (fun x => hScalar (singularValues (jac u x))) := by
    have heq : (fun x => hScalar (singularValues (jac u x))) =
        fun x => (KConst n * distSOSq (jac u x) - frobNormSq (jac u x - 1)) -
          2 * ((jac φ x).trace - ((jac u x).det - 1)) := by
      ext x; linarith [hpw x]
    rw [heq]
    exact ((hint_dist.const_mul _).sub hint_frob).sub ((hint_tr.sub hint_det).const_mul 2)
  have h_nonneg : 0 ≤ ∫ x, hScalar (singularValues (jac u x)) :=
    integral_nonneg fun x => lemma_2_1 hn (singularValues (jac u x)) (singularValues_nonneg _)
  have h_id : KConst n * (∫ x, distSOSq (jac u x)) - (∫ x, frobNormSq (jac u x - 1)) =
      ∫ x, hScalar (singularValues (jac u x)) := by
    calc KConst n * (∫ x, distSOSq (jac u x)) - (∫ x, frobNormSq (jac u x - 1))
        = (∫ x, KConst n * distSOSq (jac u x)) - (∫ x, frobNormSq (jac u x - 1)) := by
          rw [integral_const_mul]
      _ = ∫ x, (KConst n * distSOSq (jac u x) - frobNormSq (jac u x - 1)) :=
          (integral_sub (hint_dist.const_mul _) hint_frob).symm
      _ = ∫ x, (hScalar (singularValues (jac u x)) +
            2 * ((jac φ x).trace - ((jac u x).det - 1))) := by
          refine integral_congr_ae (Filter.Eventually.of_forall hpw)
      _ = (∫ x, hScalar (singularValues (jac u x))) +
            2 * ((∫ x, (jac φ x).trace) - (∫ x, ((jac u x).det - 1))) := by
          have hint_br : Integrable (fun x => 2 * ((jac φ x).trace - ((jac u x).det - 1))) :=
            (hint_tr.sub hint_det).const_mul 2
          rw [integral_add hint_h hint_br, integral_const_mul, integral_sub hint_tr hint_det]
      _ = ∫ x, hScalar (singularValues (jac u x)) := by
          rw [integral_trace_jac_eq_zero hφ_diff hsupp,
              integral_det_jac_sub_one_eq_zero (by omega) hu hsupp]
          ring
  linarith

/-! ### Equality case of Theorem 1.1 (`C¹`, `n ≥ 3`) -/

/-- **Theorem 1.1 (equality case for `n ≥ 3`, `C¹` compactly supported)**:
If `n ≥ 3` and equality holds in Theorem 1.1, then `u x = x` for all `x`. -/
theorem theorem_1_1_c1_eq {n : ℕ} (hn : 3 ≤ n) {Ω : Set (Fin n → ℝ)} (_hΩ : IsOpen Ω)
    (u : (Fin n → ℝ) → (Fin n → ℝ))
    (hu : ContDiff ℝ 1 u)
    (hsupp : HasCompactSupport (fun x => u x - x))
    (hsub : tsupport (fun x => u x - x) ⊆ Ω)
    (hdet : ∀ x ∈ Ω, 0 ≤ (jac u x).det)
    (heq : ∫ x in Ω, frobNormSq (jac u x - 1) =
      KConst n * ∫ x in Ω, distSOSq (jac u x)) :
    ∀ x, u x = x := by
  have hn2 : 2 ≤ n := by omega
  let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x => u x - x
  have hφ_diff : ContDiff ℝ 1 φ := hu.sub contDiff_id
  have hdet_all : ∀ x, 0 ≤ (jac u x).det := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact hdet x (hsub hx)
    · rw [jac_eq_one_of_notMem_tsupport hx, Matrix.det_one]; exact zero_le_one
  have hpw : ∀ x, KConst n * distSOSq (jac u x) - frobNormSq (jac u x - 1) =
      hScalar (singularValues (jac u x)) + 2 * ((jac φ x).trace - ((jac u x).det - 1)) := by
    intro x
    have hjacφ : jac φ x = jac u x - 1 := by
      have := jac_sub (u := u) (v := fun y => y) ((hu.differentiable one_ne_zero) x)
        (differentiableAt_id (x := x))
      rwa [jac_id] at this
    rw [hjacφ]
    exact lemma_2_2 hn2 (jac u x) (hdet_all x)
  have hcont_jac : Continuous (jac u) := continuous_jac hu
  have hcont_dist : Continuous (fun x => distSOSq (jac u x)) := continuous_distSOSq.comp hcont_jac
  have hcont_frob : Continuous (fun x => frobNormSq (jac u x - 1)) :=
    continuous_frobNormSq.comp (hcont_jac.sub continuous_const)
  have hcont_tr : Continuous (fun x => (jac φ x).trace) := by
    have h : Continuous (jac φ) := continuous_jac hφ_diff
    simp only [Matrix.trace, Matrix.diag]
    fun_prop
  have hcont_det : Continuous (fun x => (jac u x).det - 1) :=
    hcont_jac.matrix_det.sub continuous_const
  have hsupp_dist : HasCompactSupport (fun x => distSOSq (jac u x)) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => by
      by_contra hnot
      apply hx; dsimp only; rw [jac_eq_one_of_notMem_tsupport hnot, distSOSq_one]
  have hsupp_frob : HasCompactSupport (fun x => frobNormSq (jac u x - 1)) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => by
      by_contra hnot
      apply hx; dsimp only; rw [jac_eq_one_of_notMem_tsupport hnot, sub_self]; simp [frobNormSq]
  have hsupp_tr : HasCompactSupport (fun x => (jac φ x).trace) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => by
      by_contra hnot
      have hjacφ : jac φ x = 0 := by
        have := jac_sub (u := u) (v := fun y => y) ((hu.differentiable one_ne_zero) x)
          (differentiableAt_id (x := x))
        rw [jac_id, jac_eq_one_of_notMem_tsupport hnot, sub_self] at this; exact this
      apply hx; dsimp only; rw [hjacφ, Matrix.trace_zero]
  have hsupp_det : HasCompactSupport (fun x => (jac u x).det - 1) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => by
      by_contra hnot
      apply hx; dsimp only; rw [jac_eq_one_of_notMem_tsupport hnot, Matrix.det_one, sub_self]
  have hint_dist : Integrable (fun x => distSOSq (jac u x)) :=
    hcont_dist.integrable_of_hasCompactSupport hsupp_dist
  have hint_frob : Integrable (fun x => frobNormSq (jac u x - 1)) :=
    hcont_frob.integrable_of_hasCompactSupport hsupp_frob
  have hint_tr : Integrable (fun x => (jac φ x).trace) :=
    hcont_tr.integrable_of_hasCompactSupport hsupp_tr
  have hint_det : Integrable (fun x => (jac u x).det - 1) :=
    hcont_det.integrable_of_hasCompactSupport hsupp_det
  have hΩ_frob : ∫ x in Ω, frobNormSq (jac u x - 1) = ∫ x, frobNormSq (jac u x - 1) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hnot : x ∉ tsupport φ := fun h => hx (hsub h)
      rw [jac_eq_one_of_notMem_tsupport hnot, sub_self]; simp [frobNormSq]
  have hΩ_dist : ∫ x in Ω, distSOSq (jac u x) = ∫ x, distSOSq (jac u x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hnot : x ∉ tsupport φ := fun h => hx (hsub h)
      rw [jac_eq_one_of_notMem_tsupport hnot, distSOSq_one]
  rw [hΩ_frob, hΩ_dist] at heq
  -- Hence ∫ hScalar(singularValues(jac u x)) = 0
  have hcont_h : Continuous (fun x => hScalar (singularValues (jac u x))) := by
    have hfun : (fun x => hScalar (singularValues (jac u x))) =
        fun x => (KConst n * distSOSq (jac u x) - frobNormSq (jac u x - 1)) -
          2 * ((jac φ x).trace - ((jac u x).det - 1)) := by
      ext x; linarith [hpw x]
    rw [hfun]
    exact ((continuous_const.mul hcont_dist).sub hcont_frob).sub ((hcont_tr.sub hcont_det).const_mul 2)
  have hint_h : Integrable (fun x => hScalar (singularValues (jac u x))) := by
    have hfun : (fun x => hScalar (singularValues (jac u x))) =
        fun x => (KConst n * distSOSq (jac u x) - frobNormSq (jac u x - 1)) -
          2 * ((jac φ x).trace - ((jac u x).det - 1)) := by
      ext x; linarith [hpw x]
    rw [hfun]
    exact ((hint_dist.const_mul _).sub hint_frob).sub ((hint_tr.sub hint_det).const_mul 2)
  have hint_h_zero : ∫ x, hScalar (singularValues (jac u x)) = 0 := by
    have h_id : KConst n * (∫ x, distSOSq (jac u x)) - (∫ x, frobNormSq (jac u x - 1)) =
        ∫ x, hScalar (singularValues (jac u x)) := by
      calc KConst n * (∫ x, distSOSq (jac u x)) - (∫ x, frobNormSq (jac u x - 1))
          = (∫ x, KConst n * distSOSq (jac u x)) - (∫ x, frobNormSq (jac u x - 1)) := by
            rw [integral_const_mul]
        _ = ∫ x, (KConst n * distSOSq (jac u x) - frobNormSq (jac u x - 1)) :=
            (integral_sub (hint_dist.const_mul _) hint_frob).symm
        _ = ∫ x, (hScalar (singularValues (jac u x)) +
              2 * ((jac φ x).trace - ((jac u x).det - 1))) := by
            refine integral_congr_ae (Filter.Eventually.of_forall hpw)
        _ = (∫ x, hScalar (singularValues (jac u x))) +
              2 * ((∫ x, (jac φ x).trace) - (∫ x, ((jac u x).det - 1))) := by
            have hint_br : Integrable (fun x => 2 * ((jac φ x).trace - ((jac u x).det - 1))) :=
              (hint_tr.sub hint_det).const_mul 2
            rw [integral_add hint_h hint_br, integral_const_mul, integral_sub hint_tr hint_det]
        _ = ∫ x, hScalar (singularValues (jac u x)) := by
            rw [integral_trace_jac_eq_zero hφ_diff hsupp,
                integral_det_jac_sub_one_eq_zero (by omega) hu hsupp]
            ring
    linarith
  -- Continuous nonnegative function with zero integral vanishes everywhere
  have hh_zero : ∀ x, hScalar (singularValues (jac u x)) = 0 := by
    have hae : (fun x => hScalar (singularValues (jac u x))) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => lemma_2_1 hn2 _ (singularValues_nonneg _))
        hint_h).mp hint_h_zero
    intro x
    exact congrFun (hcont_h.ae_eq_iff_eq volume continuous_const |>.mp hae) x
  -- By Lemma 2.1 equality case, det(jac u x) ∈ {0, 1} for every x
  have hdet_01 : ∀ x, (jac u x).det = 0 ∨ (jac u x).det = 1 := by
    intro x
    have hcases := (lemma_2_1_eq_iff hn _ (singularValues_nonneg _)).mp (hh_zero x)
    rw [← prod_singularValues (jac u x) (hdet_all x)]
    rcases hcases with hall | ⟨i₀, hi₀, _⟩
    · right; exact Finset.prod_eq_one fun i _ => hall i
    · left; exact Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
  -- Since det(jac u) is continuous on connected ℝ^n and equals 1 outside compact support, det = 1 everywhere
  have hdet_one : ∀ x, (jac u x).det = 1 := by
    -- Find a point x₀ outside tsupport φ
    obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : Fin n → ℝ)
    let x₀ : Fin n → ℝ := fun _ => max R 0 + 1
    have hx₀_not : x₀ ∉ tsupport φ := by
      intro hmem
      have hball := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hball
      have hle : |max R 0 + 1| ≤ ‖x₀‖ := by
        have h0 : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
        simpa [x₀, Real.norm_eq_abs] using norm_le_pi_norm x₀ ⟨0, by omega⟩
      have hpos : 0 < max R 0 + 1 := by positivity
      rw [abs_of_pos hpos] at hle
      linarith [le_max_left R 0]
    have hx₀_det : (jac u x₀).det = 1 := by
      rw [jac_eq_one_of_notMem_tsupport hx₀_not, Matrix.det_one]
    -- Connectedness: {x | det(jac u x) = 1} is clopen and nonempty
    let S : Set (Fin n → ℝ) := { x | (jac u x).det = 1 }
    have hS_closed : IsClosed S := isClosed_eq hcont_jac.matrix_det continuous_const
    have hS_open : IsOpen S := by
      have hcompl : Sᶜ = { x | (jac u x).det = 0 } := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, S]
        constructor
        · intro hne; exact (hdet_01 x).resolve_right hne
        · intro h0 h1; linarith
      rw [← isClosed_compl_iff, hcompl]
      exact isClosed_eq hcont_jac.matrix_det continuous_const
    have hS_univ : S = Set.univ :=
      isClopen_iff.mp ⟨hS_closed, hS_open⟩ |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨x₀, hx₀_det⟩)
    intro x
    have : x ∈ S := by rw [hS_univ]; trivial
    exact this
  -- Hence all singular values are 1 everywhere, so distSOSq (jac u x) = 0 everywhere
  have hdist_zero : ∀ x, distSOSq (jac u x) = 0 := by
    intro x
    have hcases := (lemma_2_1_eq_iff hn _ (singularValues_nonneg _)).mp (hh_zero x)
    have hall : ∀ i, singularValues (jac u x) i = 1 := by
      rcases hcases with h | ⟨i₀, hi₀, _⟩
      · exact h
      · exfalso
        have h0 : (jac u x).det = 0 := by
          rw [← prod_singularValues (jac u x) (hdet_all x)]
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
        linarith [hdet_one x]
    rw [distSOSq_eq_of_det_nonneg (jac u x) (hdet_all x)]
    simp only [hall, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    ring
  -- Plug into heq to get ∫ frobNormSq (jac u x - 1) = 0, hence jac u x = 1 everywhere
  have hfrob_int_zero : ∫ x, frobNormSq (jac u x - 1) = 0 := by
    rw [heq]
    simp [hdist_zero]
  have hfrob_zero : ∀ x, frobNormSq (jac u x - 1) = 0 := by
    have hae : (fun x => frobNormSq (jac u x - 1)) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => frobNormSq_nonneg _) hint_frob).mp hfrob_int_zero
    intro x
    exact congrFun (hcont_frob.ae_eq_iff_eq volume continuous_const |>.mp hae) x
  have hfderiv_φ_zero : ∀ x, fderiv ℝ φ x = 0 := by
    intro x
    have hjac1 : jac u x = 1 := sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp (hfrob_zero x))
    have hjacφ0 : jac φ x = 0 := by
      have := jac_sub (u := u) (v := fun y => y) ((hu.differentiable one_ne_zero) x)
        (differentiableAt_id (x := x))
      rw [jac_id, hjac1, sub_self] at this
      exact this
    ext v i
    -- fderiv ℝ φ x v = (jac φ x) *ᵥ v = 0
    have hlin : (fderiv ℝ φ x).toLinearMap = Matrix.toLin' (jac φ x) := by
      unfold jac
      exact (LinearMap.toMatrix'.symm_apply_apply (fderiv ℝ φ x).toLinearMap).symm
    have hv : fderiv ℝ φ x v = (jac φ x).mulVec v := by
      change (fderiv ℝ φ x).toLinearMap v = _
      rw [hlin]; rfl
    rw [hv, hjacφ0, Matrix.zero_mulVec]
    rfl
  -- Hence φ is constant on ℝ^n, and vanishes outside compact support, so φ = 0
  have hφ_const : ∀ x y, φ x = φ y := fun x y =>
    is_const_of_fderiv_eq_zero (hφ_diff.differentiable one_ne_zero) hfderiv_φ_zero x y
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : Fin n → ℝ)
  let x₀ : Fin n → ℝ := fun _ => max R 0 + 1
  have hx₀_not : x₀ ∉ tsupport φ := by
    intro hmem
    have hball := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hle : |max R 0 + 1| ≤ ‖x₀‖ := by
      simpa [x₀, Real.norm_eq_abs] using norm_le_pi_norm x₀ ⟨0, by omega⟩
    have hpos : 0 < max R 0 + 1 := by positivity
    rw [abs_of_pos hpos] at hle
    linarith [le_max_left R 0]
  have hφ_x₀ : φ x₀ = 0 := image_eq_zero_of_notMem_tsupport hx₀_not
  intro x
  have h0 : φ x = 0 := (hφ_const x x₀).trans hφ_x₀
  exact sub_eq_zero.mp h0

end Rigidity
