import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open scoped Matrix BigOperators

namespace Rigidity

/-- `q = √(n - 1)`. -/
noncomputable def qConst (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) - 1)

/-- `K_n = 1 + √(n - 1)`. -/
noncomputable def KConst (n : ℕ) : ℝ :=
  1 + qConst n

/-- Euclidean norm on `Fin n → ℝ`. -/
noncomputable def euclidNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (v i) ^ 2)

/-- Squared Frobenius norm of an `n × n` real matrix. -/
def frobNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2

/-- Frobenius norm of an `n × n` real matrix. -/
noncomputable def frobNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (frobNormSq A)

/-- Frobenius distance from `F` to `SO(n)`. -/
noncomputable def distSO {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf { d : ℝ | ∃ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, d = frobNorm (F - R.1) }

/-- Squared Frobenius distance from `F` to `SO(n)`. -/
noncomputable def distSOSq {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (distSO F) ^ 2

/-- Jacobian matrix `∇u(x)` with `(∇u(x))_{i j} = ∂_j u_i(x)`. -/
noncomputable def jac {n : ℕ} (u : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ u x).toLinearMap

/-- Singular values of `F`: square roots of eigenvalues of `Fᵀ F`. -/
noncomputable def singularValues {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  fun i => Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self F).eigenvalues i)

/-- The scalar function `h(v)` of Lemma 2.1 (Equation 2.1). -/
noncomputable def hScalar {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  qConst n * (∑ i : Fin n, (v i) ^ 2)
    - 2 * (1 + qConst n) * (∑ i : Fin n, v i)
    + 2 * (∏ i : Fin n, v i)
    + qConst n * (1 + qConst n) ^ 2

/-! ### Basic properties of constants and Frobenius norm -/

lemma qConst_sq {n : ℕ} (hn : 1 ≤ n) : (qConst n) ^ 2 = (n : ℝ) - 1 := by
  unfold qConst
  have h : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact Real.sq_sqrt h

lemma qConst_ge_one {n : ℕ} (hn : 2 ≤ n) : 1 ≤ qConst n := by
  unfold qConst
  have h : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt ((n : ℝ) - 1) := Real.sqrt_le_sqrt h

lemma qConst_pos {n : ℕ} (hn : 2 ≤ n) : 0 < qConst n :=
  lt_of_lt_of_le zero_lt_one (qConst_ge_one hn)

lemma qConst_gt_one {n : ℕ} (hn : 3 ≤ n) : 1 < qConst n := by
  unfold qConst
  have h : (1 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_lt_sqrt zero_le_one h

lemma nat_cast_eq_qConst_sq_add_one {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) = (qConst n) ^ 2 + 1 := by
  linarith [qConst_sq hn]

lemma frobNormSq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNormSq A := by
  unfold frobNormSq
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

lemma frobNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

lemma frobNorm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (frobNorm A) ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

lemma frobNormSq_eq_trace_transpose_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq A = (Aᵀ * A).trace := by
  unfold frobNormSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma frobNormSq_eq_trace_mul_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq A = (A * Aᵀ).trace := by
  unfold frobNormSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma frobNormSq_sub_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq (A - B) = frobNormSq A - 2 * (Bᵀ * A).trace + frobNormSq B := by
  rw [frobNormSq_eq_trace_transpose_mul (A - B),
      frobNormSq_eq_trace_transpose_mul A,
      frobNormSq_eq_trace_transpose_mul B]
  have h1 : (A - B)ᵀ * (A - B) = Aᵀ * A - Aᵀ * B - Bᵀ * A + Bᵀ * B := by
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  rw [h1, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
  have htr : (Aᵀ * B).trace = (Bᵀ * A).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  linarith

lemma frobNormSq_one {n : ℕ} : frobNormSq (1 : Matrix (Fin n) (Fin n) ℝ) = (n : ℝ) := by
  rw [frobNormSq_eq_trace_transpose_mul]
  simp [Matrix.trace_one]

lemma frobNormSq_orth {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) : frobNormSq R = (n : ℝ) := by
  have h1 : Rᵀ * R = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hR
  rw [frobNormSq_eq_trace_transpose_mul, h1]
  simp [Matrix.trace_one]

lemma frobNormSq_sub_one {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq (F - 1) = frobNormSq F - 2 * F.trace + (n : ℝ) := by
  rw [frobNormSq_sub_eq, frobNormSq_one]
  simp

lemma distSO_nonneg {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ distSO F := by
  unfold distSO
  apply Real.sInf_nonneg
  rintro d ⟨R, rfl⟩
  exact frobNorm_nonneg _

lemma distSO_le_frobNorm {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    distSO F ≤ frobNorm (F - R.1) := by
  unfold distSO
  apply csInf_le
  · exact ⟨0, by rintro d ⟨Q, rfl⟩; exact frobNorm_nonneg _⟩
  · exact ⟨R, rfl⟩

lemma distSOSq_le_frobNormSq {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    distSOSq F ≤ frobNormSq (F - R.1) := by
  unfold distSOSq
  rw [← frobNorm_sq]
  exact pow_le_pow_left₀ (distSO_nonneg F) (distSO_le_frobNorm F R) 2

lemma le_distSOSq_of_forall {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, c ≤ frobNormSq (F - R.1)) :
    c ≤ distSOSq F := by
  unfold distSOSq
  have hsqrt : Real.sqrt c ≤ distSO F := by
    unfold distSO
    have hne : { d : ℝ | ∃ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, d = frobNorm (F - R.1) }.Nonempty :=
      ⟨frobNorm (F - 1), ⟨1, rfl⟩⟩
    apply le_csInf hne
    rintro d ⟨R, rfl⟩
    unfold frobNorm
    exact Real.sqrt_le_sqrt (h R)
  calc c = (Real.sqrt c) ^ 2 := (Real.sq_sqrt hc).symm
    _ ≤ (distSO F) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg c) hsqrt 2

lemma frobNormSq_eq_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    unfold frobNormSq at h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg (A i j)).mp h i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      sq_nonneg (A i j)).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · rintro rfl
    simp [frobNormSq]

lemma singularValues_nonneg {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    0 ≤ singularValues F i :=
  Real.sqrt_nonneg _

end Rigidity
