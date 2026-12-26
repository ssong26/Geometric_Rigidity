import Rigidity.Scalar
/-! # The matrix inequality -/
open Finset Matrix

namespace Rigidity
variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Squared Frobenius norm. -/
def frobSq (A : Mat n) : ℝ := ∑ i, ∑ j, A i j ^ 2

theorem frobSq_eq_trace (A : Mat n) : frobSq A = (Aᵀ * A).trace := by
  unfold frobSq Matrix.trace
  rw [Finset.sum_comm]
  simp [Matrix.mul_apply, sq]

theorem frobSq_nonneg (A : Mat n) : 0 ≤ frobSq A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem frobSq_sub (A B : Mat n) :
    frobSq (A - B) = frobSq A - 2 * (Bᵀ * A).trace + frobSq B := by
  have h : (Bᵀ * A).trace = ∑ i, ∑ j, A i j * B i j := by
    unfold Matrix.trace
    rw [Finset.sum_comm]
    simp [Matrix.mul_apply, mul_comm]
  rw [h]
  unfold frobSq
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Matrix.sub_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Existence of principal stretches `v`, with `|M|² = Σ v²`, `det M = Π v`, `tr M ≤ Σ v`. -/
theorem exists_stretches (M : Mat n) (hM : 0 ≤ M.det) :
    ∃ v : Fin n → ℝ, (∀ i, 0 ≤ v i) ∧ frobSq M = ∑ i, v i ^ 2 ∧ M.det = ∏ i, v i ∧
      M.trace ≤ ∑ i, v i := by
  have hH : (Mᵀ * M).IsHermitian := by
    have := Matrix.isHermitian_conjTranspose_mul_self M
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hpsd : (Mᵀ * M).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self M
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have h0 : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hpsd.eigenvalues_nonneg i
  refine ⟨fun i => √(hH.eigenvalues i), fun i => Real.sqrt_nonneg _, ?_, ?_, ?_⟩
  · rw [frobSq_eq_trace, hH.trace_eq_sum_eigenvalues]
    exact sum_congr rfl fun i _ => by simp [Real.sq_sqrt (h0 i)]
  · have h1 : M.det ^ 2 = (∏ i, √(hH.eigenvalues i)) ^ 2 := by
      have h2 := hH.det_eq_prod_eigenvalues
      rw [Matrix.det_mul, Matrix.det_transpose] at h2
      rw [sq, h2, ← prod_pow]
      exact prod_congr rfl fun i _ => by simp [Real.sq_sqrt (h0 i)]
    exact (sq_eq_sq₀ hM (prod_nonneg fun i _ => Real.sqrt_nonneg _)).1 h1
  · set U : Mat n := (hH.eigenvectorUnitary : Mat n) with hU
    have hUU : Uᵀ * U = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have hUU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hUU
    have hsp : Uᵀ * (Mᵀ * M) * U = Matrix.diagonal hH.eigenvalues := by
      have h3 : (Mᵀ * M) * U = U * Matrix.diagonal hH.eigenvalues := by
        ext i j
        have := congrFun (hH.mulVec_eigenvectorBasis j) i
        rw [Matrix.mul_diagonal]
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hU, mul_comm] using this
      rw [Matrix.mul_assoc, h3, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    have htr : M.trace = ∑ i, ∑ j, U j i * (M * U) j i := by
      have : M.trace = (Uᵀ * (M * U)).trace := by
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hUU', Matrix.mul_one]
      rw [this]; simp [Matrix.trace, Matrix.mul_apply]
    rw [htr]
    refine sum_le_sum fun i _ => ?_
    have h4 : ∑ j, U j i ^ 2 = 1 := by
      have := congrFun (congrFun hUU i) i
      simpa [Matrix.mul_apply, sq] using this
    have h5 : ∑ j, (M * U) j i ^ 2 = hH.eigenvalues i := by
      have h6 : (M * U)ᵀ * (M * U) = Matrix.diagonal hH.eigenvalues := by
        rw [← hsp, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      have := congrFun (congrFun h6 i) i
      rw [Matrix.mul_apply] at this
      simpa [sq] using this
    have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => U j i) (fun j => (M * U) j i)
    rw [h4, h5, one_mul] at this
    exact Real.le_sqrt_of_sq_le this

/-- `SO(n)` as a set of matrices. -/
def SO (n : ℕ) : Set (Mat n) := {R | Rᵀ * R = 1 ∧ R.det = 1}

theorem pointwise {q : ℝ} (hq : 0 < q) (hn : (n : ℝ) = q ^ 2 + 1) (F R : Mat n) (hR : R ∈ SO n)
    (hF : 0 ≤ F.det) :
    frobSq (F - 1) + 2 * (F - 1).trace - 2 * (F.det - 1) ≤ (1 + q) * frobSq (F - R) := by
  obtain ⟨hR1, hR2⟩ := hR
  have hR1' : R * Rᵀ = 1 := mul_eq_one_comm.1 hR1
  have hd : (Rᵀ * F).det = F.det := by rw [Matrix.det_mul, Matrix.det_transpose, hR2, one_mul]
  obtain ⟨v, hv, h1, h2, h3⟩ := exists_stretches (Rᵀ * F) (by rw [hd]; exact hF)
  have h4 : frobSq (Rᵀ * F) = frobSq F := by
    rw [frobSq_eq_trace, frobSq_eq_trace, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc R, hR1', Matrix.one_mul]
  have h5 := h_nonneg hq (by simpa using hn) _ v rfl hv
  unfold h at h5
  rw [← h1, ← h2, hd, h4] at h5
  have hone : frobSq (1 : Mat n) = n := by rw [frobSq_eq_trace]; simp
  have hRn : frobSq R = n := by rw [frobSq_eq_trace, hR1]; simp
  rw [frobSq_sub, frobSq_sub, hone, hRn, Matrix.trace_sub, Matrix.transpose_one, Matrix.one_mul,
    Matrix.trace_one, Fintype.card_fin, hn]
  have := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 2 * (1 + q))
  nlinarith

end Rigidity
