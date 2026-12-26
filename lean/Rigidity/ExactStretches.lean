import Rigidity.PointwiseMore
/-! # The exact distance to `SO(n)` for `det F > 0`, and Lemma 2.2 as an identity -/
open Finset Matrix

namespace Rigidity
variable {n : ℕ}

/-- For `det F > 0` the distance to `SO(n)` is `Σ (vᵢ - 1)²`, with the principal stretches `vᵢ`. -/
theorem exact_stretches (M : Mat n) (hM : 0 < M.det) :
    ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ frobSq M = ∑ i, v i ^ 2 ∧ M.det = ∏ i, v i ∧
      distSq M = ∑ i, (v i - 1) ^ 2 := by
  have hH : (Mᵀ * M).IsHermitian := by
    have := Matrix.isHermitian_conjTranspose_mul_self M
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hpsd : (Mᵀ * M).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self M
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hprod : M.det ^ 2 = ∏ i, hH.eigenvalues i := by
    have h2 := hH.det_eq_prod_eigenvalues
    rw [Matrix.det_mul, Matrix.det_transpose] at h2
    rw [sq, h2]; simp
  have h0 : ∀ i, 0 < hH.eigenvalues i := fun i =>
    lt_of_le_of_ne (hpsd.eigenvalues_nonneg i) fun h => by
      have : ∏ i, hH.eigenvalues i = 0 := prod_eq_zero (mem_univ i) h.symm
      rw [this] at hprod; nlinarith
  set v : Fin n → ℝ := fun i => √(hH.eigenvalues i) with hv
  have v0 : ∀ i, 0 < v i := fun i => Real.sqrt_pos.2 (h0 i)
  have v2 : ∀ i, v i ^ 2 = hH.eigenvalues i := fun i => Real.sq_sqrt (h0 i).le
  have f1 : frobSq M = ∑ i, v i ^ 2 := by
    rw [frobSq_eq_trace, hH.trace_eq_sum_eigenvalues]
    exact sum_congr rfl fun i _ => by simp [v2]
  have f2 : M.det = ∏ i, v i := by
    refine (sq_eq_sq₀ hM.le (prod_nonneg fun i _ => (v0 i).le)).1 ?_
    rw [hprod, ← prod_pow]; exact prod_congr rfl fun i _ => (v2 i).symm
  refine ⟨v, v0, f1, f2, ?_⟩
  set U : Mat n := (hH.eigenvectorUnitary : Mat n) with hU
  have hUU : Uᵀ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hUU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hUU
  have hsp : (Mᵀ * M) * U = U * Matrix.diagonal hH.eigenvalues := by
    ext i j
    have := congrFun (hH.mulVec_eigenvectorBasis j) i
    rw [Matrix.mul_diagonal]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hU, mul_comm] using this
  have hC : Mᵀ * M = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    rw [← hsp, Matrix.mul_assoc, hUU', Matrix.mul_one]
  apply le_antisymm
  · -- the rotation `Q = M U diag(1/v) Uᵀ`
    set E : Mat n := Matrix.diagonal fun i => (v i)⁻¹ with hE
    set S : Mat n := U * E * Uᵀ with hS
    have hSt : Sᵀ = S := by
      rw [hS, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hE,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    have key : S * (Mᵀ * M) = U * Matrix.diagonal v * Uᵀ := by
      have e : E * Matrix.diagonal hH.eigenvalues = Matrix.diagonal v := by
        rw [hE, Matrix.diagonal_mul_diagonal]; congr 1; funext i
        rw [← v2 i]; field_simp [(v0 i).ne']
      calc S * (Mᵀ * M) = S * (U * Matrix.diagonal hH.eigenvalues * Uᵀ) := congrArg (S * ·) hC
        _ = U * E * (Uᵀ * U) * Matrix.diagonal hH.eigenvalues * Uᵀ := by
            rw [hS]; simp only [Matrix.mul_assoc]
        _ = U * (E * Matrix.diagonal hH.eigenvalues) * Uᵀ := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [e]
    have hQM : (M * S)ᵀ * M = U * Matrix.diagonal v * Uᵀ := by
      rw [Matrix.transpose_mul, hSt, Matrix.mul_assoc, key]
    have hQQ : (M * S)ᵀ * (M * S) = 1 := by
      have e : Matrix.diagonal v * E = 1 := by
        rw [hE, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
        exact mul_inv_cancel₀ (v0 i).ne'
      calc (M * S)ᵀ * (M * S) = U * Matrix.diagonal v * (Uᵀ * U) * E * Uᵀ := by
            rw [← Matrix.mul_assoc, hQM, hS]; simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal v * E) * Uᵀ := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [e, Matrix.mul_one, hUU']
    have dU : U.det * U.det = 1 := by
      have := congrArg Matrix.det hUU
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    have hdet : (M * S).det = 1 := by
      generalize M * S = Q at hQM
      have h1 : Q.det * M.det = M.det := by
        have := congrArg Matrix.det hQM
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
          Matrix.det_diagonal, ← f2] at this
        rw [this]; linear_combination M.det * dU
      exact mul_right_cancel₀ hM.ne' (by rw [h1, one_mul])
    have htr : ((M * S)ᵀ * M).trace = ∑ i, v i := by
      rw [hQM, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace_diagonal]
    have h1 : distSq M ≤ frobSq (M - M * S) := ciInf_le (bdd M) ⟨M * S, hQQ, hdet⟩
    rw [frobSq_sub_rot ⟨hQQ, hdet⟩] at h1
    rw [htr, f1] at h1
    rw [sum_sub_one_sq]; linarith
  · obtain ⟨R, hR, hd⟩ := exists_distSq M
    rw [hd, frobSq_sub_rot hR, sum_sub_one_sq, f1]
    have hRR : R * Rᵀ = 1 := mul_eq_one_comm.1 hR.1
    set N : Mat n := Rᵀ * M with hN
    have hNN : Nᵀ * N = Mᵀ * M := by
      rw [hN, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc R,
        hRR, Matrix.one_mul]
    have htr : N.trace = ∑ i, ∑ j, U j i * (N * U) j i := by
      have : N.trace = (Uᵀ * (N * U)).trace := by
        rw [Matrix.trace_mul_comm Uᵀ (N * U), Matrix.mul_assoc N U, hUU', Matrix.mul_one]
      rw [this]; simp [Matrix.trace, Matrix.mul_apply]
    have hle : N.trace ≤ ∑ i, v i := by
      rw [htr]
      refine sum_le_sum fun i _ => ?_
      have h4 : ∑ j, U j i ^ 2 = 1 := by
        have := congrFun (congrFun hUU i) i
        simpa [Matrix.mul_apply, sq] using this
      have h5 : ∑ j, (N * U) j i ^ 2 = hH.eigenvalues i := by
        have h6 : (N * U)ᵀ * (N * U) = Matrix.diagonal hH.eigenvalues := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Nᵀ, hNN, hsp, ← Matrix.mul_assoc,
            hUU, Matrix.one_mul]
        have := congrFun (congrFun h6 i) i
        rw [Matrix.mul_apply] at this
        simpa [sq] using this
      have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => U j i) (fun j => (N * U) j i)
      rw [h4, h5, one_mul] at this
      exact Real.le_sqrt_of_sq_le this
    linarith

/-- **Lemma 2.2** as an identity, for `det F > 0`. -/
theorem lemma_identity (hn : 1 ≤ n) (F : Mat n) (hF : 0 < F.det) :
    ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ frobSq F = ∑ i, v i ^ 2 ∧ F.det = ∏ i, v i ∧
      (1 + √((n : ℝ) - 1)) * distSq F - frobSq (F - 1)
        = h (√((n : ℝ) - 1)) v + 2 * ((F - 1).trace - (F.det - 1)) := by
  obtain ⟨v, h0, h1, h2, h3⟩ := exact_stretches F hF
  refine ⟨v, h0, h1, h2, ?_⟩
  have hq : √((n : ℝ) - 1) ^ 2 = n - 1 := Real.sq_sqrt (by rw [sub_nonneg]; exact_mod_cast hn)
  set q := √((n : ℝ) - 1)
  have hd : h q v = q * ∑ i, v i ^ 2 - 2 * (1 + q) * ∑ i, v i + 2 * ∏ i, v i + q * (1 + q) ^ 2 := rfl
  have hn' : (n : ℝ) = q ^ 2 + 1 := by linarith
  rw [h3, sum_sub_one_sq, frobSq_sub_one, h1, hd, h2, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hn']
  ring

end Rigidity
