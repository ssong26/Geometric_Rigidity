import Rigidity

open MeasureTheory Matrix

namespace AuditTests

-- 1. distSq 1 = 0 (proved directly from the project's definitions)
theorem test_distSq_one (n : ℕ) : Rigidity.distSq (1 : Rigidity.Mat n) = 0 := by
  apply le_antisymm
  · refine (ciInf_le (Rigidity.bdd (1 : Rigidity.Mat n)) ⟨1, by simp [Rigidity.SO]⟩).trans ?_
    simp [Rigidity.frobSq]
  · exact le_ciInf fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

-- 2. distSq is nonnegative (proved directly from the project's definitions)
theorem test_distSq_nonneg {n : ℕ} (F : Rigidity.Mat n) : 0 ≤ Rigidity.distSq F :=
  le_ciInf fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

-- 2b. distSq to SO(2) vs O(2): reflection diag(1, -1) is in O(2) \ SO(2) and has distSq = 4 ≠ 0
theorem test_distSq_SO_not_O : Rigidity.distSq (!![1, 0; 0, -1] : Rigidity.Mat 2) = 4 := by
  have hval : ∀ R : Rigidity.SO 2,
      Rigidity.frobSq ((!![1, 0; 0, -1] : Rigidity.Mat 2) - (R : Rigidity.Mat 2)) = 4 := by
    rintro ⟨R, hR1, hR2⟩
    have h00 := congrFun (congrFun hR1 0) 0
    have h11 := congrFun (congrFun hR1 1) 1
    have h01 := congrFun (congrFun hR1 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11 h01
    simp [Matrix.det_fin_two] at hR2
    -- From R^T R = I and det R = 1, we have R 0 0 = R 1 1:
    -- (R 0 0 - R 1 1)^2 + (R 0 1 + R 1 0)^2 = (R 0 0^2 + R 1 0^2) + (R 0 1^2 + R 1 1^2) - 2*(R 0 0 * R 1 1 - R 0 1 * R 1 0) = 1 + 1 - 2*1 = 0
    have hsq : (R 0 0 - R 1 1) ^ 2 + (R 0 1 + R 1 0) ^ 2 = 0 := by nlinarith
    have hdiag : R 0 0 = R 1 1 := by nlinarith [sq_nonneg (R 0 0 - R 1 1), sq_nonneg (R 0 1 + R 1 0)]
    unfold Rigidity.frobSq
    simp [Fin.sum_univ_two]
    nlinarith
  unfold Rigidity.distSq
  simp [hval]

-- 3. The gradient of the identity map is the identity matrix
theorem test_grad_id {n : ℕ} (x : Rigidity.Sp n) : Rigidity.grad (fun y : Rigidity.Sp n => y) x = 1 := by
  unfold Rigidity.grad
  rw [fderiv_fun_id]
  exact LinearMap.toMatrix'_id

-- 3b. Extra check: row/column convention of grad on a non-symmetric linear map in ℝ²
-- u(x₀, x₁) = (2*x₀ + 3*x₁, 5*x₀ + 7*x₁) has (grad u x) i j = ∂_j u_i(x), i.e. !![2, 3; 5, 7]
theorem test_grad_row_col (x : Rigidity.Sp 2) :
    Rigidity.grad (fun y : Rigidity.Sp 2 => ![2 * y 0 + 3 * y 1, 5 * y 0 + 7 * y 1]) x
      = !![2, 3; 5, 7] := by
  let A : Rigidity.Mat 2 := !![2, 3; 5, 7]
  let L : Rigidity.Sp 2 →L[ℝ] Rigidity.Sp 2 := LinearMap.toContinuousLinearMap (Matrix.toLin' A)
  have hfun : (fun y : Rigidity.Sp 2 => ![2 * y 0 + 3 * y 1, 5 * y 0 + 7 * y 1]) = L := by
    funext y
    ext i
    fin_cases i <;> simp [L, A, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hfun]
  unfold Rigidity.grad
  rw [ContinuousLinearMap.fderiv]
  change LinearMap.toMatrix' (Matrix.toLin' A) = A
  exact LinearMap.toMatrix'_toLin' A

-- 4. frobSq of a concrete 2x2 matrix has the right value:
-- frobSq !![1, 2; 3, 4] = 1^2 + 2^2 + 3^2 + 4^2 = 30
theorem test_frobSq_concrete : Rigidity.frobSq (!![1, 2; 3, 4] : Rigidity.Mat 2) = 30 := by
  unfold Rigidity.frobSq
  simp [Fin.sum_univ_two]
  norm_num

-- 4b. Check measure on Sp n: volume of unit box [0,1] × [0,2] in Sp 2 is 2
theorem test_volume_box :
    volume (Set.pi Set.univ (fun i : Fin 2 => Set.Icc (0 : ℝ) (if i = 0 then 1 else 2))) = 2 := by
  change Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) _ = 2
  rw [Measure.pi_pi]
  simp [Fin.prod_univ_two]

-- 5a. rigidity_constant specialized to n = 2 gives the constant 2
theorem test_rigidity_constant_n2 {Ω : Set (Rigidity.Sp 2)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (κ : ℝ) :
    (∀ u v : Rigidity.Sp 2 → Rigidity.Sp 2,
      ContDiff ℝ (⊤ : ℕ∞) u → ContDiff ℝ (⊤ : ℕ∞) v →
      Function.LeftInverse v u → Function.RightInverse v u →
      HasCompactSupport (fun x => u x - x) → tsupport (fun x => u x - x) ⊆ Ω →
      (∀ x, 0 < (Rigidity.grad u x).det) →
      ∫ x in Ω, Rigidity.frobSq (Rigidity.grad u x - 1) ≤
        κ * ∫ x in Ω, Rigidity.distSq (Rigidity.grad u x))
    ↔ (2 : ℝ) ≤ κ := by
  have h := Rigidity.rigidity_constant (n := 2) (by decide) hΩ hne κ
  have hconst : (1 : ℝ) + √(((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
  rwa [hconst] at h

-- 5b. rigidity_constant specialized to n = 3 gives the constant 1 + √2
theorem test_rigidity_constant_n3 {Ω : Set (Rigidity.Sp 3)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (κ : ℝ) :
    (∀ u v : Rigidity.Sp 3 → Rigidity.Sp 3,
      ContDiff ℝ (⊤ : ℕ∞) u → ContDiff ℝ (⊤ : ℕ∞) v →
      Function.LeftInverse v u → Function.RightInverse v u →
      HasCompactSupport (fun x => u x - x) → tsupport (fun x => u x - x) ⊆ Ω →
      (∀ x, 0 < (Rigidity.grad u x).det) →
      ∫ x in Ω, Rigidity.frobSq (Rigidity.grad u x - 1) ≤
        κ * ∫ x in Ω, Rigidity.distSq (Rigidity.grad u x))
    ↔ 1 + √2 ≤ κ := by
  have h := Rigidity.rigidity_constant (n := 3) (by decide) hΩ hne κ
  have hconst : (1 : ℝ) + √(((3 : ℕ) : ℝ) - 1) = 1 + √2 := by norm_num
  rwa [hconst] at h

-- 6. Axiom checks
#print axioms Rigidity.rigidity_upper_on
#print axioms Rigidity.rigidity_sharp
#print axioms Rigidity.rigidity_constant
#print axioms test_distSq_one
#print axioms test_distSq_nonneg
#print axioms test_distSq_SO_not_O
#print axioms test_grad_id
#print axioms test_grad_row_col
#print axioms test_frobSq_concrete
#print axioms test_volume_box
#print axioms test_rigidity_constant_n2
#print axioms test_rigidity_constant_n3

end AuditTests
