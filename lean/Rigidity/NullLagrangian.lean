import Rigidity.Matrix
/-! # `∫ tr ∇φ = 0` and `∫ (det(1+∇φ) − 1) = 0` for `C¹` compactly supported `φ`
Proof: `x ↦ x + tφ(x)` is a bijection for small `t`, so the change of variables formula gives the
identity for small `t`; `det(1+tM)` is a polynomial of degree `≤ n` in `t`, and both statements
follow by Lagrange interpolation. -/
open Finset Matrix MeasureTheory Polynomial

namespace Rigidity
variable {n : ℕ}
abbrev Sp (n : ℕ) := Fin n → ℝ

/-- The matrix of partial derivatives, `(grad u x) i j = ∂ⱼ uᵢ (x)`. -/
noncomputable def grad (u : Sp n → Sp n) (x : Sp n) : Mat n :=
  LinearMap.toMatrix' (fderiv ℝ u x : Sp n →ₗ[ℝ] Sp n)

theorem grad_apply (u : Sp n → Sp n) (x : Sp n) (i j : Fin n) :
    grad u x i j = fderiv ℝ u x (Pi.single j 1) i := by
  simp [grad, LinearMap.toMatrix'_apply]

theorem continuous_grad {u : Sp n → Sp n} (hu : ContDiff ℝ 1 u) : Continuous (grad u) := by
  refine continuous_matrix fun i j => ?_
  simp only [grad_apply]
  exact (continuous_apply i).comp ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const)

theorem grad_id_add {φ : Sp n → Sp n} (hφ : ContDiff ℝ 1 φ) (x : Sp n) :
    grad (fun y => y + φ y) x = 1 + grad φ x := by
  have h : fderiv ℝ (fun y => y + φ y) x = ContinuousLinearMap.id ℝ (Sp n) + fderiv ℝ φ x := by
    exact ((hasFDerivAt_id x).add (hφ.differentiable (by norm_num) x).hasFDerivAt).fderiv
  unfold grad
  rw [h]
  simp [LinearMap.toMatrix'_id]

theorem grad_support {φ : Sp n → Sp n} {x : Sp n} (hx : x ∉ tsupport φ) : grad φ x = 0 := by
  have : fderiv ℝ φ x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ h)
  simp [grad, this]

/-- The polynomial `det(1 + X M)`. -/
noncomputable def dpoly (M : Mat n) : ℝ[X] := det (1 + (X : ℝ[X]) • M.map C)

theorem dpoly_eval (M : Mat n) (t : ℝ) : (dpoly M).eval t = (1 + t • M).det := by
  unfold dpoly
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h] <;> ring

theorem dpoly_natDegree (M : Mat n) : (dpoly M).natDegree ≤ n := by
  have := natDegree_det_X_add_C_le M (1 : Mat n)
  rw [Matrix.map_one _ (map_zero C) (map_one C), add_comm, Fintype.card_fin] at this
  exact this

/-- Small perturbations of the identity preserve the total volume. -/
theorem integral_det_small {φ : Sp n → Sp n} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → ∫ x, ((1 + t • grad φ x).det - 1) = 0 := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hφ (by norm_num)
  refine ⟨1 / (C + 1), by positivity, fun t ht => ?_⟩
  have htC : |t| * C < 1 := by
    calc |t| * C ≤ 1 / (C + 1) * C := by gcongr
      _ < 1 := by rw [one_div_mul_eq_div, div_lt_one (by positivity)]; linarith
  set f : Sp n → Sp n := fun x => x + t • φ x with hf
  have hlip : ∀ x y, ‖t • φ x - t • φ y‖ ≤ |t| * C * ‖x - y‖ := by
    intro x y
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    gcongr
    simpa [dist_eq_norm] using hC.dist_le_mul x y
  have hinj : Function.Injective f := by
    intro x y hxy
    have h1 : x - y = -(t • φ x - t • φ y) := by
      have : x + t • φ x = y + t • φ y := hxy
      rw [neg_sub, sub_eq_sub_iff_add_eq_add, this, add_comm]
    have h2 := hlip x y
    rw [← norm_neg, ← h1] at h2
    have h3 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  have hsurj : Function.Surjective f := by
    intro y
    have hct : ContractingWith (Real.toNNReal (|t| * C)) (fun x => y - t • φ x) := by
      refine ⟨by rw [Real.toNNReal_lt_one]; exact htC, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
      have := hlip a b
      rwa [show y - t • φ a - (y - t • φ b) = -(t • φ a - t • φ b) by abel, norm_neg]
    refine ⟨hct.fixedPoint, ?_⟩
    have := hct.fixedPoint_isFixedPt
    have h2 : y - t • φ hct.fixedPoint = hct.fixedPoint := this
    show hct.fixedPoint + t • φ hct.fixedPoint = y
    nth_rewrite 1 [← h2]; abel
  have hdf : ∀ x, HasFDerivAt f (ContinuousLinearMap.id ℝ (Sp n) + t • fderiv ℝ φ x) x := fun x =>
    (hasFDerivAt_id x).add ((hφ.differentiable (by norm_num) x).hasFDerivAt.const_smul t)
  have hdet : ∀ x, (ContinuousLinearMap.id ℝ (Sp n) + t • fderiv ℝ φ x).det
      = (1 + t • grad φ x).det := by
    intro x
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
    congr 1
    simp [grad, LinearMap.toMatrix'_id]
  have hnorm : ∀ x, ‖fderiv ℝ φ x‖ ≤ C := fun x => norm_fderiv_le_of_lipschitz ℝ hC
  have hpos : ∀ x, 0 < (1 + t • grad φ x).det := by
    intro x
    set g : ℝ → ℝ := fun s => (1 + s • (t • grad φ x)).det with hg
    have hgc : Continuous g := by
      refine Continuous.matrix_det ?_
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hne : ∀ s ∈ Set.Icc (0 : ℝ) 1, g s ≠ 0 := by
      intro s hs h0
      obtain ⟨v, hv, hv2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have h3 : v = -(s * t) • (fderiv ℝ φ x v) := by
        have h4 : grad φ x *ᵥ v = fderiv ℝ φ x v := by
          unfold grad; rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
        rw [Matrix.add_mulVec, Matrix.one_mulVec, smul_smul, Matrix.smul_mulVec, h4] at hv2
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hv2
      have h5 : ‖v‖ ≤ |t| * C * ‖v‖ := by
        calc ‖v‖ = |s * t| * ‖fderiv ℝ φ x v‖ := by
              conv_lhs => rw [h3]
              rw [norm_smul, Real.norm_eq_abs, abs_neg]
          _ ≤ |t| * (C * ‖v‖) := by
              refine mul_le_mul ?_ ?_ (norm_nonneg _) (abs_nonneg t)
              · rw [abs_mul, abs_of_nonneg hs.1]
                exact mul_le_of_le_one_left (abs_nonneg t) hs.2
              · exact (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right (hnorm x) (norm_nonneg v))
          _ = _ := by ring
      have h6 : 0 < ‖v‖ := norm_pos_iff.2 hv
      nlinarith
    by_contra hcon
    push Not at hcon
    have h1 : g 1 ≤ 0 := by simpa [hg] using hcon
    have h0 : 0 ≤ g 0 := by simp [hg]
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hgc.continuousOn ⟨h1, h0⟩
    exact hne s hs hs0
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Sp n)
  set B := Metric.closedBall (0 : Sp n) r with hB
  have hfB : ∀ x ∉ B, f x = x := by
    intro x hx
    have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hr h)
    simp [hf, this]
  have himg : f '' B = B := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      by_contra h
      have := hinj (hfB _ h)
      rw [this] at h
      exact h hx
    · intro y hy
      obtain ⟨x, rfl⟩ := hsurj y
      by_cases hx : x ∈ B
      · exact ⟨x, hx, rfl⟩
      · rw [hfB x hx] at hy; exact absurd hy hx
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_closedBall : MeasurableSet B) (fun x _ => (hdf x).hasFDerivWithinAt)
    hinj.injOn (fun _ => (1 : ℝ))
  rw [himg] at hcv
  have hcont : Continuous fun x => (1 + t • grad φ x).det :=
    Continuous.matrix_det (continuous_const.add ((continuous_grad hφ).const_smul t))
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hzero : ∀ x, x ∉ B → (1 + t • grad φ x).det - 1 = 0 := by
    intro x hx
    rw [grad_support fun h => hx (hr h)]; simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    integral_sub (hcont.continuousOn.integrableOn_compact hBc)
      (continuousOn_const.integrableOn_compact hBc), hcv, sub_eq_zero]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [hdet, abs_of_pos (hpos x), smul_eq_mul, mul_one]

/-- Any linear functional of the polynomial `det(1+X∇φ)`, minus its value on `1`, integrates to 0. -/
theorem integral_functional {φ : Sp n → Sp n} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (L : ℝ[X] →ₗ[ℝ] ℝ) : ∫ x, (L (dpoly (grad φ x)) - L 1) = 0 := by
  obtain ⟨δ, hδ, hint⟩ := integral_det_small hφ hc
  set node : ℕ → ℝ := fun i => i * (δ / (n + 1)) with hnode
  have hinj : Set.InjOn node (range (n + 1)) := by
    intro i _ j _ hij
    have : (0 : ℝ) < δ / (n + 1) := by positivity
    exact_mod_cast mul_right_cancel₀ this.ne' hij
  have hsmall : ∀ i ∈ range (n + 1), |node i| ≤ δ := by
    intro i hi
    have h1 : (i : ℝ) ≤ n + 1 := by exact_mod_cast (mem_range.1 hi).le
    rw [abs_of_nonneg (by positivity)]
    calc (i : ℝ) * (δ / (n + 1)) ≤ (n + 1) * (δ / (n + 1)) := by gcongr
      _ = δ := by field_simp
  have key : ∀ p : ℝ[X], p.natDegree ≤ n →
      L p = ∑ i ∈ range (n + 1), p.eval (node i) * L (Lagrange.basis (range (n + 1)) node i) := by
    intro p hp
    have hd : p.degree < (range (n + 1)).card := by
      rw [card_range]
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hp)
    conv_lhs => rw [Lagrange.eq_interpolate hinj hd, Lagrange.interpolate_apply]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have h1 := key 1 (by simp)
  have hpt : ∀ x, L (dpoly (grad φ x)) - L 1 = ∑ i ∈ range (n + 1),
      ((1 + node i • grad φ x).det - 1) * L (Lagrange.basis (range (n + 1)) node i) := by
    intro x
    rw [key _ (dpoly_natDegree _), h1, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [dpoly_eval, eval_one]; ring
  simp_rw [hpt]
  rw [integral_finsetSum]
  · refine sum_eq_zero fun i hi => ?_
    rw [integral_mul_const, hint _ (hsmall i hi), zero_mul]
  · intro i _
    refine Integrable.mul_const ?_ _
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (Continuous.matrix_det (continuous_const.add
        ((continuous_grad hφ).const_smul (node i)))).sub continuous_const
    · refine HasCompactSupport.intro hc.isCompact fun x hx => ?_
      rw [grad_support hx]; simp

theorem integral_trace_grad {φ : Sp n → Sp n} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ x, (grad φ x).trace = 0 := by
  have := integral_functional hφ hc (Polynomial.lcoeff ℝ 1)
  simpa [dpoly, coeff_det_one_add_X_smul_one, Polynomial.coeff_one] using this

theorem integral_det_grad {φ : Sp n → Sp n} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ x, ((1 + grad φ x).det - 1) = 0 := by
  have := integral_functional hφ hc (Polynomial.leval 1)
  simpa [dpoly_eval] using this

end Rigidity
