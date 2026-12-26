import Rigidity.Diffeo
import Rigidity.Step
/-! # Volume-preserving maps from a potential

For a smooth function `S` with compact support and two vectors `m`, `w`, the maps
`A x = x + (∂_w S)(x) m` and `B x = x + (∂_m S)(x) w` have the same Jacobian determinant
`1 + ∂_m ∂_w S`. Hence `B ∘ A⁻¹` preserves volume. -/
open Matrix MeasureTheory Set Filter Topology

namespace Rigidity
variable {n : ℕ}

/-- The gradient of a scalar function, as a vector. -/
noncomputable def nab (φ : Sp n → ℝ) (x : Sp n) : Sp n := fun j => fderiv ℝ φ x (Pi.single j 1)

theorem nab_dot (φ : Sp n → ℝ) (x v : Sp n) : nab φ x ⬝ᵥ v = fderiv ℝ φ x v := by
  conv_rhs => rw [← Finset.univ_sum_single v, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (Pi.single j (v j) : Sp n) = v j • Pi.single j 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul, nab, mul_comm]

theorem grad_shear {φ : Sp n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (a x : Sp n) :
    grad (fun x => x + φ x • a) x = 1 + vecMulVec a (nab φ x) := by
  have h1 : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ.differentiable (by simp) x).hasFDerivAt
  have h2 := (hasFDerivAt_id x).add (h1.smul_const a)
  have h3 : HasFDerivAt (fun x => x + φ x • a) _ x := h2
  ext i j
  rw [grad_apply, h3.fderiv]
  simp [vecMulVec_apply, nab, Matrix.one_apply, Pi.single_apply, mul_comm]

theorem grad_mulVec_eq (u : Sp n → Sp n) (x v : Sp n) : grad u x *ᵥ v = fderiv ℝ u x v := by
  conv_rhs => rw [← Finset.univ_sum_single v, map_sum]
  funext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (Pi.single j (v j) : Sp n) = v j • Pi.single j 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, Pi.smul_apply, smul_eq_mul, grad_apply, mul_comm]

theorem grad_comp {φ ψ : Sp n → Sp n} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (x : Sp n) : grad (φ ∘ ψ) x = grad φ (ψ x) * grad ψ x := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, grad_mulVec_eq, grad_mulVec_eq, grad_mulVec_eq,
    fderiv_comp x (hφ.differentiable (by simp) _) (hψ.differentiable (by simp) _)]
  rfl

theorem grad_congr {φ ψ : Sp n → Sp n} {x : Sp n} (h : φ =ᶠ[𝓝 x] ψ) : grad φ x = grad ψ x := by
  ext i j; rw [grad_apply, grad_apply, h.fderiv_eq]

theorem grad_id' (x : Sp n) : grad (fun x : Sp n => x) x = 1 := by
  ext i j; rw [grad_apply]; simp [Matrix.one_apply, Pi.single_apply]

theorem det_shear (a b : Sp n) : (1 + vecMulVec a b).det = 1 + b ⬝ᵥ a := by
  have := det_one_add_replicateCol_mul_replicateRow (ι := Unit) a b
  rwa [show replicateCol Unit a * replicateRow Unit b = vecMulVec a b by
    ext i j; simp [Matrix.mul_apply, vecMulVec_apply]] at this

/-- The inverse of `1 + m ⊗ a`. -/
noncomputable def shInv (m a : Sp n) : Mat n := 1 - (1 + a ⬝ᵥ m)⁻¹ • vecMulVec m a

theorem shInv_mul {m a : Sp n} (h : 1 + a ⬝ᵥ m ≠ 0) : (1 + vecMulVec m a) * shInv m a = 1 := by
  have e : vecMulVec m a * vecMulVec m a = (a ⬝ᵥ m) • vecMulVec m a := by
    rw [Matrix.vecMulVec_mul_vecMulVec]; ext i j; simp [vecMulVec_apply]; ring
  rw [shInv, mul_sub, mul_one, mul_smul_comm, add_mul, one_mul, e]
  have : (1 + a ⬝ᵥ m)⁻¹ • (vecMulVec m a + (a ⬝ᵥ m) • vecMulVec m a) = vecMulVec m a := by
    have h2 : vecMulVec m a + (a ⬝ᵥ m) • vecMulVec m a = (1 + a ⬝ᵥ m) • vecMulVec m a := by
      rw [add_smul, one_smul]
    rw [h2, smul_smul, inv_mul_cancel₀ h, one_smul]
  rw [this]; abel

/-- The directional derivative. -/
noncomputable def dir (S : Sp n → ℝ) (v x : Sp n) : ℝ := fderiv ℝ S x v

theorem dir_smooth {S : Sp n → ℝ} (hS : ContDiff ℝ (⊤ : ℕ∞) S) (v : Sp n) :
    ContDiff ℝ (⊤ : ℕ∞) (dir S v) :=
  (hS.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

theorem dir_symm {S : Sp n → ℝ} (hS : ContDiff ℝ (⊤ : ℕ∞) S) (v w x : Sp n) :
    nab (dir S v) x ⬝ᵥ w = nab (dir S w) x ⬝ᵥ v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ S) x :=
    (hS.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x
  have e : ∀ v w, fderiv ℝ (dir S v) x w = fderiv ℝ (fderiv ℝ S) x w v := fun v w => by
    have : HasFDerivAt (dir S v) _ x := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    rw [this.fderiv]; simp
  rw [nab_dot, nab_dot, e, e]
  have hs : IsSymmSndFDerivAt ℝ S x := hS.contDiffAt.isSymmSndFDerivAt (by simp)
  exact hs w v

theorem dir_zero {S : Sp n → ℝ} {x : Sp n} (hx : x ∉ tsupport S) (v : Sp n) : dir S v x = 0 := by
  have : fderiv ℝ S x = 0 := by
    by_contra h; exact hx (support_fderiv_subset ℝ h)
  simp [dir, this]

/-- Smooth maps of determinant one that equal the identity outside a compact subset of `U`. -/
def VolPres (U : Set (Sp n)) (ψ : Sp n → Sp n) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport (fun x => ψ x - x) ∧ tsupport (fun x => ψ x - x) ⊆ U ∧
    ∀ x, (grad ψ x).det = 1

theorem VolPres.out {U : Set (Sp n)} {ψ : Sp n → Sp n} (h : VolPres U ψ) {x : Sp n} (hx : x ∉ U) :
    ψ x = x := sub_eq_zero.1 (image_eq_zero_of_notMem_tsupport (f := fun x => ψ x - x) fun h' => hx (h.2.2.1 h'))

theorem VolPres.near {U : Set (Sp n)} {ψ : Sp n → Sp n} (h : VolPres U ψ) {x : Sp n} (hx : x ∉ U) :
    ψ =ᶠ[𝓝 x] fun x => x := by
  have := notMem_tsupport_iff_eventuallyEq.1 fun h' => hx (h.2.2.1 h')
  filter_upwards [this] with y hy using sub_eq_zero.1 hy

theorem VolPres.maps {U : Set (Sp n)} {ψ : Sp n → Sp n} (h : VolPres U ψ) {x : Sp n} (hx : x ∈ U) :
    ψ x ∈ U := by
  by_contra hc
  obtain ⟨v, _, hv, _⟩ := diffeo h.1 h.2.1 fun x => by rw [h.2.2.2]; norm_num
  exact hc (by rwa [hv.injective (h.out hc)])

/-- **The volume-preserving map with potential `S`.** -/
theorem exists_volPres {S : Sp n → ℝ} (hS : ContDiff ℝ (⊤ : ℕ∞) S) (hc : HasCompactSupport S) (m w : Sp n)
    (hpos : ∀ x, 0 < 1 + nab (dir S w) x ⬝ᵥ m) :
    ∃ ψ : Sp n → Sp n, VolPres (tsupport S) ψ ∧
      (∀ x, ∃ y, grad ψ x = (1 + vecMulVec w (nab (dir S m) y)) * shInv m (nab (dir S w) y)) ∧
      ∀ x, dir S w =ᶠ[𝓝 x] 0 → grad ψ x = 1 + vecMulVec w (nab (dir S m) x) := by
  set A : Sp n → Sp n := fun x => x + dir S w x • m with hA
  set B : Sp n → Sp n := fun x => x + dir S m x • w with hB
  have sA : ContDiff ℝ (⊤ : ℕ∞) A := contDiff_id.add ((dir_smooth hS w).smul contDiff_const)
  have sB : ContDiff ℝ (⊤ : ℕ∞) B := contDiff_id.add ((dir_smooth hS m).smul contDiff_const)
  have gA : ∀ x, grad A x = 1 + vecMulVec m (nab (dir S w) x) := grad_shear (dir_smooth hS w) m
  have gB : ∀ x, grad B x = 1 + vecMulVec w (nab (dir S m) x) := grad_shear (dir_smooth hS m) w
  have oA : ∀ x, x ∉ tsupport S → A x = x := fun x hx => by simp [hA, dir_zero hx]
  have oB : ∀ x, x ∉ tsupport S → B x = x := fun x hx => by simp [hB, dir_zero hx]
  obtain ⟨v, sv, l1, l2⟩ := diffeo sA
    (HasCompactSupport.intro hc.isCompact fun x hx => by rw [oA x hx, sub_self])
    fun x => by rw [gA, det_shear]; exact hpos x
  have ov : ∀ x, x ∉ tsupport S → v x = x := fun x hx => by
    have := l1 x; rwa [oA x hx] at this
  have gv : ∀ x, grad v x = shInv m (nab (dir S w) (v x)) := fun x => by
    have h1 := grad_comp sv sA (v x)
    rw [l2 x, gA] at h1
    have h2 : v ∘ A = fun x => x := funext l1
    rw [h2, grad_id'] at h1
    have h3 := shInv_mul (hpos (v x)).ne'
    calc grad v x = grad v x * ((1 + vecMulVec m (nab (dir S w) (v x))) * shInv m (nab (dir S w) (v x))) := by
          rw [h3, mul_one]
      _ = _ := by rw [← mul_assoc, ← h1, one_mul]
  have g0 : ∀ x, grad (B ∘ v) x = (1 + vecMulVec w (nab (dir S m) (v x))) * shInv m (nab (dir S w) (v x)) :=
    fun x => by rw [grad_comp sB sv, gB, gv]
  have o0 : ∀ x, x ∉ tsupport S → (B ∘ v) x - x = 0 := fun x hx => by
    simp only [Function.comp]; rw [ov x hx, oB x hx, sub_self]
  refine ⟨B ∘ v, ⟨sB.comp sv, HasCompactSupport.intro hc.isCompact o0,
    closure_minimal (fun x hx => by by_contra h; exact hx (o0 x h)) (isClosed_tsupport S), fun x => ?_⟩,
    fun x => ⟨v x, g0 x⟩, fun x hx => ?_⟩
  · have h3 := congrArg Matrix.det (shInv_mul (hpos (v x)).ne')
    rw [Matrix.det_mul, det_shear, Matrix.det_one] at h3
    rw [g0, Matrix.det_mul, det_shear, dir_symm hS m w]; exact h3
  · rw [← gB]
    refine grad_congr ?_
    filter_upwards [hx] with y hy
    have h1 : A y = y := by simp [hA, hy]
    have h2 : v y = y := by have := l1 y; rwa [h1] at this
    simp only [Function.comp]; rw [h2]

end Rigidity
