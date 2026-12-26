import Rigidity.ShearMap
import Rigidity.Profile
/-! # The oscillating potential -/
open Matrix MeasureTheory Set Filter Topology

namespace Rigidity
variable {n : ℕ}

theorem nab_smul {φ : Sp n → ℝ} {x : Sp n} (h : DifferentiableAt ℝ φ x) (a : ℝ) :
    nab (fun x => a * φ x) x = a • nab φ x := by
  funext j; simp only [nab, Pi.smul_apply, smul_eq_mul]; rw [fderiv_const_mul h]; rfl

theorem nab_add {φ χ : Sp n → ℝ} {x : Sp n} (h : DifferentiableAt ℝ φ x) (h' : DifferentiableAt ℝ χ x) :
    nab (fun x => φ x + χ x) x = nab φ x + nab χ x := by
  funext j; simp only [nab, Pi.add_apply]; rw [fderiv_fun_add h h']; rfl

theorem nab_wave {φ : Sp n → ℝ} {J : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hJ : ContDiff ℝ (⊤ : ℕ∞) J)
    (m : Sp n) (k θ : ℝ) (x : Sp n) :
    nab (fun x => φ x * J (k * (m ⬝ᵥ x) + θ)) x
      = J (k * (m ⬝ᵥ x) + θ) • nab φ x + (φ x * (deriv J (k * (m ⬝ᵥ x) + θ) * k)) • m := by
  have h1 : HasFDerivAt (fun x : Sp n => m ⬝ᵥ x) (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ m)) x :=
    (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ m)).hasFDerivAt
  have h2 := (h1.const_mul k).add_const θ
  have h3 := (hJ.differentiable (by simp) (k * (m ⬝ᵥ x) + θ)).hasDerivAt.comp_hasFDerivAt x h2
  have h4 := (hφ.differentiable (by simp) x).hasFDerivAt.mul h3
  have h5 : HasFDerivAt (fun x => φ x * J (k * (m ⬝ᵥ x) + θ)) _ x := h4
  funext j
  simp only [nab, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h5.fderiv]
  simp
  ring

theorem nab_continuous {φ : Sp n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : Continuous (nab φ) :=
  continuous_pi fun _ => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

theorem nab_zero {φ : Sp n → ℝ} {x : Sp n} (hx : x ∉ tsupport φ) : nab φ x = 0 :=
  funext fun _ => dir_zero hx _

theorem nab_of_const {φ : Sp n → ℝ} {x : Sp n} {a : ℝ} (h : φ =ᶠ[𝓝 x] fun _ => a) : nab φ x = 0 := by
  funext j; simp [nab, h.fderiv_eq]

theorem dir_tsupport (φ : Sp n → ℝ) (v : Sp n) : tsupport (dir φ v) ⊆ tsupport φ :=
  closure_minimal (fun x hx => by by_contra h; exact hx (dir_zero h v)) (isClosed_tsupport φ)

/-- The primitive of a bounded smooth function. -/
theorem exists_primitive {H : ℝ → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) {C : ℝ} (hC : ∀ t, |H t| ≤ C) (θ : ℝ) :
    ∃ G : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ (∀ t, deriv G t = H t) ∧ ∀ t, |G t| ≤ C * |t - θ| := by
  have hd : ∀ t, HasDerivAt (fun t => ∫ s in θ..t, H s) (H t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hH.continuous.intervalIntegrable _ _)
      (hH.continuous.stronglyMeasurableAtFilter _ _) hH.continuous.continuousAt
  have e : deriv (fun t => ∫ s in θ..t, H s) = H := funext fun t => (hd t).deriv
  refine ⟨_, contDiff_infty_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, by rw [e]; exact hH⟩,
    fun t => (hd t).deriv, fun t => ?_⟩
  exact intervalIntegral.norm_integral_le_of_norm_le_const (f := H) fun s _ => (Real.norm_eq_abs _).trans_le (hC s)

theorem exists_wave {ζ : Sp n → ℝ} {H : ℝ → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) {C : ℝ} (hC : ∀ t, |H t| ≤ C) {m w : Sp n} (hmw : m ⬝ᵥ w = 0)
    (hm : m ⬝ᵥ m = 1) (b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℝ, 0 < k → ∀ θ : ℝ, ∃ S : Sp n → ℝ, ContDiff ℝ (⊤ : ℕ∞) S ∧
      HasCompactSupport S ∧ tsupport S ⊆ tsupport ζ ∧ (∀ x, ‖nab (dir S w) x‖ ≤ K / k) ∧
      (∀ x, ‖nab (dir S m) x - (b * (ζ x * deriv H (k * (m ⬝ᵥ x) + θ))) • m‖ ≤ K / k) ∧
      ∀ x, ζ =ᶠ[𝓝 x] (fun _ => 1) → dir S w =ᶠ[𝓝 x] 0 ∧
        nab (dir S m) x = (b * deriv H (k * (m ⬝ᵥ x) + θ)) • m := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set p := dir ζ w with hp
  set q := dir ζ m with hq
  have sp : ContDiff ℝ (⊤ : ℕ∞) p := dir_smooth hζ w
  have sq' : ContDiff ℝ (⊤ : ℕ∞) q := dir_smooth hζ m
  have hdot : Continuous fun x : Sp n => m ⬝ᵥ x := Continuous.dotProduct continuous_const continuous_id
  have zp : ∀ x, x ∉ tsupport ζ → nab p x = 0 := fun x hx => nab_zero fun h => hx (dir_tsupport ζ w h)
  have zq : ∀ x, x ∉ tsupport ζ → nab q x = 0 := fun x hx => nab_zero fun h => hx (dir_tsupport ζ m h)
  obtain ⟨D1, h1⟩ := (HasCompactSupport.intro hζc.isCompact (f := fun x => (m ⬝ᵥ x) • nab p x)
    fun x hx => by simp only [zp x hx, smul_zero]).exists_bound_of_continuous (hdot.smul (nab_continuous sp))
  obtain ⟨D2, h2⟩ := (HasCompactSupport.intro hζc.isCompact (f := fun x => (m ⬝ᵥ x) • nab q x)
    fun x hx => by simp only [zq x hx, smul_zero]).exists_bound_of_continuous (hdot.smul (nab_continuous sq'))
  obtain ⟨D3, h3⟩ := (HasCompactSupport.intro hζc.isCompact (f := p)
    fun x hx => dir_zero hx w).exists_bound_of_continuous sp.continuous
  obtain ⟨D4, h4⟩ := (HasCompactSupport.intro hζc.isCompact (f := q)
    fun x hx => dir_zero hx m).exists_bound_of_continuous sq'.continuous
  obtain ⟨D5, h5⟩ := (HasCompactSupport.intro hζc.isCompact (f := nab ζ)
    fun x hx => nab_zero hx).exists_bound_of_continuous (nab_continuous hζ)
  have p1 := (norm_nonneg _).trans (h1 0)
  have p2 := (norm_nonneg _).trans (h2 0)
  have p3 := (norm_nonneg _).trans (h3 0)
  have p4 := (norm_nonneg _).trans (h4 0)
  have p5 := (norm_nonneg _).trans (h5 0)
  refine ⟨|b| * C * (D1 + D3 * ‖m‖ + (D2 + D4 * ‖m‖ + D5)), by positivity, fun k hk θ => ?_⟩
  obtain ⟨G, hG, hGd, hGb⟩ := exists_primitive hH hC θ
  set c : Sp n → ℝ := fun x => k * (m ⬝ᵥ x) + θ with hc
  have hlin : ContDiff ℝ (⊤ : ℕ∞) c :=
    (contDiff_const.mul (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ m)).contDiff).add contDiff_const
  have hGc : ∀ x, |G (c x)| ≤ C * k * |m ⬝ᵥ x| := fun x => by
    have := hGb (c x)
    rw [show c x - θ = k * (m ⬝ᵥ x) by simp [hc], abs_mul, abs_of_pos hk] at this
    linarith
  have hGn : ∀ x (a : Sp n), ‖G (c x) • a‖ ≤ C * k * ‖(m ⬝ᵥ x) • a‖ := fun x a => by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hGc x) (norm_nonneg _)
  have s0 : ∀ {φ : Sp n → ℝ} {J : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → ContDiff ℝ (⊤ : ℕ∞) J →
      ContDiff ℝ (⊤ : ℕ∞) fun x => φ x * J (c x) := fun h h' => h.mul (h'.comp hlin)
  set S : Sp n → ℝ := fun x => b / k ^ 2 * (ζ x * G (c x)) with hS
  have sS : ContDiff ℝ (⊤ : ℕ∞) S := contDiff_const.mul (s0 hζ hG)
  have oS : ∀ x, x ∉ tsupport ζ → S x = 0 := fun x hx => by
    simp [hS, image_eq_zero_of_notMem_tsupport hx]
  have nS : ∀ x, nab S x = (b / k ^ 2) • (G (c x) • nab ζ x + (ζ x * (H (c x) * k)) • m) := fun x => by
    rw [hS, nab_smul ((s0 hζ hG).differentiable (by simp) x), nab_wave hζ hG, hGd]
  have ef : dir S w = fun x => b / k ^ 2 * (p x * G (c x)) := by
    funext x
    show fderiv ℝ S x w = _
    rw [← nab_dot, nS, smul_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hmw, nab_dot]
    simp only [smul_eq_mul, hp, dir]; ring
  have eg : dir S m = fun x => b / k ^ 2 * (q x * G (c x)) + b / k * (ζ x * H (c x)) := by
    funext x
    show fderiv ℝ S x m = _
    rw [← nab_dot, nS, smul_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hm, nab_dot]
    simp only [smul_eq_mul, hq, dir]; field_simp
  have nf : ∀ x, nab (dir S w) x = (b / k ^ 2) • (G (c x) • nab p x + (p x * (H (c x) * k)) • m) := fun x => by
    rw [ef, nab_smul ((s0 sp hG).differentiable (by simp) x), nab_wave sp hG, hGd]
  have ng : ∀ x, nab (dir S m) x = (b / k ^ 2) • (G (c x) • nab q x + (q x * (H (c x) * k)) • m)
      + (b / k) • (H (c x) • nab ζ x + (ζ x * (deriv H (c x) * k)) • m) := fun x => by
    rw [eg, nab_add ((contDiff_const.mul (s0 sq' hG)).differentiable (by simp) x)
      ((contDiff_const.mul (s0 hζ hH)).differentiable (by simp) x),
      nab_smul ((s0 sq' hG).differentiable (by simp) x), nab_smul ((s0 hζ hH).differentiable (by simp) x),
      nab_wave sq' hG, nab_wave hζ hH, hGd]
  have est : ∀ (x a : Sp n) (r D D' : ℝ), ‖(m ⬝ᵥ x) • a‖ ≤ D → ‖r‖ ≤ D' →
      ‖(b / k ^ 2) • (G (c x) • a + (r * (H (c x) * k)) • m)‖ ≤ |b| * C * (D + D' * ‖m‖) / k := by
    intro x a r D D' ha hr
    have hD' := (norm_nonneg _).trans hr
    have e1 : ‖G (c x) • a‖ ≤ C * k * D := (hGn x a).trans (by gcongr)
    have e2 : ‖(r * (H (c x) * k)) • m‖ ≤ D' * (C * k) * ‖m‖ := by
      rw [norm_smul, norm_mul, norm_mul, Real.norm_eq_abs (H _), Real.norm_eq_abs k, abs_of_pos hk]
      gcongr; exact hC _
    rw [norm_smul, norm_div, Real.norm_eq_abs b, Real.norm_eq_abs (k ^ 2), abs_of_pos (pow_pos hk 2)]
    calc |b| / k ^ 2 * ‖G (c x) • a + (r * (H (c x) * k)) • m‖
        ≤ |b| / k ^ 2 * (C * k * D + D' * (C * k) * ‖m‖) := by
          gcongr; exact (norm_add_le _ _).trans (add_le_add e1 e2)
      _ = _ := by field_simp; try ring
  refine ⟨S, sS, HasCompactSupport.intro hζc.isCompact oS,
    closure_minimal (fun x hx => by by_contra h; exact hx (oS x h)) (isClosed_tsupport ζ), fun x => ?_,
    fun x => ?_, fun x hx => ?_⟩
  · rw [nf]
    refine (est x _ _ _ _ (h1 x) (h3 x)).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith [mul_nonneg p4 (norm_nonneg m)]) (by positivity)) hk.le
  · have e : nab (dir S m) x - (b * (ζ x * deriv H (c x))) • m
        = (b / k ^ 2) • (G (c x) • nab q x + (q x * (H (c x) * k)) • m) + (b / k) • (H (c x) • nab ζ x) := by
      rw [ng]
      have : (b / k) • ((ζ x * (deriv H (c x) * k)) • m) = (b * (ζ x * deriv H (c x))) • m := by
        rw [smul_smul]; congr 1; field_simp
      rw [smul_add (b / k), this]; abel
    show ‖nab (dir S m) x - (b * (ζ x * deriv H (c x))) • m‖ ≤ _
    rw [e]
    have e3 : ‖(b / k) • (H (c x) • nab ζ x)‖ ≤ |b| * C * D5 / k := by
      rw [norm_smul, norm_smul, norm_div, Real.norm_eq_abs b, Real.norm_eq_abs k, abs_of_pos hk, Real.norm_eq_abs]
      calc |b| / k * (|H (c x)| * ‖nab ζ x‖) ≤ |b| / k * (C * D5) := by gcongr; exacts [hC _, h5 x]
        _ = _ := by ring
    refine (norm_add_le _ _).trans ((add_le_add (est x _ _ _ _ (h2 x) (h4 x)) e3).trans ?_)
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hk.le
    have : 0 ≤ |b| * C * (D1 + D3 * ‖m‖) := by positivity
    linarith
  · have hn : ∀ v, dir ζ v =ᶠ[𝓝 x] fun _ => 0 := fun v => by
      filter_upwards [hx.eventuallyEq_nhds] with y hy
      simp [dir, hy.fderiv_eq]
    refine ⟨?_, ?_⟩
    · filter_upwards [hn w] with y hy
      rw [ef]; simp only [hp, hy, Pi.zero_apply, zero_mul, mul_zero]
    · have a1 : nab q x = 0 := nab_of_const (hn m)
      have a2 : q x = 0 := (hn m).self_of_nhds
      have a3 : nab ζ x = 0 := nab_of_const hx
      have a4 : ζ x = 1 := hx.self_of_nhds
      show nab (dir S m) x = (b * deriv H (c x)) • m
      rw [ng, a1, a2, a3, a4]
      simp only [smul_zero, zero_mul, zero_smul, add_zero, zero_add, one_mul, smul_smul]
      congr 1; field_simp

end Rigidity
