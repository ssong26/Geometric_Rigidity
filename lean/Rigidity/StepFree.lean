import Rigidity.Laminate
/-! # Lamination without the determinant condition, and the bound `8/3` for `n = 3` -/
open Finset Matrix MeasureTheory Set

namespace Rigidity
variable {n : ℕ}

/-- As `Attains`, but with no condition on the determinant. -/
def Reaches (f : Mat n → ℝ) (F : Mat n) (s : ℝ) : Prop :=
  ∀ U : Set (Sp n), IsOpen U → Bornology.IsBounded U → ∀ η > 0, ∃ φ : Sp n → Sp n,
    ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
    s * volume.real U - η ≤ ∫ x in U, f (F + grad φ x)

theorem reaches_const (f : Mat n → ℝ) {F : Mat n} {s : ℝ} (hs : s ≤ f F) : Reaches f F s := by
  intro U hU hb η hη
  refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp [tsupport], ?_⟩
  simp only [grad_zero, add_zero, setIntegral_const, smul_eq_mul]
  have := mul_le_mul_of_nonneg_right hs (measureReal_nonneg (μ := volume) (s := U))
  linarith

/-- **One lamination step**, without a condition on the determinant (compare `Attains.step`). -/
theorem Reaches.step {f : Mat n → ℝ} (hf : Continuous f) {F : Mat n} {a m : Sp n} {l s₁ s₂ : ℝ}
    (h0 : 0 < l) (h1 : l < 1)
    (aP : Reaches f (F + (1 - l) • vecMulVec a m) s₁) (aQ : Reaches f (F + (-l) • vecMulVec a m) s₂) :
    Reaches f F (l * s₁ + (1 - l) * s₂) := by
  intro U hU hb η hη
  -- a lower bound for `f` on all gradients that occur
  have hvc : Continuous fun b : Sp n => F + vecMulVec a b :=
    continuous_const.add (continuous_const.matrix_vecMulVec continuous_id)
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Sp n) (‖m‖ + 1)).exists_bound_of_continuousOn
    (hf.comp hvc).continuousOn
  set M := max M0 0
  have hM : ∀ b : Sp n, ‖b‖ ≤ ‖m‖ + 1 → -M ≤ f (F + vecMulVec a b) := by
    intro b hb
    have := hM0 b (by simpa using hb)
    rw [Real.norm_eq_abs] at this
    have := (abs_le.1 this).1
    have h2 := le_max_left M0 0
    simp only [Function.comp] at this
    linarith
  have hvs : ∀ s : ℝ, vecMulVec a (s • m) = s • vecMulVec a m := fun s => by
    ext i j; simp [vecMulVec_apply]; ring
  set V := volume.real U
  have hV : 0 ≤ V := measureReal_nonneg
  set A := |s₁ + M| + |s₂ + M| + 1 with hA
  have hA0 : 0 < A := by positivity
  have hAs : |l * s₁ + (1 - l) * s₂ + M| ≤ A := by
    have e : l * s₁ + (1 - l) * s₂ + M = l * (s₁ + M) + (1 - l) * (s₂ + M) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos h0, abs_of_pos (by linarith : 0 < 1 - l)]
    nlinarith [abs_nonneg (s₁ + M), abs_nonneg (s₂ + M)]
  obtain ⟨W, ζ, hWo, hWU, hWv, hζ, hζc, hζU, hζ01, hζ1⟩ :=
    exists_cutoff hU hb (by positivity : 0 < η / (4 * A))
  -- the profile
  obtain ⟨w, hw, hwl, hw1, hwA⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ l ∧ l + w < 1 ∧ w * A * V ≤ η / 4 := by
    refine ⟨min (min l ((1 - l) / 2)) (η / (4 * A * (V + 1))), by
      have : 0 < 1 - l := by linarith
      positivity, (min_le_left _ _).trans (min_le_left _ _), ?_, ?_⟩
    · have := (min_le_left (min l ((1 - l) / 2)) (η / (4 * A * (V + 1)))).trans (min_le_right _ _)
      linarith
    · calc _ ≤ η / (4 * A * (V + 1)) * A * V := by gcongr; exact min_le_right _ _
        _ = η / 4 * (V / (V + 1)) := by field_simp
        _ ≤ η / 4 * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
        _ = _ := mul_one _
  obtain ⟨H, hH, ⟨C, hC⟩, hHd, hHP, hHQ⟩ := exists_profile hw hwl hw1
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  -- the frequency
  set dζ : Sp n → Sp n := fun x j => fderiv ℝ ζ x (Pi.single j 1) with hdζ
  have hdζc : Continuous dζ := continuous_pi fun j =>
    (hζ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdζ0 : HasCompactSupport dζ := by
    refine HasCompactSupport.intro hζc.isCompact fun x hx => ?_
    have : fderiv ℝ ζ x = 0 := by
      by_contra h; exact hx (support_fderiv_subset ℝ h)
    funext j; simp [hdζ, this]
  obtain ⟨D, hD⟩ := hdζ0.exists_bound_of_continuous hdζc
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  set r : ℝ := 1 / 2 with hr
  have hr0 : 0 < r := by positivity
  set k := (C * D + 1) / r with hk
  have hk0 : 0 < k := by positivity
  have hkr : C * D / k < r := by
    rw [hk, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  -- the phase
  have hcm : Measurable fun x : Sp n => k * (m ⬝ᵥ x) := by
    have : Continuous fun x : Sp n => k * (m ⬝ᵥ x) :=
      continuous_const.mul (Continuous.dotProduct continuous_const continuous_id)
    exact this.measurable
  have hWfin : volume W ≠ ⊤ := ((measure_mono hWU).trans_lt hb.measure_lt_top).ne
  have : IsFiniteMeasure (volume.restrict W) := ⟨by simpa using hWfin.lt_top⟩
  obtain ⟨θ, hθ⟩ := exists_phase (μ := volume.restrict W) hcm hw.le hwl h1.le
    (by linarith : 0 ≤ l + w) hw1.le le_rfl (s₁ + M) (s₂ + M)
  set c : Sp n → ℝ := fun x => k * (m ⬝ᵥ x) + θ with hc
  have hcc : Continuous c :=
    (continuous_const.mul (Continuous.dotProduct continuous_const continuous_id)).add continuous_const
  set VP := c ⁻¹' (Int.fract ⁻¹' Ioo w l) ∩ W with hVP
  set VQ := c ⁻¹' (Int.fract ⁻¹' Ioo (l + w) 1) ∩ W with hVQ
  have oP : IsOpen VP := ((isOpen_fract hw.le h1.le).preimage hcc).inter hWo
  have oQ : IsOpen VQ := ((isOpen_fract (by linarith) le_rfl).preimage hcc).inter hWo
  have hPU : VP ⊆ U := inter_subset_right.trans hWU
  have hQU : VQ ⊆ U := inter_subset_right.trans hWU
  have hPQ : Disjoint VP VQ := Set.disjoint_left.2 fun x hx hx' => by
    have := hx.1.2; have := hx'.1.1; linarith
  have rP : (volume.restrict W).real {x | Int.fract (k * (m ⬝ᵥ x) + θ) ∈ Ioo w l} = volume.real VP := by
    simp only [Measure.real]
    change ((volume.restrict W) (c ⁻¹' (Int.fract ⁻¹' Ioo w l))).toReal = _
    rw [Measure.restrict_apply ((isOpen_fract hw.le h1.le).preimage hcc).measurableSet]
  have rQ : (volume.restrict W).real {x | Int.fract (k * (m ⬝ᵥ x) + θ) ∈ Ioo (l + w) 1} = volume.real VQ := by
    simp only [Measure.real]
    change ((volume.restrict W) (c ⁻¹' (Int.fract ⁻¹' Ioo (l + w) 1))).toReal = _
    rw [Measure.restrict_apply ((isOpen_fract (by linarith) le_rfl).preimage hcc).measurableSet]
  have rW : (volume.restrict W).real Set.univ = volume.real W := by simp [Measure.real]
  rw [rP, rQ, rW] at hθ
  obtain ⟨φP, sP, cP, tP, iP⟩ := aP VP oP (hb.subset hPU) (η / 4) (by positivity)
  obtain ⟨φQ, sQ, cQ, tQ, iQ⟩ := aQ VQ oQ (hb.subset hQU) (η / 4) (by positivity)
  set φ0 : Sp n → Sp n := fun x => (ζ x * (H (k * (m ⬝ᵥ x) + θ) / k)) • a with hφ0
  have s0 : ContDiff ℝ (⊤ : ℕ∞) φ0 := by
    have hlin : ContDiff ℝ (⊤ : ℕ∞) fun x : Sp n => k * (m ⬝ᵥ x) + θ :=
      (contDiff_const.mul (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ m)).contDiff).add contDiff_const
    exact (hζ.mul ((hH.comp hlin).div_const k)).smul contDiff_const
  have t0' : ∀ x, x ∉ tsupport ζ → φ0 x = 0 := fun x hx => by
    simp [hφ0, image_eq_zero_of_notMem_tsupport hx]
  have c0 : HasCompactSupport φ0 := HasCompactSupport.intro hζc.isCompact t0'
  have t0 : tsupport φ0 ⊆ U := (closure_minimal (fun x hx => by
    by_contra h; exact hx (t0' x h)) (isClosed_tsupport ζ)).trans hζU
  -- gradients of the wave
  set b : Sp n → Sp n := fun x => (ζ x * deriv H (c x)) • m + (H (c x) / k) • dζ x with hbd
  have g0' : ∀ x, grad φ0 x = vecMulVec a (b x) := fun x => grad_wave hζ hH a m hk0.ne' θ x
  have hslope : ∀ x, ζ x * deriv H (c x) ∈ Icc (-l) (1 - l) := by
    intro x
    have h2 := hζ01 x
    have h3 := hHd (c x)
    constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]
  have hsmall : ∀ x, ‖(H (c x) / k) • dζ x‖ < r := by
    intro x
    refine lt_of_le_of_lt ?_ hkr
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hk0, div_mul_eq_mul_div]
    gcongr
    · exact hC _
    · exact hD x
  have hbnorm : ∀ x, ‖b x‖ ≤ ‖m‖ + 1 := by
    intro x
    refine (norm_add_le _ _).trans (add_le_add ?_ ((hsmall x).le.trans ?_))
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
      · linarith [(hslope x).1]
      · linarith [(hslope x).2]
    · rw [hr]; norm_num
  have hbW : ∀ x ∈ W, b x = deriv H (c x) • m := by
    intro x hx
    have h2 : dζ x = 0 := by
      have : ζ =ᶠ[nhds x] fun _ => (1:ℝ) := by
        filter_upwards [hWo.mem_nhds hx] with y hy using hζ1 y hy
      funext j; simp [hdζ, this.fderiv_eq]
    simp [hbd, h2, hζ1 x hx]
  have gP : ∀ x ∈ VP, F + grad φ0 x = F + (1 - l) • vecMulVec a m := fun x hx => by
    rw [g0', hbW x hx.2, hHP _ hx.1, hvs]
  have gQ : ∀ x ∈ VQ, F + grad φ0 x = F + (-l) • vecMulVec a m := fun x hx => by
    rw [g0', hbW x hx.2, hHQ _ hx.1, hvs]
  have zP : ∀ x, x ∉ VP → grad φP x = 0 := fun x hx => grad_support fun h => hx (tP h)
  have zQ : ∀ x, x ∉ VQ → grad φQ x = 0 := fun x hx => grad_support fun h => hx (tQ h)
  have s0P : ContDiff ℝ (⊤ : ℕ∞) (φ0 + φP) := s0.add sP
  have sφ : ContDiff ℝ (⊤ : ℕ∞) (φ0 + φP + φQ) := s0P.add sQ
  have gg : ∀ x, F + grad (φ0 + φP + φQ) x = F + grad φ0 x + grad φP x + grad φQ x := fun x => by
    rw [grad_add s0P sQ, grad_add s0 sP]; abel
  have ggP : ∀ x ∈ VP, F + grad (φ0 + φP + φQ) x = F + (1 - l) • vecMulVec a m + grad φP x :=
    fun x hx => by rw [gg, zQ x (Set.disjoint_left.1 hPQ hx), gP x hx, add_zero]
  have ggQ : ∀ x ∈ VQ, F + grad (φ0 + φP + φQ) x = F + (-l) • vecMulVec a m + grad φQ x :=
    fun x hx => by rw [gg, zP x (Set.disjoint_right.1 hPQ hx), gQ x hx, add_zero]
  have ggR : ∀ x, x ∉ VP → x ∉ VQ → F + grad (φ0 + φP + φQ) x = F + vecMulVec a (b x) :=
    fun x h2 h3 => by rw [gg, zP x h2, zQ x h3, g0', add_zero, add_zero]
  refine ⟨φ0 + φP + φQ, sφ, (c0.add cP).add cQ, ?_, ?_⟩
  · refine (tsupport_add _ _).trans (union_subset ((tsupport_add _ _).trans
      (union_subset t0 (tP.trans hPU))) (tQ.trans hQU))
  · set g : Sp n → ℝ := fun x => f (F + grad (φ0 + φP + φQ) x) with hg
    have hgi : IntegrableOn g U := integrableOn_bounded (continuous_wave hf F sφ) hb
    set R := U \ (VP ∪ VQ) with hR
    have hPQU : VP ∪ VQ ⊆ U := union_subset hPU hQU
    have mPQ : MeasurableSet (VP ∪ VQ) := (oP.union oQ).measurableSet
    have split : ∫ x in U, g x = (∫ x in VP, g x) + (∫ x in VQ, g x) + ∫ x in R, g x := by
      rw [← setIntegral_union hPQ oQ.measurableSet (hgi.mono_set hPU) (hgi.mono_set hQU),
        ← setIntegral_union disjoint_sdiff_right (hU.measurableSet.diff mPQ) (hgi.mono_set hPQU)
          (hgi.mono_set diff_subset), union_diff_cancel hPQU]
    have eP : ∫ x in VP, g x = ∫ x in VP, f (F + (1 - l) • vecMulVec a m + grad φP x) :=
      setIntegral_congr_fun oP.measurableSet fun x hx => by simp only [hg]; rw [ggP x hx]
    have eQ : ∫ x in VQ, g x = ∫ x in VQ, f (F + (-l) • vecMulVec a m + grad φQ x) :=
      setIntegral_congr_fun oQ.measurableSet fun x hx => by simp only [hg]; rw [ggQ x hx]
    have finU : volume U ≠ ⊤ := hb.measure_lt_top.ne
    have finR : volume R ≠ ⊤ := ((measure_mono diff_subset).trans_lt hb.measure_lt_top).ne
    have eR : -M * volume.real R ≤ ∫ x in R, g x := by
      have h4 : ∫ _ in R, (-M) = -M * volume.real R := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← h4]
      refine setIntegral_mono_on (integrableOn_const finR) (hgi.mono_set diff_subset)
        (hU.measurableSet.diff mPQ) fun x hx => ?_
      simp only [hg]
      rw [ggR x (fun h => hx.2 (Or.inl h)) (fun h => hx.2 (Or.inr h))]
      exact hM _ (hbnorm x)
    have vR : volume.real R = V - (volume.real VP + volume.real VQ) := by
      have finP : volume VP ≠ ⊤ := ((measure_mono hPU).trans_lt hb.measure_lt_top).ne
      have finQ : volume VQ ≠ ⊤ := ((measure_mono hQU).trans_lt hb.measure_lt_top).ne
      have h7 := measureReal_union (μ := volume) hPQ oQ.measurableSet finP finQ
      have h8 := measureReal_union (μ := volume) (s₁ := VP ∪ VQ) (s₂ := R) disjoint_sdiff_right
        (hU.measurableSet.diff mPQ) ((measure_mono hPQU).trans_lt hb.measure_lt_top).ne finR
      rw [hR, union_diff_cancel hPQU] at h8
      rw [hR]; linarith
    rw [split, eP, eQ]
    rw [vR] at eR
    have hWle : volume.real W ≤ V := measureReal_mono hWU finU
    have hW0 : 0 ≤ volume.real W := measureReal_nonneg
    exact step_arith hη hA0 hw.le hV hAs
      ((add_le_add (le_abs_self _) (le_abs_self _)).trans (by rw [hA]; linarith)) hwA hWv hWle hW0
      hθ iP iQ eR

end Rigidity
