import Rigidity.Upper
import Rigidity.Profile
import Rigidity.Averaging
/-! # One lamination step, realised by smooth maps with positive determinant -/
open Finset Matrix MeasureTheory Set

namespace Rigidity
variable {n : ℕ}

/-- `F` attains the value `s` for `f`: on every bounded open `U` there is a smooth compactly
supported `φ` with `det(F+∇φ) > 0` everywhere and `∫_U f(F+∇φ) ≥ s|U| − η`. -/
def Attains (f : Mat n → ℝ) (F : Mat n) (s : ℝ) : Prop :=
  ∀ U : Set (Sp n), IsOpen U → Bornology.IsBounded U → ∀ η > 0, ∃ φ : Sp n → Sp n,
    ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
    (∀ x, 0 < (F + grad φ x).det) ∧ s * volume.real U - η ≤ ∫ x in U, f (F + grad φ x)

theorem grad_zero (x : Sp n) : grad (0 : Sp n → Sp n) x = 0 := by
  simp [grad]

theorem attains_const (f : Mat n → ℝ) {F : Mat n} (hF : 0 < F.det) {s : ℝ} (hs : s ≤ f F) :
    Attains f F s := by
  intro U hU hb η hη
  refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp [tsupport], fun x => by simpa [grad_zero] using hF, ?_⟩
  simp only [grad_zero, add_zero, setIntegral_const, smul_eq_mul]
  have := mul_le_mul_of_nonneg_right hs (measureReal_nonneg (μ := volume) (s := U))
  linarith

theorem det_line {F : Mat n} {a m : Sp n} {l : ℝ}
    (hP : 0 < (F + (1 - l) • vecMulVec a m).det) (hQ : 0 < (F + (-l) • vecMulVec a m).det)
    {s : ℝ} (hs : s ∈ Icc (-l) (1 - l)) : 0 < (F + s • vecMulVec a m).det := by
  set P := F + (1 - l) • vecMulVec a m with hPd
  have key : ∀ r : ℝ, (P + r • vecMulVec a m).det = P.det * (1 + r * (m ᵥ* P⁻¹ ⬝ᵥ a)) := by
    intro r
    have h2 := det_add_replicateCol_mul_replicateRow (ι := Unit) (isUnit_iff_ne_zero.2 hP.ne') (r • a) m
    have h3 : replicateCol Unit (r • a) * replicateRow Unit m = r • vecMulVec a m := by
      ext i j; simp [Matrix.mul_apply, vecMulVec_apply, mul_assoc]
    rw [h3] at h2
    rw [h2]; congr 1
    rw [det_unique]
    simp only [Matrix.add_apply, Matrix.one_apply_eq]
    congr 1
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Finset.mul_sum]
    refine sum_congr rfl fun i _ => by ring
  have hq : 0 < (P + (-1 : ℝ) • vecMulVec a m).det := by
    have : P + (-1 : ℝ) • vecMulVec a m = F + (-l) • vecMulVec a m := by
      rw [hPd, add_assoc, ← add_smul]; congr 2; ring
    rw [this]; exact hQ
  rw [key] at hq
  have hc := pos_of_mul_pos_right hq hP.le
  have e : F + s • vecMulVec a m = P + (s - (1 - l)) • vecMulVec a m := by
    rw [hPd, add_assoc, ← add_smul]; congr 2; ring
  rw [e, key]
  refine mul_pos hP ?_
  have h5 : s - (1 - l) ≤ 0 := by linarith [hs.2]
  have h6 : -1 ≤ s - (1 - l) := by linarith [hs.1]
  generalize m ᵥ* P⁻¹ ⬝ᵥ a = c at hc ⊢
  generalize s - (1 - l) = r at h5 h6 ⊢
  have h7 := mul_nonneg (neg_nonneg.2 h5) hc.le
  rcases h6.eq_or_lt with h | h
  · rw [← h]; exact hc
  · nlinarith

theorem isOpen_fract {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : IsOpen (Int.fract ⁻¹' Ioo a b : Set ℝ) := by
  have : (Int.fract ⁻¹' Ioo a b : Set ℝ) = ⋃ k : ℤ, Ioo (k + a) (k + b) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ioo]
    constructor
    · intro h
      exact ⟨⌊t⌋, by have := Int.floor_add_fract t; constructor <;> linarith [h.1, h.2]⟩
    · rintro ⟨k, h1, h2⟩
      have : ⌊t⌋ = k := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
      rw [Int.fract, this]; constructor <;> linarith
  rw [this]; exact isOpen_iUnion fun _ => isOpen_Ioo

theorem grad_add {φ ψ : Sp n → Sp n} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : Sp n) :
    grad (φ + ψ) x = grad φ x + grad ψ x := by
  have : fderiv ℝ (φ + ψ) x = fderiv ℝ φ x + fderiv ℝ ψ x :=
    fderiv_add (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)
  simp [grad, this]

/-- A smooth cutoff which is `1` on an open set filling `U` up to `ε`. -/
theorem exists_cutoff {U : Set (Sp n)} (hU : IsOpen U) (hb : Bornology.IsBounded U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Set (Sp n)) (ζ : Sp n → ℝ), IsOpen W ∧ W ⊆ U ∧ volume.real U - ε ≤ volume.real W ∧
      ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ U ∧ (∀ x, ζ x ∈ Icc (0:ℝ) 1) ∧
      ∀ x ∈ W, ζ x = 1 := by
  have hfin : volume U ≠ ⊤ := hb.measure_lt_top.ne
  obtain ⟨K, hKU, hK, hKv⟩ := hU.measurableSet.exists_isCompact_lt_add hfin
    (ENNReal.ofReal_pos.2 hε).ne'
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hU hKU
  obtain ⟨L, hL, hK'L, hLU⟩ := exists_compact_between hK' hU hK'U
  obtain ⟨ζ, h1, h2, h3, h4⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞))
    (isOpen_interior (s := L)).isClosed_compl hK'.isClosed
    (Set.disjoint_left.2 fun x hx hx' => hx (hK'L hx'))
  have hsupp : tsupport ζ ⊆ L := by
    refine closure_minimal (fun x hx => ?_) hL.isClosed
    by_contra h
    exact hx ((h3 x).1 fun h' => h (interior_subset h'))
  refine ⟨interior K', ζ, isOpen_interior, interior_subset.trans hK'U, ?_, h1,
    hL.of_isClosed_subset (isClosed_tsupport ζ) hsupp, hsupp.trans hLU, fun x => h2 ⟨x, rfl⟩,
    fun x hx => (h4 x).1 (interior_subset hx)⟩
  have h5 : volume U ≤ volume (interior K') + ENNReal.ofReal ε :=
    hKv.le.trans (by gcongr)
  have hfW : volume (interior K') ≠ ⊤ :=
    (measure_mono (interior_subset.trans hK'U) |>.trans_lt hb.measure_lt_top).ne
  have h6 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfW, ENNReal.ofReal_ne_top⟩) h5
  rw [ENNReal.toReal_add hfW ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h6
  simp only [Measure.real]; linarith

/-- The gradient of the oscillating perturbation. -/
theorem grad_wave {ζ : Sp n → ℝ} {H : ℝ → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (a m : Sp n) {k : ℝ} (hk : k ≠ 0) (θ : ℝ) (x : Sp n) :
    grad (fun x => (ζ x * (H (k * (m ⬝ᵥ x) + θ) / k)) • a) x =
      vecMulVec a ((ζ x * deriv H (k * (m ⬝ᵥ x) + θ)) • m +
        (H (k * (m ⬝ᵥ x) + θ) / k) • fun j => fderiv ℝ ζ x (Pi.single j 1)) := by
  set L : Sp n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ m) with hL
  have hLa : ∀ y, L y = m ⬝ᵥ y := fun y => rfl
  have h1 : HasFDerivAt (fun x : Sp n => k * (m ⬝ᵥ x) + θ) (k • L) x := by
    have := (L.hasFDerivAt (x := x)).const_mul k |>.add_const θ
    exact this
  have h2 := ((hH.differentiable (by simp) (k * (m ⬝ᵥ x) + θ)).hasDerivAt.comp_hasFDerivAt x h1)
  have h3 := h2.mul_const (k⁻¹)
  have h4 := ((hζ.differentiable (by simp) x).hasFDerivAt.mul h3).smul_const a
  have h5 : HasFDerivAt (fun x => (ζ x * (H (k * (m ⬝ᵥ x) + θ) / k)) • a) _ x := h4
  ext i j
  rw [grad_apply, h5.fderiv, vecMulVec_apply]
  simp only [ContinuousLinearMap.smulRight_apply, _root_.add_apply,
    _root_.smul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hLa,
    dotProduct_single, mul_one, Function.comp]
  field_simp

theorem continuous_wave {f : Mat n → ℝ} (hf : Continuous f) (F : Mat n) {φ : Sp n → Sp n}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : Continuous fun x => f (F + grad φ x) :=
  hf.comp (continuous_const.add (continuous_grad (hφ.of_le (by exact_mod_cast le_top))))

theorem integrableOn_bounded {g : Sp n → ℝ} (hg : Continuous g) {U : Set (Sp n)}
    (hb : Bornology.IsBounded U) : IntegrableOn g U :=
  (hg.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

theorem step_arith {η A w V W vP vQ IP IQ IR M l s₁ s₂ : ℝ} (hη : 0 < η) (hA0 : 0 < A) (hw : 0 ≤ w)
    (hV : 0 ≤ V) (hAs : |l * s₁ + (1 - l) * s₂ + M| ≤ A) (hA2 : (s₁ + M) + (s₂ + M) ≤ A)
    (hwA : w * A * V ≤ η / 4) (hWv : V - η / (4 * A) ≤ W) (hWle : W ≤ V) (hW0 : 0 ≤ W)
    (hθ : ((s₁ + M) * (l - w) + (s₂ + M) * (1 - (l + w))) * W ≤ (s₁ + M) * vP + (s₂ + M) * vQ)
    (iP : s₁ * vP - η / 4 ≤ IP) (iQ : s₂ * vQ - η / 4 ≤ IQ) (eR : -M * (V - (vP + vQ)) ≤ IR) :
    (l * s₁ + (1 - l) * s₂) * V - η ≤ IP + IQ + IR := by
  obtain ⟨S, hS⟩ : ∃ S, S = l * s₁ + (1 - l) * s₂ + M := ⟨_, rfl⟩
  rw [← hS] at hAs
  have k1 : (S - w * A) * W ≤ ((s₁ + M) * (l - w) + (s₂ + M) * (1 - (l + w))) * W := by
    refine mul_le_mul_of_nonneg_right ?_ hW0
    have := mul_le_mul_of_nonneg_left hA2 hw
    rw [hS]; linarith
  have k2 : S * (V - W) ≤ η / 4 := by
    calc S * (V - W) ≤ A * (V - W) :=
          mul_le_mul_of_nonneg_right ((le_abs_self S).trans hAs) (by linarith)
      _ ≤ A * (η / (4 * A)) := mul_le_mul_of_nonneg_left (by linarith) hA0.le
      _ = η / 4 := by field_simp
  have k3 : w * A * W ≤ η / 4 := (mul_le_mul_of_nonneg_left hWle (by positivity)).trans hwA
  have e : (l * s₁ + (1 - l) * s₂) * V = S * V - M * V := by rw [hS]; ring
  rw [e]
  linarith

/-- **One lamination step.** -/
theorem Attains.step {f : Mat n → ℝ} (hf : Continuous f) {F : Mat n} {a m : Sp n} {l s₁ s₂ : ℝ}
    (h0 : 0 < l) (h1 : l < 1)
    (hP : 0 < (F + (1 - l) • vecMulVec a m).det) (hQ : 0 < (F + (-l) • vecMulVec a m).det)
    (aP : Attains f (F + (1 - l) • vecMulVec a m) s₁) (aQ : Attains f (F + (-l) • vecMulVec a m) s₂) :
    Attains f F (l * s₁ + (1 - l) * s₂) := by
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
  -- a neighbourhood of the segment on which the determinant is positive
  set Sg : Set (Sp n) := (fun s : ℝ => s • m) '' Icc (-l) (1 - l) with hSg
  have hSgc : IsCompact Sg := isCompact_Icc.image (continuous_id.smul continuous_const)
  have hvs : ∀ s : ℝ, vecMulVec a (s • m) = s • vecMulVec a m := fun s => by
    ext i j; simp [vecMulVec_apply]; ring
  obtain ⟨ρ, hρ, hρs⟩ := hSgc.exists_thickening_subset_open
    (isOpen_lt continuous_const hvc.matrix_det : IsOpen {b : Sp n | 0 < (F + vecMulVec a b).det})
    (by
      rintro _ ⟨s, hs, rfl⟩
      show 0 < (F + vecMulVec a (s • m)).det
      rw [hvs]; exact det_line hP hQ hs)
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
  set r := min ρ 1 / 2 with hr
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
  obtain ⟨φP, sP, cP, tP, dP, iP⟩ := aP VP oP (hb.subset hPU) (η / 4) (by positivity)
  obtain ⟨φQ, sQ, cQ, tQ, dQ, iQ⟩ := aQ VQ oQ (hb.subset hQU) (η / 4) (by positivity)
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
  have hbdet : ∀ x, 0 < (F + vecMulVec a (b x)).det := by
    intro x
    refine hρs (Metric.mem_thickening_iff.2 ⟨_, ⟨_, hslope x, rfl⟩, ?_⟩)
    rw [dist_eq_norm, hbd]
    simp only [add_sub_cancel_left]
    refine (hsmall x).trans_le ?_
    have := min_le_left ρ 1
    rw [hr]; linarith
  have hbnorm : ∀ x, ‖b x‖ ≤ ‖m‖ + 1 := by
    intro x
    refine (norm_add_le _ _).trans (add_le_add ?_ ((hsmall x).le.trans ?_))
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
      · linarith [(hslope x).1]
      · linarith [(hslope x).2]
    · have := min_le_right ρ 1
      rw [hr]; linarith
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
  refine ⟨φ0 + φP + φQ, sφ, (c0.add cP).add cQ, ?_, ?_, ?_⟩
  · refine (tsupport_add _ _).trans (union_subset ((tsupport_add _ _).trans
      (union_subset t0 (tP.trans hPU))) (tQ.trans hQU))
  · intro x
    by_cases h2 : x ∈ VP
    · rw [ggP x h2]; exact dP x
    by_cases h3 : x ∈ VQ
    · rw [ggQ x h3]; exact dQ x
    rw [ggR x h2 h3]; exact hbdet x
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
