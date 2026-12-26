import Rigidity.ShearWave
/-! # One shear splitting, realised by smooth volume-preserving maps -/
open Finset Matrix MeasureTheory Set Filter Topology

namespace Rigidity
variable {n : ℕ}

/-- `F` reaches the value `s` for `f` by volume-preserving maps: on every bounded open `U` there is a
smooth `ψ` with `det ∇ψ = 1`, equal to the identity outside a compact subset of `U`, with
`∫_U f(F ∇ψ) ≥ s|U| − η`. -/
def VReach (f : Mat n → ℝ) (F : Mat n) (s : ℝ) : Prop :=
  ∀ U : Set (Sp n), IsOpen U → Bornology.IsBounded U → ∀ η > 0, ∃ ψ : Sp n → Sp n, VolPres U ψ ∧
    s * volume.real U - η ≤ ∫ x in U, f (F * grad ψ x)

theorem VReach.const (f : Mat n → ℝ) {F : Mat n} {s : ℝ} (hs : s ≤ f F) : VReach f F s := by
  intro U hU hb η hη
  have e : (fun x : Sp n => x - x) = 0 := by funext x; simp
  refine ⟨fun x => x, ⟨contDiff_id, by rw [e]; exact HasCompactSupport.zero, by rw [e]; simp [tsupport],
    fun x => by rw [grad_id', Matrix.det_one]⟩, ?_⟩
  simp only [grad_id', mul_one, setIntegral_const, smul_eq_mul]
  have := mul_le_mul_of_nonneg_right hs (measureReal_nonneg (μ := volume) (s := U))
  linarith

theorem continuousOn_shear {f : Mat n → ℝ} (hf : Continuous f) (F : Mat n) (m w : Sp n) {K : Set (Sp n × Sp n)}
    (hK : ∀ z ∈ K, 1 + z.1 ⬝ᵥ m ≠ 0) :
    ContinuousOn (fun z : Sp n × Sp n => f (F * ((1 + vecMulVec w z.2) * shInv m z.1))) K := by
  refine hf.comp_continuousOn (continuousOn_const.mul ?_)
  have h1 : Continuous fun z : Sp n × Sp n => 1 + vecMulVec w z.2 :=
    continuous_const.add (continuous_const.matrix_vecMulVec continuous_snd)
  have h2 : Continuous fun z : Sp n × Sp n => vecMulVec m z.1 :=
    continuous_const.matrix_vecMulVec continuous_fst
  have h3 : Continuous fun z : Sp n × Sp n => 1 + z.1 ⬝ᵥ m :=
    continuous_const.add (Continuous.dotProduct continuous_fst continuous_const)
  exact h1.continuousOn.mul (continuousOn_const.sub ((h3.continuousOn.inv₀ hK).smul h2.continuousOn))

theorem small_dot (m : Sp n) : ∃ r > 0, ∀ a : Sp n, ‖a‖ ≤ r → 1 / 2 ≤ 1 + a ⬝ᵥ m := by
  have h0 : 0 ≤ ∑ i, |m i| := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 / (2 * (∑ i, |m i| + 1)), by positivity, fun a ha => ?_⟩
  have h1 : |a ⬝ᵥ m| ≤ ‖a‖ * ∑ i, |m i| := by
    rw [dotProduct, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm a i) (abs_nonneg _)
  have h2 : ‖a‖ * ∑ i, |m i| ≤ 1 / 2 := by
    calc _ ≤ 1 / (2 * (∑ i, |m i| + 1)) * (∑ i, |m i| + 1) := by gcongr; linarith
      _ = 1 / 2 := by field_simp
  linarith [(abs_le.1 (h1.trans h2)).1]

/-- Two volume-preserving maps with disjoint supports. -/
theorem volPres_glue {VP VQ : Set (Sp n)} {ψP ψQ : Sp n → Sp n} (hP : VolPres VP ψP) (hQ : VolPres VQ ψQ)
    (hd : Disjoint VP VQ) :
    ∃ χ : Sp n → Sp n, VolPres (VP ∪ VQ) χ ∧ (∀ x ∈ VP, χ x = ψP x ∧ grad χ x = grad ψP x) ∧
      (∀ x ∈ VQ, χ x = ψQ x ∧ grad χ x = grad ψQ x) ∧ ∀ x, x ∉ VP → x ∉ VQ → χ x = x ∧ grad χ x = 1 := by
  set χ : Sp n → Sp n := fun x => x + ((ψP x - x) + (ψQ x - x)) with hχ
  have e1 : ∀ x ∈ VP, χ x = ψP x ∧ grad χ x = grad ψP x := fun x hx => by
    have h := hQ.near (Set.disjoint_left.1 hd hx)
    have : χ =ᶠ[𝓝 x] ψP := by filter_upwards [h] with y hy; simp [hχ, hy]
    exact ⟨this.self_of_nhds, grad_congr this⟩
  have e2 : ∀ x ∈ VQ, χ x = ψQ x ∧ grad χ x = grad ψQ x := fun x hx => by
    have h := hP.near (Set.disjoint_right.1 hd hx)
    have : χ =ᶠ[𝓝 x] ψQ := by filter_upwards [h] with y hy; simp [hχ, hy]
    exact ⟨this.self_of_nhds, grad_congr this⟩
  have e3 : ∀ x, x ∉ VP → x ∉ VQ → χ x = x ∧ grad χ x = 1 := fun x h2 h3 => by
    have : χ =ᶠ[𝓝 x] fun x => x := by
      filter_upwards [hP.near h2, hQ.near h3] with y hy hy'; simp [hχ, hy, hy']
    exact ⟨this.self_of_nhds, by rw [grad_congr this, grad_id']⟩
  have e0 : (fun x => χ x - x) = (fun x => ψP x - x) + fun x => ψQ x - x := by
    funext x; simp [hχ]
  refine ⟨χ, ⟨contDiff_id.add ((hP.1.sub contDiff_id).add (hQ.1.sub contDiff_id)), ?_, ?_, fun x => ?_⟩, e1, e2, e3⟩
  · rw [e0]; exact hP.2.1.add hQ.2.1
  · rw [e0]; exact (tsupport_add _ _).trans (union_subset_union hP.2.2.1 hQ.2.2.1)
  · by_cases h2 : x ∈ VP
    · rw [(e1 x h2).2]; exact hP.2.2.2 x
    by_cases h3 : x ∈ VQ
    · rw [(e2 x h3).2]; exact hQ.2.2.2 x
    rw [(e3 x h2 h3).2, Matrix.det_one]

theorem VolPres.comp {U V : Set (Sp n)} {ψ χ : Sp n → Sp n} (h : VolPres U ψ) (h' : VolPres V χ) (hV : V ⊆ U) :
    VolPres U (ψ ∘ χ) := by
  have o : ∀ x, x ∉ tsupport (fun x => ψ x - x) ∪ tsupport (fun x => χ x - x) → (ψ ∘ χ) x - x = 0 := by
    intro x hx
    have h1 := sub_eq_zero.1 (image_eq_zero_of_notMem_tsupport (f := fun x => χ x - x) fun h => hx (Or.inr h))
    have h2 := sub_eq_zero.1 (image_eq_zero_of_notMem_tsupport (f := fun x => ψ x - x) fun h => hx (Or.inl h))
    simp only [Function.comp]; rw [h1, h2, sub_self]
  refine ⟨h.1.comp h'.1, HasCompactSupport.intro (h.2.1.isCompact.union h'.2.1.isCompact) o,
    (closure_minimal (fun x hx => by by_contra h; exact hx (o x h))
      ((isClosed_tsupport _).union (isClosed_tsupport _))).trans (union_subset h.2.2.1 (h'.2.2.1.trans hV)),
    fun x => ?_⟩
  rw [grad_comp h.1 h'.1, Matrix.det_mul, h.2.2.2, h'.2.2.2, one_mul]

set_option maxHeartbeats 1000000 in
/-- **One shear splitting**: `F` is the mean of `F(1 ± (b/2) w ⊗ m)`. -/
theorem VReach.step {f : Mat n → ℝ} (hf : Continuous f) {F : Mat n} {m w : Sp n} {b s : ℝ}
    (hmw : m ⬝ᵥ w = 0) (hm : m ⬝ᵥ m = 1)
    (aP : VReach f (F * (1 + vecMulVec w ((b * (1 - 1 / 2)) • m))) s)
    (aQ : VReach f (F * (1 + vecMulVec w ((b * -(1 / 2)) • m))) s) : VReach f F s := by
  intro U hU hb η hη
  -- a lower bound for `f` on all gradients that occur
  obtain ⟨r0, hr0, hr0m⟩ := small_dot m
  obtain ⟨M0, hM0⟩ := ((isCompact_closedBall (0 : Sp n) r0).prod
    (isCompact_closedBall (0 : Sp n) (|b| * ‖m‖ + 1))).exists_bound_of_continuousOn
    (continuousOn_shear hf F m w fun z hz => by
      have := hr0m z.1 (by simpa using hz.1); linarith)
  set M := max M0 0
  have hM : ∀ a b' : Sp n, ‖a‖ ≤ r0 → ‖b'‖ ≤ |b| * ‖m‖ + 1 →
      -M ≤ f (F * ((1 + vecMulVec w b') * shInv m a)) := by
    intro a b' ha hb'
    have := hM0 (a, b') ⟨by simpa using ha, by simpa using hb'⟩
    rw [Real.norm_eq_abs] at this
    have := (abs_le.1 this).1
    have h2 := le_max_left M0 0
    simp only at this
    linarith
  set V := volume.real U
  have hV : 0 ≤ V := measureReal_nonneg
  set A := |s + M| + |s + M| + 1 with hA
  have hA0 : 0 < A := by positivity
  have hAs : |1 / 2 * s + (1 - 1 / 2) * s + M| ≤ A := by
    rw [show 1 / 2 * s + (1 - 1 / 2) * s + M = s + M by ring, hA]
    linarith [abs_nonneg (s + M)]
  obtain ⟨W, ζ, hWo, hWU, hWv, hζ, hζc, hζU, hζ01, hζ1⟩ :=
    exists_cutoff hU hb (by positivity : 0 < η / (4 * A))
  obtain ⟨δ, hδ, hδl, hδ1, hδA⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 1 / 2 + δ < 1 ∧ δ * A * V ≤ η / 4 := by
    refine ⟨min (1 / 4) (η / (4 * A * (V + 1))), by positivity,
      (min_le_left _ _).trans (by norm_num), ?_, ?_⟩
    · have := min_le_left (1 / 4 : ℝ) (η / (4 * A * (V + 1))); linarith
    · calc _ ≤ η / (4 * A * (V + 1)) * A * V := by gcongr; exact min_le_right _ _
        _ = η / 4 * (V / (V + 1)) := by field_simp
        _ ≤ η / 4 * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
        _ = _ := mul_one _
  obtain ⟨H, hH, ⟨C, hC⟩, hHd, hHP, hHQ⟩ := exists_profile hδ hδl hδ1
  obtain ⟨K, hK0, hKw⟩ := exists_wave hζ hζc hH hC hmw hm b
  set r := min r0 1 with hr
  have hrp : 0 < r := lt_min hr0 one_pos
  set k := (K + 1) / r with hk
  have hk0 : 0 < k := by positivity
  have hkr : K / k ≤ r := by
    rw [hk, div_div_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  -- the phase
  have hcm : Measurable fun x : Sp n => k * (m ⬝ᵥ x) := by
    have : Continuous fun x : Sp n => k * (m ⬝ᵥ x) :=
      continuous_const.mul (Continuous.dotProduct continuous_const continuous_id)
    exact this.measurable
  have hWfin : volume W ≠ ⊤ := ((measure_mono hWU).trans_lt hb.measure_lt_top).ne
  have : IsFiniteMeasure (volume.restrict W) := ⟨by simpa using hWfin.lt_top⟩
  obtain ⟨θ, hθ⟩ := exists_phase (μ := volume.restrict W) hcm hδ.le hδl (by norm_num)
    (by linarith : 0 ≤ 1 / 2 + δ) hδ1.le le_rfl (s + M) (s + M)
  set c : Sp n → ℝ := fun x => k * (m ⬝ᵥ x) + θ with hc
  have hcc : Continuous c :=
    (continuous_const.mul (Continuous.dotProduct continuous_const continuous_id)).add continuous_const
  set VP := c ⁻¹' (Int.fract ⁻¹' Ioo δ (1 / 2)) ∩ W with hVP
  set VQ := c ⁻¹' (Int.fract ⁻¹' Ioo (1 / 2 + δ) 1) ∩ W with hVQ
  have oP : IsOpen VP := ((isOpen_fract hδ.le (by norm_num)).preimage hcc).inter hWo
  have oQ : IsOpen VQ := ((isOpen_fract (by linarith) le_rfl).preimage hcc).inter hWo
  have hPU : VP ⊆ U := inter_subset_right.trans hWU
  have hQU : VQ ⊆ U := inter_subset_right.trans hWU
  have hPQ : Disjoint VP VQ := Set.disjoint_left.2 fun x hx hx' => by
    have := hx.1.2; have := hx'.1.1; linarith
  have rP : (volume.restrict W).real {x | Int.fract (k * (m ⬝ᵥ x) + θ) ∈ Ioo δ (1 / 2)} = volume.real VP := by
    simp only [Measure.real]
    change ((volume.restrict W) (c ⁻¹' (Int.fract ⁻¹' Ioo δ (1 / 2)))).toReal = _
    rw [Measure.restrict_apply ((isOpen_fract hδ.le (by norm_num)).preimage hcc).measurableSet]
  have rQ : (volume.restrict W).real {x | Int.fract (k * (m ⬝ᵥ x) + θ) ∈ Ioo (1 / 2 + δ) 1} = volume.real VQ := by
    simp only [Measure.real]
    change ((volume.restrict W) (c ⁻¹' (Int.fract ⁻¹' Ioo (1 / 2 + δ) 1))).toReal = _
    rw [Measure.restrict_apply ((isOpen_fract (by linarith) le_rfl).preimage hcc).measurableSet]
  have rW : (volume.restrict W).real Set.univ = volume.real W := by simp [Measure.real]
  rw [rP, rQ, rW] at hθ
  obtain ⟨ψP, vP, iP⟩ := aP VP oP (hb.subset hPU) (η / 4) (by positivity)
  obtain ⟨ψQ, vQ, iQ⟩ := aQ VQ oQ (hb.subset hQU) (η / 4) (by positivity)
  obtain ⟨S, sS, cS, tS, b1, b2, b3⟩ := hKw k hk0 θ
  have b1' : ∀ x, ‖nab (dir S w) x‖ ≤ r0 := fun x => (b1 x).trans (hkr.trans (min_le_left _ _))
  have b2' : ∀ x, ‖nab (dir S m) x‖ ≤ |b| * ‖m‖ + 1 := fun x => by
    have h1 := (b2 x).trans (hkr.trans (min_le_right _ _))
    have h2 : ‖(b * (ζ x * deriv H (k * (m ⬝ᵥ x) + θ))) • m‖ ≤ |b| * ‖m‖ := by
      rw [norm_smul, norm_mul, Real.norm_eq_abs b]
      have h3 := hζ01 x
      have h4 := hHd (k * (m ⬝ᵥ x) + θ)
      have : ‖ζ x * deriv H (k * (m ⬝ᵥ x) + θ)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_one₀ (abs_le.2 ⟨by linarith [h3.1], h3.2⟩) (abs_nonneg _)
          (abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩)
      calc _ ≤ |b| * 1 * ‖m‖ := by gcongr
        _ = _ := by ring
    have h5 := norm_add_le ((b * (ζ x * deriv H (k * (m ⬝ᵥ x) + θ))) • m)
      (nab (dir S m) x - (b * (ζ x * deriv H (k * (m ⬝ᵥ x) + θ))) • m)
    rw [add_sub_cancel] at h5
    linarith
  obtain ⟨ψ0, v0, g0, g1⟩ := exists_volPres sS cS m w fun x => by
    have := hr0m _ (b1' x); linarith
  have v0U : VolPres U ψ0 := ⟨v0.1, v0.2.1, v0.2.2.1.trans (tS.trans hζU), v0.2.2.2⟩
  have gW : ∀ x ∈ W, grad ψ0 x = 1 + vecMulVec w ((b * deriv H (c x)) • m) := fun x hx => by
    obtain ⟨h1, h2⟩ := b3 x (by filter_upwards [hWo.mem_nhds hx] with y hy using hζ1 y hy)
    rw [g1 x h1, h2]
  have gP : ∀ x ∈ VP, grad ψ0 x = 1 + vecMulVec w ((b * (1 - 1 / 2)) • m) := fun x hx => by
    rw [gW x hx.2, hHP _ hx.1]
  have gQ : ∀ x ∈ VQ, grad ψ0 x = 1 + vecMulVec w ((b * -(1 / 2)) • m) := fun x hx => by
    rw [gW x hx.2, hHQ _ hx.1]
  obtain ⟨χ, vχ, cP, cQ, cR⟩ := volPres_glue vP vQ hPQ
  have hPQU : VP ∪ VQ ⊆ U := union_subset hPU hQU
  have vv : VolPres U (ψ0 ∘ χ) := v0U.comp vχ hPQU
  have ggP : ∀ x ∈ VP, F * grad (ψ0 ∘ χ) x = F * (1 + vecMulVec w ((b * (1 - 1 / 2)) • m)) * grad ψP x :=
    fun x hx => by
      rw [grad_comp v0.1 vχ.1, (cP x hx).1, (cP x hx).2, gP _ (vP.maps hx), mul_assoc]
  have ggQ : ∀ x ∈ VQ, F * grad (ψ0 ∘ χ) x = F * (1 + vecMulVec w ((b * -(1 / 2)) • m)) * grad ψQ x :=
    fun x hx => by
      rw [grad_comp v0.1 vχ.1, (cQ x hx).1, (cQ x hx).2, gQ _ (vQ.maps hx), mul_assoc]
  have ggR : ∀ x, x ∉ VP → x ∉ VQ → -M ≤ f (F * grad (ψ0 ∘ χ) x) := fun x h2 h3 => by
    rw [grad_comp v0.1 vχ.1, (cR x h2 h3).1, (cR x h2 h3).2, mul_one]
    obtain ⟨y, hy⟩ := g0 x
    rw [hy]; exact hM _ _ (b1' y) (b2' y)
  refine ⟨ψ0 ∘ χ, vv, ?_⟩
  set g : Sp n → ℝ := fun x => f (F * grad (ψ0 ∘ χ) x) with hg
  have hgc : Continuous g := hf.comp (continuous_const.mul
    (continuous_grad (vv.1.of_le (by exact_mod_cast le_top))))
  have hgi : IntegrableOn g U := integrableOn_bounded hgc hb
  set R := U \ (VP ∪ VQ) with hR
  have mPQ : MeasurableSet (VP ∪ VQ) := (oP.union oQ).measurableSet
  have split : ∫ x in U, g x = (∫ x in VP, g x) + (∫ x in VQ, g x) + ∫ x in R, g x := by
    rw [← setIntegral_union hPQ oQ.measurableSet (hgi.mono_set hPU) (hgi.mono_set hQU),
      ← setIntegral_union disjoint_sdiff_right (hU.measurableSet.diff mPQ) (hgi.mono_set hPQU)
        (hgi.mono_set diff_subset), union_diff_cancel hPQU]
  have eP : ∫ x in VP, g x = ∫ x in VP, f (F * (1 + vecMulVec w ((b * (1 - 1 / 2)) • m)) * grad ψP x) :=
    setIntegral_congr_fun oP.measurableSet fun x hx => by simp only [hg]; rw [ggP x hx]
  have eQ : ∫ x in VQ, g x = ∫ x in VQ, f (F * (1 + vecMulVec w ((b * -(1 / 2)) • m)) * grad ψQ x) :=
    setIntegral_congr_fun oQ.measurableSet fun x hx => by simp only [hg]; rw [ggQ x hx]
  have finU : volume U ≠ ⊤ := hb.measure_lt_top.ne
  have finR : volume R ≠ ⊤ := ((measure_mono diff_subset).trans_lt hb.measure_lt_top).ne
  have eR : -M * volume.real R ≤ ∫ x in R, g x := by
    have h4 : ∫ _ in R, (-M) = -M * volume.real R := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← h4]
    exact setIntegral_mono_on (integrableOn_const finR) (hgi.mono_set diff_subset)
      (hU.measurableSet.diff mPQ) fun x hx => ggR x (fun h => hx.2 (Or.inl h)) (fun h => hx.2 (Or.inr h))
  have vR : volume.real R = V - (volume.real VP + volume.real VQ) := by
    have finP : volume VP ≠ ⊤ := ((measure_mono hPU).trans_lt hb.measure_lt_top).ne
    have finQ : volume VQ ≠ ⊤ := ((measure_mono hQU).trans_lt hb.measure_lt_top).ne
    have h7 := measureReal_union (μ := volume) hPQ oQ.measurableSet finP finQ
    have h8 := measureReal_union (μ := volume) (s₁ := VP ∪ VQ) (s₂ := R) disjoint_sdiff_right
      (hU.measurableSet.diff mPQ) ((measure_mono hPQU).trans_lt hb.measure_lt_top).ne finR
    rw [hR, union_diff_cancel hPQU] at h8
    rw [hR]; linarith
  rw [vR] at eR
  have hWle : volume.real W ≤ V := measureReal_mono hWU finU
  have hW0 : 0 ≤ volume.real W := measureReal_nonneg
  have fin := step_arith hη hA0 hδ.le hV hAs
    ((add_le_add (le_abs_self _) (le_abs_self _)).trans (by rw [hA]; linarith)) hδA hWv hWle hW0
    hθ iP iQ eR
  rw [show 1 / 2 * s + (1 - 1 / 2) * s = s by ring] at fin
  rw [split, eP, eQ]
  exact fin

end Rigidity
