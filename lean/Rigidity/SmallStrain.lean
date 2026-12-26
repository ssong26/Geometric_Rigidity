import Rigidity.Sobolev
/-! # Proposition 4.1 for `u − x ∈ W₀^{1,2}(Ω)`: the null Lagrangian for bounded gradients

The gradient of `φ ∈ W₀^{1,2}(Ω)` is bounded. We mollify the smooth approximations of `φ`, pass to
the limit first in the approximation, then in the mollifier. -/
open Finset Matrix MeasureTheory Filter Topology
open scoped ENNReal Convolution

namespace Rigidity
variable {n : ℕ} {Ω : Set (Sp n)} {φ : Sp n → Sp n} {G : Sp n → Mat n}

theorem det_bound (M : ℝ) : ∃ D, ∀ A : Mat n, (∀ i j, |A i j| ≤ M) → |(1 + A).det - 1| ≤ D := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Set.Icc (-M) M) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hc : Continuous fun A : Mat n => (1 + A).det - 1 := by
    have : Continuous fun A : Mat n => 1 + A := by fun_prop
    exact this.matrix_det.sub continuous_const
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (f := fun A : Mat n => (1 + A).det - 1) hc.continuousOn
  exact ⟨D, fun A hA => hD A fun i _ j _ => abs_le.1 (hA i j)⟩

/-- Dominated convergence for `∫ (det(1+A_k) − 1) = 0`. -/
theorem det_dominated {A : ℕ → Sp n → Mat n} {B : Sp n → Mat n} {R M : ℝ}
    (hz : ∀ k x, x ∉ Metric.closedBall (0 : Sp n) R → A k x = 0)
    (hM : ∀ᶠ k in atTop, ∀ x i j, |A k x i j| ≤ M)
    (hm : ∀ k, AEStronglyMeasurable (fun x => (1 + A k x).det - 1) volume)
    (hl : ∀ᵐ x, ∀ i j, Tendsto (fun k => A k x i j) atTop (𝓝 (B x i j)))
    (h0 : ∀ k, ∫ x, ((1 + A k x).det - 1) = 0) : ∫ x, ((1 + B x).det - 1) = 0 := by
  obtain ⟨D, hD⟩ := det_bound (n := n) M
  have hc : Continuous fun A : Mat n => (1 + A).det - 1 := by
    have : Continuous fun A : Mat n => 1 + A := by fun_prop
    exact this.matrix_det.sub continuous_const
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
    (F := fun k x => (1 + A k x).det - 1) (f := fun x => (1 + B x).det - 1)
    ((Metric.closedBall (0 : Sp n) R).indicator fun _ => D) (Eventually.of_forall hm) ?_ ?_ ?_
  · simp only [h0] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · filter_upwards [hM] with k hk
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Metric.closedBall (0 : Sp n) R
    · rw [Set.indicator_of_mem hx]; exact hD _ (hk x)
    · rw [Set.indicator_of_notMem hx, hz k x hx]; simp
  · exact (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne)
  · filter_upwards [hl] with x hx
    have : Tendsto (fun k => A k x) atTop (𝓝 (B x)) :=
      tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hx i j
    exact (hc.tendsto _).comp this

/-- Mollification of a map. -/
noncomputable def moll (w : Sp n → ℝ) (f : Sp n → Sp n) (x : Sp n) : Sp n :=
  fun i => (w ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => f y i) x

theorem conv_eq (w g : Sp n → ℝ) (x : Sp n) :
    (w ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x = ∫ t, w t * g (x - t) := rfl

theorem conv_ae (ρ : ℕ → ContDiffBump (0 : Sp n)) (hr : Tendsto (fun m => (ρ m).rOut) atTop (𝓝 0))
    (hK : ∀ᶠ m in atTop, (ρ m).rOut ≤ 2 * (ρ m).rIn) {g : Sp n → ℝ} (hg : Integrable g) :
    ∀ᵐ x, Tendsto (fun m => ∫ t, (ρ m).normed volume t * g (x - t)) atTop (𝓝 (g x)) := by
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume) hr hK hg.locallyIntegrable
  filter_upwards [h] with x hx
  simpa only [conv_eq] using hx

theorem conv_bound {w g : Sp n → ℝ} {C : ℝ} (hw : ∀ x, |w x| ≤ C) (hg : Integrable g) (x : Sp n) :
    |∫ t, w t * g (x - t)| ≤ C * ∫ t, |g t| := by
  rw [← integral_sub_left_eq_self (fun t => |g t|) volume x, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hg.comp_sub_left x).abs.const_mul C) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hw t) (abs_nonneg _)

section
variable {w : Sp n → ℝ} {f : Sp n → Sp n} (hw : Continuous w) (hwc : HasCompactSupport w)
  (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
include hw hf hc

omit hw in
theorem moll_comp (i : Fin n) : ContDiff ℝ 1 (fun y => f y i) ∧ HasCompactSupport (fun y => f y i) :=
  ⟨(contDiff_pi.1 hf) i, HasCompactSupport.intro hc.isCompact fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx]; rfl⟩

theorem moll_contDiff : ContDiff ℝ 1 (moll w f) :=
  contDiff_pi.2 fun i => by
    obtain ⟨h1, h2⟩ := moll_comp hf hc i
    exact h2.contDiff_convolution_right (n := 1) _ hw.locallyIntegrable h1

theorem moll_grad (x : Sp n) (i j : Fin n) : grad (moll w f) x i j = ∫ t, w t * grad f (x - t) i j := by
  obtain ⟨h1, h2⟩ := moll_comp hf hc i
  have hd := h2.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (hw.locallyIntegrable (μ := volume)) h1 x
  have hm : DifferentiableAt ℝ (moll w f) x := (moll_contDiff hw hf hc).differentiable one_ne_zero x
  have e1 : grad (moll w f) x i j = fderiv ℝ (fun y => moll w f y i) x (Pi.single j 1) := by
    rw [grad_apply, fderiv_apply hm]; rfl
  have e2 : fderiv ℝ (fun y => moll w f y i) x = _ := hd.fderiv
  rw [e1, e2, convolution_precompR_apply _ hw.locallyIntegrable (h2.fderiv ℝ) (h1.continuous_fderiv one_ne_zero)]
  rw [conv_eq]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hm' : DifferentiableAt ℝ f (x - t) := hf.differentiable one_ne_zero _
  simp only [grad_apply]
  rw [fderiv_apply hm']; rfl
end

set_option maxHeartbeats 1000000 in
/-- `∫_Ω (det(1+G) − 1) = 0` if `φ ∈ W₀^{1,2}(Ω)` has a bounded gradient `G`. -/
theorem Approx.det_bounded (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (h : Approx 2 Ω φ G)
    {M : ℝ} (hM : ∀ᵐ x ∂volume.restrict Ω, ∀ i j, |G x i j| ≤ M) :
    Integrable (fun x => (1 + G x).det - 1) (volume.restrict Ω) ∧
      ∫ x in Ω, ((1 + G x).det - 1) = 0 := by
  have := finite_restrict hb
  have hcd : Continuous fun A : Mat n => (1 + A).det - 1 := by
    have : Continuous fun A : Mat n => 1 + A := by fun_prop
    exact this.matrix_det.sub continuous_const
  have hadm := h.admissible hb le_rfl
  obtain ⟨D, hD⟩ := det_bound (n := n) M
  refine ⟨Integrable.mono' (integrable_const D) (hcd.comp_aestronglyMeasurable hadm.meas)
    (by filter_upwards [hM] with x hx using hD _ hx), ?_⟩
  have h1 := h.mono hb one_pos (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have iG := fun i j => memLp_one_iff_integrable.1 (h1.memLp i j)
  obtain ⟨f, f1, _, f3⟩ := h1
  -- extension by zero
  set g : Sp n → Mat n := fun x i j => Ω.indicator (fun x => G x i j) x with hg
  have ig : ∀ i j, Integrable fun x => g x i j := fun i j =>
    (integrable_indicator_iff hΩ.measurableSet).2 (iG i j)
  have gM : ∀ i j, ∀ᵐ x, |g x i j| ≤ max M 0 := by
    intro i j
    have := (ae_restrict_iff' hΩ.measurableSet).1 hM
    filter_upwards [this] with x hx
    by_cases hxΩ : x ∈ Ω
    · simp only [hg, Set.indicator_of_mem hxΩ]; exact (hx hxΩ i j).trans (le_max_left _ _)
    · simp only [hg, Set.indicator_of_notMem hxΩ, abs_zero]; exact le_max_right _ _
  have gz : ∀ x, x ∉ Ω → g x = 0 := fun x hx => by
    ext i j; simp only [hg, Set.indicator_of_notMem hx]; rfl
  have hred : ∫ x in Ω, ((1 + G x).det - 1) = ∫ x, ((1 + g x).det - 1) := by
    have e : ∫ x in Ω, ((1 + g x).det - 1) = ∫ x, ((1 + g x).det - 1) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [gz x hx]; simp
    rw [← e]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    have : g x = G x := by ext i j; simp only [hg, Set.indicator_of_mem hx]
    simp only [this]
  rw [hred]
  -- `L¹` convergence of the approximations on the whole space
  have iF : ∀ k i j, Integrable fun x => grad (f k) x i j := fun k i j =>
    (continuous_entry (f1 k).1 i j).integrable_of_hasCompactSupport (compact_entry (f1 k).2.1 i j)
  have L1 : ∀ i j, Tendsto (fun k => ∫ x, |grad (f k) x i j - g x i j|) atTop (𝓝 0) := by
    intro i j
    have e : ∀ k, ∫ x, |grad (f k) x i j - g x i j|
        = (eLpNorm (fun x => grad (f k) x i j - G x i j) 1 (volume.restrict Ω)).toReal := by
      intro k
      have hi : Integrable (fun x => grad (f k) x i j - G x i j) (volume.restrict Ω) :=
        ((iF k i j).restrict).sub (iG i j)
      rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable, ← integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx => by
          rw [gz x hx, grad_support fun h => hx ((f1 k).2.2 h)]; simp]
      refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
      simp only [hg, Set.indicator_of_mem hx, Real.norm_eq_abs]
    simp only [e]
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (f3 i j)
    simpa [Function.comp_def] using this
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Sp n)
  -- the mollifiers
  let ρ : ℕ → ContDiffBump (0 : Sp n) := fun m =>
    ⟨1 / (2 * ((m : ℝ) + 1)), 1 / ((m : ℝ) + 1), by positivity, by
      apply one_div_lt_one_div_of_lt <;> [positivity; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]]⟩
  set w : ℕ → Sp n → ℝ := fun m => (ρ m).normed volume with hwdef
  have wc : ∀ m, Continuous (w m) := fun m => (ρ m).continuous_normed
  have ws : ∀ m, HasCompactSupport (w m) := fun m => (ρ m).hasCompactSupport_normed
  have wz : ∀ m t, 1 < ‖t‖ → w m t = 0 := by
    intro m t ht
    by_contra hne
    have : t ∈ Function.support ((ρ m).normed volume) := hne
    rw [(ρ m).support_normed_eq, mem_ball_zero_iff] at this
    have h2 : (ρ m).rOut ≤ 1 := by
      show 1 / ((m : ℝ) + 1) ≤ 1
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    linarith
  have conv0 : ∀ m (F : Sp n → ℝ), (∀ y, y ∉ Ω → F y = 0) → ∀ x, x ∉ Metric.closedBall (0 : Sp n) (R + 1) →
      ∫ t, w m t * F (x - t) = 0 := by
    intro m F hF x hx
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : 1 < ‖t‖
    · simp [wz m t ht]
    · have : x - t ∉ Ω := fun h => by
        have h3 := hR h
        rw [mem_closedBall_zero_iff] at h3 hx
        have := norm_le_norm_sub_add x t
        push Not at ht; linarith
      simp [hF _ this]
  -- first limit
  have step1 : ∀ m, ∫ x, ((1 + (Matrix.of fun i j => ∫ t, w m t * g (x - t) i j : Mat n)).det - 1) = 0 := by
    intro m
    obtain ⟨C, hC⟩ := (ws m).exists_bound_of_continuous (wc m)
    have hC' : ∀ x, |w m x| ≤ C := fun x => by simpa using hC x
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC' 0)
    set S := ∑ i, ∑ j, ∫ x, |g x i j| with hS
    refine det_dominated (A := fun k => grad (moll (w m) (f k))) (R := R + 1) (M := C * (1 + S)) ?_ ?_ ?_ ?_ ?_
    · intro k x hx
      ext i j
      rw [moll_grad (wc m) (f1 k).1 (f1 k).2.1]
      exact conv0 m (fun y => grad (f k) y i j) (fun y hy => by
        show grad (f k) y i j = 0
        rw [grad_support fun h => hy ((f1 k).2.2 h)]; rfl) x hx
    · have ev : ∀ᶠ k in atTop, ∀ i j, ∫ x, |grad (f k) x i j - g x i j| ≤ 1 :=
        eventually_all.2 fun i => eventually_all.2 fun j => (L1 i j).eventually (ge_mem_nhds one_pos)
      filter_upwards [ev] with k hk x i j
      rw [moll_grad (wc m) (f1 k).1 (f1 k).2.1]
      refine (conv_bound hC' (iF k i j) x).trans (mul_le_mul_of_nonneg_left ?_ hC0)
      have h3 : ∫ x, |grad (f k) x i j| ≤ (∫ x, |grad (f k) x i j - g x i j|) + ∫ x, |g x i j| := by
        have i1 : Integrable fun x => |grad (f k) x i j - g x i j| := ((iF k i j).sub (ig i j)).abs
        rw [← integral_add i1 (ig i j).abs]
        refine integral_mono (iF k i j).abs (i1.add (ig i j).abs) fun x => ?_
        have := abs_add_le (grad (f k) x i j - g x i j) (g x i j)
        simpa using this
      have h4 : ∫ x, |g x i j| ≤ S := by
        refine le_trans ?_ (single_le_sum (f := fun i => ∑ j, ∫ x, |g x i j|)
          (fun i _ => sum_nonneg fun j _ => integral_nonneg fun x => abs_nonneg _) (mem_univ i))
        exact single_le_sum (f := fun j => ∫ x, |g x i j|) (fun j _ => integral_nonneg fun x => abs_nonneg _) (mem_univ j)
      linarith [hk i j]
    · intro k
      have cg : Continuous fun x => (1 + grad (moll (w m) (f k)) x).det - 1 :=
        hcd.comp (continuous_grad (moll_contDiff (wc m) (f1 k).1 (f1 k).2.1))
      exact cg.aestronglyMeasurable
    · refine Eventually.of_forall fun x i j => ?_
      simp only [moll_grad (wc m) (f1 _).1 (f1 _).2.1, Matrix.of_apply]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have l := (L1 i j).const_mul C
      rw [mul_zero] at l
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) l
      have hi : ∀ F : Sp n → ℝ, Integrable F → Integrable fun t => w m t * F (x - t) := fun F hF =>
        (hF.comp_sub_left x).bdd_mul (wc m).aestronglyMeasurable (Eventually.of_forall hC)
      rw [Real.norm_eq_abs, ← integral_sub (hi _ (iF k i j)) (hi _ (ig i j))]
      have := conv_bound hC' ((iF k i j).sub (ig i j)) x
      simpa only [Pi.sub_apply, mul_sub] using this
    · intro k
      refine integral_det_grad (moll_contDiff (wc m) (f1 k).1 (f1 k).2.1) ?_
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Sp n) (R + 1)) fun x hx => ?_
      funext i
      exact conv0 m (fun y => f k y i) (fun y hy => by
        show f k y i = 0
        rw [image_eq_zero_of_notMem_tsupport fun h => hy ((f1 k).2.2 h)]; rfl) x hx
  -- second limit
  refine det_dominated (A := fun m x => (Matrix.of fun i j => ∫ t, w m t * g (x - t) i j : Mat n))
    (R := R + 1) (M := max M 0) ?_ ?_ ?_ ?_ step1
  · intro m x hx
    ext i j
    exact conv0 m (fun y => g y i j) (fun y hy => by show g y i j = 0; rw [gz y hy]; rfl) x hx
  · refine Eventually.of_forall fun m x i j => ?_
    rw [Matrix.of_apply, ← Real.norm_eq_abs]
    have h5 : ∫ t, max M 0 * w m t = max M 0 := by
      rw [integral_const_mul, (ρ m).integral_normed, mul_one]
    rw [← h5]
    refine norm_integral_le_of_norm_le ((ρ m).integrable_normed.const_mul _) ?_
    have := (Measure.measurePreserving_sub_left (volume : Measure (Sp n)) x).quasiMeasurePreserving.ae (gM i j)
    filter_upwards [this] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((ρ m).nonneg_normed t), mul_comm]
    exact mul_le_mul_of_nonneg_right ht ((ρ m).nonneg_normed t)
  · intro m
    refine Continuous.aestronglyMeasurable (hcd.comp (continuous_matrix fun i j => ?_))
    exact (ws m).continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (wc m) (ig i j).locallyIntegrable
  · have hr : Tendsto (fun m => (ρ m).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hK : ∀ᶠ m in atTop, (ρ m).rOut ≤ 2 * (ρ m).rIn := Eventually.of_forall fun m => by
      show 1 / ((m : ℝ) + 1) ≤ 2 * (1 / (2 * ((m : ℝ) + 1)))
      apply le_of_eq; field_simp
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    have h6 := conv_ae ρ hr hK (ig i j)
    simp only [Matrix.of_apply]
    exact h6

/-- **Proposition 4.1.** -/
theorem sobolev_small_strain (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : Sp n → Sp n} {Du : Sp n → Mat n}
    (h : W0 2 Ω (fun x => u x - x) (fun x => Du x - 1)) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hs : ∀ᵐ x ∂volume.restrict Ω, distSq (Du x) ≤ ε ^ 2) :
    ∫ x in Ω, frobSq (Du x - 1) ≤ 2 * (1 + cConst n * ε) * ∫ x in Ω, distSq (Du x) := by
  have a := h.approx.admissible hb le_rfl
  have hM : ∀ᵐ x ∂volume.restrict Ω, ∀ i j, |(Du x - 1) i j| ≤ 3 := by
    filter_upwards [hs] with x hx i j
    obtain ⟨R, hR, hd⟩ := exists_distSq (Du x)
    have h1 : ((Du x - R) i j) ^ 2 ≤ frobSq (Du x - R) :=
      (single_le_sum (f := fun j => (Du x - R) i j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
        (single_le_sum (f := fun i => ∑ j, (Du x - R) i j ^ 2)
          (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
    have h2 : |(Du x - R) i j| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]; rw [← hd] at h1; nlinarith
    have h3 := SO_entry hR i j
    have h4 := SO_entry (one_mem_SO (n := n)) i j
    have e : (Du x - 1) i j = (Du x - R) i j + R i j - (1 : Mat n) i j := by
      simp only [Matrix.sub_apply]; ring
    rw [e]
    have := abs_le.1 h2; have := abs_le.1 h3; have := abs_le.1 h4
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨d1, d2⟩ := h.approx.det_bounded hΩ hb hM
  simpa only [add_sub_cancel] using a.small hn d1 d2.le hε hε1 (by simpa only [add_sub_cancel] using hs)

end Rigidity
