import Mathlib
/-! # A smooth bounded profile whose slope is `1−l` or `−l` except on a small set -/
open MeasureTheory Set intervalIntegral

namespace Rigidity

local notation "T" => Real.smoothTransition

noncomputable def g0 (l w s : ℝ) : ℝ := T (s / w) - T ((s - l) / w)

variable {l w : ℝ}

theorem g0_smooth : ContDiff ℝ (⊤ : ℕ∞) (g0 l w) := by
  unfold g0
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.div_const w)).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const w))

theorem g0_left (hw : 0 < w) (hl : 0 < l) {s : ℝ} (hs : s ≤ 0) : g0 l w s = 0 := by
  unfold g0
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hw.le),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le), sub_zero]

theorem g0_right (hw : 0 < w) (hl : 0 < l) {s : ℝ} (hs : l + w ≤ s) : g0 l w s = 0 := by
  unfold g0
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hw).2 (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hw).2 (by linarith)), sub_self]

theorem g0_mid (hw : 0 < w) {s : ℝ} (hs : w ≤ s) (hs' : s ≤ l) : g0 l w s = 1 := by
  unfold g0
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hw).2 hs),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le), sub_zero]

theorem g0_mem (hw : 0 < w) (hwl : w ≤ l) (s : ℝ) : 0 ≤ g0 l w s ∧ g0 l w s ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg (s / w)
  have h2 := Real.smoothTransition.le_one (s / w)
  have h3 := Real.smoothTransition.nonneg ((s - l) / w)
  have h4 := Real.smoothTransition.le_one ((s - l) / w)
  unfold g0
  rcases le_total s l with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith : s - l ≤ 0) hw.le)]
    constructor <;> linarith
  · rw [Real.smoothTransition.one_of_one_le ((one_le_div hw).2 (hwl.trans h))]
    constructor <;> linarith

theorem g0_integral (hw : 0 < w) (hwl : w ≤ l) (hl1 : l + w ≤ 1) : ∫ s in (0:ℝ)..1, g0 l w s = l := by
  have hc : Continuous fun s : ℝ => T (s / w) :=
    Real.smoothTransition.continuous.comp (continuous_id.div_const w)
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ => T (s / w)) volume a b := fun a b =>
    hc.intervalIntegrable a b
  have h1 : ∫ s in (0:ℝ)..1, T ((s - l) / w) = ∫ s in (-l)..(1 - l), T (s / w) := by
    rw [intervalIntegral.integral_comp_sub_right (fun s => T (s / w)) l]; simp
  have h2 : ∫ s in (-l)..0, T (s / w) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro s hs
      rw [uIcc_of_le (by linarith)] at hs
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs.2 hw.le)
  have h3 : ∫ s in (1 - l)..1, T (s / w) = l := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ))]
    · simp
    · intro s hs
      rw [uIcc_of_le (by linarith)] at hs
      exact Real.smoothTransition.one_of_one_le ((one_le_div hw).2 (by linarith [hs.1]))
  unfold g0
  have hc2 : Continuous fun s : ℝ => T ((s - l) / w) :=
    Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const w)
  rw [intervalIntegral.integral_sub (hi 0 1) (hc2.intervalIntegrable 0 1), h1]
  have h4 := integral_add_adjacent_intervals (hi (-l) 0) (hi 0 (1 - l))
  have h5 := integral_add_adjacent_intervals (hi 0 (1 - l)) (hi (1 - l) 1)
  linarith

theorem g0_fract_smooth (hw : 0 < w) (hwl : w ≤ l) (hl1 : l + w < 1) :
    ContDiff ℝ (⊤ : ℕ∞) fun t => g0 l w (Int.fract t) := by
  rw [contDiff_iff_contDiffAt]
  intro t0
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => g0 l w (t - ⌊t0⌋)) t0 :=
    (g0_smooth.comp (contDiff_id.sub contDiff_const)).contDiffAt
  refine hs.congr_of_eventuallyEq ?_
  have hU : Ioo ((⌊t0⌋ : ℝ) - (1 - l - w)) (⌊t0⌋ + 1) ∈ nhds t0 :=
    Ioo_mem_nhds (by linarith [Int.floor_le t0]) (Int.lt_floor_add_one t0)
  filter_upwards [hU] with t ht
  rcases le_or_gt (⌊t0⌋ : ℝ) t with h | h
  · have : ⌊t⌋ = ⌊t0⌋ := Int.floor_eq_iff.2 ⟨h, ht.2⟩
    rw [Int.fract, this]
  · have : ⌊t⌋ = ⌊t0⌋ - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith [ht.1], by push_cast; linarith⟩
    rw [Int.fract, this, g0_left hw (by linarith) (by linarith : t - ⌊t0⌋ ≤ 0),
      g0_right hw (by linarith) (by push_cast; linarith [ht.1])]

theorem exists_profile (hw : 0 < w) (hwl : w ≤ l) (hl1 : l + w < 1) :
    ∃ H : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) H ∧ (∃ C, ∀ t, |H t| ≤ C) ∧
      (∀ t, deriv H t ∈ Icc (-l) (1 - l)) ∧
      (∀ t, Int.fract t ∈ Ioo w l → deriv H t = 1 - l) ∧
      (∀ t, Int.fract t ∈ Ioo (l + w) 1 → deriv H t = -l) := by
  set p : ℝ → ℝ := fun t => g0 l w (Int.fract t) - l with hp
  have hps : ContDiff ℝ (⊤ : ℕ∞) p := (g0_fract_smooth hw hwl hl1).sub contDiff_const
  have hpc : Continuous p := hps.continuous
  have hd : ∀ t, HasDerivAt (fun t => ∫ s in (0:ℝ)..t, p s) (p t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hpc.intervalIntegrable _ _)
      (hpc.stronglyMeasurableAtFilter _ _) hpc.continuousAt
  have hderiv : deriv (fun t => ∫ s in (0:ℝ)..t, p s) = p := funext fun t => (hd t).deriv
  have hper : Function.Periodic p 1 := fun t => by simp [hp]
  have h01 : ∫ s in (0:ℝ)..1, p s = 0 := by
    have h1 : ∫ s in (0:ℝ)..1, p s = ∫ s in (0:ℝ)..1, (g0 l w s - l) := by
      refine intervalIntegral.integral_congr_ae ?_
      have : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
      filter_upwards [this] with s hs1 hs
      rw [uIoc_of_le zero_le_one] at hs
      simp only [hp]
      rw [Int.fract_eq_self.2 ⟨hs.1.le, lt_of_le_of_ne hs.2 hs1⟩]
    rw [h1, intervalIntegral.integral_sub (g0_smooth.continuous.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), g0_integral hw hwl hl1.le]
    simp
  have hHper : Function.Periodic (fun t => ∫ s in (0:ℝ)..t, p s) 1 := by
    intro t
    have h2 := hper.intervalIntegral_add_eq t 0
    rw [zero_add, h01] at h2
    show ∫ s in (0:ℝ)..(t + 1), p s = ∫ s in (0:ℝ)..t, p s
    rw [← integral_add_adjacent_intervals (hpc.intervalIntegrable 0 t) (hpc.intervalIntegrable t (t+1)), h2, add_zero]
  refine ⟨fun t => ∫ s in (0:ℝ)..t, p s, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show ((⊤ : ℕ∞) : WithTop ℕ∞) = (⊤ : ℕ∞) from rfl, contDiff_infty_iff_deriv, hderiv]
    exact ⟨fun t => (hd t).differentiableAt, hps⟩
  · have hc : Continuous fun t => ∫ s in (0:ℝ)..t, p s :=
      continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨C, fun t => ?_⟩
    obtain ⟨y, hy, hy2⟩ := hHper.exists_mem_Ico₀ one_pos t
    have := hC y ⟨hy.1, hy.2.le⟩
    rw [Real.norm_eq_abs] at this
    have h3 : (∫ s in (0:ℝ)..t, p s) = ∫ s in (0:ℝ)..y, p s := hy2
    show |∫ s in (0:ℝ)..t, p s| ≤ C
    rw [h3]; exact this
  · intro t
    rw [hderiv]
    have := g0_mem hw hwl (Int.fract t)
    exact ⟨by simp only [hp]; linarith, by simp only [hp]; linarith⟩
  · intro t ht
    rw [hderiv]; simp only [hp]; rw [g0_mid hw ht.1.le ht.2.le]
  · intro t ht
    rw [hderiv]; simp only [hp]; rw [g0_right hw (by linarith) ht.1.le, zero_sub]

end Rigidity
