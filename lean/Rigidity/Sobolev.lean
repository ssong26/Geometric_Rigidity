import Rigidity.SobolevLimit
import Rigidity.Smooth
/-! # Theorem 1.1 and the remarks for `u − x ∈ W₀^{1,p}(Ω)` -/
open Finset Matrix MeasureTheory Filter Topology
open scoped ENNReal

namespace Rigidity
variable {n : ℕ} {Ω : Set (Sp n)} {φ : Sp n → Sp n} {G : Sp n → Mat n} {p q : ℝ≥0∞}

theorem finite_restrict (hb : Bornology.IsBounded Ω) : IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by simpa using hb.measure_lt_top⟩

theorem tendsto_mono {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] {F : ℕ → X → E} (hq : 0 < q) (hqp : q ≤ p)
    (h : Tendsto (fun k => eLpNorm (F k) p μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (F k) q μ) atTop (𝓝 0) := by
  have hc : μ Set.univ ^ (1 / q.toReal - 1 / p.toReal) ≠ ∞ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
    by_cases hp : p = ∞
    · simp [hp]
    · rw [sub_nonneg]
      exact one_div_le_one_div_of_le (ENNReal.toReal_pos hq.ne' (ne_top_of_le_ne_top hp hqp))
        (ENNReal.toReal_mono hp hqp)
  have h1 := ENNReal.Tendsto.mul_const h (Or.inr hc)
  rw [zero_mul] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun k => eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hqp hq

theorem Approx.mono (hb : Bornology.IsBounded Ω) (hq : 0 < q) (hqp : q ≤ p) (h : Approx p Ω φ G) :
    Approx q Ω φ G := by
  have := finite_restrict hb
  obtain ⟨f, h1, h2, h3⟩ := h
  exact ⟨f, h1, tendsto_mono hq hqp h2, fun i j => tendsto_mono hq hqp (h3 i j)⟩

theorem continuous_entry {f : Sp n → Sp n} (hf : ContDiff ℝ 1 f) (i j : Fin n) :
    Continuous fun x => grad f x i j := (continuous_grad hf).matrix_elem i j

theorem compact_entry {f : Sp n → Sp n} (hc : HasCompactSupport f) (i j : Fin n) :
    HasCompactSupport fun x => grad f x i j :=
  HasCompactSupport.intro hc.isCompact fun x hx => by rw [grad_support hx]; rfl

theorem memLp_entry_smooth {f : Sp n → Sp n} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (i j : Fin n) : MemLp (fun x => grad f x i j) p (volume.restrict Ω) :=
  ((continuous_entry hf i j).memLp_of_hasCompactSupport (compact_entry hc i j)).restrict Ω

theorem Approx.memLp (h : Approx p Ω φ G) (i j : Fin n) :
    MemLp (fun x => G x i j) p (volume.restrict Ω) := by
  obtain ⟨f, h1, _, h3⟩ := h
  obtain ⟨k, hk⟩ := ((h3 i j).eventually (gt_mem_nhds one_pos)).exists
  have h4 : MemLp (fun x => grad (f k) x i j - G x i j) p (volume.restrict Ω) := hk.trans ENNReal.one_lt_top
  have h5 := (memLp_entry_smooth (p := p) (Ω := Ω) (h1 k).1 (h1 k).2.1 i j).sub h4
  have e : (fun x => G x i j) = (fun x => grad (f k) x i j) - fun x => grad (f k) x i j - G x i j := by
    funext x; simp
  rw [e]; exact h5

theorem Approx.tendsto_entry (h : Approx 1 Ω φ G) : ∃ f : ℕ → Sp n → Sp n,
    (∀ k, ContDiff ℝ 1 (f k) ∧ HasCompactSupport (f k) ∧ tsupport (f k) ⊆ Ω) ∧
    ∀ i j, Tendsto (fun k => ∫ x in Ω, grad (f k) x i j) atTop (𝓝 (∫ x in Ω, G x i j)) := by
  obtain ⟨f, h1, _, h3⟩ := h
  exact ⟨f, h1, fun i j => tendsto_integral_of_L1' _ (Eventually.of_forall fun k =>
    memLp_one_iff_integrable.1 (memLp_entry_smooth (h1 k).1 (h1 k).2.1 i j)) (h3 i j)⟩

theorem setIntegral_grad {f : Sp n → Sp n} (hs : tsupport f ⊆ Ω) {F : Mat n → ℝ} (hF : F 0 = 0) :
    ∫ x in Ω, F (grad f x) = ∫ x, F (grad f x) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [grad_support fun h => hx (hs h), hF]

/-- `∇φ` for `φ ∈ W₀^{1,p}(Ω)`, `p ≥ 2`, is admissible. -/
theorem Approx.admissible (hb : Bornology.IsBounded Ω) (hp : 2 ≤ p) (h : Approx p Ω φ G) :
    Admissible (volume.restrict Ω) G := by
  have := finite_restrict hb
  have h2 := h.mono hb (by norm_num) hp
  have h1 := h.mono hb one_pos (le_trans (by norm_num) hp)
  have i1 : ∀ i j, Integrable (fun x => G x i j) (volume.restrict Ω) := fun i j =>
    memLp_one_iff_integrable.1 (h1.memLp i j)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm : AEMeasurable (β := Fin n → Fin n → ℝ) G (volume.restrict Ω) :=
      aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun j => (i1 i j).aemeasurable
    exact AEMeasurable.aestronglyMeasurable (β := Fin n → Fin n → ℝ) hm
  · unfold frobSq
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h2.memLp i j).integrable_sq
  · exact integrable_finsetSum _ fun i _ => i1 i i
  · obtain ⟨f, f1, f2⟩ := h1.tendsto_entry
    have e1 : ∫ x in Ω, (G x).trace = ∑ i, ∫ x in Ω, G x i i := integral_finsetSum _ fun i _ => i1 i i
    have e2 : ∀ k, ∑ i, ∫ x in Ω, grad (f k) x i i = 0 := fun k => by
      rw [← integral_finsetSum _ fun i _ => memLp_one_iff_integrable.1 (memLp_entry_smooth (f1 k).1 (f1 k).2.1 i i)]
      have := setIntegral_grad (f1 k).2.2 (F := Matrix.trace) (Matrix.trace_zero _ _)
      rw [integral_trace_grad (f1 k).1 (f1 k).2.1] at this
      exact this
    rw [e1]
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => f2 i i) ?_
    simp only [e2]; exact tendsto_const_nhds

/-- The determinant is a null Lagrangian on `W₀^{1,n}`. -/
theorem Approx.det (hn : 0 < n) (hb : Bornology.IsBounded Ω) (h : Approx n Ω φ G) :
    Integrable (fun x => (1 + G x).det - 1) (volume.restrict Ω) ∧
      ∫ x in Ω, ((1 + G x).det - 1) = 0 := by
  have := finite_restrict hb
  have hG := h.memLp
  obtain ⟨f, f1, _, f3⟩ := h
  have hc : ∀ i j, MemLp (fun _ : Sp n => (1 : Mat n) i j) n (volume.restrict Ω) := fun i j => memLp_const _
  obtain ⟨d1, d2⟩ := det_limit hn (A := fun k x => 1 + grad (f k) x) (B := fun x => 1 + G x)
    (fun k i j => (hc i j).add (memLp_entry_smooth (f1 k).1 (f1 k).2.1 i j))
    (fun i j => (hc i j).add (hG i j)) (fun i j => by simpa using f3 i j)
  refine ⟨d1.sub (integrable_const 1), ?_⟩
  have i1 : ∀ k, Integrable (fun x => (1 + grad (f k) x).det) (volume.restrict Ω) := fun k =>
    integrableOn_bounded ((continuous_const.add (continuous_grad (f1 k).1)).matrix_det) hb
  have e : ∀ k, ∫ x in Ω, (1 + grad (f k) x).det = ∫ _ in Ω, (1 : ℝ) := fun k => by
    have h1 := setIntegral_grad (f1 k).2.2 (F := fun M => (1 + M).det - 1) (by simp)
    rw [integral_det_grad (f1 k).1 (f1 k).2.1, integral_sub (i1 k) (integrable_const 1)] at h1
    linarith
  simp only [e] at d2
  rw [integral_sub d1 (integrable_const 1), ← tendsto_nhds_unique d2 tendsto_const_nhds, sub_self]

/-! ### `∇φ = 0` implies `φ = 0` -/

theorem norm_fderiv_le_entries (f : Sp n → Sp n) (x : Sp n) :
    ‖fderiv ℝ f x‖ ≤ ∑ i, ∑ j, |grad f x i j| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have e : fderiv ℝ f x v i = ∑ j, grad f x i j * v j := by
    have h : grad f x *ᵥ v = fderiv ℝ f x v := by
      unfold grad; rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
    rw [← h]; rfl
  rw [e]
  calc ‖∑ j, grad f x i j * v j‖ ≤ ∑ j, |grad f x i j| * ‖v‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j, |grad f x i j|) * ‖v‖ := by rw [sum_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact single_le_sum (f := fun i => ∑ j, |grad f x i j|) (fun i _ => by positivity) (mem_univ i)

theorem Approx.eq_zero (hn : 2 ≤ n) (hb : Bornology.IsBounded Ω) (hp : 1 ≤ p)
    (h : Approx p Ω φ G) (hG : ∀ᵐ x ∂volume.restrict Ω, G x = 0) : ∀ᵐ x ∂volume.restrict Ω, φ x = 0 := by
  have := finite_restrict hb
  obtain ⟨f, f1, f2, f3⟩ := h.mono hb one_pos hp
  -- the exponent `n / (n - 1)`
  obtain ⟨r, hr⟩ : ∃ r : NNReal, NNReal.HolderConjugate (Module.finrank ℝ (Sp n)) r := by
    refine ⟨_, NNReal.HolderConjugate.conjExponent ?_⟩
    rw [Module.finrank_fin_fun]; exact_mod_cast hn
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.symm.pos.ne'
  have g1 : ∀ i j, Tendsto (fun k => eLpNorm (fun x => |grad (f k) x i j|) 1 volume) atTop (𝓝 0) := by
    intro i j
    refine (f3 i j).congr fun k => ?_
    have e1 : eLpNorm (fun x => grad (f k) x i j - G x i j) 1 (volume.restrict Ω)
        = eLpNorm (fun x => grad (f k) x i j) 1 (volume.restrict Ω) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [hG] with x hx
      rw [hx]; simp
    rw [e1, eLpNorm_restrict_eq_of_support_subset (continuous_entry (f1 k).1 i j).aestronglyMeasurable
      fun x hx => by
        by_contra h'
        exact hx (by show grad (f k) x i j = 0; rw [grad_support fun h => h' ((f1 k).2.2 h)]; rfl)]
    exact (eLpNorm_norm _ (continuous_entry (f1 k).1 i j).aestronglyMeasurable).symm
  have g2 : Tendsto (fun k => eLpNorm (fderiv ℝ (f k)) 1 volume) atTop (𝓝 0) := by
    have l : Tendsto (fun k => ∑ i, ∑ j, eLpNorm (fun x => |grad (f k) x i j|) 1 volume) atTop (𝓝 0) := by
      have := tendsto_finsetSum (univ : Finset (Fin n)) fun i _ =>
        tendsto_finsetSum (univ : Finset (Fin n)) fun j _ => g1 i j
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l (fun _ => zero_le) fun k => ?_
    calc eLpNorm (fderiv ℝ (f k)) 1 volume
        ≤ eLpNorm (∑ i, ∑ j, fun x => |grad (f k) x i j|) 1 volume := by
          refine eLpNorm_mono_real ((f1 k).1.continuous_fderiv one_ne_zero).aestronglyMeasurable fun x => ?_
          simpa [Finset.sum_apply] using norm_fderiv_le_entries (f k) x
      _ ≤ ∑ i, eLpNorm (∑ j, fun x => |grad (f k) x i j|) 1 volume := eLpNorm_sum_le le_rfl
      _ ≤ _ := sum_le_sum fun i _ => eLpNorm_sum_le le_rfl
  have g3 : Tendsto (fun k => eLpNorm (f k) r (volume.restrict Ω)) atTop (𝓝 0) := by
    have l := ENNReal.Tendsto.const_mul (a := eLpNormLESNormFDerivOneConst (volume : Measure (Sp n)) r) g2
      (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at l
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l (fun _ => zero_le) fun k => ?_
    exact (eLpNorm_restrict_le _ _ _ _).trans (eLpNorm_le_eLpNorm_fderiv_one volume (f1 k).1 (f1 k).2.1 hr)
  have m1 := tendstoInMeasure_of_tendsto_eLpNorm (p := 1) (g := φ) one_ne_zero f2
  have m2 := tendstoInMeasure_of_tendsto_eLpNorm (p := (r : ℝ≥0∞)) (f := f) (g := fun _ => (0 : Sp n))
    (l := atTop) (μ := volume.restrict Ω) hr0 (by simpa [Pi.sub_def] using g3)
  exact tendstoInMeasure_ae_unique m1 m2

/-! ### Statements for `u : Ω → ℝⁿ` with weak gradient `Du` and `u − x ∈ W₀^{1,p}(Ω)` -/

variable {u : Sp n → Sp n} {Du : Sp n → Mat n}

/-- **Theorem 1.1.** -/
theorem sobolev_upper (hn : 2 ≤ n) (hb : Bornology.IsBounded Ω)
    (h : W0 n Ω (fun x => u x - x) (fun x => Du x - 1))
    (hdet : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ (Du x).det) :
    ∫ x in Ω, frobSq (Du x - 1) ≤ (1 + √((n : ℝ) - 1)) * ∫ x in Ω, distSq (Du x) := by
  have a := h.approx.admissible hb (by exact_mod_cast hn)
  obtain ⟨d1, d2⟩ := h.approx.det (by omega) hb
  simpa only [add_sub_cancel] using a.upper hn d1 d2.le (by simpa only [add_sub_cancel] using hdet)

/-- **Theorem 1.1, equality**: `u(x) = x` almost everywhere. -/
theorem sobolev_equality (hn : 2 ≤ n) (hb : Bornology.IsBounded Ω)
    (h : W0 n Ω (fun x => u x - x) (fun x => Du x - 1))
    (hdet : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ (Du x).det)
    (he : ∫ x in Ω, frobSq (Du x - 1) = (1 + √((n : ℝ) - 1)) * ∫ x in Ω, distSq (Du x)) :
    ∀ᵐ x ∂volume.restrict Ω, u x = x := by
  have a := h.approx.admissible hb (by exact_mod_cast hn)
  obtain ⟨d1, d2⟩ := h.approx.det (by omega) hb
  have h0 := a.eq hn d1 d2.le (by simpa only [add_sub_cancel] using hdet) (by simpa only [add_sub_cancel] using he)
  filter_upwards [h.approx.eq_zero hn hb (by exact_mod_cast (by omega : 1 ≤ n)) h0] with x hx
  exact sub_eq_zero.1 hx

/-- **Remark 2.3**: `u − x ∈ W₀^{1,2}` and `∫ det ∇u ≤ |Ω|` suffice. -/
theorem sobolev_upper_two (hn : 2 ≤ n) (hb : Bornology.IsBounded Ω)
    (h : W0 2 Ω (fun x => u x - x) (fun x => Du x - 1))
    (hdet : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ (Du x).det)
    (hi : IntegrableOn (fun x => (Du x).det) Ω) (hv : ∫ x in Ω, (Du x).det ≤ volume.real Ω) :
    ∫ x in Ω, frobSq (Du x - 1) ≤ (1 + √((n : ℝ) - 1)) * ∫ x in Ω, distSq (Du x) := by
  have := finite_restrict hb
  have a := h.approx.admissible hb le_rfl
  have d : ∫ x in Ω, ((Du x).det - 1) ≤ 0 := by
    rw [integral_sub hi (integrable_const 1), setIntegral_const, smul_eq_mul, mul_one]; linarith
  have i : Integrable (fun x => (Du x).det - 1) (volume.restrict Ω) := hi.sub (integrable_const 1)
  simpa only [add_sub_cancel] using a.upper hn (by simpa only [add_sub_cancel] using i)
    (by simpa only [add_sub_cancel] using d) (by simpa only [add_sub_cancel] using hdet)

/-- **`n = 2`**: no condition on the determinant. -/
theorem sobolev_plane {Ω : Set (Sp 2)} {u : Sp 2 → Sp 2} {Du : Sp 2 → Mat 2} (hb : Bornology.IsBounded Ω)
    (h : W0 2 Ω (fun x => u x - x) (fun x => Du x - 1)) :
    ∫ x in Ω, frobSq (Du x - 1) ≤ 2 * ∫ x in Ω, distSq (Du x) := by
  have a := h.approx.admissible hb le_rfl
  obtain ⟨d1, d2⟩ := Approx.det (n := 2) (by norm_num) hb (by exact_mod_cast h.approx)
  simpa only [add_sub_cancel] using a.plane d1 d2.le

theorem sobolev_plane_equality {Ω : Set (Sp 2)} {u : Sp 2 → Sp 2} {Du : Sp 2 → Mat 2}
    (hb : Bornology.IsBounded Ω) (h : W0 2 Ω (fun x => u x - x) (fun x => Du x - 1))
    (he : ∫ x in Ω, frobSq (Du x - 1) = 2 * ∫ x in Ω, distSq (Du x)) :
    ∀ᵐ x ∂volume.restrict Ω, u x = x := by
  have a := h.approx.admissible hb le_rfl
  obtain ⟨d1, d2⟩ := Approx.det (n := 2) (by norm_num) hb (by exact_mod_cast h.approx)
  have h0 := a.plane_eq d1 d2.le (by simpa only [add_sub_cancel] using he)
  filter_upwards [h.approx.eq_zero le_rfl hb (by norm_num) h0] with x hx
  exact sub_eq_zero.1 hx

/-- **Theorem 1.4**, upper bound. -/
theorem sobolev_incompressible (hn : 3 ≤ n) (hb : Bornology.IsBounded Ω)
    (h : W0 2 Ω (fun x => u x - x) (fun x => Du x - 1))
    (hdet : ∀ᵐ x ∂volume.restrict Ω, (Du x).det = 1) :
    ∫ x in Ω, frobSq (Du x - 1) ≤ incConst n * ∫ x in Ω, distSq (Du x) := by
  have a := h.approx.admissible hb le_rfl
  simpa only [add_sub_cancel] using a.incompressible hn (by simpa only [add_sub_cancel] using hdet)

end Rigidity
