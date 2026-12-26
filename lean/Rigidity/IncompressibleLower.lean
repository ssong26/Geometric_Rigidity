import Rigidity.ExactStretches
import Rigidity.Smooth
/-! # Theorem 1.4: the constant for `det ∇u = 1` is at least `2`

The maps are twists `x ↦ x` rotated in the `(x₁,x₂)` plane by the angle `t ψ(|x-c|²)`. -/
open Finset Matrix MeasureTheory Filter Topology

namespace Rigidity
variable {n : ℕ}

/-! ### Pointwise -/

theorem inc_lower (hn : 1 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Fin n → ℝ) (ε : ℝ), ∏ i, v i = 1 → 0 ≤ ε → ε ≤ 1 →
    ∑ i, (v i - 1) ^ 2 ≤ ε ^ 2 → (2 - C * ε) * ∑ i, (v i - 1) ^ 2 ≤ ∑ i, v i ^ 2 - n := by
  have hc := cConst_nonneg n
  set c := cConst n
  set k : ℝ := (n + 1 + 2 * c) / 2 with hk
  have hk0 : 0 ≤ k := by positivity
  refine ⟨k ^ 2 + 2 * c, by positivity, fun v ε hp hε hε1 hd => ?_⟩
  have ht := tail_bound hn (fun i => v i - 1) hε hε1 hd
  have hs : ∑ i, (v i - 1) = ∑ i, v i - n := by rw [sum_sub_distrib]; simp
  have hsq := sum_sub_one_sq v
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun i => v i - 1)
  simp only [card_univ, Fintype.card_fin] at hcs
  simp only [add_sub_cancel] at ht
  rw [hp, hs] at ht
  rw [hs] at hcs
  have hD : 0 ≤ ∑ i, (v i - 1) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  set D := ∑ i, (v i - 1) ^ 2
  set s := ∑ i, v i - (n : ℝ) with hsd
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have hcε : c * ε * D ≤ c * D := by
    have := mul_le_mul_of_nonneg_left hε1 (mul_nonneg hc hD); nlinarith
  have hs1 : |s| ≤ k * D := by
    rw [abs_le, hk]; constructor <;> nlinarith [sq_nonneg s]
  have hs2 : s ^ 2 ≤ (k * D) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs1 2
  have hDε : D ≤ ε := hd.trans (by nlinarith)
  have hs3 : (k * D) ^ 2 ≤ k ^ 2 * ε * D := by
    have := mul_le_mul_of_nonneg_left hDε (mul_nonneg (sq_nonneg k) hD); nlinarith
  have e : ∑ i, v i ^ 2 - n = D + 2 * s := by rw [hsq, hsd]; ring
  rw [e]
  nlinarith

/-! ### The rotation in the `(x₁,x₂)` plane -/

section twist
variable (o l : Fin n)

noncomputable def Pm : Mat n := Matrix.single o o 1 + Matrix.single l l 1
noncomputable def Jm : Mat n := Matrix.single l o 1 - Matrix.single o l 1
noncomputable def Rm (θ : ℝ) : Mat n := 1 + (Real.cos θ - 1) • Pm o l + Real.sin θ • Jm o l

variable {o l} (hol : o ≠ l)
include hol

theorem PP : Pm o l * Pm o l = Pm o l := by
  simp [Pm, Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_of_ne, hol, hol.symm]
theorem PJ : Pm o l * Jm o l = Jm o l := by
  simp [Pm, Jm, Matrix.add_mul, Matrix.mul_sub, Matrix.single_mul_single_of_ne, hol, hol.symm]
theorem JP : Jm o l * Pm o l = Jm o l := by
  simp [Pm, Jm, Matrix.sub_mul, Matrix.mul_add, Matrix.single_mul_single_of_ne, hol, hol.symm]; abel
theorem JJ : Jm o l * Jm o l = -Pm o l := by
  simp [Pm, Jm, Matrix.sub_mul, Matrix.mul_sub, Matrix.single_mul_single_of_ne, hol, hol.symm]; abel

theorem Rm_add (a b : ℝ) : Rm o l a * Rm o l b = Rm o l (a + b) := by
  have e : Rm o l a * Rm o l b = 1 + (Real.cos a - 1) • Pm o l + Real.sin a • Jm o l
      + (Real.cos b - 1) • Pm o l + ((Real.cos a - 1) * (Real.cos b - 1)) • (Pm o l * Pm o l)
      + (Real.sin a * (Real.cos b - 1)) • (Jm o l * Pm o l)
      + Real.sin b • Jm o l + ((Real.cos a - 1) * Real.sin b) • (Pm o l * Jm o l)
      + (Real.sin a * Real.sin b) • (Jm o l * Jm o l) := by
    simp only [Rm, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    module
  rw [e, PP hol, PJ hol, JP hol, JJ hol, Rm, Real.cos_add, Real.sin_add]
  module

theorem Rm_det (θ : ℝ) : (Rm o l θ).det = 1 := by
  have ht : ∀ a, (Rm o l a)ᵀ = Rm o l (-a) := fun a => by
    simp only [Rm, Pm, Jm, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_single, Real.cos_neg, Real.sin_neg]
    module
  have h0 : Rm o l 0 = 1 := by simp [Rm]
  have h1 : (Rm o l (θ / 2)).det * (Rm o l (θ / 2)).det = 1 := by
    have := congrArg Matrix.det (Rm_add hol (-(θ / 2)) (θ / 2))
    rwa [← ht, Matrix.det_mul, Matrix.det_transpose, neg_add_cancel, h0, Matrix.det_one] at this
  rw [show θ = θ / 2 + θ / 2 by ring, ← Rm_add hol, Matrix.det_mul, h1]

theorem Rm_J (θ : ℝ) (y : Sp n) :
    Rm o l θ *ᵥ (Jm o l *ᵥ y) = Real.cos θ • (Jm o l *ᵥ y) - Real.sin θ • (Pm o l *ᵥ y) := by
  rw [Matrix.mulVec_mulVec]
  have : Rm o l θ * Jm o l = Real.cos θ • Jm o l - Real.sin θ • Pm o l := by
    simp only [Rm, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, PJ hol, JJ hol]; module
  rw [this, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]

omit hol in
theorem J_orth (y : Sp n) : y ⬝ᵥ (Jm o l *ᵥ y) = 0 := by
  have e : ∀ (i : Fin n) (a : ℝ), (Function.update 0 i a : Sp n) = Pi.single i a := fun _ _ => rfl
  simp only [Jm, Matrix.sub_mulVec, dotProduct_sub, Matrix.single_mulVec, e, dotProduct_single]; ring

/-! ### The twist -/

/-- The twist about `c` with profile `g` and size `t`. -/
noncomputable def twist (o l : Fin n) (g : ℝ → ℝ) (c : Sp n) (t : ℝ) (x : Sp n) : Sp n :=
  x + ((Real.cos (t * g ((x - c) ⬝ᵥ (x - c))) - 1) • (Pm o l *ᵥ (x - c))
    + Real.sin (t * g ((x - c) ⬝ᵥ (x - c))) • (Jm o l *ᵥ (x - c)))

/-- Its gradient. -/
noncomputable def twistGrad (o l : Fin n) (g : ℝ → ℝ) (c : Sp n) (t : ℝ) (x : Sp n) : Mat n :=
  Rm o l (t * g ((x - c) ⬝ᵥ (x - c))) *
    (1 + vecMulVec (Jm o l *ᵥ (x - c)) ((t * deriv g ((x - c) ⬝ᵥ (x - c)) * 2) • (x - c)))

theorem twistGrad_det (g : ℝ → ℝ) (c : Sp n) (t : ℝ) (x : Sp n) : (twistGrad o l g c t x).det = 1 := by
  have h2 := det_one_add_replicateCol_mul_replicateRow (ι := Unit) (Jm o l *ᵥ (x - c))
    ((t * deriv g ((x - c) ⬝ᵥ (x - c)) * 2) • (x - c))
  have h3 : replicateCol Unit (Jm o l *ᵥ (x - c)) * replicateRow Unit ((t * deriv g ((x - c) ⬝ᵥ (x - c)) * 2) • (x - c))
      = vecMulVec (Jm o l *ᵥ (x - c)) ((t * deriv g ((x - c) ⬝ᵥ (x - c)) * 2) • (x - c)) := by
    ext i j; simp [Matrix.mul_apply, vecMulVec_apply]
  rw [h3, smul_dotProduct, J_orth, smul_zero, add_zero] at h2
  rw [twistGrad, Matrix.det_mul, Rm_det hol, h2, one_mul]

omit hol in
theorem twist_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : Sp n) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (twist o l g c t) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x : Sp n => x - c := contDiff_id.sub contDiff_const
  have hM : ∀ M : Mat n, ContDiff ℝ (⊤ : ℕ∞) fun x : Sp n => M *ᵥ (x - c) := fun M =>
    (LinearMap.toContinuousLinearMap (Matrix.toLin' M)).contDiff.comp h1
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun x : Sp n => (x - c) ⬝ᵥ (x - c) := by
    unfold dotProduct
    exact ContDiff.sum fun i _ => ((contDiff_pi.1 h1) i).mul ((contDiff_pi.1 h1) i)
  have h3 : ContDiff ℝ (⊤ : ℕ∞) fun x : Sp n => t * g ((x - c) ⬝ᵥ (x - c)) := contDiff_const.mul (hg.comp h2)
  exact contDiff_id.add (((h3.cos.sub contDiff_const).smul (hM _)).add (h3.sin.smul (hM _)))

set_option maxHeartbeats 1000000 in
theorem twist_grad {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : Sp n) (t : ℝ) (x : Sp n) :
    grad (twist o l g c t) x = twistGrad o l g c t x := by
  set y := x - c with hy
  have h1 : HasFDerivAt (fun x : Sp n => x - c) (ContinuousLinearMap.id ℝ (Sp n)) x :=
    (hasFDerivAt_id x).sub_const c
  have hM : ∀ M : Mat n, HasFDerivAt (fun x : Sp n => M *ᵥ (x - c))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' M)) x := fun M =>
    (LinearMap.toContinuousLinearMap (Matrix.toLin' M)).hasFDerivAt.comp x h1
  set L : Sp n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ y) with hL
  have hLv : ∀ v, L v = y ⬝ᵥ v := fun v => rfl
  have h2 : HasFDerivAt (fun x : Sp n => (x - c) ⬝ᵥ (x - c)) ((2 : ℝ) • L) x := by
    have h3 : ∀ i, HasFDerivAt (fun x : Sp n => (x - c) i) (ContinuousLinearMap.proj (R := ℝ) i) x := fun i =>
      ((hasFDerivAt_apply i x).sub_const (c i))
    have h4 := HasFDerivAt.fun_sum (u := univ) fun i _ => (h3 i).mul (h3 i)
    refine h4.congr_fderiv ?_
    ext v
    simp [hLv, dotProduct, mul_sum, hy]
    refine sum_congr rfl fun i _ => by ring
  have h5 := ((hg.differentiable (by simp) (y ⬝ᵥ y)).hasDerivAt.comp_hasFDerivAt x h2).const_mul t
  set θ := t * g (y ⬝ᵥ y) with hθ
  have hc := (Real.hasDerivAt_cos θ).comp_hasFDerivAt x h5
  have hs := (Real.hasDerivAt_sin θ).comp_hasFDerivAt x h5
  have h6 := (hasFDerivAt_id x).add (((hc.sub_const 1).smul (hM (Pm o l))).add (hs.smul (hM (Jm o l))))
  have h7 : HasFDerivAt (twist o l g c t) _ x := h6
  have hR := Rm_J hol θ y
  have e : ∀ v : Sp n, fderiv ℝ (twist o l g c t) x v = twistGrad o l g c t x *ᵥ v := by
    intro v
    rw [h7.fderiv, twistGrad, ← hy, ← hθ, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.vecMulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, hR, smul_dotProduct]
    funext i
    have hθ' : t * g ((x - c) ⬝ᵥ (x - c)) = θ := rfl
    simp [Rm, hLv, Matrix.add_mulVec, Matrix.smul_mulVec, ← hy, hθ', -sub_dotProduct, -dotProduct_sub]
    ring
  ext i j
  rw [grad_apply, e]
  simp

omit hol in
theorem twistGrad_continuous {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : Sp n) :
    Continuous fun z : ℝ × Sp n => twistGrad o l g c z.1 z.2 := by
  have g1 : Continuous g := hg.continuous
  have g2 : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have y1 : Continuous fun z : ℝ × Sp n => z.2 - c := continuous_snd.sub continuous_const
  have y2 : Continuous fun z : ℝ × Sp n => (z.2 - c) ⬝ᵥ (z.2 - c) := y1.dotProduct y1
  have t1 : Continuous fun z : ℝ × Sp n => z.1 * g ((z.2 - c) ⬝ᵥ (z.2 - c)) := continuous_fst.mul (g1.comp y2)
  have t2 : Continuous fun z : ℝ × Sp n => z.1 * deriv g ((z.2 - c) ⬝ᵥ (z.2 - c)) * 2 :=
    (continuous_fst.mul (g2.comp y2)).mul continuous_const
  have r : Continuous fun θ : ℝ => Rm o l θ := by
    unfold Rm
    exact (continuous_const.add ((Real.continuous_cos.sub continuous_const).smul continuous_const)).add
      (Real.continuous_sin.smul continuous_const)
  have j : Continuous fun z : ℝ × Sp n => Jm o l *ᵥ (z.2 - c) := continuous_const.matrix_mulVec y1
  exact (r.comp t1).matrix_mul (continuous_const.add (j.matrix_vecMulVec (t2.smul y1)))

omit hol in
theorem twistGrad_zero (g : ℝ → ℝ) (c x : Sp n) : twistGrad o l g c 0 x = 1 := by
  simp [twistGrad, Rm]

end twist

/-- **The constant for `det ∇u = 1` is at least `2`.** For every `κ < 2` there is a smooth volume-preserving
diffeomorphism, equal to the identity outside a compact subset of `Ω`, that violates the
inequality with the constant `κ`. -/
theorem incompressible_at_least_two (hn : 2 ≤ n) {κ : ℝ} (hκ : κ < 2) {Ω : Set (Sp n)}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ u v : Sp n → Sp n, ContDiff ℝ (⊤ : ℕ∞) u ∧ ContDiff ℝ (⊤ : ℕ∞) v ∧
      Function.LeftInverse v u ∧ Function.RightInverse v u ∧
      HasCompactSupport (fun x => u x - x) ∧ tsupport (fun x => u x - x) ⊆ Ω ∧
      (∀ x, (grad u x).det = 1) ∧
      κ * ∫ x in Ω, distSq (grad u x) < ∫ x in Ω, frobSq (grad u x - 1) := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ c hc
  set o : Fin n := ⟨0, by omega⟩
  set l : Fin n := ⟨1, by omega⟩
  have hol : o ≠ l := by simp [o, l]
  set ρ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  let b : ContDiffBump (0 : ℝ) := ⟨ρ ^ 2 / 2, ρ ^ 2, by positivity, by linarith [pow_pos hρ0 2]⟩
  have hb : ContDiff ℝ (⊤ : ℕ∞) (b : ℝ → ℝ) := b.contDiff
  -- the constant in the pointwise estimate, and `ε`
  obtain ⟨C, hC0, hC⟩ := inc_lower (n := n) (by omega)
  obtain ⟨ε, hε, hε1, hεC⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ κ < 2 - C * ε := by
    refine ⟨min 1 ((2 - κ) / (2 * (C + 1))), lt_min one_pos (div_pos (by linarith) (by positivity)),
      min_le_left _ _, ?_⟩
    have h1 : min 1 ((2 - κ) / (2 * (C + 1))) * (2 * (C + 1)) ≤ 2 - κ := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    have h3 : 0 < min 1 ((2 - κ) / (2 * (C + 1))) := lt_min one_pos (div_pos (by linarith) (by positivity))
    nlinarith
  set K := Metric.closedBall c ρ with hK
  have hKc : IsCompact K := isCompact_closedBall c ρ
  have hKΩ : K ⊆ Ω := (Metric.closedBall_subset_ball (by rw [hρ]; linarith)).trans hrΩ
  -- outside `K` the twist is the identity
  have hout : ∀ t x, x ∉ K → twist o l b c t x - x = 0 := by
    intro t x hx
    have h1 : ρ ^ 2 ≤ (x - c) ⬝ᵥ (x - c) := by
      by_contra hcon
      push Not at hcon
      refine hx ?_
      rw [hK, mem_closedBall_iff_norm]
      refine (pi_norm_le_iff_of_nonneg hρ0.le).2 fun i => ?_
      have h2 : (x - c) i * (x - c) i ≤ (x - c) ⬝ᵥ (x - c) :=
        single_le_sum (f := fun i => (x - c) i * (x - c) i) (fun _ _ => mul_self_nonneg _) (mem_univ i)
      rw [Real.norm_eq_abs]
      exact abs_le_of_sq_le_sq (by nlinarith) hρ0.le
    have h2 : b ((x - c) ⬝ᵥ (x - c)) = 0 := b.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero]; exact h1.trans (le_abs_self _))
    unfold twist; rw [h2]; simp
  have hcomp : ∀ t, HasCompactSupport fun x => twist o l b c t x - x := fun t =>
    HasCompactSupport.intro hKc (hout t)
  have hsupp : ∀ t, tsupport (fun x => twist o l b c t x - x) ⊆ K := fun t =>
    closure_minimal (fun x hx => by by_contra h; exact hx (hout t x h)) Metric.isClosed_closedBall
  -- the gradient is uniformly close to `I` for small `t`
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ K, frobSq (twistGrad o l b c t x - 1) < ε ^ 2 := by
    refine hKc.eventually_forall_of_forall_eventually fun x _ => ?_
    have h1 : Continuous fun z : ℝ × Sp n => frobSq (twistGrad o l b c z.1 z.2 - 1) :=
      continuous_frobSq.comp ((twistGrad_continuous hb c).sub continuous_const)
    have h2 := h1.tendsto (0, x)
    simp only [twistGrad_zero, sub_self] at h2
    have h3 : frobSq (0 : Mat n) = 0 := by simp [frobSq]
    rw [h3] at h2
    exact h2.eventually (gt_mem_nhds (by positivity))
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hsmall
  set t := min (δ / 2) 1 with ht
  have ht0 : 0 < t := lt_min (by positivity) one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have htδ : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set u := twist o l b c t with hu
  have su : ContDiff ℝ (⊤ : ℕ∞) u := twist_contDiff hb c t
  have su1 : ContDiff ℝ 1 u := su.of_le (by exact_mod_cast le_top)
  have gu : ∀ x, grad u x = twistGrad o l b c t x := twist_grad hol hb c t
  have du : ∀ x, (grad u x).det = 1 := fun x => by rw [gu, twistGrad_det hol]
  obtain ⟨v, sv, l1, l2⟩ := diffeo su (hcomp t) fun x => by rw [du]; norm_num
  have hF : Fixed Ω u := ⟨su1, hcomp t, (hsupp t).trans hKΩ⟩
  refine ⟨u, v, su, sv, l1, l2, hF.compact, hF.inside, du, ?_⟩
  have hdist : ∀ x, distSq (grad u x) ≤ ε ^ 2 := by
    intro x
    by_cases hx : x ∈ K
    · rw [gu]; exact (distSq_le _).trans (hδs htδ x hx).le
    · rw [grad_out su1 fun h => hx (hsupp t h), distSq_one]; positivity
  have hpt : ∀ x, (2 - C * ε) * distSq (grad u x) ≤ frobSq (grad u x - 1) + 2 * (grad u x - 1).trace := by
    intro x
    obtain ⟨v, _, h1, h2, h3⟩ := exact_stretches (grad u x) (by rw [du]; norm_num)
    have h4 := hC v ε (by rw [← h2, du]) hε.le hε1 (by rw [← h3]; exact hdist x)
    rw [frobSq_sub_one, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, h3, h1]
    linarith
  -- `u` is not the identity
  have hpos : 0 < ∫ x in Ω, frobSq (grad u x - 1) := by
    refine lt_of_le_of_ne (integral_nonneg fun x => frobSq_nonneg _) fun h0 => ?_
    rw [hF.int_frob] at h0
    have h1 := (integral_eq_zero_iff_of_nonneg (fun x => frobSq_nonneg _) (integrable_frob su1 hF.compact)).1 h0.symm
    have h2 := hF.eq_id (by omega) (h1.mono fun x hx => frobSq_eq_zero hx) (c + Pi.single o (ρ / 2))
    have h3 := congrFun h2 l
    have h4 : (Pi.single o (ρ / 2) : Sp n) ⬝ᵥ Pi.single o (ρ / 2) = (ρ / 2) ^ 2 := by simp; ring
    have h5 : b ((ρ / 2) ^ 2) = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      show (ρ / 2) ^ 2 ≤ ρ ^ 2 / 2
      nlinarith [pow_pos hρ0 2])
    have h6 : Real.sin t * (ρ / 2) = 0 := by
      simpa [hu, twist, add_sub_cancel_left, h4, h5, Pm, Jm, Matrix.add_mulVec, Matrix.sub_mulVec,
        Matrix.single_mulVec, hol, hol.symm] using h3
    have h7 := Real.sin_pos_of_pos_of_le_one ht0 ht1
    have : 0 < Real.sin t * (ρ / 2) := by positivity
    linarith
  have hdpos := denominator_pos hn su1 hF.compact hF.inside hpos
  have a := hF.admissible
  have h8 : (2 - C * ε) * ∫ x, distSq (grad u x) ≤ ∫ x, frobSq (grad u x - 1) := by
    have h9 := integral_mono ((integrable_dist su1 hF.compact).const_mul (2 - C * ε)) (a.sq.add (a.tr.const_mul 2)) hpt
    have e2 := integral_add a.sq (a.tr.const_mul 2)
    simp only [Pi.add_apply] at h9
    rw [e2, integral_const_mul, integral_const_mul, a.tr0] at h9
    linarith
  have h10 : ∫ x in Ω, distSq (grad u x) = ∫ x, distSq (grad u x) := by
    rw [hF.int_dist]; simp only [add_sub_cancel]
  rw [h10] at hdpos ⊢
  rw [hF.int_frob]
  exact (mul_lt_mul_of_pos_right hεC hdpos).trans_le h8

end Rigidity
