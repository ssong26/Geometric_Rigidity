import Rigidity.Abstract
/-! # The closure `W₀^{1,p}` and passage to the limit in `∫ tr ∇φ = 0`, `∫ (det(1+∇φ) − 1) = 0` -/
open Finset Matrix MeasureTheory Filter Topology
open scoped ENNReal

namespace Rigidity
variable {n : ℕ}

/-- `φ ∈ W₀^{1,p}(Ω; ℝⁿ)` with weak gradient `G`: `φ` is a limit of smooth maps with compact
support in `Ω`, in the sense that `φ_k → φ` and `∇φ_k → G` in `L^p(Ω)`. This is the usual
definition of `W₀^{1,p}(Ω)` as the closure of `C_c^∞(Ω)`. -/
def W0 (p : ℝ≥0∞) (Ω : Set (Sp n)) (φ : Sp n → Sp n) (G : Sp n → Mat n) : Prop :=
  ∃ f : ℕ → Sp n → Sp n,
    (∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k) ∧ HasCompactSupport (f k) ∧ tsupport (f k) ⊆ Ω) ∧
    Tendsto (fun k => eLpNorm (fun x => f k x - φ x) p (volume.restrict Ω)) atTop (𝓝 0) ∧
    ∀ i j, Tendsto (fun k => eLpNorm (fun x => grad (f k) x i j - G x i j) p (volume.restrict Ω)) atTop (𝓝 0)

/-- The same with `C¹` approximations. Used in the proofs, it contains `W0` and the `C¹` maps. -/
def Approx (p : ℝ≥0∞) (Ω : Set (Sp n)) (φ : Sp n → Sp n) (G : Sp n → Mat n) : Prop :=
  ∃ f : ℕ → Sp n → Sp n,
    (∀ k, ContDiff ℝ 1 (f k) ∧ HasCompactSupport (f k) ∧ tsupport (f k) ⊆ Ω) ∧
    Tendsto (fun k => eLpNorm (fun x => f k x - φ x) p (volume.restrict Ω)) atTop (𝓝 0) ∧
    ∀ i j, Tendsto (fun k => eLpNorm (fun x => grad (f k) x i j - G x i j) p (volume.restrict Ω)) atTop (𝓝 0)

theorem W0.approx {p : ℝ≥0∞} {Ω : Set (Sp n)} {φ : Sp n → Sp n} {G : Sp n → Mat n} (h : W0 p Ω φ G) :
    Approx p Ω φ G := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨f, fun k => ⟨(h1 k).1.of_le (by exact_mod_cast le_top), (h1 k).2⟩, h2⟩

theorem approx_of_contDiff (p : ℝ≥0∞) {Ω : Set (Sp n)} {φ : Sp n → Sp n} (h1 : ContDiff ℝ 1 φ)
    (h2 : HasCompactSupport φ) (h3 : tsupport φ ⊆ Ω) : Approx p Ω φ (grad φ) :=
  ⟨fun _ => φ, fun _ => ⟨h1, h2, h3⟩, by simp, fun i j => by simp⟩

/-! ### Products of `m ≤ n` functions converging in `L^n` -/

theorem holder_step (_hn : 0 < n) (m : ℕ) :
    ENNReal.HolderTriple (n : ℝ≥0∞) ((m : ℝ≥0∞) / n)⁻¹ (((m + 1 : ℕ) : ℝ≥0∞) / n)⁻¹ := by
  constructor
  rw [inv_inv, inv_inv, Nat.cast_add, Nat.cast_one, ENNReal.add_div, one_div, add_comm]

theorem one_le_exp (_hn : 0 < n) {m : ℕ} (hm : m ≤ n) : 1 ≤ ((m : ℝ≥0∞) / n)⁻¹ := by
  rw [ENNReal.one_le_inv]
  exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast hm)

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

theorem prod_limit [DecidableEq ι] (hn : 0 < n) {f : ℕ → ι → X → ℝ} {g : ι → X → ℝ}
    (hf : ∀ k i, MemLp (f k i) n μ) (hg : ∀ i, MemLp (g i) n μ)
    (hl : ∀ i, Tendsto (fun k => eLpNorm (f k i - g i) n μ) atTop (𝓝 0)) (s : Finset ι) :
    s.card ≤ n → (∀ k, MemLp (∏ i ∈ s, f k i) ((s.card : ℝ≥0∞) / n)⁻¹ μ) ∧
      MemLp (∏ i ∈ s, g i) ((s.card : ℝ≥0∞) / n)⁻¹ μ ∧
      Tendsto (fun k => eLpNorm (∏ i ∈ s, f k i - ∏ i ∈ s, g i) ((s.card : ℝ≥0∞) / n)⁻¹ μ) atTop (𝓝 0) := by
  induction s using Finset.induction_on with
  | empty =>
    intro _
    have h1 : MemLp (1 : X → ℝ) ∞ μ := memLp_top_const 1
    simp [h1]
  | insert a s ha ih =>
    intro hc
    rw [card_insert_of_notMem ha] at hc ⊢
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    have := holder_step hn s.card
    simp only [prod_insert ha]
    refine ⟨fun k => (hf k a).mul (i1 k), (hg a).mul i2, ?_⟩
    set P := ∏ i ∈ s, g i
    have hG := (hg a).eLpNorm_lt_top.ne
    have hP := i2.eLpNorm_lt_top.ne
    have hn1 : (1 : ℝ≥0∞) ≤ n := by exact_mod_cast hn
    have lim : Tendsto (fun k => (eLpNorm (f k a - g a) n μ + eLpNorm (g a) n μ) *
        eLpNorm (∏ i ∈ s, f k i - P) ((s.card : ℝ≥0∞) / n)⁻¹ μ +
        eLpNorm (f k a - g a) n μ * eLpNorm P ((s.card : ℝ≥0∞) / n)⁻¹ μ) atTop (𝓝 0) := by
      have l1 := ENNReal.Tendsto.mul ((hl a).add (tendsto_const_nhds (x := eLpNorm (g a) n μ)))
        (Or.inr ENNReal.zero_ne_top) i3 (Or.inr (by simpa using hG))
      have l2 := ENNReal.Tendsto.mul (hl a) (Or.inr hP) (tendsto_const_nhds (x := eLpNorm P ((s.card : ℝ≥0∞) / n)⁻¹ μ))
        (Or.inr ENNReal.zero_ne_top)
      simpa using l1.add l2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => zero_le) fun k => ?_
    have e : f k a * ∏ i ∈ s, f k i - g a * P = f k a * (∏ i ∈ s, f k i - P) + (f k a - g a) * P := by ring
    have hd := (hf k a).sub (hg a)
    have hdP := (i1 k).sub i2
    calc eLpNorm (f k a * ∏ i ∈ s, f k i - g a * P) (((s.card + 1 : ℕ) : ℝ≥0∞) / n)⁻¹ μ
        ≤ eLpNorm (f k a * (∏ i ∈ s, f k i - P)) (((s.card + 1 : ℕ) : ℝ≥0∞) / n)⁻¹ μ
          + eLpNorm ((f k a - g a) * P) (((s.card + 1 : ℕ) : ℝ≥0∞) / n)⁻¹ μ := by
          rw [e]
          exact eLpNorm_add_le (one_le_exp hn hc)
      _ ≤ eLpNorm (f k a) n μ * eLpNorm (∏ i ∈ s, f k i - P) ((s.card : ℝ≥0∞) / n)⁻¹ μ
          + eLpNorm (f k a - g a) n μ * eLpNorm P ((s.card : ℝ≥0∞) / n)⁻¹ μ :=
          add_le_add (eLpNorm_smul_le_mul_eLpNorm (hf k a).aestronglyMeasurable hdP.aestronglyMeasurable) (eLpNorm_smul_le_mul_eLpNorm hd.aestronglyMeasurable i2.aestronglyMeasurable)
      _ ≤ _ := by
          gcongr
          calc eLpNorm (f k a) n μ = eLpNorm ((f k a - g a) + g a) n μ := by rw [sub_add_cancel]
            _ ≤ _ := eLpNorm_add_le hn1

/-- `A ↦ ∫ det A` is continuous for convergence of the entries in `L^n`. -/
theorem det_limit (hn : 0 < n) {A : ℕ → X → Mat n} {B : X → Mat n}
    (hA : ∀ k i j, MemLp (fun x => A k x i j) n μ) (hB : ∀ i j, MemLp (fun x => B x i j) n μ)
    (hl : ∀ i j, Tendsto (fun k => eLpNorm (fun x => A k x i j - B x i j) n μ) atTop (𝓝 0)) :
    Integrable (fun x => (B x).det) μ ∧
      Tendsto (fun k => ∫ x, (A k x).det ∂μ) atTop (𝓝 (∫ x, (B x).det ∂μ)) := by
  have hexp : (((univ : Finset (Fin n)).card : ℝ≥0∞) / n)⁻¹ = 1 := by
    rw [card_univ, Fintype.card_fin, ENNReal.div_self (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n), inv_one]
  have key : ∀ σ : Equiv.Perm (Fin n), (∀ k, Integrable (fun x => ∏ i, A k x (σ i) i) μ) ∧
      Integrable (fun x => ∏ i, B x (σ i) i) μ ∧
      Tendsto (fun k => ∫ x, ∏ i, A k x (σ i) i ∂μ) atTop (𝓝 (∫ x, ∏ i, B x (σ i) i ∂μ)) := by
    intro σ
    obtain ⟨h1, h2, h3⟩ := prod_limit hn (f := fun k i x => A k x (σ i) i) (g := fun i x => B x (σ i) i)
      (fun k i => hA k _ _) (fun i => hB _ _) (fun i => hl _ _) univ (by simp)
    rw [hexp] at h2 h3
    simp only [hexp] at h1
    have e1 : ∀ k, (∏ i, fun x => A k x (σ i) i) = fun x => ∏ i, A k x (σ i) i := fun k => by
      funext x; simp
    have e2 : (∏ i, fun x => B x (σ i) i) = fun x => ∏ i, B x (σ i) i := by funext x; simp
    simp only [e1, e2] at h1 h2 h3
    have j1 : ∀ k, Integrable (fun x => ∏ i, A k x (σ i) i) μ := fun k => memLp_one_iff_integrable.1 (h1 k)
    have j2 := memLp_one_iff_integrable.1 h2
    exact ⟨j1, j2, tendsto_integral_of_L1' _ (Eventually.of_forall j1) h3⟩
  have e : ∀ M : Mat n, M.det = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i := fun M =>
    Matrix.det_apply' M
  simp only [e]
  refine ⟨integrable_finsetSum _ fun σ _ => (key σ).2.1.const_mul _, ?_⟩
  rw [integral_finsetSum _ fun σ _ => (key σ).2.1.const_mul _]
  have : ∀ k, ∫ x, ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A k x (σ i) i ∂μ
      = ∑ σ : Equiv.Perm (Fin n), ∫ x, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A k x (σ i) i ∂μ := fun k =>
    integral_finsetSum _ fun σ _ => ((key σ).1 k).const_mul _
  simp only [this, integral_const_mul]
  exact tendsto_finsetSum _ fun σ _ => (key σ).2.2.const_mul _

end Rigidity
