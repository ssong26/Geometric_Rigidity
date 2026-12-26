import Rigidity.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

open scoped Matrix BigOperators Topology ContDiff Convolution Pointwise
open MeasureTheory Filter

namespace Rigidity

/-! ### Partial derivatives and Jacobian helpers -/

/-- The `j`-th partial derivative of a scalar function on `Fin n → ℝ`. -/
noncomputable def pderiv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (j : Fin n) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single j 1)

lemma jac_apply {n : ℕ} {u : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hu : DifferentiableAt ℝ u x) (i j : Fin n) :
    jac u x i j = pderiv (fun y => u y i) j x := by
  unfold jac pderiv
  rw [LinearMap.toMatrix'_apply]
  change (fderiv ℝ u x (Pi.single j 1)) i = fderiv ℝ (fun y => u y i) x (Pi.single j 1)
  have hproj : HasFDerivAt (fun v : Fin n → ℝ => v i) (ContinuousLinearMap.proj i) (u x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
  have hcomp : HasFDerivAt (fun y => u y i) ((ContinuousLinearMap.proj i).comp (fderiv ℝ u x)) x :=
    hproj.comp x hu.hasFDerivAt
  rw [hcomp.fderiv]
  rfl

lemma jac_id {n : ℕ} (x : Fin n → ℝ) : jac (fun y : Fin n → ℝ => y) x = 1 := by
  unfold jac
  rw [fderiv_fun_id]
  ext i j
  rw [LinearMap.toMatrix'_apply]
  simp [Pi.single_apply, Matrix.one_apply]

lemma jac_add {n : ℕ} {u v : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    jac (fun y => u y + v y) x = jac u x + jac v x := by
  unfold jac
  have h : fderiv ℝ (fun y => u y + v y) x = fderiv ℝ u x + fderiv ℝ v x :=
    fderiv_add hu hv
  rw [h]
  ext i j
  simp [LinearMap.toMatrix'_apply]

lemma jac_sub {n : ℕ} {u v : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    jac (fun y => u y - v y) x = jac u x - jac v x := by
  unfold jac
  have h : fderiv ℝ (fun y => u y - v y) x = fderiv ℝ u x - fderiv ℝ v x :=
    fderiv_sub hu hv
  rw [h]
  ext i j
  simp [LinearMap.toMatrix'_apply]

lemma jac_eq_one_of_notMem_tsupport {n : ℕ} {u : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∉ tsupport (fun y => u y - y)) :
    jac u x = 1 := by
  have hev : u =ᶠ[𝓝 x] (fun y => y) := by
    have hopen : IsOpen (tsupport (fun y => u y - y))ᶜ := isClosed_tsupport _ |>.isOpen_compl
    filter_upwards [hopen.mem_nhds hx] with y hy
    have h0 : u y - y = 0 := image_eq_zero_of_notMem_tsupport (f := fun z => u z - z) hy
    exact sub_eq_zero.mp h0
  unfold jac
  rw [hev.fderiv_eq, fderiv_fun_id]
  ext i j
  simp [LinearMap.toMatrix'_apply, Pi.single_apply, Matrix.one_apply]

lemma continuous_jac {n : ℕ} {u : (Fin n → ℝ) → (Fin n → ℝ)} (hu : ContDiff ℝ 1 u) :
    Continuous (jac u) := by
  refine continuous_matrix fun i j => ?_
  have hcont : Continuous (fun x => fderiv ℝ u x (Pi.single j 1)) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact (continuous_apply i).comp hcont

lemma continuous_pderiv {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin n) :
    Continuous (pderiv f j) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma hasCompactSupport_pderiv {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hsupp : HasCompactSupport f) (j : Fin n) :
    HasCompactSupport (pderiv f j) := by
  have h1 : HasCompactSupport (fderiv ℝ f) := hsupp.fderiv ℝ
  exact h1.comp_left (g := fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single j 1)) rfl

/-! ### 1D Fundamental Theorem of Calculus along a coordinate -/

private lemma integrable_finset_sum_aux {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → (Fin n → ℝ) → ℝ) (hg : ∀ i ∈ s, Integrable (g i)) :
    Integrable (fun x => ∑ i ∈ s, g i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero (Fin n → ℝ) ℝ volume
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → (Fin n → ℝ) → ℝ) (hg : ∀ i ∈ s, Integrable (g i)) :
    ∫ x, ∑ i ∈ s, g i x = ∑ i ∈ s, ∫ x, g i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s g fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

private lemma insertNth_eq_add_smul {m : ℕ} (j : Fin (m + 1)) (t : ℝ) (y : Fin m → ℝ) :
    j.insertNth (α := fun _ => ℝ) t y = j.insertNth (α := fun _ => ℝ) 0 y + t • Pi.single j 1 := by
  ext k
  by_cases hk : k = j
  · subst hk
    simp [Fin.insertNth_apply_same, Pi.single_eq_same]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
    simp [Fin.insertNth_apply_succAbove, Pi.single_eq_of_ne (Fin.succAbove_ne j i)]

private lemma hasDerivAt_comp_insertNth {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ}
    (j : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ)
    (hf : DifferentiableAt ℝ f (j.insertNth (α := fun _ => ℝ) t y)) :
    HasDerivAt (fun s => f (j.insertNth (α := fun _ => ℝ) s y))
      (pderiv f j (j.insertNth (α := fun _ => ℝ) t y)) t := by
  have hline : HasDerivAt (fun s : ℝ => j.insertNth (α := fun _ => ℝ) s y) (Pi.single j 1) t := by
    have hfun : (fun s : ℝ => j.insertNth (α := fun _ => ℝ) s y) =
        fun s => j.insertNth (α := fun _ => ℝ) 0 y + s • Pi.single j 1 :=
      funext fun s => insertNth_eq_add_smul j s y
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ => j.insertNth (α := fun _ => ℝ) 0 y + s • (Pi.single j 1 : Fin (m + 1) → ℝ))
        (0 + (1 : ℝ) • (Pi.single j (1 : ℝ) : Fin (m + 1) → ℝ)) t :=
      (hasDerivAt_const t (j.insertNth (α := fun _ => ℝ) 0 y)).fun_add
        ((hasDerivAt_id' t).smul_const (Pi.single j (1 : ℝ) : Fin (m + 1) → ℝ))
    rwa [zero_add, one_smul] at h1
  exact hf.hasFDerivAt.comp_hasDerivAt t hline

/-- The integral of any partial derivative of a `C¹` compactly supported function is zero. -/
theorem integral_pderiv_eq_zero {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (j : Fin n) :
    ∫ x, pderiv f j x = 0 := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    have hcont : Continuous (pderiv f j) := continuous_pderiv hf j
    have hint : Integrable (pderiv f j) := hcont.integrable_of_hasCompactSupport (hasCompactSupport_pderiv hsupp j)
    -- Rewrite integral via MeasurableEquiv.piFinSuccAbove
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
    have hmp_symm : MeasurePreserving e.symm (volume.prod volume) volume := hmp.symm
    have hcomp_eq : ∫ x, pderiv f j x = ∫ p : ℝ × (Fin m → ℝ), pderiv f j (e.symm p) :=
      (hmp_symm.integral_comp' (g := pderiv f j)).symm
    rw [hcomp_eq]
    have hint_prod : Integrable (fun p : ℝ × (Fin m → ℝ) => pderiv f j (e.symm p)) (volume.prod volume) :=
      (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
    change ∫ p : ℝ × (Fin m → ℝ), pderiv f j (e.symm p) ∂(volume.prod volume) = 0
    rw [integral_prod_symm _ hint_prod]
    -- Find R > 0 such that tsupport f ⊆ closedBall 0 R
    obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : Fin (m + 1) → ℝ)
    set R' : ℝ := max R 0 + 1
    have hR'_pos : 0 < R' := by positivity
    have hR_le : R < R' := by dsimp [R']; linarith [le_max_left R 0]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    have hzero_out : ∀ t : ℝ, R' ≤ |t| → f (j.insertNth (α := fun _ => ℝ) t y) = 0 := by
      intro t ht
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hball := hR hmem
      rw [mem_closedBall_zero_iff] at hball
      have hcoord : |t| ≤ ‖j.insertNth (α := fun _ => ℝ) t y‖ := by
        simpa [Fin.insertNth_apply_same, Real.norm_eq_abs] using
          norm_le_pi_norm (j.insertNth (α := fun _ => ℝ) t y) j
      linarith
    have hpzero_out : ∀ t : ℝ, R' < |t| → pderiv f j (j.insertNth (α := fun _ => ℝ) t y) = 0 := by
      intro t ht
      have hopen : IsOpen { s : ℝ | R' < |s| } := isOpen_lt continuous_const continuous_abs
      have hev : (fun s => f (j.insertNth (α := fun _ => ℝ) s y)) =ᶠ[𝓝 t] 0 := by
        filter_upwards [hopen.mem_nhds ht] with s hs
        exact hzero_out s (le_of_lt hs)
      have hderiv := hasDerivAt_comp_insertNth j y t ((hf.differentiable one_ne_zero) _)
      have hderiv0 : HasDerivAt (fun s => f (j.insertNth (α := fun _ => ℝ) s y)) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      exact hderiv.unique hderiv0
    have he_symm : ∀ t : ℝ, e.symm (t, y) = j.insertNth (α := fun _ => ℝ) t y := fun _ => rfl
    simp_rw [he_symm]
    have hcont_line : Continuous (fun s : ℝ => j.insertNth (α := fun _ => ℝ) s y) := by
      have hfun : (fun s : ℝ => j.insertNth (α := fun _ => ℝ) s y) =
          fun s => j.insertNth (α := fun _ => ℝ) 0 y + s • Pi.single j 1 :=
        funext fun s => insertNth_eq_add_smul j s y
      rw [hfun]; fun_prop
    have hcont_t : Continuous (fun s => pderiv f j (j.insertNth (α := fun _ => ℝ) s y)) :=
      hcont.comp hcont_line
    have hset_eq : ∫ t : ℝ, pderiv f j (j.insertNth (α := fun _ => ℝ) t y) =
        ∫ t in Set.Ioc (-R') R', pderiv f j (j.insertNth (α := fun _ => ℝ) t y) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with hle | hgt
      · by_cases hlt : t < -R'
        · exact hpzero_out t (by rw [abs_of_neg (by linarith)]; linarith)
        · have heq : t = -R' := le_antisymm hle (not_lt.mp hlt)
          subst heq
          have hlim : Tendsto (fun s : ℝ => pderiv f j (j.insertNth (α := fun _ => ℝ) s y))
              (𝓝[<] (-R')) (𝓝 (pderiv f j (j.insertNth (α := fun _ => ℝ) (-R') y))) :=
            hcont_t.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have h0 : Tendsto (fun s : ℝ => pderiv f j (j.insertNth (α := fun _ => ℝ) s y))
              (𝓝[<] (-R')) (𝓝 0) :=
            tendsto_const_nhds.congr' (by
              filter_upwards [self_mem_nhdsWithin] with s hs
              exact (hpzero_out s (by rw [abs_of_neg (by linarith [Set.mem_Iio.mp hs])]; linarith [Set.mem_Iio.mp hs])).symm)
          exact tendsto_nhds_unique hlim h0
      · exact hpzero_out t (by rw [abs_of_pos (by linarith)]; linarith)
    rw [hset_eq, ← intervalIntegral.integral_of_le (by linarith : -R' ≤ R')]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := -R') (b := R')
      (f := fun s => f (j.insertNth (α := fun _ => ℝ) s y))
      (f' := fun s => pderiv f j (j.insertNth (α := fun _ => ℝ) s y))
      (fun t _ => hasDerivAt_comp_insertNth j y t ((hf.differentiable one_ne_zero) _))
      (hcont_t.intervalIntegrable (-R') R')
    rw [hftc, hzero_out R' (by rw [abs_of_pos hR'_pos]),
        hzero_out (-R') (by rw [abs_neg, abs_of_pos hR'_pos]), sub_self]
    rfl

/-- The integral of `tr(∇φ)` vanishes for `φ ∈ C¹_c(ℝ^n; ℝ^n)`. -/
theorem integral_trace_jac_eq_zero {n : ℕ} {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    ∫ x, (jac φ x).trace = 0 := by
  have htr : ∀ x, (jac φ x).trace = ∑ i : Fin n, pderiv (fun y => φ y i) i x := by
    intro x
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ => jac_apply ((hφ.differentiable one_ne_zero) x) i i
  simp_rw [htr]
  rw [integral_finset_sum_aux]
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hi_diff : ContDiff ℝ 1 (fun y => φ y i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.comp hφ
    have hi_supp : HasCompactSupport (fun y => φ y i) :=
      hsupp.comp_left (g := fun v : Fin n → ℝ => v i) rfl
    exact integral_pderiv_eq_zero hi_diff hi_supp i
  · intro i _
    have hi_diff : ContDiff ℝ 1 (fun y => φ y i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.comp hφ
    have hi_supp : HasCompactSupport (fun y => φ y i) :=
      hsupp.comp_left (g := fun v : Fin n → ℝ => v i) rfl
    exact (continuous_pderiv hi_diff i).integrable_of_hasCompactSupport
      (hasCompactSupport_pderiv hi_supp i)

/-! ### Symmetry of second partial derivatives and Piola identity for `C²` maps -/

private lemma contDiff_pderiv {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (j : Fin n) :
    ContDiff ℝ 1 (pderiv f j) := by
  unfold pderiv
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact h1.clm_apply contDiff_const

private lemma pderiv_comm {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (j k : Fin n) (x : Fin n → ℝ) :
    pderiv (pderiv f k) j x = pderiv (pderiv f j) k x := by
  have hsymm := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have heq : ∀ l : Fin n, fderiv ℝ (pderiv f l) x (Pi.single j 1) =
      fderiv ℝ (fderiv ℝ f) x (Pi.single j 1) (Pi.single l 1) := by
    intro l
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
      ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero) x
    have hclm : HasFDerivAt (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single l 1))
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1)) (fderiv ℝ f x) :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1)).hasFDerivAt
    have hcomp : HasFDerivAt (fun y => (fderiv ℝ f y) (Pi.single l 1))
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      hclm.comp x hdiff.hasFDerivAt
    change fderiv ℝ (fun y => (fderiv ℝ f y) (Pi.single l 1)) x (Pi.single j 1) = _
    rw [hcomp.fderiv]
    rfl
  unfold pderiv
  have h1 : fderiv ℝ (pderiv f k) x (Pi.single j 1) =
      fderiv ℝ (fderiv ℝ f) x (Pi.single j 1) (Pi.single k 1) := heq k
  have h2 : fderiv ℝ (pderiv f j) x (Pi.single k 1) =
      fderiv ℝ (fderiv ℝ f) x (Pi.single k 1) (Pi.single j 1) := by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
      ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero) x
    have hclm : HasFDerivAt (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single j 1))
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) (fderiv ℝ f x) :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt
    have hcomp : HasFDerivAt (fun y => (fderiv ℝ f y) (Pi.single j 1))
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      hclm.comp x hdiff.hasFDerivAt
    change fderiv ℝ (fun y => (fderiv ℝ f y) (Pi.single j 1)) x (Pi.single k 1) = _
    rw [hcomp.fderiv]
    rfl
  change fderiv ℝ (pderiv f k) x (Pi.single j 1) = fderiv ℝ (pderiv f j) x (Pi.single k 1)
  rw [h1, h2]
  exact hsymm.eq (Pi.single j 1) (Pi.single k 1)

private lemma contDiff_finset_prod_aux {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → (Fin n → ℝ) → ℝ) (hg : ∀ i ∈ s, ContDiff ℝ 1 (g i)) :
    ContDiff ℝ 1 (fun y => ∏ i ∈ s, g i y) := by
  induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | @insert a s ha ih =>
    have hmul : (fun y => ∏ i ∈ insert a s, g i y) = fun y => g a y * ∏ i ∈ s, g i y := by
      ext y; rw [Finset.prod_insert ha]
    rw [hmul]
    exact (hg a (Finset.mem_insert_self a s)).mul (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_finset_prod_aux {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) x) :
    DifferentiableAt ℝ (fun y => ∏ i ∈ s, g i y) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hmul : (fun y => ∏ i ∈ insert a s, g i y) = fun y => g a y * ∏ i ∈ s, g i y := by
      ext y; rw [Finset.prod_insert ha]
    rw [hmul]
    exact (hg a (Finset.mem_insert_self a s)).mul (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma pderiv_prod {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → (Fin n → ℝ) → ℝ) (j : Fin n) (x : Fin n → ℝ)
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) x) :
    pderiv (fun y => ∏ i ∈ s, g i y) j x =
      ∑ i ∈ s, (pderiv (g i) j x * ∏ k ∈ s.erase i, g k x) := by
  induction s using Finset.induction_on with
  | empty => simp [pderiv]
  | @insert a s ha ih =>
    have hga : DifferentiableAt ℝ (g a) x := hg a (Finset.mem_insert_self a s)
    have hgs : DifferentiableAt ℝ (fun y => ∏ i ∈ s, g i y) x :=
      differentiableAt_finset_prod_aux s g x fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hmul : (fun y => ∏ i ∈ insert a s, g i y) = fun y => g a y * ∏ i ∈ s, g i y := by
      ext y; rw [Finset.prod_insert ha]
    rw [hmul]
    have hfderiv : fderiv ℝ (fun y => g a y * ∏ i ∈ s, g i y) x =
        g a x • fderiv ℝ (fun y => ∏ i ∈ s, g i y) x +
        (∏ i ∈ s, g i x) • fderiv ℝ (g a) x :=
      fderiv_mul hga hgs
    unfold pderiv at *
    rw [hfderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]
    rw [Finset.erase_insert ha, Finset.mul_sum]
    have hrest :
        ∑ i ∈ s, g a x * (fderiv ℝ (g i) x (Pi.single j 1) * ∏ k ∈ s.erase i, g k x) =
        ∑ i ∈ s, fderiv ℝ (g i) x (Pi.single j 1) * ∏ k ∈ (insert a s).erase i, g k x := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
      ring
    rw [hrest]
    ring

/-- For a `C²` map `u : ℝ^n → ℝ^n` (`n ≥ 1`) with `u - id` compactly supported,
`∫ (det(∇u) - 1) = 0`. -/
theorem integral_det_jac_sub_one_eq_zero_of_contDiff2 {n : ℕ} (hn : 1 ≤ n)
    {u : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ContDiff ℝ 2 u)
    (hsupp : HasCompactSupport (fun x => u x - x)) :
    ∫ x, ((jac u x).det - 1) = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  -- Define vector field W j x for j : Fin n:
  -- W j x = ∑_{σ : σ i₀ = j} sign(σ) * u(x)_{i₀} * ∏_{i ≠ i₀} ∂_{σ i} u_i(x)
  --         - (if j = i₀ then x i₀ else 0)
  let W : Fin n → (Fin n → ℝ) → ℝ := fun j x =>
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i₀ = j),
      (Equiv.Perm.sign σ : ℝ) * u x i₀ *
        ∏ i ∈ Finset.univ.erase i₀, pderiv (fun y => u y i) (σ i) x) -
    (if j = i₀ then x i₀ else 0)
  have hu_coord : ∀ i : Fin n, ContDiff ℝ 2 (fun y => u y i) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.comp hu
  have hW_diff : ∀ j : Fin n, ContDiff ℝ 1 (W j) := by
    intro j
    apply ContDiff.sub
    · apply ContDiff.sum
      intro σ _
      apply ContDiff.mul
      · exact contDiff_const.mul ((hu_coord i₀).of_le (by norm_num))
      · exact contDiff_finset_prod_aux (Finset.univ.erase i₀)
          (fun i y => pderiv (fun z => u z i) (σ i) y) fun i _ => contDiff_pderiv (hu_coord i) (σ i)
    · by_cases hj : j = i₀
      · simp [hj]; exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₀).contDiff
      · simp [hj]; exact contDiff_const
  have hW_supp : ∀ j : Fin n, HasCompactSupport (W j) := by
    intro j
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact ?_
    intro x hx
    by_contra hx_not
    have hux : u x = x := sub_eq_zero.mp (image_eq_zero_of_notMem_tsupport (f := fun y => u y - y) hx_not)
    have hjac : jac u x = 1 := jac_eq_one_of_notMem_tsupport hx_not
    have hp : ∀ i k : Fin n, pderiv (fun y => u y i) k x = if i = k then 1 else 0 := by
      intro i k
      rw [← jac_apply ((hu.differentiable (by norm_num)) x) i k, hjac, Matrix.one_apply]
    -- Show W j x = 0
    apply hx
    dsimp only [W]
    have hterm : ∀ σ : Equiv.Perm (Fin n), σ i₀ = j →
        (Equiv.Perm.sign σ : ℝ) * u x i₀ *
          (∏ i ∈ Finset.univ.erase i₀, pderiv (fun y => u y i) (σ i) x) =
        if σ = 1 then x i₀ else 0 := by
      intro σ hσj
      by_cases h1 : σ = 1
      · subst h1
        simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, hux, ↓reduceIte]
        have hprod1 : ∏ i ∈ Finset.univ.erase i₀, pderiv (fun y => u y i) ((1 : Equiv.Perm (Fin n)) i) x = 1 :=
          Finset.prod_eq_one fun i _ => by simp [hp i i]
        rw [hprod1, mul_one]
      · simp only [h1, ↓reduceIte]
        -- Since σ ≠ 1, there is some i ≠ i₀ with σ i ≠ i (if all i ≠ i₀ had σ i = i then σ i₀ = i₀ too!)
        have hex : ∃ i ∈ Finset.univ.erase i₀, σ i ≠ i := by
          by_contra hall
          push Not at hall
          apply h1
          refine Equiv.ext fun k => ?_
          by_cases hk : k = i₀
          · subst hk
            by_contra hne
            have hne' : σ i₀ ≠ i₀ := hne
            have hmem : σ i₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne', Finset.mem_univ _⟩
            have := hall (σ i₀) hmem
            exact hne' (σ.injective this)
          · exact hall k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
        obtain ⟨i, hi, hne⟩ := hex
        have hprod0 : ∏ k ∈ Finset.univ.erase i₀, pderiv (fun y => u y k) (σ k) x = 0 :=
          Finset.prod_eq_zero hi (by rw [hp i (σ i)]; simp [hne.symm])
        rw [hprod0, mul_zero]
    rw [Finset.sum_congr rfl fun σ hσ => hterm σ (Finset.mem_filter.mp hσ).2]
    rw [Finset.sum_ite_eq']
    by_cases hj : j = i₀
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  -- Pointwise divergence identity: ∑ j, pderiv (W j) j x = (jac u x).det - 1
  have hdiv : ∀ x, (jac u x).det - 1 = ∑ j : Fin n, pderiv (W j) j x := by
    intro x
    -- First compute pderiv of each W j at x
    have hp_const_part : ∑ j : Fin n, pderiv (fun y => if j = i₀ then y i₀ else 0) j x = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp only [↓reduceIte]
        have h := jac_apply (u := fun y => y) (differentiableAt_id (x := x)) i₀ i₀
        rw [jac_id, Matrix.one_apply_eq] at h
        exact h.symm
      · intro j _ hj
        simp [hj, pderiv]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hp_W : ∀ j : Fin n, pderiv (W j) j x =
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i₀ = j),
          (Equiv.Perm.sign σ : ℝ) * pderiv (fun y => u y i₀) j x *
            ∏ i ∈ Finset.univ.erase i₀, pderiv (fun y => u y i) (σ i) x) +
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i₀ = j),
          (Equiv.Perm.sign σ : ℝ) * u x i₀ *
            ∑ k ∈ Finset.univ.erase i₀,
              (pderiv (pderiv (fun y => u y k) (σ k)) j x *
                ∏ i ∈ (Finset.univ.erase i₀).erase k, pderiv (fun y => u y i) (σ i) x)) -
        pderiv (fun y => if j = i₀ then y i₀ else 0) j x := by
      intro j
      have hdiff1 : DifferentiableAt ℝ (fun y =>
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i₀ = j),
            (Equiv.Perm.sign σ : ℝ) * u y i₀ *
              ∏ i ∈ Finset.univ.erase i₀, pderiv (fun z => u z i) (σ i) y) x := by
        apply DifferentiableAt.fun_sum
        intro σ _
        apply DifferentiableAt.mul
        · exact (differentiableAt_const _).mul (((hu_coord i₀).differentiable (by norm_num)) x)
        · exact differentiableAt_finset_prod_aux (Finset.univ.erase i₀)
            (fun i z => pderiv (fun w => u w i) (σ i) z) x fun i _ =>
              ((contDiff_pderiv (hu_coord i) (σ i)).differentiable one_ne_zero) x
      have hdiff2 : DifferentiableAt ℝ (fun y : Fin n → ℝ => if j = i₀ then y i₀ else 0) x := by
        by_cases hj : j = i₀
        · simp [hj]; exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₀).differentiableAt
        · simp [hj]
      dsimp only [W]
      change fderiv ℝ (fun y =>
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i₀ = j),
          (Equiv.Perm.sign σ : ℝ) * u y i₀ *
            ∏ i ∈ Finset.univ.erase i₀, pderiv (fun z => u z i) (σ i) y) -
        (if j = i₀ then y i₀ else 0)) x (Pi.single j 1) = _
      rw [fderiv_fun_sub hdiff1 hdiff2]
      simp only [ContinuousLinearMap.sub_apply]
      congr 1
      rw [fderiv_fun_sum (fun σ _ => by
        apply DifferentiableAt.mul
        · exact (differentiableAt_const _).mul (((hu_coord i₀).differentiable (by norm_num)) x)
        · exact differentiableAt_finset_prod_aux (Finset.univ.erase i₀)
            (fun i z => pderiv (fun w => u w i) (σ i) z) x fun i _ =>
              ((contDiff_pderiv (hu_coord i) (σ i)).differentiable one_ne_zero) x)]
      rw [ContinuousLinearMap.sum_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hda : DifferentiableAt ℝ (fun y => (Equiv.Perm.sign σ : ℝ) * u y i₀) x :=
        (differentiableAt_const _).mul (((hu_coord i₀).differentiable (by norm_num)) x)
      have hdb : DifferentiableAt ℝ (fun y => ∏ i ∈ Finset.univ.erase i₀, pderiv (fun z => u z i) (σ i) y) x :=
        differentiableAt_finset_prod_aux (Finset.univ.erase i₀)
          (fun i y => pderiv (fun z => u z i) (σ i) y) x fun i _ =>
            ((contDiff_pderiv (hu_coord i) (σ i)).differentiable one_ne_zero) x
      rw [fderiv_fun_mul hda hdb]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have hfa : fderiv ℝ (fun y => (Equiv.Perm.sign σ : ℝ) * u y i₀) x (Pi.single j 1) =
          (Equiv.Perm.sign σ : ℝ) * pderiv (fun y => u y i₀) j x := by
        rw [fderiv_const_mul (((hu_coord i₀).differentiable (by norm_num)) x)]
        rfl
      have hfb := pderiv_prod (Finset.univ.erase i₀)
        (fun i y => pderiv (fun z => u z i) (σ i) y) j x
        (fun i _ => ((contDiff_pderiv (hu_coord i) (σ i)).differentiable one_ne_zero) x)
      rw [hfa]
      change _ + _ = _
      rw [show fderiv ℝ (fun y => ∏ i ∈ Finset.univ.erase i₀, pderiv (fun z => u z i) (σ i) y) x (Pi.single j 1) =
        ∑ k ∈ Finset.univ.erase i₀, (pderiv (pderiv (fun z => u z k) (σ k)) j x *
          ∏ i ∈ (Finset.univ.erase i₀).erase k, pderiv (fun z => u z i) (σ i) x) from hfb]
      ring
    -- Sum over j : Fin n
    simp_rw [hp_W]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp_const_part]
    -- Part 1: the first sum equals (jac u x).det
    have hpart1 :
        ∑ j : Fin n, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i₀ = j),
          (Equiv.Perm.sign σ : ℝ) * pderiv (fun y => u y i₀) j x *
            ∏ i ∈ Finset.univ.erase i₀, pderiv (fun y => u y i) (σ i) x =
        (jac u x).det := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      simp only [Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul]
      have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
        (t := (Finset.univ : Finset (Fin n))) (g := fun σ : Equiv.Perm (Fin n) => σ i₀)
        (fun _ _ => Finset.mem_univ _)
        (f := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, jac u x i (σ i))
      rw [← hpart]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ hσ => ?_
      have hσj : σ i₀ = j := (Finset.mem_filter.mp hσ).2
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      simp only [jac_apply ((hu.differentiable (by norm_num)) x), hσj]
      ring
    -- Part 2: the second sum equals 0 by the involution σ ↦ σ * swap i₀ k
    have hpart2 :
        ∑ j : Fin n, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i₀ = j),
          (Equiv.Perm.sign σ : ℝ) * u x i₀ *
            ∑ k ∈ Finset.univ.erase i₀,
              (pderiv (pderiv (fun y => u y k) (σ k)) j x *
                ∏ i ∈ (Finset.univ.erase i₀).erase k, pderiv (fun y => u y i) (σ i) x) = 0 := by
      -- Combine fiberwise sum over j into a single sum over all σ : Perm (Fin n)
      have hcomb :
          ∑ j : Fin n, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i₀ = j),
            (Equiv.Perm.sign σ : ℝ) * u x i₀ *
              ∑ k ∈ Finset.univ.erase i₀,
                (pderiv (pderiv (fun y => u y k) (σ k)) j x *
                  ∏ i ∈ (Finset.univ.erase i₀).erase k, pderiv (fun y => u y i) (σ i) x) =
          ∑ σ : Equiv.Perm (Fin n),
            (Equiv.Perm.sign σ : ℝ) * u x i₀ *
              ∑ k ∈ Finset.univ.erase i₀,
                (pderiv (pderiv (fun y => u y k) (σ k)) (σ i₀) x *
                  ∏ i ∈ (Finset.univ.erase i₀).erase k, pderiv (fun y => u y i) (σ i) x) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := fun σ : Equiv.Perm (Fin n) => σ i₀) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ hσ => ?_
        rw [(Finset.mem_filter.mp hσ).2]
      rw [hcomb]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hki₀ : k ≠ i₀ := (Finset.mem_erase.mp hk).1
      -- Use involution τ(σ) = σ * swap i₀ k
      let sw : Equiv.Perm (Fin n) := Equiv.swap i₀ k
      let F : Equiv.Perm (Fin n) → ℝ := fun σ =>
        (Equiv.Perm.sign σ : ℝ) * u x i₀ *
          (pderiv (pderiv (fun y => u y k) (σ k)) (σ i₀) x *
            ∏ i ∈ (Finset.univ.erase i₀).erase k, pderiv (fun y => u y i) (σ i) x)
      have hneg : ∀ σ : Equiv.Perm (Fin n), F (σ * sw) = -F σ := by
        intro σ
        dsimp only [F]
        have hsign : (Equiv.Perm.sign (σ * sw) : ℝ) = -(Equiv.Perm.sign σ : ℝ) := by
          rw [map_mul, Equiv.Perm.sign_swap hki₀.symm]
          simp
        have hσ_k : (σ * sw) k = σ i₀ := by simp [sw]
        have hσ_i₀ : (σ * sw) i₀ = σ k := by simp [sw]
        have hσ_other : ∀ i ∈ (Finset.univ.erase i₀).erase k, (σ * sw) i = σ i := by
          intro i hi
          have hik : i ≠ k := (Finset.mem_erase.mp hi).1
          have hii₀ : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [sw, Equiv.swap_apply_of_ne_of_ne hii₀ hik]
        rw [hsign, hσ_k, hσ_i₀,
            Finset.prod_congr rfl fun i hi => by rw [hσ_other i hi],
            pderiv_comm (hu_coord k) (σ k) (σ i₀) x]
        ring
      have hsum_eq : ∑ σ : Equiv.Perm (Fin n), F (σ * sw) = ∑ σ : Equiv.Perm (Fin n), F σ :=
        Fintype.sum_equiv (Equiv.mulRight sw) _ _ fun _ => rfl
      have hsum_neg : ∑ σ : Equiv.Perm (Fin n), F (σ * sw) = -∑ σ : Equiv.Perm (Fin n), F σ := by
        simp_rw [hneg, Finset.sum_neg_distrib]
      linarith
    rw [hpart1, hpart2, add_zero]
  simp_rw [hdiv]
  rw [integral_finset_sum_aux]
  · exact Finset.sum_eq_zero fun j _ => integral_pderiv_eq_zero (hW_diff j) (hW_supp j) j
  · intro j _
    exact (continuous_pderiv (hW_diff j) j).integrable_of_hasCompactSupport
      (hasCompactSupport_pderiv (hW_supp j) j)

/-! ### Mollification extension from `C²_c` to `C¹_c` -/

/-- For a `C¹` map `u : ℝ^n → ℝ^n` (`n ≥ 1`) with `u - id` compactly supported,
`∫ (det(∇u) - 1) = 0`. -/
theorem integral_det_jac_sub_one_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {u : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ContDiff ℝ 1 u)
    (hsupp : HasCompactSupport (fun x => u x - x)) :
    ∫ x, ((jac u x).det - 1) = 0 := by
  let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x => u x - x
  have hφ_diff : ContDiff ℝ 1 φ := hu.sub contDiff_id
  have hφ_supp : HasCompactSupport φ := hsupp
  -- Sequence of normed smooth bump functions with radius 1/(k+1)
  let ρ : ℕ → ContDiffBump (0 : Fin n → ℝ) := fun k =>
    ⟨1 / (2 * ((k : ℝ) + 1)), 1 / ((k : ℝ) + 1), by positivity, by
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ (by positivity) hpos]
      linarith⟩
  let φk : ℕ → (Fin n → ℝ) → (Fin n → ℝ) := fun k =>
    (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  let uk : ℕ → (Fin n → ℝ) → (Fin n → ℝ) := fun k x => x + φk k x
  have hρ_rOut : Tendsto (fun k => (ρ k).rOut) atTop (𝓝 0) := by
    simpa [ρ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hφk_contDiff : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (φk k) := fun k =>
    ((ρ k).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((ρ k).contDiff_normed)
      hφ_diff.continuous.locallyIntegrable
  have hφk_supp : ∀ k, HasCompactSupport (φk k) := fun k =>
    ((ρ k).hasCompactSupport_normed (μ := volume)).convolution (ContinuousLinearMap.lsmul ℝ ℝ) hφ_supp
  -- All φk are supported inside K = closedBall 0 1 + tsupport φ
  let K : Set (Fin n → ℝ) := Metric.closedBall (0 : Fin n → ℝ) 1 + tsupport φ
  have hK_compact : IsCompact K := (isCompact_closedBall _ _).add hφ_supp.isCompact
  have hφk_tsupp : ∀ k, tsupport (φk k) ⊆ K := by
    intro k
    refine closure_minimal ?_ hK_compact.isClosed
    refine (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)).trans ?_
    refine Set.add_subset_add ?_ (subset_tsupport φ)
    have hsub1 : Function.support ((ρ k).normed volume) ⊆ Metric.closedBall 0 (ρ k).rOut := by
      rw [(ρ k).support_normed_eq]
      exact Metric.ball_subset_closedBall
    refine hsub1.trans (Metric.closedBall_subset_closedBall ?_)
    dsimp [ρ]
    exact div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1) (by positivity)
  -- For every k, ∫ (det(jac (uk k) x) - 1) = 0 by the C² theorem
  have hint_zero : ∀ k, ∫ x, ((jac (uk k) x).det - 1) = 0 := by
    intro k
    have huk_diff : ContDiff ℝ 2 (uk k) :=
      contDiff_id.add ((hφk_contDiff k).of_le (by simp))
    have huk_supp : HasCompactSupport (fun x => uk k x - x) := by
      simpa [uk] using hφk_supp k
    exact integral_det_jac_sub_one_eq_zero_of_contDiff2 hn huk_diff huk_supp
  -- Express fderiv (φk k) x as convolution of ρ k with fderiv φ
  have hfderiv_φk : ∀ k x,
      fderiv ℝ (φk k) x =
      ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fderiv ℝ φ)) x := by
    intro k x
    have h := hφ_supp.hasFDerivAt_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
      (((ρ k).contDiff_normed (n := 0) (μ := volume)).continuous.locallyIntegrable) hφ_diff x
    rw [h.fderiv]
    -- Show lsmul.precompR equals lsmul on continuous linear maps
    rfl
  -- Pointwise convergence fderiv (φk k) x → fderiv φ x
  have htendsto_fderiv : ∀ x, Tendsto (fun k => fderiv ℝ (φk k) x) atTop (𝓝 (fderiv ℝ φ x)) := by
    intro x
    simp_rw [hfderiv_φk]
    exact ContDiffBump.convolution_tendsto_right_of_continuous hρ_rOut
      (hφ_diff.continuous_fderiv one_ne_zero) x
  -- Pointwise convergence det(jac (uk k) x) - 1 → det(jac u x) - 1
  have htendsto_det : ∀ x,
      Tendsto (fun k => (jac (uk k) x).det - 1) atTop (𝓝 ((jac u x).det - 1)) := by
    intro x
    have hjac_uk : ∀ k, jac (uk k) x = 1 + LinearMap.toMatrix' (fderiv ℝ (φk k) x).toLinearMap := by
      intro k
      have := jac_add (u := fun y => y) (v := φk k) (differentiableAt_id (x := x))
        (((hφk_contDiff k).differentiable (by simp)) x)
      rw [jac_id] at this
      exact this
    have hjac_u : jac u x = 1 + LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap := by
      have hu_eq : u = fun y => y + φ y := by ext y; simp [φ]
      rw [hu_eq]
      have := jac_add (u := fun y => y) (v := φ) (differentiableAt_id (x := x))
        ((hφ_diff.differentiable one_ne_zero) x)
      rw [jac_id] at this
      exact this
    simp_rw [hjac_uk]
    rw [hjac_u]
    have hcont_mat : Continuous (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) =>
        (1 + LinearMap.toMatrix' L.toLinearMap).det - 1) := by
      have h1 : Continuous (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) =>
          LinearMap.toMatrix' L.toLinearMap) := by
        refine continuous_matrix fun i j => ?_
        exact (continuous_apply i).comp (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single j 1)).continuous
      exact ((continuous_const.add h1).matrix_det).sub continuous_const
    exact (hcont_mat.continuousAt.tendsto).comp (htendsto_fderiv x)
  -- Uniform bound on fderiv (φk k) x (since fderiv φ is continuous with compact support)
  obtain ⟨C, hC⟩ := (hφ_supp.fderiv ℝ).exists_bound_of_continuous (hφ_diff.continuous_fderiv one_ne_zero)
  have hC_nn : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  have hfderiv_bound : ∀ k x, ‖fderiv ℝ (φk k) x‖ ≤ C := by
    intro k x
    rw [hfderiv_φk]
    have hnn : ∀ t, 0 ≤ (ρ k).normed volume t := (ρ k).nonneg_normed
    have hint1 : ∫ t, (ρ k).normed volume t = 1 := (ρ k).integral_normed
    calc ‖((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fderiv ℝ φ)) x‖
        = ‖∫ t, (ρ k).normed volume t • fderiv ℝ φ (x - t)‖ := rfl
      _ ≤ ∫ t, ‖(ρ k).normed volume t • fderiv ℝ φ (x - t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, (ρ k).normed volume t * C := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
            (((ρ k).integrable_normed).mul_const C) (Eventually.of_forall fun t => ?_)
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg (hnn t)]
          exact mul_le_mul_of_nonneg_left (hC (x - t)) (hnn t)
      _ = (∫ t, (ρ k).normed volume t) * C := integral_mul_const C _
      _ = C := by rw [hint1, one_mul]
  -- Uniform bound on |(jac (uk k) x).det - 1| supported on K
  let B : ℝ := (Nat.factorial n : ℝ) * (1 + C) ^ n + 1
  have hbound : ∀ k x, ‖(jac (uk k) x).det - 1‖ ≤ K.indicator (fun _ => B) x := by
    intro k x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      have hjac_uk : jac (uk k) x = 1 + LinearMap.toMatrix' (fderiv ℝ (φk k) x).toLinearMap := by
        have := jac_add (u := fun y => y) (v := φk k) (differentiableAt_id (x := x))
          (((hφk_contDiff k).differentiable (by simp)) x)
        rw [jac_id] at this; exact this
      have hentry : ∀ i j : Fin n, ‖jac (uk k) x i j‖ ≤ 1 + C := by
        intro i j
        rw [hjac_uk, Matrix.add_apply]
        have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ) i j‖ ≤ 1 := by
          rw [Matrix.one_apply]; split_ifs <;> norm_num
        have h2 : ‖LinearMap.toMatrix' (fderiv ℝ (φk k) x).toLinearMap i j‖ ≤ C := by
          rw [LinearMap.toMatrix'_apply]
          calc ‖(fderiv ℝ (φk k) x (Pi.single j 1)) i‖
              ≤ ‖fderiv ℝ (φk k) x (Pi.single j 1)‖ := norm_le_pi_norm _ i
            _ ≤ ‖fderiv ℝ (φk k) x‖ * ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ :=
              ContinuousLinearMap.le_opNorm _ _
            _ ≤ C * 1 := by
              have hpi : ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ = 1 := by
                rw [Pi.norm_single]; norm_num
              rw [hpi]
              exact mul_le_mul_of_nonneg_right (hfderiv_bound k x) zero_le_one
            _ = C := mul_one C
        exact le_trans (norm_add_le _ _) (add_le_add h1 h2)
      have hdet_le : ‖(jac (uk k) x).det‖ ≤ (Nat.factorial n : ℝ) * (1 + C) ^ n := by
        rw [Matrix.det_apply]
        calc ‖∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, jac (uk k) x (σ i) i‖
            ≤ ∑ σ : Equiv.Perm (Fin n), ‖(Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, jac (uk k) x (σ i) i‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _σ : Equiv.Perm (Fin n), (1 + C) ^ n := by
              refine Finset.sum_le_sum fun σ _ => ?_
              rw [zsmul_eq_mul, norm_mul, norm_prod]
              have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 := by
                rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
              rw [hsign, one_mul]
              have hprod_le : ∀ s : Finset (Fin n),
                  ∏ i ∈ s, ‖jac (uk k) x (σ i) i‖ ≤ (1 + C) ^ s.card := by
                intro s
                induction s using Finset.induction_on with
                | empty => simp
                | @insert a s ha ih =>
                  rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
                  exact mul_le_mul (hentry (σ a) a) ih
                    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by linarith)
              simpa [Finset.card_univ, Fintype.card_fin] using hprod_le Finset.univ
          _ = (Nat.factorial n : ℝ) * (1 + C) ^ n := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      calc ‖(jac (uk k) x).det - 1‖
          ≤ ‖(jac (uk k) x).det‖ + ‖(1 : ℝ)‖ := norm_sub_le _ _
        _ ≤ (Nat.factorial n : ℝ) * (1 + C) ^ n + 1 := add_le_add hdet_le (by norm_num)
    · rw [Set.indicator_of_notMem hx]
      have hx_not : x ∉ tsupport (fun y => uk k y - y) := by
        have : (fun y => uk k y - y) = φk k := by ext y; simp [uk]
        rw [this]
        exact fun h => hx (hφk_tsupp k h)
      rw [jac_eq_one_of_notMem_tsupport hx_not, Matrix.det_one, sub_self, norm_zero]
  -- Dominated convergence
  have hbound_int : Integrable (K.indicator (fun _ => B)) volume :=
    integrable_indicator_iff hK_compact.measurableSet |>.mpr
      (integrableOn_const (by simp [hK_compact.measure_lt_top.ne]))
  have hmeas : ∀ k, AEStronglyMeasurable (fun x => (jac (uk k) x).det - 1) volume := fun k =>
    (((continuous_jac (contDiff_id.add ((hφk_contDiff k).of_le (by simp)))).matrix_det).sub
      continuous_const).aestronglyMeasurable
  have hlim := tendsto_integral_of_dominated_convergence (K.indicator (fun _ => B))
    hmeas hbound_int (fun k => Eventually.of_forall (hbound k)) (Eventually.of_forall htendsto_det)
  have hlim0 : Tendsto (fun k => ∫ x, ((jac (uk k) x).det - 1)) atTop (𝓝 0) := by
    simp [hint_zero]
  exact tendsto_nhds_unique hlim hlim0

end Rigidity
