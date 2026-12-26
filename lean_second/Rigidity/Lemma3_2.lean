import Rigidity.Lemma3_1

open scoped Matrix BigOperators Topology ContDiff
open MeasureTheory

namespace Rigidity

/-- A finite laminate with average `F` whose intermediate matrices all have positive determinant. -/
inductive PosDetLaminate (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ → List (ℝ × Matrix (Fin n) (Fin n) ℝ) → Prop
  | single (F : Matrix (Fin n) (Fin n) ℝ) (hF : 0 < F.det) :
      PosDetLaminate n F [(1, F)]
  | split {F : Matrix (Fin n) (Fin n) ℝ}
      {pre post : List (ℝ × Matrix (Fin n) (Fin n) ℝ)}
      {w : ℝ} {Fj : Matrix (Fin n) (Fin n) ℝ}
      (hl : PosDetLaminate n F (pre ++ (w, Fj) :: post))
      (a m : Fin n → ℝ) (ha : a ≠ 0) (hm : m ≠ 0)
      (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
      (hP : 0 < (Fj + (1 - lam) • Matrix.vecMulVec a m).det)
      (hQ : 0 < (Fj - lam • Matrix.vecMulVec a m).det) :
      PosDetLaminate n F
        (pre ++ (lam * w, Fj + (1 - lam) • Matrix.vecMulVec a m) ::
                ((1 - lam) * w, Fj - lam • Matrix.vecMulVec a m) :: post)

/-- Weights of a `PosDetLaminate` are positive and sum to `1`. -/
lemma PosDetLaminate.weights_pos {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    {L : List (ℝ × Matrix (Fin n) (Fin n) ℝ)} (hL : PosDetLaminate n F L) :
    ∀ p ∈ L, 0 < p.1 := by
  induction hL with
  | single hF =>
    intro p hp
    simp only [List.mem_singleton] at hp
    rw [hp]; exact zero_lt_one
  | @split pre post w Fj hl a m ha hm lam hlam0 hlam1 hP hQ ih =>
    intro p hp
    have hw : 0 < w := ih (w, Fj) (by simp)
    simp only [List.mem_append, List.mem_cons] at hp
    rcases hp with hpre | rfl | rfl | hpost
    · exact ih p (by simp [hpre])
    · exact mul_pos hlam0 hw
    · exact mul_pos (sub_pos.mpr hlam1) hw
    · exact ih p (by simp [hpost])

lemma PosDetLaminate.sum_weights {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    {L : List (ℝ × Matrix (Fin n) (Fin n) ℝ)} (hL : PosDetLaminate n F L) :
    (L.map Prod.fst).sum = 1 := by
  induction hL with
  | single _ => simp
  | @split pre post w Fj hl a m ha hm lam hlam0 hlam1 hP hQ ih =>
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at ih ⊢
    linarith

/-- **Lemma 3.2** (Paper: Lemma `iter`): Any positive-determinant finite laminate with average `F`
can be realized on any bounded open set `U` by a `C_c^∞` map `φ` with `det(F + ∇φ) > 0`
and uniformly bounded gradient. -/
theorem lemma_3_2 {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    {L : List (ℝ × Matrix (Fin n) (Fin n) ℝ)}
    (hL : PosDetLaminate n F L) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (U : Set (Fin n → ℝ)), IsOpen U → Bornology.IsBounded U →
      ∀ η > 0,
        ∃ (φ : (Fin n → ℝ) → (Fin n → ℝ)) (Us : Fin L.length → Set (Fin n → ℝ)),
          ContDiff ℝ (⊤ : ℕ∞) φ ∧
          HasCompactSupport φ ∧
          tsupport φ ⊆ U ∧
          (∀ i, IsOpen (Us i)) ∧
          (∀ i, Us i ⊆ U) ∧
          Pairwise (Function.onFun Disjoint Us) ∧
          (∀ i, ∀ x ∈ Us i, F + jac φ x = (L.get i).2) ∧
          (∀ i, (L.get i).1 * (volume U).toReal - η ≤ (volume (Us i)).toReal) ∧
          (∀ x, frobNorm (jac φ x) ≤ M) ∧
          (∀ x ∈ U, 0 < (F + jac φ x).det) := by
  induction hL with
  | single hF =>
    refine ⟨0, le_rfl, fun U hU_open _ η hη => ?_⟩
    refine ⟨0, fun _ => U, contDiff_const, HasCompactSupport.zero, by simp,
      fun _ => hU_open, fun _ => Set.Subset.rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hne
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact absurd (Fin.ext (by omega)) hne
    · intro i x _
      have hjac0 : jac (0 : (Fin n → ℝ) → (Fin n → ℝ)) x = 0 := by
        unfold jac; ext r c; simp [LinearMap.toMatrix'_apply]
      rw [hjac0, add_zero]; simp
    · intro i
      have h1 : ([(1, F)].get i).1 = 1 := by simp
      rw [h1, one_mul]; linarith
    · intro x
      have hjac0 : jac (0 : (Fin n → ℝ) → (Fin n → ℝ)) x = 0 := by
        unfold jac; ext r c; simp [LinearMap.toMatrix'_apply]
      rw [hjac0]; simp [frobNorm, frobNormSq]
    · intro x _
      have hjac0 : jac (0 : (Fin n → ℝ) → (Fin n → ℝ)) x = 0 := by
        unfold jac; ext r c; simp [LinearMap.toMatrix'_apply]
      rw [hjac0, add_zero]; exact hF
  | @split pre post w Fj hl a m ha hm lam hlam0 hlam1 hP hQ ih =>
    obtain ⟨M, hM_nn, hM⟩ := ih
    let P := Fj + (1 - lam) • Matrix.vecMulVec a m
    let Q := Fj - lam • Matrix.vecMulVec a m
    let Lold := pre ++ (w, Fj) :: post
    let Lnew := pre ++ (lam * w, P) :: ((1 - lam) * w, Q) :: post
    let M' : ℝ := max M (frobNorm (Fj - F) + euclidNorm a * euclidNorm m + 1)
    have hM'_nn : 0 ≤ M' := le_trans hM_nn (le_max_left _ _)
    refine ⟨M', hM'_nn, fun U hU_open hU_bdd η hη => ?_⟩
    obtain ⟨φ, Us, hφ_smooth, hφ_supp, hφ_tsupp, hUs_open, hUs_sub, hUs_disj,
      hUs_val, hUs_vol, hφ_grad, hφ_det⟩ := hM U hU_open hU_bdd (η / 2) (half_pos hη)
    let j0 : Fin Lold.length := ⟨pre.length, by simp [Lold]⟩
    have hj0_get : Lold.get j0 = (w, Fj) := by simp [Lold, j0]
    have hUj0_bdd : Bornology.IsBounded (Us j0) := hU_bdd.subset (hUs_sub j0)
    obtain ⟨ψ, U_P, U_Q, hψ_smooth, hψ_supp, hψ_tsupp, hUP_open, hUQ_open,
      hUP_sub, hUQ_sub, hPQ_disj, hUP_val, hUQ_val, hUP_vol, hUQ_vol, hψ_grad, hψ_det⟩ :=
      lemma_3_1 Fj a m ha hm lam hlam0 hlam1 hP hQ (Us j0) (hUs_open j0) hUj0_bdd (η / 2) (half_pos hη)
    let φ' : (Fin n → ℝ) → (Fin n → ℝ) := fun x => φ x + ψ x
    -- Map indices of Lnew back to old sets or U_P / U_Q
    let Us' : Fin Lnew.length → Set (Fin n → ℝ) := fun i =>
      if h1 : i.val < pre.length then Us ⟨i.val, by simp [Lold]; omega⟩
      else if h2 : i.val = pre.length then U_P
      else if h3 : i.val = pre.length + 1 then U_Q
      else Us ⟨i.val - 1, by
        have hi := i.isLt
        simp only [Lnew, List.length_append, List.length_cons] at hi
        simp only [Lold, List.length_append, List.length_cons]
        omega⟩
    have hjac_ψ_zero_out : ∀ x, x ∉ Us j0 → jac ψ x = 0 := by
      intro x hx
      have hnot : x ∉ tsupport ψ := fun h => hx (hψ_tsupp h)
      have hev : ψ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      unfold jac
      rw [hev.fderiv_eq]
      ext r c; simp [LinearMap.toMatrix'_apply]
    have hjac_φ' : ∀ x, jac φ' x = jac φ x + jac ψ x := fun x =>
      jac_add ((hφ_smooth.differentiable (by simp)) x) ((hψ_smooth.differentiable (by simp)) x)
    refine ⟨φ', Us', hφ_smooth.add hψ_smooth, hφ_supp.add hψ_supp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- tsupport φ' ⊆ U
      refine (tsupport_add (f := φ) (g := ψ)).trans ?_
      exact Set.union_subset hφ_tsupp (hψ_tsupp.trans (hUs_sub j0))
    · -- IsOpen (Us' i)
      intro i
      dsimp only [Us']
      split_ifs <;> first | exact hUs_open _ | exact hUP_open | exact hUQ_open
    · -- Us' i ⊆ U
      intro i
      dsimp only [Us']
      split_ifs
      · exact hUs_sub _
      · exact hUP_sub.trans (hUs_sub j0)
      · exact hUQ_sub.trans (hUs_sub j0)
      · exact hUs_sub _
    · -- Pairwise disjoint
      intro i₁ i₂ hne
      have hne_val : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
      dsimp only [Function.onFun, Us']
      split_ifs with h1a h2a h3a h1b h2b h3b h1b' h2b' h3b' h1b'' h2b'' h3b''
      all_goals try exact absurd (by omega) hne_val
      all_goals try exact hUs_disj (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      all_goals try exact (hUs_disj (by intro h; have := congrArg Fin.val h; dsimp [j0] at this; omega)).mono_right hUP_sub
      all_goals try exact (hUs_disj (by intro h; have := congrArg Fin.val h; dsimp [j0] at this; omega)).mono_right hUQ_sub
      all_goals try exact (hUs_disj (by intro h; have := congrArg Fin.val h; dsimp [j0] at this; omega)).mono_left hUP_sub
      all_goals try exact (hUs_disj (by intro h; have := congrArg Fin.val h; dsimp [j0] at this; omega)).mono_left hUQ_sub
      all_goals try exact hPQ_disj
      all_goals try exact hPQ_disj.symm
    · -- Value of F + jac φ' x on Us' i
      intro i x hx
      rw [hjac_φ' x]
      dsimp only [Us'] at hx
      split_ifs at hx with h1 h2 h3
      · have hne : (⟨i.val, by simp [Lold]; omega⟩ : Fin Lold.length) ≠ j0 := by
          intro h; have := congrArg Fin.val h; dsimp [j0] at this; omega
        have hx_not : x ∉ Us j0 := Set.disjoint_left.mp (hUs_disj hne) hx
        rw [hjac_ψ_zero_out x hx_not, add_zero, hUs_val _ x hx]
        simp only [Lold, Lnew, List.get_eq_getElem, List.getElem_append_left h1]
      · have hx0 : x ∈ Us j0 := hUP_sub hx
        have hFj : F + jac φ x = Fj := by
          have h := hUs_val j0 x hx0; rw [hj0_get] at h; exact h
        rw [← add_assoc, hFj, hUP_val x hx]
        simp only [Lnew, List.get_eq_getElem, List.getElem_append_right (by omega : pre.length ≤ i.val),
          show i.val - pre.length = 0 by omega, List.getElem_cons_zero]
      · have hx0 : x ∈ Us j0 := hUQ_sub hx
        have hFj : F + jac φ x = Fj := by
          have h := hUs_val j0 x hx0; rw [hj0_get] at h; exact h
        rw [← add_assoc, hFj, hUQ_val x hx]
        simp only [Lnew, List.get_eq_getElem, List.getElem_append_right (by omega : pre.length ≤ i.val),
          show i.val - pre.length = 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero]
      · have hne : (⟨i.val - 1, by
            have hi := i.isLt
            simp only [Lnew, List.length_append, List.length_cons] at hi
            simp only [Lold, List.length_append, List.length_cons]; omega⟩ : Fin Lold.length) ≠ j0 := by
          intro h; have := congrArg Fin.val h; dsimp [j0] at this; omega
        have hx_not : x ∉ Us j0 := Set.disjoint_left.mp (hUs_disj hne) hx
        rw [hjac_ψ_zero_out x hx_not, add_zero, hUs_val _ x hx]
        have hgt : pre.length + 1 < i.val := by omega
        simp only [Lold, Lnew, List.get_eq_getElem,
          List.getElem_append_right (by omega : pre.length ≤ i.val),
          List.getElem_append_right (by omega : pre.length ≤ i.val - 1)]
        have hk : ∃ k, i.val - pre.length = k + 2 ∧ i.val - 1 - pre.length = k + 1 :=
          ⟨i.val - pre.length - 2, by omega, by omega⟩
        obtain ⟨k, hk1, hk2⟩ := hk
        simp [hk1, hk2]
    · -- Measure lower bound for Us' i
      intro i
      dsimp only [Us']
      split_ifs with h1 h2 h3
      · have hget : (Lnew.get i).1 = (Lold.get ⟨i.val, by simp [Lold]; omega⟩).1 := by
          simp only [Lold, Lnew, List.get_eq_getElem, List.getElem_append_left h1]
        rw [hget]
        linarith [hUs_vol ⟨i.val, by simp [Lold]; omega⟩]
      · have hget : (Lnew.get i).1 = lam * w := by
          simp only [Lnew, List.get_eq_getElem, List.getElem_append_right (by omega : pre.length ≤ i.val),
            show i.val - pre.length = 0 by omega, List.getElem_cons_zero]
        rw [hget]
        have hvol_j0 : w * (volume U).toReal - η / 2 ≤ (volume (Us j0)).toReal := by
          have h := hUs_vol j0; rw [hj0_get] at h; exact h
        nlinarith [hUP_vol]
      · have hget : (Lnew.get i).1 = (1 - lam) * w := by
          simp only [Lnew, List.get_eq_getElem, List.getElem_append_right (by omega : pre.length ≤ i.val),
            show i.val - pre.length = 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hget]
        have hvol_j0 : w * (volume U).toReal - η / 2 ≤ (volume (Us j0)).toReal := by
          have h := hUs_vol j0; rw [hj0_get] at h; exact h
        nlinarith [hUQ_vol]
      · have hget : (Lnew.get i).1 = (Lold.get ⟨i.val - 1, by
            have hi := i.isLt
            simp only [Lnew, List.length_append, List.length_cons] at hi
            simp only [Lold, List.length_append, List.length_cons]; omega⟩).1 := by
          simp only [Lold, Lnew, List.get_eq_getElem,
            List.getElem_append_right (by omega : pre.length ≤ i.val),
            List.getElem_append_right (by omega : pre.length ≤ i.val - 1)]
          have hk : ∃ k, i.val - pre.length = k + 2 ∧ i.val - 1 - pre.length = k + 1 :=
            ⟨i.val - pre.length - 2, by omega, by omega⟩
          obtain ⟨k, hk1, hk2⟩ := hk
          simp [hk1, hk2]
        rw [hget]
        linarith [hUs_vol ⟨i.val - 1, by
          have hi := i.isLt
          simp only [Lnew, List.length_append, List.length_cons] at hi
          simp only [Lold, List.length_append, List.length_cons]; omega⟩]
    · -- Gradient bound
      intro x
      rw [hjac_φ' x]
      by_cases hx : x ∈ Us j0
      · have hFj : jac φ x = Fj - F := by
          have h := hUs_val j0 x hx
          rw [hj0_get] at h
          exact eq_sub_of_add_eq' h
        rw [hFj]
        have htri := frobNorm_triangle (Fj - F) (jac ψ x)
        have hle := le_max_right M (frobNorm (Fj - F) + euclidNorm a * euclidNorm m + 1)
        linarith [hψ_grad x]
      · rw [hjac_ψ_zero_out x hx, add_zero]
        exact le_trans (hφ_grad x) (le_max_left _ _)
    · -- Positive determinant in U
      intro x hxU
      rw [hjac_φ' x]
      by_cases hx : x ∈ Us j0
      · have hFj : F + jac φ x = Fj := by
          have h := hUs_val j0 x hx; rw [hj0_get] at h; exact h
        rw [← add_assoc, hFj]
        exact hψ_det x hx
      · rw [hjac_ψ_zero_out x hx, add_zero]
        exact hφ_det x hxU

end Rigidity
