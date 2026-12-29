-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiouvilleRegularCovers.Defs
public import LiouvilleRegularCovers.Proofs.WalksEntropy
public import LiouvilleRegularCovers.Proofs.WalksRemoval
public import LiouvilleRegularCovers.Proofs.WalksRange
public import LiouvilleRegularCovers.Proofs.WalksModels

@[expose] public noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology

namespace LiouvilleRegularCovers

/-!
# Three-Step Descent (`Fin_0 → Fin → Γ̂ → {s_5, s_8, s_9}`)

Completes the Liouville direction of Theorem 2.5 (`thm:walks`) by proving
`walks_special_invariant_main`:
1. `walksK1_kill`: removes every `u ∈ K₁` (`Fin_0`) via `walks_remove_element` + `hsmall`.
2. `walksK2_kill`: removes every `u ∈ K₂` (`Fin`) via `walks_remove_element` + `walks_range_comb`.
3. `walks_special_invariant_main`: combines `walksK2_kill`, `qHat_ker_mem_fin`, and
   `walks_models_kill_special` to prove `F (a * FreeInvolutions.gen i * b) = F (a * b)` for
   `i ∈ {4, 7, 8}`.
-/

/-! ### Part 1: Public linear part `combLinear` and basic fibre algebra -/

abbrev CombFibre (L : LabelledComb ℕ) :=
  CombSite L.comb →₀ GradedF2 L.dim

lemma combLinearGenFun_invol (L : LabelledComb ℕ) (i : Fin 9) (f : CombFibre L) :
    combFibreLinearGenFun L i (combFibreLinearGenFun L i f) = f := by
  by_cases hi : i.val = 8
  · simp [combFibreLinearGenFun, hi]
  · have heq : ∀ g : CombFibre L, combFibreLinearGenFun L i g = combFibreGenFun L i g := by
      intro g; simp [combFibreLinearGenFun, combFibreGenFun, hi]
    rw [heq, heq]
    exact combFibreGenFun_invol L i f

def combLinearGen (L : LabelledComb ℕ) (i : Fin 9) :
    CombFibre L ≃ₗ[ZMod 2] CombFibre L where
  toFun := combFibreLinearGenFun L i
  invFun := combFibreLinearGenFun L i
  left_inv := combLinearGenFun_invol L i
  right_inv := combLinearGenFun_invol L i
  map_add' f g := by
    by_cases h8 : i.val = 8
    · simp [combFibreLinearGenFun, h8]
    by_cases h7 : i.val = 7
    · apply Finsupp.ext; intro y
      simp only [combFibreLinearGenFun, if_neg h8, if_pos h7, combTipAction_apply,
        Finsupp.add_apply, map_add]
    · apply Finsupp.ext; intro y
      simp [combFibreLinearGenFun, h8, h7, Finsupp.equivMapDomain_apply]
  map_smul' c f := by
    by_cases h8 : i.val = 8
    · simp [combFibreLinearGenFun, h8]
    by_cases h7 : i.val = 7
    · apply Finsupp.ext; intro y
      simp only [combFibreLinearGenFun, if_neg h8, if_pos h7, combTipAction_apply,
        Finsupp.smul_apply, map_smul, RingHom.id_apply]
    · apply Finsupp.ext; intro y
      simp [combFibreLinearGenFun, h8, h7, Finsupp.equivMapDomain_apply]

def combLinear (L : LabelledComb ℕ) : W9 →* (CombFibre L ≃ₗ[ZMod 2] CombFibre L) :=
  FreeInvolutions.lift (combLinearGen L) (fun i => LinearEquiv.ext (combLinearGenFun_invol L i))

lemma combAction_affine (L : LabelledComb ℕ) (x : W9) (f g : CombFibre L) :
    combAction L x (f + g) = combAction L x f + combLinear L x g := by
  have hgen : ∀ (i : Fin 9) (f g : CombFibre L),
      combFibreGenPerm L i (f + g) = combFibreGenPerm L i f + combLinearGen L i g := by
    intro i f g
    change combFibreGenFun L i (f + g) = combFibreGenFun L i f + combFibreLinearGenFun L i g
    by_cases h8 : i.val = 8
    · simp [combFibreGenFun, combFibreLinearGenFun, h8, add_right_comm]
    · have heq : ∀ h : CombFibre L, combFibreGenFun L i h = combLinearGen L i h := by
        intro h; change combFibreGenFun L i h = combFibreLinearGenFun L i h
        simp [combFibreGenFun, combFibreLinearGenFun, h8]
      rw [heq, heq]
      exact map_add (combLinearGen L i) f g
  have hword : ∀ (w : List (Fin 9)) (f g : CombFibre L),
      (w.map (combFibreGenPerm L)).prod (f + g) =
        (w.map (combFibreGenPerm L)).prod f + (w.map (combLinearGen L)).prod g := by
    intro w
    induction w with
    | nil => intro _ _; rfl
    | cons a w ih =>
      intro f g
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
      rw [ih, hgen]; rfl
  exact hword x.word f g

private lemma combLinear_single (L : LabelledComb ℕ) (x : W9) (y : CombSite L.comb) :
    ∃ T : GradedF2 L.dim ≃ₗ[ZMod 2] GradedF2 L.dim,
      (∀ d, combLinear L x (Finsupp.single y d) = Finsupp.single (combSitePerm L.comb x y) (T d)) ∧
      (∀ m d, d ∈ subspaceDgt L.dim m → T d ∈ subspaceDgt L.dim m) := by
  have hword : ∀ (w : List (Fin 9)) (y : CombSite L.comb),
      ∃ T : GradedF2 L.dim ≃ₗ[ZMod 2] GradedF2 L.dim,
        (∀ d, (w.map (combLinearGen L)).prod (Finsupp.single y d) =
          Finsupp.single ((w.map (combGenPerm L.comb)).prod y) (T d)) ∧
        (∀ m d, d ∈ subspaceDgt L.dim m → T d ∈ subspaceDgt L.dim m) := by
    intro w
    induction w with
    | nil =>
      intro y
      exact ⟨LinearEquiv.refl (ZMod 2) _, fun _ => rfl, fun _ _ hd => hd⟩
    | cons a w ih =>
      intro y
      obtain ⟨T₁, hT₁, hD₁⟩ := ih y
      let y₁ := (w.map (combGenPerm L.comb)).prod y
      let S : GradedF2 L.dim ≃ₗ[ZMod 2] GradedF2 L.dim :=
        if a.val = 7 then tipLabelAt L y₁ else LinearEquiv.refl (ZMod 2) _
      refine ⟨T₁.trans S, fun d => ?_, fun m d hd => ?_⟩
      · simp only [List.map_cons, List.prod_cons, LinearEquiv.mul_apply, Equiv.Perm.mul_apply,
          LinearEquiv.trans_apply]
        rw [hT₁ d]
        change combFibreLinearGenFun L a (Finsupp.single y₁ (T₁ d)) =
          Finsupp.single (combGenSiteFun L.comb a y₁) (S (T₁ d))
        unfold combFibreLinearGenFun
        by_cases h8 : a.val = 8
        · rw [if_pos h8]
          have hS : S = LinearEquiv.refl (ZMod 2) _ := by simp [S, show a.val ≠ 7 by omega]
          have hy : combGenSiteFun L.comb a y₁ = y₁ := by
            have : a = 8 := Fin.ext h8; subst this; cases y₁ <;> rfl
          rw [hS, hy]; rfl
        · rw [if_neg h8]
          by_cases h7 : a.val = 7
          · rw [if_pos h7]
            have hS : S = tipLabelAt L y₁ := by simp [S, h7]
            have hy : combGenSiteFun L.comb a y₁ = y₁ := by
              have : a = 7 := Fin.ext h7; subst this; cases y₁ <;> rfl
            rw [hS, hy]
            apply Finsupp.ext; intro z
            rw [combTipAction_apply]
            by_cases hz : z = y₁
            · subst hz; simp
            · simp [Finsupp.single_eq_of_ne hz]
          · rw [if_neg h7]
            have hS : S = LinearEquiv.refl (ZMod 2) _ := by simp [S, h7]
            rw [hS, LinearEquiv.refl_apply, Finsupp.equivMapDomain_single]
            rfl
      · have h1 := hD₁ m d hd
        dsimp only [LinearEquiv.trans_apply, S]
        split_ifs
        · cases y₁ with
          | spine _ => exact h1
          | tooth j k _ _ =>
            dsimp only [tipLabelAt]; split_ifs
            · exact L.label_preserves_Dgt j m _ h1
            · exact h1
        · exact h1
  exact hword x.word y

private lemma combLinear_preserves_Dgt (L : LabelledComb ℕ) (x : W9) (m : ℕ)
    (f : CombFibre L) (hf : ∀ y, f y ∈ subspaceDgt L.dim m) :
    ∀ y, combLinear L x f y ∈ subspaceDgt L.dim m := by
  have hgen : ∀ (i : Fin 9) (g : CombFibre L),
      (∀ y, g y ∈ subspaceDgt L.dim m) → ∀ y, combLinearGen L i g y ∈ subspaceDgt L.dim m := by
    intro i g hg y
    change combFibreLinearGenFun L i g y ∈ subspaceDgt L.dim m
    unfold combFibreLinearGenFun
    split_ifs with h8 h7
    · exact hg y
    · rw [combTipAction_apply]
      cases y with
      | spine _ => exact hg _
      | tooth j k _ _ =>
        dsimp only [tipLabelAt]; split_ifs
        · exact L.label_preserves_Dgt j m _ (hg _)
        · exact hg _
    · simp only [Finsupp.equivMapDomain_apply]
      exact hg _
  have hword : ∀ (w : List (Fin 9)) (g : CombFibre L),
      (∀ y, g y ∈ subspaceDgt L.dim m) → ∀ y, (w.map (combLinearGen L)).prod g y ∈ subspaceDgt L.dim m := by
    intro w
    induction w with
    | nil => intro g hg y; exact hg y
    | cons a w ih =>
      intro g hg y
      simp only [List.map_cons, List.prod_cons, LinearEquiv.mul_apply]
      exact hgen a _ (ih g hg) y
  exact hword x.word f hf

private lemma finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) :
    (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma combLinear_apply_site_fixed (L : LabelledComb ℕ) (x : W9)
    (hsite : combSitePerm L.comb x = 1) (f : CombFibre L) (y : CombSite L.comb) :
    combLinear L x f y = combLinear L x (Finsupp.single y (f y)) y := by
  classical
  have hsupp : ∀ (z : CombSite L.comb) (d : GradedF2 L.dim),
      z ≠ y → combLinear L x (Finsupp.single z d) y = 0 := by
    intro z d hzy
    obtain ⟨T, hT, _⟩ := combLinear_single L x z
    rw [hT d, hsite, Equiv.Perm.coe_one, id_eq]
    exact Finsupp.single_eq_of_ne hzy.symm
  have hf_sum : f = ∑ z ∈ f.support ∪ {y}, Finsupp.single z (f z) := by
    apply Finsupp.ext; intro z
    rw [finsupp_finset_sum_apply]
    by_cases hz : z ∈ f.support ∪ {y}
    · rw [Finset.sum_eq_single z]
      · simp
      · intro z' _ hne; exact Finsupp.single_eq_of_ne hne.symm
      · intro h; exact absurd hz h
    · have hz' : z ∉ f.support := fun h => hz (Finset.mem_union_left _ h)
      rw [Finsupp.notMem_support_iff.mp hz']
      symm
      refine Finset.sum_eq_zero fun z' hz' => ?_
      have hne : z' ≠ z := fun h => hz (h ▸ hz')
      exact Finsupp.single_eq_of_ne hne.symm
  conv_lhs => rw [hf_sum, map_sum, finsupp_finset_sum_apply]
  rw [Finset.sum_eq_single y]
  · intro z _ hzy; exact hsupp z (f z) hzy
  · intro h; exact absurd (Finset.mem_union_right _ (Finset.mem_singleton_self y)) h

/-! ### Part 2: Transitivity of `{s_1, …, s_7}` on `CombSite C` -/

private lemma reduceCons_mem {n : ℕ} (a : Fin n) (l : List (Fin n)) (x : Fin n)
    (hx : x ∈ reduceCons a l) : x = a ∨ x ∈ l := by
  cases l with
  | nil => simp [reduceCons] at hx; exact Or.inl hx
  | cons b t =>
    dsimp only [reduceCons] at hx
    split_ifs at hx with hab
    · exact Or.inr (List.mem_cons_of_mem b hx)
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr hx'

private lemma reduceAppend_mem {n : ℕ} (u v : List (Fin n)) (x : Fin n)
    (hx : x ∈ reduceAppend u v) : x ∈ u ∨ x ∈ v := by
  induction u with
  | nil => exact Or.inr hx
  | cons a t ih =>
    simp only [reduceAppend] at hx
    rcases reduceCons_mem a _ x hx with rfl | hx'
    · exact Or.inl List.mem_cons_self
    · rcases ih hx' with hu | hv
      · exact Or.inl (List.mem_cons_of_mem a hu)
      · exact Or.inr hv

private lemma word_mul_mem {g h : W9} {P : Fin 9 → Prop}
    (hg : ∀ a ∈ g.word, P a) (hh : ∀ a ∈ h.word, P a) :
    ∀ a ∈ (g * h).word, P a := by
  intro a ha
  rcases reduceAppend_mem g.word h.word a ha with h1 | h2
  · exact hg a h1
  · exact hh a h2

private lemma reach_spine_no78 (C : Comb ℕ) (z : ℤ) :
    ∃ g : W9, (∀ a ∈ g.word, a.val < 7) ∧ combSitePerm C g CombSite.root = .spine z := by
  have hstep_pos : ∀ k : ℕ, ∃ g : W9, (∀ a ∈ g.word, a.val < 7) ∧
      combSitePerm C g CombSite.root = .spine (k : ℤ) := by
    intro k
    induction k with
    | zero => exact ⟨1, fun _ h => (by cases h), rfl⟩
    | succ k ih =>
      obtain ⟨g, hg, hpos⟩ := ih
      by_cases hev : Even (k : ℤ)
      · refine ⟨FreeInvolutions.gen 5 * g, word_mul_mem (fun a ha => by
            simp [FreeInvolutions.gen] at ha; subst ha; decide) hg, ?_⟩
        rw [map_mul, Equiv.Perm.mul_apply, hpos]
        change combGenSiteFun C 5 (.spine (k : ℤ)) = .spine ((k + 1 : ℕ) : ℤ)
        simp only [combGenSiteFun, show (5 : Fin 9).val ≠ 4 by decide, show (5 : Fin 9).val = 5 from rfl,
          ↓reduceIte, swapEvenOdd, if_pos hev]
        push_cast; rfl
      · refine ⟨FreeInvolutions.gen 6 * g, word_mul_mem (fun a ha => by
            simp [FreeInvolutions.gen] at ha; subst ha; decide) hg, ?_⟩
        rw [map_mul, Equiv.Perm.mul_apply, hpos]
        change combGenSiteFun C 6 (.spine (k : ℤ)) = .spine ((k + 1 : ℕ) : ℤ)
        simp only [combGenSiteFun, show (6 : Fin 9).val ≠ 4 by decide, show (6 : Fin 9).val ≠ 5 by decide,
          show (6 : Fin 9).val = 6 from rfl, ↓reduceIte, swapOddEven, if_neg hev]
        push_cast; rfl
  have hstep_neg : ∀ k : ℕ, ∃ g : W9, (∀ a ∈ g.word, a.val < 7) ∧
      combSitePerm C g CombSite.root = .spine (-(k : ℤ)) := by
    intro k
    induction k with
    | zero => exact ⟨1, fun _ h => (by cases h), by simp [CombSite.root]⟩
    | succ k ih =>
      obtain ⟨g, hg, hpos⟩ := ih
      by_cases hev : Even (-(k : ℤ))
      · refine ⟨FreeInvolutions.gen 6 * g, word_mul_mem (fun a ha => by
            simp [FreeInvolutions.gen] at ha; subst ha; decide) hg, ?_⟩
        rw [map_mul, Equiv.Perm.mul_apply, hpos]
        change combGenSiteFun C 6 (.spine (-(k : ℤ))) = .spine (-((k + 1 : ℕ) : ℤ))
        simp only [combGenSiteFun, show (6 : Fin 9).val = 6 from rfl, show (6 : ℕ) ≠ 4 by decide,
          show (6 : ℕ) ≠ 5 by decide, ↓reduceIte, swapOddEven, if_pos hev]
        congr 1; omega
      · refine ⟨FreeInvolutions.gen 5 * g, word_mul_mem (fun a ha => by
            simp [FreeInvolutions.gen] at ha; subst ha; decide) hg, ?_⟩
        rw [map_mul, Equiv.Perm.mul_apply, hpos]
        change combGenSiteFun C 5 (.spine (-(k : ℤ))) = .spine (-((k + 1 : ℕ) : ℤ))
        simp only [combGenSiteFun, show (5 : Fin 9).val = 5 from rfl, show (5 : ℕ) ≠ 4 by decide,
          ↓reduceIte, swapEvenOdd, if_neg hev]
        congr 1; omega
  rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
  · exact hstep_pos k
  · exact hstep_neg k

private lemma reach_site_no78 (C : Comb ℕ) (y : CombSite C) :
    ∃ g : W9, (∀ a ∈ g.word, a.val < 7) ∧ combSitePerm C g CombSite.root = y := by
  cases y with
  | spine z => exact reach_spine_no78 C z
  | tooth t k hk1 hkl =>
    obtain ⟨g0, hg0, hsp⟩ := reach_spine_no78 C (C.attach t)
    have h1 : ∃ g : W9, (∀ a ∈ g.word, a.val < 7) ∧
        combSitePerm C g CombSite.root = .tooth t 1 le_rfl (Nat.le_trans (by decide : 1 ≤ 3) (C.len_ge_three t)) := by
      refine ⟨FreeInvolutions.gen 4 * g0, word_mul_mem (fun a ha => by
          simp [FreeInvolutions.gen] at ha; subst ha; decide) hg0, ?_⟩
      rw [map_mul, Equiv.Perm.mul_apply, hsp]
      change combGenSiteFun C 4 (.spine (C.attach t)) = _
      simp only [combGenSiteFun, show (4 : Fin 9).val = 4 from rfl, ↓reduceIte]
      have hex : ∃ j, C.attach j = C.attach t := ⟨t, rfl⟩
      rw [dif_pos hex]
      have huniq : hex.choose = t := C.attach_inj hex.choose_spec
      have : ∀ (j₁ j₂ : ℕ) (h1 : 1 ≤ 1) (h2 : 1 ≤ C.len j₁) (h3 : 1 ≤ C.len j₂),
          j₁ = j₂ → CombSite.tooth j₁ 1 h1 h2 = CombSite.tooth j₂ 1 h1 h3 := by
        rintro _ _ _ _ _ rfl; rfl
      exact this _ _ _ _ _ huniq
    -- Climb from `1` to `k` along tooth `t`
    suffices ∀ m : ℕ, (hm1 : 1 ≤ m) → (hml : m ≤ C.len t) →
        ∃ g : W9, (∀ a ∈ g.word, a.val < 7) ∧ combSitePerm C g CombSite.root = .tooth t m hm1 hml from
      this k hk1 hkl
    intro m
    induction m with
    | zero => intro hm1; omega
    | succ m ih =>
      intro hm1 hml
      by_cases hm0 : m = 0
      · subst hm0; exact h1
      have hm1' : 1 ≤ m := by omega
      have hml' : m ≤ C.len t := by omega
      obtain ⟨g, hg, hpos⟩ := ih hm1' hml'
      by_cases hmod : m % 2 = 1
      · cases hc : C.colour t
        · refine ⟨FreeInvolutions.gen 0 * g, word_mul_mem (fun a ha => by
              simp [FreeInvolutions.gen] at ha; subst ha; decide) hg, ?_⟩
          rw [map_mul, Equiv.Perm.mul_apply, hpos]
          change combGenSiteFun C 0 (.tooth t m hm1' hml') = .tooth t (m + 1) hm1 hml
          simp [combGenSiteFun, hc, toothSwapOdd, hmod, hml]
        · refine ⟨FreeInvolutions.gen 2 * g, word_mul_mem (fun a ha => by
              simp [FreeInvolutions.gen] at ha; subst ha; decide) hg, ?_⟩
          rw [map_mul, Equiv.Perm.mul_apply, hpos]
          change combGenSiteFun C 2 (.tooth t m hm1' hml') = .tooth t (m + 1) hm1 hml
          simp [combGenSiteFun, hc, toothSwapOdd, hmod, hml]
      · have hm0' : m % 2 = 0 := by omega
        have hmne1 : m ≠ 1 := by omega
        cases hc : C.colour t
        · refine ⟨FreeInvolutions.gen 1 * g, word_mul_mem (fun a ha => by
              simp [FreeInvolutions.gen] at ha; subst ha; decide) hg, ?_⟩
          rw [map_mul, Equiv.Perm.mul_apply, hpos]
          change combGenSiteFun C 1 (.tooth t m hm1' hml') = .tooth t (m + 1) hm1 hml
          simp [combGenSiteFun, hc, toothSwapEven, hmne1, hm0', hml]
        · refine ⟨FreeInvolutions.gen 3 * g, word_mul_mem (fun a ha => by
              simp [FreeInvolutions.gen] at ha; subst ha; decide) hg, ?_⟩
          rw [map_mul, Equiv.Perm.mul_apply, hpos]
          change combGenSiteFun C 3 (.tooth t m hm1' hml') = .tooth t (m + 1) hm1 hml
          simp [combGenSiteFun, hc, toothSwapEven, hmne1, hm0', hml]

private lemma combLinear_single_of_no78 (L : LabelledComb ℕ) (g : W9)
    (hg : ∀ a ∈ g.word, a.val < 7) (y : CombSite L.comb) (d : GradedF2 L.dim) :
    combLinear L g (Finsupp.single y d) = Finsupp.single (combSitePerm L.comb g y) d := by
  have hword : ∀ (w : List (Fin 9)), (∀ a ∈ w, a.val < 7) →
      (w.map (combLinearGen L)).prod (Finsupp.single y d) =
        Finsupp.single ((w.map (combGenPerm L.comb)).prod y) d := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons a w ih =>
      intro hw
      have ha : a.val < 7 := hw a List.mem_cons_self
      simp only [List.map_cons, List.prod_cons, LinearEquiv.mul_apply, Equiv.Perm.mul_apply]
      rw [ih (fun b hb => hw b (List.mem_cons_of_mem a hb))]
      change combFibreLinearGenFun L a _ = _
      simp only [combFibreLinearGenFun, show a.val ≠ 8 by omega, show a.val ≠ 7 by omega,
        ↓reduceIte, Finsupp.equivMapDomain_single]
  exact hword g.word hg

/-! ### Part 3: Subgroups `walksK1` (`Fin_0`) and `walksK2` (`Fin`), and grading stage bound -/

def walksKernel' (L : ℕ → LabelledComb ℕ) : Subgroup W9 :=
  ⨅ j : ℕ, (combAction (L j)).ker

lemma walksKernel'_normal (L : ℕ → LabelledComb ℕ) : (walksKernel' L).Normal := by
  constructor
  intro x hx g
  refine Subgroup.mem_iInf.mpr fun j => ?_
  have hxj : combAction (L j) x = 1 := Subgroup.mem_iInf.mp hx j
  change combAction (L j) (g * x * g⁻¹) = 1
  simp [hxj]

def walksK1 (L : ℕ → LabelledComb ℕ) : Subgroup W9 where
  carrier := { u : W9 |
    (∀ j, combSitePerm (L j).comb u = 1) ∧
    { j : ℕ | combAction (L j) u ≠ 1 }.Finite ∧
    ∀ j : ℕ, { y : CombSite (L j).comb | ∃ f, combAction (L j) u f y ≠ f y }.Finite }
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    refine ⟨fun j => by simp [hu.1 j, hv.1 j], ?_, fun j => ?_⟩
    · refine (hu.2.1.union hv.2.1).subset fun j hj => ?_
      by_contra hnot
      have h1 : combAction (L j) u = 1 := not_not.mp fun h => hnot (Or.inl h)
      have h2 : combAction (L j) v = 1 := not_not.mp fun h => hnot (Or.inr h)
      exact hj (by simp [h1, h2])
    · refine ((hu.2.2 j).union (hv.2.2 j)).subset fun y hy => ?_
      by_contra hnot
      obtain ⟨f, hf⟩ := hy
      have h1 : ∀ g, combAction (L j) u g y = g y := fun g =>
        not_not.mp fun h => hnot (Or.inl ⟨g, h⟩)
      have h2 : ∀ g, combAction (L j) v g y = g y := fun g =>
        not_not.mp fun h => hnot (Or.inr ⟨g, h⟩)
      exact hf (by rw [map_mul, Equiv.Perm.mul_apply, h1, h2])
  inv_mem' {u} hu := by
    refine ⟨fun j => by simp [hu.1 j], ?_, fun j => ?_⟩
    · refine hu.2.1.subset fun j hj => ?_
      intro h1; exact hj (by simp [h1])
    · refine (hu.2.2 j).subset fun y hy => ?_
      by_contra hnot
      obtain ⟨f, hf⟩ := hy
      have h1 : ∀ g, combAction (L j) u g y = g y := fun g =>
        not_not.mp fun h => hnot ⟨g, h⟩
      have heq := h1 (combAction (L j) u⁻¹ f)
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.coe_one, id_eq] at heq
      exact hf heq.symm

lemma walksK1_normal (L : ℕ → LabelledComb ℕ) : (walksK1 L).Normal := by
  constructor
  intro u hu g
  refine ⟨fun j => by simp [hu.1 j], ?_, fun j => ?_⟩
  · refine hu.2.1.subset fun j hj => ?_
    intro h1; exact hj (by simp [h1])
  · -- If `y ∉ combSitePerm g '' S`, then `combAction (g * u * g⁻¹) f y = f y`!
    refine ((hu.2.2 j).image (combSitePerm (L j).comb g)).subset fun y hy => ?_
    by_contra hnot
    obtain ⟨f, hf⟩ := hy
    have hpre : (combSitePerm (L j).comb g)⁻¹ y ∉
        { z : CombSite (L j).comb | ∃ h, combAction (L j) u h z ≠ h z } := by
      intro hmem
      apply hnot
      exact ⟨(combSitePerm (L j).comb g)⁻¹ y, hmem, by rw [Equiv.Perm.inv_def]; exact Equiv.apply_symm_apply _ y⟩
    have hfix_u : ∀ h, combAction (L j) u h ((combSitePerm (L j).comb g)⁻¹ y) =
        h ((combSitePerm (L j).comb g)⁻¹ y) := fun h =>
      not_not.mp fun hne => hpre ⟨h, hne⟩
    -- Use `combAction (g * u * g⁻¹) f = combAction g (combAction u (combAction g⁻¹ f))`
    -- and the fact that `(combAction g h) y` depends ONLY on `h ((combSitePerm g)⁻¹ y)`!
    have hdep : ∀ (h₁ h₂ : CombFibre (L j)),
        h₁ ((combSitePerm (L j).comb g)⁻¹ y) = h₂ ((combSitePerm (L j).comb g)⁻¹ y) →
        combAction (L j) g h₁ y = combAction (L j) g h₂ y := by
      intro h₁ h₂ heq
      have hdiff : combAction (L j) g h₁ y - combAction (L j) g h₂ y =
          combLinear (L j) g (h₁ - h₂) y := by
        have h1 := combAction_affine (L j) g h₂ (h₁ - h₂)
        rw [add_sub_cancel] at h1
        rw [h1, Finsupp.add_apply]; abel
      suffices combLinear (L j) g (h₁ - h₂) y = 0 by exact sub_eq_zero.mp (hdiff.trans this)
      have hword : ∀ (w : List (Fin 9)) (d : CombFibre (L j)) (z : CombSite (L j).comb),
          d (((w.map (combGenPerm (L j).comb)).prod)⁻¹ z) = 0 →
          (w.map (combLinearGen (L j))).prod d z = 0 := by
        intro w
        induction w with
        | nil => intro d z hz; exact hz
        | cons a w ih =>
          intro d z hz
          simp only [List.map_cons, List.prod_cons, LinearEquiv.mul_apply, mul_inv_rev,
            Equiv.Perm.mul_apply] at hz ⊢
          change combFibreLinearGenFun (L j) a ((w.map (combLinearGen (L j))).prod d) z = 0
          unfold combFibreLinearGenFun
          split_ifs with h8 h7
          · have hs : combGenPerm (L j).comb a = 1 := by
              ext x; change combGenSiteFun (L j).comb a x = x
              have : a = 8 := Fin.ext h8; subst this; cases x <;> rfl
            rw [hs, inv_one, Equiv.Perm.coe_one, id_eq] at hz
            exact ih d z hz
          · rw [combTipAction_apply]
            have hs : combGenPerm (L j).comb a = 1 := by
              ext x; change combGenSiteFun (L j).comb a x = x
              have : a = 7 := Fin.ext h7; subst this; cases x <;> rfl
            rw [hs, inv_one, Equiv.Perm.coe_one, id_eq] at hz
            rw [ih d z hz, map_zero]
          · simp only [Finsupp.equivMapDomain_apply]
            exact ih d ((combGenPerm (L j).comb a)⁻¹ z) hz
      exact hword g.word (h₁ - h₂) y (by
        change h₁ ((combSitePerm (L j).comb g)⁻¹ y) - h₂ ((combSitePerm (L j).comb g)⁻¹ y) = 0
        rw [heq, sub_self])
    apply hf
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    rw [hdep (combAction (L j) u (combAction (L j) g⁻¹ f)) (combAction (L j) g⁻¹ f) (hfix_u _)]
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl

/-- Projection of `GradedF2 dim` onto `subspaceW dim m`. -/
def projWFun (dim : ℕ → ℕ) (m : ℕ) (x : GradedF2 dim) : GradedF2 dim :=
  DFinsupp.mk x.support (fun i => if i.val ≤ m then x i.val else 0)

private lemma projWFun_apply (dim : ℕ → ℕ) (m : ℕ) (x : GradedF2 dim) (i : ℕ) :
    projWFun dim m x i = if i ≤ m then x i else 0 := by
  dsimp only [projWFun]
  rw [DFinsupp.mk_apply]
  by_cases h : i ∈ x.support
  · rw [dif_pos h]
  · rw [dif_neg h, DFinsupp.notMem_support_iff.mp h]; split_ifs <;> rfl

def projW (dim : ℕ → ℕ) (m : ℕ) : GradedF2 dim →ₗ[ZMod 2] GradedF2 dim where
  toFun := projWFun dim m
  map_add' x y := by
    ext i j
    simp only [DirectSum.add_apply, Pi.add_apply, projWFun_apply]
    split_ifs <;> simp
  map_smul' c x := by
    ext i j
    simp only [DirectSum.smul_apply, Pi.smul_apply, RingHom.id_apply, projWFun_apply]
    split_ifs <;> simp

private lemma projW_apply (dim : ℕ → ℕ) (m : ℕ) (x : GradedF2 dim) (h : ℕ) :
    projW dim m x h = if h ≤ m then x h else 0 :=
  projWFun_apply dim m x h

private lemma projW_mem_W (dim : ℕ → ℕ) (m : ℕ) (x : GradedF2 dim) :
    projW dim m x ∈ subspaceW dim m := by
  intro h hh
  rw [projW_apply, if_neg (by omega)]

private lemma sub_projW_mem_Dgt (dim : ℕ → ℕ) (m : ℕ) (x : GradedF2 dim) :
    x - projW dim m x ∈ subspaceDgt dim m := by
  intro h hh
  simp only [DirectSum.sub_apply, projW_apply, if_pos hh, sub_self]

/-- Any word `u` applied at a finite set of sites `S` on `L` only affects grades `≤ m`
for a uniform finite stage `m`! -/
private lemma exists_stage_for_finset (L : LabelledComb ℕ) (u : W9)
    (S : Finset (CombSite L.comb)) :
    ∃ m : ℕ,
      (∀ y ∈ S, combAction L u 0 y ∈ subspaceW L.dim m) ∧
      (∀ y ∈ S, ∀ f : CombFibre L,
        (∀ z, f z ∈ subspaceDgt L.dim m) → combLinear L u f y = f (combSitePerm L.comb u⁻¹ y)) ∧
      (∀ y ∈ S, ∀ d : GradedF2 L.dim, d ∈ subspaceW L.dim m →
        combLinear L u (Finsupp.single (combSitePerm L.comb u⁻¹ y) d) y ∈ subspaceW L.dim m) := by
  classical
  -- Every site reachable from `S` in `≤ u.word.length` steps visits only finitely many teeth!
  let R := u.word.length
  let teethNear : CombSite L.comb → Set ℕ := fun y =>
    { t : ℕ | combDist y (CombSite.tip t) ≤ R }
  have hteeth_fin : ∀ y : CombSite L.comb, (teethNear y).Finite := by
    intro y
    cases y with
    | spine z =>
      refine (Set.Finite.preimage (L.comb.attach_inj.injOn) (Set.finite_Icc (z - (R : ℤ)) (z + (R : ℤ)))).subset ?_
      intro t ht
      simp only [teethNear, Set.mem_setOf_eq, combDist, CombSite.tip] at ht
      exact Set.mem_Icc.mpr (by omega)
    | tooth j k _ _ =>
      refine ((Set.finite_singleton j).union
        (Set.Finite.preimage (L.comb.attach_inj.injOn)
          (Set.finite_Icc (L.comb.attach j - (R : ℤ)) (L.comb.attach j + (R : ℤ))))).subset ?_
      intro t ht
      by_cases hjt : j = t
      · exact Or.inl hjt.symm
      · right
        simp only [teethNear, Set.mem_setOf_eq, combDist, CombSite.tip, if_neg hjt] at ht
        exact Set.mem_Icc.mpr (by omega)
  let Tfin : Finset ℕ := S.biUnion fun y => (hteeth_fin y).toFinset
  let m : ℕ := Tfin.sup L.labelStage
  have hstage_le : ∀ y ∈ S, ∀ t : ℕ, combDist y (CombSite.tip t) ≤ R → L.labelStage t ≤ m := by
    intro y hy t ht
    refine Finset.le_sup (f := L.labelStage) ?_
    exact Finset.mem_biUnion.mpr ⟨y, hy, (hteeth_fin y).mem_toFinset.mpr ht⟩
  have hdist1 : ∀ (a : Fin 9) (y z : CombSite L.comb),
      ((combDist (combGenSiteFun L.comb a y) z : ℤ) - (combDist y z : ℤ)).natAbs ≤ 1 := by
    intro a y z
    cases y with
    | spine s =>
      dsimp only [combGenSiteFun]
      split_ifs with h4 hex h5 h6
      · cases z with
        | spine s' => simp only [combDist, hex.choose_spec]; omega
        | tooth j' k' _ _ =>
          simp only [combDist, hex.choose_spec]
          by_cases hj : hex.choose = j'
          · subst hj; simp only [↓reduceIte, sub_self, Int.natAbs_zero, zero_add]; omega
          · simp only [if_neg hj]; omega
      · simp
      · cases z <;> simp only [combDist] <;> unfold swapEvenOdd <;> split_ifs <;> omega
      · cases z <;> simp only [combDist] <;> unfold swapOddEven <;> split_ifs <;> omega
      · simp
    | tooth j k hk1 hkl =>
      dsimp only [combGenSiteFun]
      split_ifs with h0 hc0 h1 hc1 h2 hc2 h3 hc3 h4 hk1eq
      · cases z with
        | spine _ => simp only [combDist]; unfold toothSwapOdd; split_ifs <;> omega
        | tooth j' _ _ _ =>
          simp only [combDist]; by_cases hj : j = j'
          · subst hj; simp only [↓reduceIte]; unfold toothSwapOdd; split_ifs <;> omega
          · simp only [if_neg hj]; unfold toothSwapOdd; split_ifs <;> omega
      · simp
      · cases z with
        | spine _ => simp only [combDist]; unfold toothSwapEven; split_ifs <;> omega
        | tooth j' _ _ _ =>
          simp only [combDist]; by_cases hj : j = j'
          · subst hj; simp only [↓reduceIte]; unfold toothSwapEven; split_ifs <;> omega
          · simp only [if_neg hj]; unfold toothSwapEven; split_ifs <;> omega
      · simp
      · cases z with
        | spine _ => simp only [combDist]; unfold toothSwapOdd; split_ifs <;> omega
        | tooth j' _ _ _ =>
          simp only [combDist]; by_cases hj : j = j'
          · subst hj; simp only [↓reduceIte]; unfold toothSwapOdd; split_ifs <;> omega
          · simp only [if_neg hj]; unfold toothSwapOdd; split_ifs <;> omega
      · simp
      · cases z with
        | spine _ => simp only [combDist]; unfold toothSwapEven; split_ifs <;> omega
        | tooth j' _ _ _ =>
          simp only [combDist]; by_cases hj : j = j'
          · subst hj; simp only [↓reduceIte]; unfold toothSwapEven; split_ifs <;> omega
          · simp only [if_neg hj]; unfold toothSwapEven; split_ifs <;> omega
      · simp
      · subst hk1eq
        cases z with
        | spine _ => simp only [combDist]; omega
        | tooth j' _ _ _ =>
          simp only [combDist]; by_cases hj : j = j'
          · subst hj; simp only [↓reduceIte, sub_self, Int.natAbs_zero, zero_add]; omega
          · simp only [if_neg hj]; omega
      · simp
      · simp
  have hlabel_W : ∀ (t : ℕ), L.labelStage t ≤ m → ∀ d ∈ subspaceW L.dim m, L.label t d ∈ subspaceW L.dim m := by
    intro t ht d hd
    have hsplit : d = projW L.dim (L.labelStage t) d + (d - projW L.dim (L.labelStage t) d) := by abel
    rw [hsplit, map_add]
    have h1 : L.label t (projW L.dim (L.labelStage t) d) ∈ subspaceW L.dim m := by
      have hmem := L.label_preserves_W t _ (projW_mem_W L.dim (L.labelStage t) d)
      intro h hh; exact hmem h (by omega)
    have h2 : L.label t (d - projW L.dim (L.labelStage t) d) = d - projW L.dim (L.labelStage t) d :=
      L.label_id_Dgt t _ (sub_projW_mem_Dgt L.dim (L.labelStage t) d)
    rw [h2]
    exact Submodule.add_mem _ h1 (Submodule.sub_mem _ hd (fun h hh => projW_mem_W L.dim (L.labelStage t) d h (by omega)))
  have hlabel_id : ∀ (t : ℕ), L.labelStage t ≤ m → ∀ d ∈ subspaceDgt L.dim m, L.label t d = d := by
    intro t ht d hd
    exact L.label_id_Dgt t d (fun h hh => hd h (by omega))
  -- Induction on any word `w` with `∀ t, combDist y (tip t) ≤ w.length → labelStage t ≤ m`
  have hword_all : ∀ (w : List (Fin 9)) (y : CombSite L.comb),
      (∀ t : ℕ, combDist y (CombSite.tip t) ≤ w.length → L.labelStage t ≤ m) →
      ((w.map (combFibreGenPerm L)).prod 0 y ∈ subspaceW L.dim m) ∧
      (∀ f : CombFibre L, (∀ z, f z ∈ subspaceDgt L.dim m) →
        (w.map (combLinearGen L)).prod f y = f (((w.map (combGenPerm L.comb)).prod)⁻¹ y)) ∧
      (∀ f : CombFibre L, (∀ z, f z ∈ subspaceW L.dim m) →
        (w.map (combLinearGen L)).prod f y ∈ subspaceW L.dim m) := by
    intro w
    induction w with
    | nil =>
      intro y _
      exact ⟨Submodule.zero_mem _, fun _ _ => rfl, fun f hf => hf y⟩
    | cons a w ih =>
      intro y hfar
      have hfar_tail : ∀ t : ℕ, combDist (combGenSiteFun L.comb a y) (CombSite.tip t) ≤ w.length →
          L.labelStage t ≤ m := by
        intro t ht
        refine hfar t ?_
        have hd := hdist1 a y (CombSite.tip t)
        simp only [List.length_cons]
        omega
      have hrec := ih (combGenSiteFun L.comb a y) hfar_tail
      have hrec_self := ih y (fun t ht => hfar t (by simp only [List.length_cons]; omega))
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, LinearEquiv.mul_apply, mul_inv_rev]
      refine ⟨?_, ?_, ?_⟩
      · change combFibreGenFun L a ((w.map (combFibreGenPerm L)).prod 0) y ∈ subspaceW L.dim m
        unfold combFibreGenFun
        split_ifs with h8 h7
        · rw [Finsupp.add_apply]
          refine Submodule.add_mem _ hrec_self.1 ?_
          by_cases hy : y = CombSite.root
          · subst hy; simp only [Finsupp.single_eq_same]
            intro h hh; exact L.rootVec_mem_D0 h (by omega)
          · simp [Finsupp.single_eq_of_ne hy]
        · rw [combTipAction_apply]
          cases y with
          | spine _ => exact hrec_self.1
          | tooth t k hk1 hkl =>
            dsimp only [tipLabelAt]
            split_ifs with hkt
            · subst hkt
              refine hlabel_W t (hfar t ?_) _ hrec_self.1
              simp [combDist, CombSite.tip]
            · exact hrec_self.1
        · simp only [Finsupp.equivMapDomain_apply]
          exact hrec.1
      · intro f hf
        change combFibreLinearGenFun L a ((w.map (combLinearGen L)).prod f) y =
          f (((w.map (combGenPerm L.comb)).prod)⁻¹ ((combGenPerm L.comb a)⁻¹ y))
        unfold combFibreLinearGenFun
        split_ifs with h8 h7
        · have hs : combGenPerm L.comb a = 1 := by
            ext x; change combGenSiteFun L.comb a x = x
            have : a = 8 := Fin.ext h8; subst this; cases x <;> rfl
          rw [hs, inv_one, Equiv.Perm.coe_one, id_eq]
          exact hrec_self.2.1 f hf
        · rw [combTipAction_apply]
          have hs : combGenPerm L.comb a = 1 := by
            ext x; change combGenSiteFun L.comb a x = x
            have : a = 7 := Fin.ext h7; subst this; cases x <;> rfl
          rw [hs, inv_one, Equiv.Perm.coe_one, id_eq, hrec_self.2.1 f hf]
          cases y with
          | spine _ => rfl
          | tooth t k hk1 hkl =>
            dsimp only [tipLabelAt]
            split_ifs with hkt
            · subst hkt
              exact hlabel_id t (hfar t (by simp [combDist, CombSite.tip])) _ (hf _)
            · rfl
        · simp only [Finsupp.equivMapDomain_apply]
          exact hrec.2.1 f hf
      · intro f hf
        change combFibreLinearGenFun L a ((w.map (combLinearGen L)).prod f) y ∈ subspaceW L.dim m
        unfold combFibreLinearGenFun
        split_ifs with h8 h7
        · exact hrec_self.2.2 f hf
        · rw [combTipAction_apply]
          cases y with
          | spine _ => exact hrec_self.2.2 f hf
          | tooth t k hk1 hkl =>
            dsimp only [tipLabelAt]
            split_ifs with hkt
            · subst hkt
              exact hlabel_W t (hfar t (by simp [combDist, CombSite.tip])) _ (hrec_self.2.2 f hf)
            · exact hrec_self.2.2 f hf
        · simp only [Finsupp.equivMapDomain_apply]
          exact hrec.2.2 f hf
  refine ⟨m, fun y hy => (hword_all u.word y (hstage_le y hy)).1,
    fun y hy f hf => by
      rw [map_inv]
      exact (hword_all u.word y (hstage_le y hy)).2.1 f hf,
    fun y hy d hd => (hword_all u.word y (hstage_le y hy)).2.2 (Finsupp.single _ d) (fun z => by
      by_cases hz : z = combSitePerm L.comb u⁻¹ y
      · subst hz; simp [hd]
      · rw [Finsupp.single_eq_of_ne hz]; exact Submodule.zero_mem _)⟩

/-! ### Part 4: Step B1 — Removal of `K₁` (`Fin_0`) via `hsmall` -/

private lemma subspaceW_finDim (dim : ℕ → ℕ) (m : ℕ) :
    FiniteDimensional (ZMod 2) ↥(subspaceW dim m) := by
  classical
  let f : ↥(subspaceW dim m) → ((h : Fin (m + 1)) → Fin (dim h.val) → ZMod 2) :=
    fun x h => x.val h.val
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext; apply DFinsupp.ext; intro h
    by_cases hh : h ≤ m
    · exact congrFun hxy ⟨h, by omega⟩
    · exact (x.property h (by omega)).trans (y.property h (by omega)).symm
  letI : Finite ↥(subspaceW dim m) := Finite.of_injective f hf
  letI : Fintype ↥(subspaceW dim m) := Fintype.ofFinite _
  exact ⟨⟨Finset.univ, by simp⟩⟩

private lemma iSup_fin_eq_sup {n : ℕ} {α : Type*} [CompleteLattice α] (f : Fin n → α) :
    (⨆ t : Fin n, f t) = Finset.univ.sup f :=
  le_antisymm (iSup_le fun t => Finset.le_sup (f := f) (Finset.mem_univ t))
    (Finset.sup_le fun t _ => le_iSup f t)

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma card_addHom_le_pow {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] [AddCommMonoid W] [Fintype W]
    (F : Type*) [Fintype F] (eval : F → V → W)
    (hinj : Function.Injective eval)
    (hadd : ∀ f x y, eval f (x + y) = eval f x + eval f y)
    (hzero : ∀ f, eval f 0 = 0) :
    Fintype.card F ≤ (Fintype.card W) ^ (Module.finrank (ZMod 2) V) := by
  let b := Module.finBasis (ZMod 2) V
  have hsum : ∀ (f : F) (s : Finset (Fin (Module.finrank (ZMod 2) V))) (g : _ → V),
      eval f (∑ k ∈ s, g k) = ∑ k ∈ s, eval f (g k) := by
    intro f s g; classical
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | insert a s ha ih => simp [Finset.sum_insert ha, hadd, ih]
  have hsmul : ∀ (f : F) (c : ZMod 2) (v : V),
      eval f (c • v) = if c = 1 then eval f v else 0 := by
    intro f c v
    have hall : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hall c with rfl | rfl <;> simp [hzero]
  have hmap_inj : Function.Injective (fun (f : F) (k : Fin (Module.finrank (ZMod 2) V)) => eval f (b k)) := by
    intro f₁ f₂ heq
    apply hinj; funext x
    have hx : x = ∑ k, (b.repr x k) • b k := (b.sum_repr x).symm
    rw [hx, hsum f₁, hsum f₂]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : eval f₁ (b k) = eval f₂ (b k) := congrFun heq k
    rw [hsmul f₁, hsmul f₂, hk]
  exact (Fintype.card_le_of_injective _ hmap_inj).trans (by simp)

private lemma finiteDimensional_finset_sup {ι V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (s : Finset ι) (f : ι → Submodule (ZMod 2) V)
    (hf : ∀ i ∈ s, FiniteDimensional (ZMod 2) ↥(f i)) :
    FiniteDimensional (ZMod 2) ↥(s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; infer_instance
  | insert a s ha ih =>
    rw [Finset.sup_insert]
    haveI := hf a (Finset.mem_insert_self a s)
    haveI := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    infer_instance

private lemma finrank_finset_sup_le {ι V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (s : Finset ι) (f : ι → Submodule (ZMod 2) V)
    (hf : ∀ i ∈ s, FiniteDimensional (ZMod 2) ↥(f i)) :
    Module.finrank (ZMod 2) ↥(s.sup f) ≤ ∑ i ∈ s, Module.finrank (ZMod 2) ↥(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.sum_empty]
    simp [finrank_bot]
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    haveI := hf a (Finset.mem_insert_self a s)
    haveI := finiteDimensional_finset_sup s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (f a) (s.sup f)
    have hrec := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    omega

private lemma finrank_iSup_single_le {ι : Type*} [DecidableEq ι] {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V]
    (T : Finset ι) (W : Submodule (ZMod 2) (ι →₀ V))
    [FiniteDimensional (ZMod 2) ↥W] :
    (∑ y ∈ T, Module.finrank (ZMod 2) ↥(W.comap (Finsupp.lsingle y))) ≤
      Module.finrank (ZMod 2) ↥W := by
  classical
  let Φ : (Π y : ↥T, ↥(W.comap (Finsupp.lsingle y.val))) →ₗ[ZMod 2] ↥W :=
    { toFun := fun v => ⟨∑ y : ↥T, Finsupp.single y.val (v y).val,
        Submodule.sum_mem W fun y _ => (v y).property⟩
      map_add' := fun u v => by
        apply Subtype.ext; simp [Finsupp.single_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        apply Subtype.ext; simp [Finsupp.smul_single, Finset.smul_sum] }
  have hinj : Function.Injective Φ := by
    intro u v heq
    funext y
    apply Subtype.ext
    have hval := congrArg (fun x : ↥W => x.val y.val) heq
    dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at hval
    rw [finsupp_finset_sum_apply, finsupp_finset_sum_apply] at hval
    rw [Finset.sum_eq_single y (fun y' _ hne => Finsupp.single_eq_of_ne (fun h => hne (Subtype.ext h.symm)))
      (fun h => absurd (Finset.mem_univ y) h)] at hval
    rw [Finset.sum_eq_single y (fun y' _ hne => Finsupp.single_eq_of_ne (fun h => hne (Subtype.ext h.symm)))
      (fun h => absurd (Finset.mem_univ y) h)] at hval
    simpa using hval
  haveI : ∀ y : ↥T, FiniteDimensional (ZMod 2) ↥(W.comap (Finsupp.lsingle y.val)) := fun y =>
    FiniteDimensional.of_injective
      ((Finsupp.lsingle y.val).restrict (p := W.comap (Finsupp.lsingle y.val)) (q := W) (fun _ hx => hx))
      (fun a b h => Subtype.ext (Finsupp.single_injective y.val (congrArg Subtype.val h)))
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype] at hle
  rwa [Finset.sum_coe_sort T (fun y => Module.finrank (ZMod 2) ↥(W.comap (Finsupp.lsingle y)))] at hle

/-- Step B1: Every `u ∈ walksK1 L` (`Fin_0`) satisfies `F (x * u) = F x`! -/
theorem walksK1_kill
    (L : ℕ → LabelledComb ℕ) (μ : ExpTailSymmetricLaw)
    (hsmall : ∀ (j i : ℕ) (g : W9),
      Tendsto (fun n : ℕ =>
        (∫ ω, (Module.finrank (ZMod 2)
          ↥(⨆ t : Fin n, (((subspaceW (L j).dim i).map (Finsupp.lsingle CombSite.root)).map
            (combLinear (L j) g).toLinearMap).map
            (combLinear (L j) (groupWalkPos ω t.val)).toLinearMap) : ℝ)
          ∂(pathMeasure μ)) / (n : ℝ)) atTop (𝓝 0))
    (F : W9 → ℝ) (C : ℝ) (hC : ∀ x, |F x| ≤ C)
    (hF : IsWalkHarmonic (MonoidHom.id W9) μ F)
    (hker : ∀ x y : W9, x⁻¹ * y ∈ walksKernel' L → F x = F y)
    (u : W9) (hu : u ∈ walksK1 L) :
    ∀ x : W9, F (x * u) = F x := by
  classical
  letI : (walksKernel' L).Normal := walksKernel'_normal L
  let q := QuotientGroup.mk' (walksKernel' L)
  have hfac : ∀ x y : W9, q x = q y → F x = F y := fun x y hxy =>
    hker x y (QuotientGroup.eq.mp hxy)
  let J : Finset ℕ := hu.2.1.toFinset
  let S : ∀ j : ℕ, Finset (CombSite (L j).comb) := fun j => (hu.2.2 j).toFinset
  -- Choose uniform stage `m` covering all `j ∈ J` and `y ∈ S j`
  have hex_m : ∀ j : ℕ, ∃ m : ℕ,
      (∀ y ∈ S j, combAction (L j) u 0 y ∈ subspaceW (L j).dim m) ∧
      (∀ y ∈ S j, ∀ f : CombFibre (L j),
        (∀ z, f z ∈ subspaceDgt (L j).dim m) → combLinear (L j) u f y = f (combSitePerm (L j).comb u⁻¹ y)) ∧
      (∀ y ∈ S j, ∀ d : GradedF2 (L j).dim, d ∈ subspaceW (L j).dim m →
        combLinear (L j) u (Finsupp.single (combSitePerm (L j).comb u⁻¹ y) d) y ∈ subspaceW (L j).dim m) :=
    fun j => exists_stage_for_finset (L j) u (S j)
  choose mf hmf using hex_m
  let m : ℕ := J.sup mf
  have hmf_le : ∀ j ∈ J, mf j ≤ m := fun j hj => Finset.le_sup (f := mf) hj
  -- For each `j` and `s : CombSite (L j).comb`, pick `reachG j s` with no `7, 8` sending `root ↦ s`
  choose reachG hreach_no78 hreach_pos using fun j (s : CombSite (L j).comb) => reach_site_no78 (L j).comb s
  let Wroot : ∀ j : ℕ, Submodule (ZMod 2) (CombFibre (L j)) := fun j =>
    (subspaceW (L j).dim m).map (Finsupp.lsingle CombSite.root)
  let Vwalk : ∀ (j : ℕ) (n : ℕ) (w : Fin n → W9), Submodule (ZMod 2) (CombFibre (L j)) := fun j n w =>
    ⨆ s ∈ S j, ⨆ t : Fin n, ((Wroot j).map (combLinear (L j) (reachG j s)).toLinearMap).map
      (combLinear (L j) (finWalkPos w t.val)).toLinearMap
  have hVwalk_single : ∀ (j n : ℕ) (w : Fin n → W9) (s : CombSite (L j).comb), s ∈ S j →
      ∀ (t : Fin n) (d : GradedF2 (L j).dim), d ∈ subspaceW (L j).dim m →
      combLinear (L j) (finWalkPos w t.val) (Finsupp.single s d) ∈ Vwalk j n w := by
    intro j n w s hs t d hd
    refine Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs (Submodule.mem_iSup_of_mem t ?_))
    refine ⟨Finsupp.single s d, ?_, rfl⟩
    refine ⟨Finsupp.single CombSite.root d, ⟨d, hd, rfl⟩, ?_⟩
    change combLinear (L j) (reachG j s) (Finsupp.single CombSite.root d) = Finsupp.single s d
    rw [combLinear_single_of_no78 (L j) (reachG j s) (hreach_no78 j s), hreach_pos j s]
  -- `Vwalk j n w` is closed under single-site projection `f ↦ Finsupp.single y (f y)`!
  have hVwalk_proj : ∀ (j n : ℕ) (w : Fin n → W9) (f : CombFibre (L j)),
      f ∈ Vwalk j n w → ∀ y : CombSite (L j).comb, Finsupp.single y (f y) ∈ Vwalk j n w := by
    intro j n w f hf
    let P : Submodule (ZMod 2) (CombFibre (L j)) :=
      { carrier := { g | ∀ y, Finsupp.single y (g y) ∈ Vwalk j n w }
        add_mem' := fun hg₁ hg₂ y => by
          rw [Finsupp.add_apply, Finsupp.single_add]; exact Submodule.add_mem _ (hg₁ y) (hg₂ y)
        zero_mem' := fun y => by simp
        smul_mem' := fun c g hg y => by
          rw [Finsupp.smul_apply, ← Finsupp.smul_single]; exact Submodule.smul_mem _ c (hg y) }
    have hle : Vwalk j n w ≤ P := by
      refine iSup_le fun s => iSup_le fun hs => iSup_le fun t => ?_
      rintro _ ⟨_, ⟨_, ⟨d, hd, rfl⟩, rfl⟩, rfl⟩
      intro y
      have hmem : combLinear (L j) (finWalkPos w t.val) (combLinear (L j) (reachG j s) (Finsupp.single CombSite.root d)) ∈ Vwalk j n w :=
        Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs
          (Submodule.mem_iSup_of_mem t ⟨_, ⟨_, ⟨d, hd, rfl⟩, rfl⟩, rfl⟩))
      obtain ⟨T, hT, _⟩ := combLinear_single (L j) (finWalkPos w t.val * reachG j s) CombSite.root
      have hsing : combLinear (L j) (finWalkPos w t.val) (combLinear (L j) (reachG j s) (Finsupp.single CombSite.root d)) =
          Finsupp.single (combSitePerm (L j).comb (finWalkPos w t.val * reachG j s) CombSite.root) (T d) := by
        rw [← LinearEquiv.mul_apply, ← map_mul]; exact hT d
      change Finsupp.single y
          ((combLinear (L j) (finWalkPos w t.val) (combLinear (L j) (reachG j s) (Finsupp.single CombSite.root d))) y) ∈
        Vwalk j n w
      rw [hsing] at hmem ⊢
      by_cases hy : y = combSitePerm (L j).comb (finWalkPos w t.val * reachG j s) CombSite.root
      · subst hy; simpa using hmem
      · rw [Finsupp.single_eq_of_ne hy, Finsupp.single_zero]; exact Submodule.zero_mem _
    exact hle hf
  have hVwalk_fd : ∀ (j n : ℕ) (w : Fin n → W9), FiniteDimensional (ZMod 2) ↥(Vwalk j n w) := by
    intro j n w
    haveI : FiniteDimensional (ZMod 2) ↥(subspaceW (L j).dim m) := subspaceW_finDim (L j).dim m
    haveI : FiniteDimensional (ZMod 2) ↥(Wroot j) := Module.Finite.map _ _
    have hfin_s : ∀ s : CombSite (L j).comb, FiniteDimensional (ZMod 2)
        ↥(⨆ t : Fin n, ((Wroot j).map (combLinear (L j) (reachG j s)).toLinearMap).map
          (combLinear (L j) (finWalkPos w t.val)).toLinearMap) := fun s => by
      rw [iSup_fin_eq_sup]
      exact finiteDimensional_finset_sup Finset.univ _ (fun _ _ => Module.Finite.map _ _)
    have hrew : Vwalk j n w = (S j).sup (fun s => ⨆ t : Fin n,
        ((Wroot j).map (combLinear (L j) (reachG j s)).toLinearMap).map
          (combLinear (L j) (finWalkPos w t.val)).toLinearMap) := by
      rw [Finset.sup_eq_iSup]
    rw [hrew]
    exact finiteDimensional_finset_sup (S j) _ (fun s _ => hfin_s s)
  -- Define `B n w` using the sum of `finrank` over `j ∈ J` and `s ∈ S j`!
  let dimW : ℕ → ℕ := fun j => Module.finrank (ZMod 2) ↥(subspaceW (L j).dim m)
  let B : ∀ n : ℕ, (Fin n → W9) → ℝ := fun n w =>
    ∑ j ∈ J, ((dimW j + 1 : ℕ) : ℝ) * Real.log 2 *
      ∑ s ∈ S j, (Module.finrank (ZMod 2)
        ↥(⨆ t : Fin n, ((Wroot j).map (combLinear (L j) (reachG j s)).toLinearMap).map
          (combLinear (L j) (finWalkPos w t.val)).toLinearMap) : ℝ)
  have hB0 : ∀ n w, 0 ≤ B n w := fun n w =>
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hfinrank_single_le : ∀ (j n : ℕ) (w : Fin n → W9) (s : CombSite (L j).comb),
      (Module.finrank (ZMod 2)
        ↥(⨆ t : Fin n, ((Wroot j).map (combLinear (L j) (reachG j s)).toLinearMap).map
          (combLinear (L j) (finWalkPos w t.val)).toLinearMap) : ℝ) ≤ (n : ℝ) * (dimW j : ℝ) := by
    intro j n w s
    haveI : FiniteDimensional (ZMod 2) ↥(subspaceW (L j).dim m) := subspaceW_finDim (L j).dim m
    haveI : FiniteDimensional (ZMod 2) ↥(Wroot j) := Module.Finite.map _ _
    have h1 : Module.finrank (ZMod 2)
        ↥(⨆ t : Fin n, ((Wroot j).map (combLinear (L j) (reachG j s)).toLinearMap).map
          (combLinear (L j) (finWalkPos w t.val)).toLinearMap) ≤
        ∑ t : Fin n, Module.finrank (ZMod 2)
          ↥(((Wroot j).map (combLinear (L j) (reachG j s)).toLinearMap).map
            (combLinear (L j) (finWalkPos w t.val)).toLinearMap) := by
      rw [iSup_fin_eq_sup]
      exact finrank_finset_sup_le Finset.univ _ (fun _ _ => Module.Finite.map _ _)
    have h2 : ∀ t : Fin n, Module.finrank (ZMod 2)
        ↥(((Wroot j).map (combLinear (L j) (reachG j s)).toLinearMap).map
          (combLinear (L j) (finWalkPos w t.val)).toLinearMap) ≤ dimW j := fun t => by
      calc _ ≤ Module.finrank (ZMod 2) ↥((Wroot j).map (combLinear (L j) (reachG j s)).toLinearMap) :=
            Submodule.finrank_map_le _ _
        _ ≤ Module.finrank (ZMod 2) ↥(Wroot j) := Submodule.finrank_map_le _ _
        _ ≤ dimW j := Submodule.finrank_map_le _ _
    have h3 : Module.finrank (ZMod 2)
        ↥(⨆ t : Fin n, ((Wroot j).map (combLinear (L j) (reachG j s)).toLinearMap).map
          (combLinear (L j) (finWalkPos w t.val)).toLinearMap) ≤ n * dimW j :=
      h1.trans ((Finset.sum_le_sum fun t _ => h2 t).trans (by simp))
    exact_mod_cast h3
  have hB_bdd : ∀ n, ∃ M : ℝ, ∀ w, B n w ≤ M := fun n => by
    refine ⟨∑ j ∈ J, ((dimW j + 1 : ℕ) : ℝ) * Real.log 2 * (((S j).card : ℝ) * ((n : ℝ) * (dimW j : ℝ))), fun w => ?_⟩
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ s ∈ S j, _ ≤ ∑ _s ∈ S j, ((n : ℝ) * (dimW j : ℝ)) :=
          Finset.sum_le_sum fun s _ => hfinrank_single_le j n w s
      _ = ((S j).card : ℝ) * ((n : ℝ) * (dimW j : ℝ)) := by simp
  have hB_card : ∀ n (w : Fin n → W9), ∃ S_out : Finset (W9 ⧸ walksKernel' L),
      (∀ v : Fin n → W9,
        (∀ t : Fin n, v t = w t ∨ (w t = 1 ∧ v t = u) ∨ (w t = u ∧ v t = 1)) →
        q (finWalkPos v n) ∈ S_out) ∧
      Real.log (S_out.card : ℝ) ≤ B n w := by
    intro n w
    let Tset : ∀ j : ℕ, Finset (CombSite (L j).comb) := fun j =>
      (S j).biUnion fun s => Finset.image (fun t : Fin n => combSitePerm (L j).comb (finWalkPos w t.val) s) Finset.univ
    -- Work in `H_W9 := Subgroup.closure { X_t * u * X_t⁻¹ : t : Fin n } ≤ W9`
    let H_W9 : Subgroup W9 := Subgroup.closure
      { g : W9 | ∃ t : Fin n, g = finWalkPos w t.val * u * (finWalkPos w t.val)⁻¹ }
    -- Every `g ∈ H_W9` satisfies our 5 invariants on every `j`!
    have hH_prop : ∀ g ∈ H_W9,
        (∀ j, combSitePerm (L j).comb g = 1) ∧
        (∀ j, j ∉ J → combAction (L j) g = 1) ∧
        (∀ j ∈ J, ∀ y ∉ Tset j, ∀ f : CombFibre (L j), combAction (L j) g f y = f y) ∧
        (∀ j ∈ J, combAction (L j) g 0 ∈ Vwalk j n w) ∧
        (∀ j ∈ J, ∀ f : CombFibre (L j), combLinear (L j) g f - f ∈ Vwalk j n w) ∧
        (∀ j ∈ J, ∀ f : CombFibre (L j), (∀ z, f z ∈ subspaceDgt (L j).dim m) → combLinear (L j) g f = f) := by
      intro g hg
      refine Subgroup.closure_induction
        (p := fun g _ =>
          (∀ j, combSitePerm (L j).comb g = 1) ∧
          (∀ j, j ∉ J → combAction (L j) g = 1) ∧
          (∀ j ∈ J, ∀ y ∉ Tset j, ∀ f : CombFibre (L j), combAction (L j) g f y = f y) ∧
          (∀ j ∈ J, combAction (L j) g 0 ∈ Vwalk j n w) ∧
          (∀ j ∈ J, ∀ f : CombFibre (L j), combLinear (L j) g f - f ∈ Vwalk j n w) ∧
          (∀ j ∈ J, ∀ f : CombFibre (L j), (∀ z, f z ∈ subspaceDgt (L j).dim m) → combLinear (L j) g f = f))
        ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨t, rfl⟩
        set X := finWalkPos w t.val
        have hsite : ∀ j, combSitePerm (L j).comb (X * u * X⁻¹) = 1 := fun j => by simp [hu.1 j]
        have houtJ : ∀ j, j ∉ J → combAction (L j) (X * u * X⁻¹) = 1 := fun j hj => by
          have hu1 : combAction (L j) u = 1 := not_not.mp fun h => hj (hu.2.1.mem_toFinset.mpr h)
          simp [hu1]
        have houtT : ∀ j ∈ J, ∀ y ∉ Tset j, ∀ f : CombFibre (L j),
            combAction (L j) (X * u * X⁻¹) f y = f y := by
          intro j _ y hy f
          have hpre : (combSitePerm (L j).comb X)⁻¹ y ∉ S j := fun hmem => hy
            (Finset.mem_biUnion.mpr ⟨_, hmem, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, by rw [Equiv.Perm.inv_def]; exact Equiv.apply_symm_apply _ y⟩⟩)
          have hfix_u : ∀ h, combAction (L j) u h ((combSitePerm (L j).comb X)⁻¹ y) =
              h ((combSitePerm (L j).comb X)⁻¹ y) := fun h =>
            not_not.mp fun hne => hpre ((hu.2.2 j).mem_toFinset.mpr ⟨h, hne⟩)
          -- Same site-locality argument as `walksK1_normal`
          have hdep : ∀ (h₁ h₂ : CombFibre (L j)),
              h₁ ((combSitePerm (L j).comb X)⁻¹ y) = h₂ ((combSitePerm (L j).comb X)⁻¹ y) →
              combAction (L j) X h₁ y = combAction (L j) X h₂ y := by
            intro h₁ h₂ heq
            have h1 := combAction_affine (L j) X h₂ (h₁ - h₂)
            rw [add_sub_cancel] at h1
            have hdiff : combAction (L j) X h₁ y - combAction (L j) X h₂ y =
                combLinear (L j) X (h₁ - h₂) y := by rw [h1, Finsupp.add_apply]; abel
            suffices combLinear (L j) X (h₁ - h₂) y = 0 by exact sub_eq_zero.mp (hdiff.trans this)
            have hword : ∀ (w' : List (Fin 9)) (d : CombFibre (L j)) (z : CombSite (L j).comb),
                d (((w'.map (combGenPerm (L j).comb)).prod)⁻¹ z) = 0 →
                (w'.map (combLinearGen (L j))).prod d z = 0 := by
              intro w'
              induction w' with
              | nil => intro d z hz; exact hz
              | cons a w' ih =>
                intro d z hz
                simp only [List.map_cons, List.prod_cons, LinearEquiv.mul_apply, mul_inv_rev,
                  Equiv.Perm.mul_apply] at hz ⊢
                change combFibreLinearGenFun (L j) a ((w'.map (combLinearGen (L j))).prod d) z = 0
                unfold combFibreLinearGenFun
                split_ifs with h8 h7
                · have hs : combGenPerm (L j).comb a = 1 := by
                    ext x; change combGenSiteFun (L j).comb a x = x
                    have : a = 8 := Fin.ext h8; subst this; cases x <;> rfl
                  rw [hs, inv_one, Equiv.Perm.coe_one, id_eq] at hz; exact ih d z hz
                · rw [combTipAction_apply]
                  have hs : combGenPerm (L j).comb a = 1 := by
                    ext x; change combGenSiteFun (L j).comb a x = x
                    have : a = 7 := Fin.ext h7; subst this; cases x <;> rfl
                  rw [hs, inv_one, Equiv.Perm.coe_one, id_eq] at hz; rw [ih d z hz, map_zero]
                · simp only [Finsupp.equivMapDomain_apply]; exact ih d _ hz
            exact hword X.word (h₁ - h₂) y (by
              change h₁ ((combSitePerm (L j).comb X)⁻¹ y) - h₂ ((combSitePerm (L j).comb X)⁻¹ y) = 0
              rw [heq, sub_self])
          rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
          rw [hdep _ _ (hfix_u _), ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
        have hlin_u : ∀ j ∈ J, ∀ h : CombFibre (L j),
            combLinear (L j) u h - h ∈ ⨆ s ∈ S j, (subspaceW (L j).dim m).map (Finsupp.lsingle s) := by
          intro j hj h
          have hsupp : ∀ y ∉ S j, (combLinear (L j) u h - h) y = 0 := by
            intro y hy
            have hfix : ∀ f, combAction (L j) u f y = f y := fun f =>
              not_not.mp fun hne => hy ((hu.2.2 j).mem_toFinset.mpr ⟨f, hne⟩)
            have haff := combAction_affine (L j) u 0 h
            rw [zero_add] at haff
            have h1 : combAction (L j) u h y = combAction (L j) u 0 y + combLinear (L j) u h y := by
              rw [haff, Finsupp.add_apply]
            rw [hfix h, hfix 0, Finsupp.zero_apply, zero_add] at h1
            rw [Finsupp.sub_apply, ← h1, sub_self]
          have hsum : combLinear (L j) u h - h = ∑ s ∈ S j, Finsupp.single s ((combLinear (L j) u h - h) s) := by
            apply Finsupp.ext; intro y
            rw [finsupp_finset_sum_apply]
            by_cases hy : y ∈ S j
            · rw [Finset.sum_eq_single y (fun s _ hne => Finsupp.single_eq_of_ne hne.symm) (fun h => absurd hy h),
                Finsupp.single_eq_same]
            · rw [hsupp y hy]; symm
              refine Finset.sum_eq_zero fun s hs => Finsupp.single_eq_of_ne (fun h => hy (h ▸ hs))
          rw [hsum]
          refine Submodule.sum_mem _ fun s hs => Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs ?_)
          refine ⟨(combLinear (L j) u h - h) s, ?_, rfl⟩
          -- Split `h s = projW m (h s) + (h s - projW m (h s))`!
          rw [Finsupp.sub_apply, combLinear_apply_site_fixed (L j) u (hu.1 j) h s]
          have hmfj : mf j ≤ m := hmf_le j hj
          have hsplit : h s = projW (L j).dim m (h s) + (h s - projW (L j).dim m (h s)) := by abel
          have hsingle_split : Finsupp.single s (h s) =
              Finsupp.single s (projW (L j).dim m (h s)) +
              Finsupp.single s (h s - projW (L j).dim m (h s)) := by
            rw [← Finsupp.single_add, ← hsplit]
          rw [hsingle_split, map_add, Finsupp.add_apply]
          have hdgt : combLinear (L j) u (Finsupp.single s (h s - projW (L j).dim m (h s))) s =
              h s - projW (L j).dim m (h s) := by
            have h1 := (hmf j).2.1 s hs (Finsupp.single s (h s - projW (L j).dim m (h s))) (fun z => by
              by_cases hz : z = s
              · subst hz; simp only [Finsupp.single_eq_same]
                intro k hk; exact sub_projW_mem_Dgt (L j).dim m (h z) k (by omega)
              · rw [Finsupp.single_eq_of_ne hz]; exact Submodule.zero_mem _)
            have huinv : combSitePerm (L j).comb u⁻¹ s = s := by simp [hu.1 j]
            rw [huinv, Finsupp.single_eq_same] at h1
            exact h1
          have hW : combLinear (L j) u (Finsupp.single s (projW (L j).dim m (h s))) s ∈ subspaceW (L j).dim m := by
            have huinv : combSitePerm (L j).comb u⁻¹ s = s := by simp [hu.1 j]
            have h1 := (hmf j).2.2 s hs (projW (L j).dim (mf j) (projW (L j).dim m (h s)))
              (projW_mem_W (L j).dim (mf j) _)
            have h2 := (hmf j).2.1 s hs
              (Finsupp.single s (projW (L j).dim m (h s) - projW (L j).dim (mf j) (projW (L j).dim m (h s))))
              (fun z => by
                by_cases hz : z = s
                · subst hz; simp only [Finsupp.single_eq_same]
                  exact sub_projW_mem_Dgt (L j).dim (mf j) _
                · rw [Finsupp.single_eq_of_ne hz]; exact Submodule.zero_mem _)
            rw [huinv] at h1 h2
            rw [Finsupp.single_eq_same] at h2
            have hsp2 : Finsupp.single s (projW (L j).dim m (h s)) =
                Finsupp.single s (projW (L j).dim (mf j) (projW (L j).dim m (h s))) +
                Finsupp.single s (projW (L j).dim m (h s) - projW (L j).dim (mf j) (projW (L j).dim m (h s))) := by
              rw [← Finsupp.single_add]; congr 1; abel
            rw [hsp2, map_add, Finsupp.add_apply, h2]
            refine Submodule.add_mem _ (fun k hk => h1 k (by omega))
              (Submodule.sub_mem _ (projW_mem_W (L j).dim m (h s))
                (fun k hk => projW_mem_W (L j).dim (mf j) _ k (by omega)))
          rw [hdgt]
          have hrew : combLinear (L j) u (Finsupp.single s (projW (L j).dim m (h s))) s +
              (h s - projW (L j).dim m (h s)) - h s =
              combLinear (L j) u (Finsupp.single s (projW (L j).dim m (h s))) s -
              projW (L j).dim m (h s) := by abel
          rw [hrew]
          exact Submodule.sub_mem _ hW (projW_mem_W (L j).dim m (h s))
        have hlin_conj : ∀ j ∈ J, ∀ f : CombFibre (L j),
            combLinear (L j) (X * u * X⁻¹) f - f ∈ Vwalk j n w := by
          intro j hj f
          have hrew : combLinear (L j) (X * u * X⁻¹) f - f =
              combLinear (L j) X (combLinear (L j) u (combLinear (L j) X⁻¹ f) - combLinear (L j) X⁻¹ f) := by
            rw [map_sub]
            congr 1
            · simp [map_mul]
            · rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
          rw [hrew]
          have hmem := hlin_u j hj (combLinear (L j) X⁻¹ f)
          have hmap : (⨆ s ∈ S j, (subspaceW (L j).dim m).map (Finsupp.lsingle s)).map
              (combLinear (L j) X).toLinearMap ≤ Vwalk j n w := by
            rw [Submodule.map_iSup]
            refine iSup_le fun s => ?_
            rw [Submodule.map_iSup]
            refine iSup_le fun hs => ?_
            rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
            exact hVwalk_single j n w s hs t d hd
          exact hmap ⟨_, hmem, rfl⟩
        have htr_u : ∀ j ∈ J, combAction (L j) u 0 ∈ ⨆ s ∈ S j, (subspaceW (L j).dim m).map (Finsupp.lsingle s) := by
          intro j hj
          have hmfj : mf j ≤ m := hmf_le j hj
          have hsupp : ∀ y ∉ S j, combAction (L j) u 0 y = 0 := fun y hy =>
            not_not.mp fun hne => hy ((hu.2.2 j).mem_toFinset.mpr ⟨0, hne⟩)
          have hsum : combAction (L j) u 0 = ∑ s ∈ S j, Finsupp.single s (combAction (L j) u 0 s) := by
            apply Finsupp.ext; intro y
            rw [finsupp_finset_sum_apply]
            by_cases hy : y ∈ S j
            · rw [Finset.sum_eq_single y (fun s _ hne => Finsupp.single_eq_of_ne hne.symm) (fun h => absurd hy h),
                Finsupp.single_eq_same]
            · rw [hsupp y hy]; symm
              refine Finset.sum_eq_zero fun s hs => Finsupp.single_eq_of_ne (fun h => hy (h ▸ hs))
          rw [hsum]
          refine Submodule.sum_mem _ fun s hs => Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs ?_)
          exact ⟨combAction (L j) u 0 s, fun k hk => (hmf j).1 s hs k (by omega), rfl⟩
        have htr_conj : ∀ j ∈ J, combAction (L j) (X * u * X⁻¹) 0 ∈ Vwalk j n w := by
          intro j hj
          -- `A(X * u * X⁻¹)(0) = A(X)(0) + M_X(A(u)(0)) + M_X M_u (M_X⁻¹ (-A(X)(0)))`
          -- In char 2, `-v = v`, so `A(X)(0) + M_X M_u M_X⁻¹ (A(X)(0)) = (M_{X u X⁻¹} - id)(A(X)(0))`!
          have hinv0 : combAction (L j) X⁻¹ 0 = -(combLinear (L j) X⁻¹ (combAction (L j) X 0)) := by
            have h1 := combAction_affine (L j) X⁻¹ (combAction (L j) X 0) (-(combAction (L j) X 0))
            rw [add_neg_cancel, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
              Equiv.Perm.coe_one, id_eq, zero_add, map_neg] at h1
            exact h1
          have hexp : combAction (L j) (X * u * X⁻¹) 0 =
              combLinear (L j) X (combAction (L j) u 0) -
              (combLinear (L j) (X * u * X⁻¹) (combAction (L j) X 0) - combAction (L j) X 0) := by
            rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv0]
            have h1 := combAction_affine (L j) u 0 (-(combLinear (L j) X⁻¹ (combAction (L j) X 0)))
            rw [zero_add] at h1; rw [h1]
            have h2 := combAction_affine (L j) X 0 (combAction (L j) u 0 + combLinear (L j) u (-(combLinear (L j) X⁻¹ (combAction (L j) X 0))))
            rw [zero_add] at h2; rw [h2, map_add, map_neg, map_neg]
            have h3 : combLinear (L j) (X * u * X⁻¹) (combAction (L j) X 0) =
                combLinear (L j) X (combLinear (L j) u (combLinear (L j) X⁻¹ (combAction (L j) X 0))) := by
              simp [map_mul]
            rw [h3]; abel
          rw [hexp]
          have hmap : (⨆ s ∈ S j, (subspaceW (L j).dim m).map (Finsupp.lsingle s)).map
              (combLinear (L j) X).toLinearMap ≤ Vwalk j n w := by
            rw [Submodule.map_iSup]
            refine iSup_le fun s => ?_
            rw [Submodule.map_iSup]
            refine iSup_le fun hs => ?_
            rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
            exact hVwalk_single j n w s hs t d hd
          exact Submodule.sub_mem _ (hmap ⟨_, htr_u j hj, rfl⟩) (hlin_conj j hj _)
        have hdgt_conj : ∀ j ∈ J, ∀ f : CombFibre (L j),
            (∀ z, f z ∈ subspaceDgt (L j).dim m) → combLinear (L j) (X * u * X⁻¹) f = f := by
          intro j hj f hf
          have hmfj : mf j ≤ m := hmf_le j hj
          have hpre : ∀ z, combLinear (L j) X⁻¹ f z ∈ subspaceDgt (L j).dim m :=
            combLinear_preserves_Dgt (L j) X⁻¹ m f hf
          have hu_fix : combLinear (L j) u (combLinear (L j) X⁻¹ f) = combLinear (L j) X⁻¹ f := by
            apply Finsupp.ext; intro y
            by_cases hy : y ∈ S j
            · have h1 := (hmf j).2.1 y hy (combLinear (L j) X⁻¹ f) (fun z k hk => hpre z k (by omega))
              have huinv : combSitePerm (L j).comb u⁻¹ y = y := by simp [hu.1 j]
              rwa [huinv] at h1
            · have hfix : ∀ g, combAction (L j) u g y = g y := fun g =>
                not_not.mp fun hne => hy ((hu.2.2 j).mem_toFinset.mpr ⟨g, hne⟩)
              have haff := combAction_affine (L j) u 0 (combLinear (L j) X⁻¹ f)
              rw [zero_add] at haff
              have h1 : combAction (L j) u (combLinear (L j) X⁻¹ f) y =
                  combAction (L j) u 0 y + combLinear (L j) u (combLinear (L j) X⁻¹ f) y := by
                rw [haff, Finsupp.add_apply]
              rw [hfix _, hfix 0, Finsupp.zero_apply, zero_add] at h1
              exact h1.symm
          rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hu_fix,
            ← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
        exact ⟨hsite, houtJ, houtT, htr_conj, hlin_conj, hdgt_conj⟩
      · exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => Submodule.zero_mem _,
          fun _ _ _ => by simp, fun _ _ _ _ => rfl⟩
      · rintro a b _ _ ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩
        refine ⟨fun j => by simp [ha1 j, hb1 j], fun j hj => by simp [ha2 j hj, hb2 j hj],
          fun j hj y hy f => by rw [map_mul, Equiv.Perm.mul_apply, ha3 j hj y hy _, hb3 j hj y hy f],
          fun j hj => ?_, fun j hj f => ?_, fun j hj f hf => ?_⟩
        · rw [map_mul, Equiv.Perm.mul_apply]
          have h1 := combAction_affine (L j) a 0 (combAction (L j) b 0)
          rw [zero_add] at h1; rw [h1]
          have h2 : combLinear (L j) a (combAction (L j) b 0) =
              (combLinear (L j) a (combAction (L j) b 0) - combAction (L j) b 0) + combAction (L j) b 0 := by abel
          rw [h2]
          exact Submodule.add_mem _ (ha4 j hj) (Submodule.add_mem _ (ha5 j hj _) (hb4 j hj))
        · rw [map_mul, LinearEquiv.mul_apply]
          have hrew : combLinear (L j) a (combLinear (L j) b f) - f =
              (combLinear (L j) a (combLinear (L j) b f) - combLinear (L j) b f) +
              (combLinear (L j) b f - f) := by abel
          rw [hrew]
          exact Submodule.add_mem _ (ha5 j hj _) (hb5 j hj f)
        · rw [map_mul, LinearEquiv.mul_apply, hb6 j hj f hf, ha6 j hj f hf]
      · rintro a _ ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩
        refine ⟨fun j => by simp [ha1 j], fun j hj => by simp [ha2 j hj],
          fun j hj y hy f => ?_, fun j hj => ?_, fun j hj f => ?_, fun j hj f hf => ?_⟩
        · have h1 := ha3 j hj y hy (combAction (L j) a⁻¹ f)
          rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.coe_one, id_eq] at h1
          exact h1.symm
        · have h1 := combAction_affine (L j) a 0 (combAction (L j) a⁻¹ 0)
          rw [zero_add, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
            Equiv.Perm.coe_one, id_eq] at h1
          have hrew : combAction (L j) a⁻¹ 0 =
              -(combAction (L j) a 0 + (combLinear (L j) a (combAction (L j) a⁻¹ 0) - combAction (L j) a⁻¹ 0)) := by
            calc combAction (L j) a⁻¹ 0
                = (combAction (L j) a 0 + combLinear (L j) a (combAction (L j) a⁻¹ 0)) -
                    (combAction (L j) a 0 + (combLinear (L j) a (combAction (L j) a⁻¹ 0) - combAction (L j) a⁻¹ 0)) := by abel
              _ = 0 - _ := by rw [← h1]
              _ = _ := zero_sub _
          rw [hrew]
          exact Submodule.neg_mem _ (Submodule.add_mem _ (ha4 j hj) (ha5 j hj _))
        · have hrew : combLinear (L j) a⁻¹ f - f =
              -(combLinear (L j) a (combLinear (L j) a⁻¹ f) - combLinear (L j) a⁻¹ f) := by
            rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; simp
          rw [hrew]; exact Submodule.neg_mem _ (ha5 j hj _)
        · have h1 := ha6 j hj f hf
          have := congrArg (combLinear (L j) a⁻¹) h1
          simpa [← LinearEquiv.mul_apply, ← map_mul] using this.symm
    -- Now embed `q '' H_W9` injectively into `Π (j : J) (y : Tset j), V_y × (W_m →ₗ[ZMod 2] V_y)`!
    let Vy : ∀ (j : ℕ), CombSite (L j).comb → Submodule (ZMod 2) (GradedF2 (L j).dim) := fun j y =>
      (Vwalk j n w).comap (Finsupp.lsingle y)
    let Code := Π (j : ↥J) (y : ↥(Tset j.val)),
      ↥(Vy j.val y.val) × (↥(subspaceW (L j.val).dim m) →ₗ[ZMod 2] ↥(Vy j.val y.val))
    let encodeW9 : ↥H_W9 → Code := fun g j y =>
      (⟨combAction (L j.val) g.val 0 y.val,
        hVwalk_proj j.val n w _ ((hH_prop g.val g.property).2.2.2.1 j.val j.property) y.val⟩,
       { toFun := fun d =>
          ⟨(combLinear (L j.val) g.val (Finsupp.single y.val d.val) - Finsupp.single y.val d.val) y.val,
           hVwalk_proj j.val n w _ ((hH_prop g.val g.property).2.2.2.2.1 j.val j.property _) y.val⟩
         map_add' := fun d₁ d₂ => by
           apply Subtype.ext; simp [Finsupp.single_add, map_add]; abel
         map_smul' := fun c d => by
           apply Subtype.ext; simp [← Finsupp.smul_single, map_smul, smul_sub] })
    -- If `encodeW9 g₁ = encodeW9 g₂`, then `q g₁.val = q g₂.val`!
    have hcode_ker : ∀ g₁ g₂ : ↥H_W9, encodeW9 g₁ = encodeW9 g₂ → q g₁.val = q g₂.val := by
      intro g₁ g₂ heq
      apply QuotientGroup.eq.mpr
      refine Subgroup.mem_iInf.mpr fun j => ?_
      change combAction (L j) (g₁.val⁻¹ * g₂.val) = 1
      have h1 := hH_prop g₁.val g₁.property
      have h2 := hH_prop g₂.val g₂.property
      suffices combAction (L j) g₁.val = combAction (L j) g₂.val by
        rw [map_mul, map_inv, this, inv_mul_cancel]
      by_cases hj : j ∈ J
      · apply Equiv.ext; intro f; apply Finsupp.ext; intro y
        by_cases hy : y ∈ Tset j
        · have haff1 := combAction_affine (L j) g₁.val 0 f
          have haff2 := combAction_affine (L j) g₂.val 0 f
          rw [zero_add] at haff1 haff2
          rw [haff1, haff2, Finsupp.add_apply, Finsupp.add_apply]
          have h0eq : combAction (L j) g₁.val 0 y = combAction (L j) g₂.val 0 y := by
            have := congrArg (fun c : Code => (c ⟨j, hj⟩ ⟨y, hy⟩).1.val) heq
            exact this
          rw [h0eq]; congr 1
          rw [combLinear_apply_site_fixed (L j) g₁.val (h1.1 j) f y,
            combLinear_apply_site_fixed (L j) g₂.val (h2.1 j) f y]
          have hsp : Finsupp.single y (f y) =
              Finsupp.single y (projW (L j).dim m (f y)) +
              Finsupp.single y (f y - projW (L j).dim m (f y)) := by
            rw [← Finsupp.single_add]; congr 1; abel
          rw [hsp, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply]
          have hdgt1 : combLinear (L j) g₁.val (Finsupp.single y (f y - projW (L j).dim m (f y))) =
              Finsupp.single y (f y - projW (L j).dim m (f y)) :=
            h1.2.2.2.2.2 j hj _ (fun z => by
              by_cases hz : z = y
              · subst hz; simpa using sub_projW_mem_Dgt (L j).dim m (f z)
              · simp [Finsupp.single_eq_of_ne hz])
          have hdgt2 : combLinear (L j) g₂.val (Finsupp.single y (f y - projW (L j).dim m (f y))) =
              Finsupp.single y (f y - projW (L j).dim m (f y)) :=
            h2.2.2.2.2.2 j hj _ (fun z => by
              by_cases hz : z = y
              · subst hz; simpa using sub_projW_mem_Dgt (L j).dim m (f z)
              · simp [Finsupp.single_eq_of_ne hz])
          rw [hdgt1, hdgt2]; congr 1
          have hlineq : (combLinear (L j) g₁.val (Finsupp.single y (projW (L j).dim m (f y))) -
                Finsupp.single y (projW (L j).dim m (f y))) y =
              (combLinear (L j) g₂.val (Finsupp.single y (projW (L j).dim m (f y))) -
                Finsupp.single y (projW (L j).dim m (f y))) y := by
            have := congrArg (fun c : Code => ((c ⟨j, hj⟩ ⟨y, hy⟩).2
              ⟨projW (L j).dim m (f y), projW_mem_W (L j).dim m (f y)⟩).val) heq
            exact this
          simp only [Finsupp.sub_apply] at hlineq
          exact sub_left_inj.mp hlineq
        · exact (h1.2.2.1 j hj y hy f).trans (h2.2.2.1 j hj y hy f).symm
      · rw [h1.2.1 j hj, h2.2.1 j hj]
    -- Establish finiteness & cardinality of `Code`!
    haveI : ∀ j : ℕ, FiniteDimensional (ZMod 2) ↥(subspaceW (L j).dim m) :=
      fun j => subspaceW_finDim (L j).dim m
    haveI : ∀ j : ℕ, FiniteDimensional (ZMod 2) ↥(Vwalk j n w) :=
      fun j => hVwalk_fd j n w
    haveI : ∀ (j : ℕ) (y : CombSite (L j).comb), FiniteDimensional (ZMod 2) ↥(Vy j y) := fun j y => by
      let emb : ↥(Vy j y) →ₗ[ZMod 2] ↥(Vwalk j n w) :=
        { toFun := fun x => ⟨Finsupp.single y x.val, x.property⟩
          map_add' := fun a b => Subtype.ext (Finsupp.single_add _ _ _)
          map_smul' := fun c a => Subtype.ext (Finsupp.smul_single c y a.val).symm }
      exact FiniteDimensional.of_injective emb (fun a b h =>
        Subtype.ext (Finsupp.single_injective y (congrArg Subtype.val h)))
    haveI : ∀ (j : ℕ) (y : CombSite (L j).comb), Finite ↥(Vy j y) :=
      fun _ _ => Module.finite_of_finite (ZMod 2)
    haveI : ∀ (j : ℕ) (y : CombSite (L j).comb), Fintype ↥(Vy j y) :=
      fun _ _ => Fintype.ofFinite _
    haveI : ∀ j : ℕ, Finite ↥(subspaceW (L j).dim m) :=
      fun _ => Module.finite_of_finite (ZMod 2)
    haveI : ∀ j : ℕ, Fintype ↥(subspaceW (L j).dim m) :=
      fun _ => Fintype.ofFinite _
    haveI : ∀ (j : ℕ) (y : CombSite (L j).comb),
        Finite (↥(subspaceW (L j).dim m) →ₗ[ZMod 2] ↥(Vy j y)) :=
      fun _ _ => Finite.of_injective DFunLike.coe DFunLike.coe_injective
    haveI : ∀ (j : ℕ) (y : CombSite (L j).comb),
        Fintype (↥(subspaceW (L j).dim m) →ₗ[ZMod 2] ↥(Vy j y)) :=
      fun _ _ => Fintype.ofFinite _
    haveI : Fintype Code := inferInstance
    let Hq : Finset (W9 ⧸ walksKernel' L) :=
      (Finset.univ : Finset Code).biUnion fun c =>
        if h : ∃ g : ↥H_W9, encodeW9 g = c then {q h.choose.val} else ∅
    let S_out : Finset (W9 ⧸ walksKernel' L) := Hq.image (fun x => x * q (finWalkPos w n))
    refine ⟨S_out, ?_, ?_⟩
    · intro v hv
      have hmem_q := finWalkPos_flip_mem_closure q u n w v hv
      -- Also `finWalkPos v n * (finWalkPos w n)⁻¹ ∈ H_W9` by `finWalkPos_flip_mem_closure (MonoidHom.id W9)`!
      have hmem_W9 : finWalkPos v n * (finWalkPos w n)⁻¹ ∈ H_W9 :=
        finWalkPos_flip_mem_closure (MonoidHom.id W9) u n w v hv
      let g : ↥H_W9 := ⟨finWalkPos v n * (finWalkPos w n)⁻¹, hmem_W9⟩
      have hq_in : q g.val ∈ Hq := by
        refine Finset.mem_biUnion.mpr ⟨encodeW9 g, Finset.mem_univ _, ?_⟩
        have hex : ∃ g' : ↥H_W9, encodeW9 g' = encodeW9 g := ⟨g, rfl⟩
        rw [dif_pos hex, Finset.mem_singleton]
        exact (hcode_ker hex.choose g hex.choose_spec).symm
      refine Finset.mem_image.mpr ⟨q g.val, hq_in, ?_⟩
      simp [g, map_mul, map_inv]
    · have hS_pos : (0 : ℝ) < (S_out.card : ℝ) := by
        refine Nat.cast_pos.mpr (Finset.card_pos.mpr ?_)
        have h1_in : q 1 ∈ Hq := by
          refine Finset.mem_biUnion.mpr ⟨encodeW9 ⟨1, Subgroup.one_mem H_W9⟩, Finset.mem_univ _, ?_⟩
          have hex : ∃ g' : ↥H_W9, encodeW9 g' = encodeW9 ⟨1, Subgroup.one_mem H_W9⟩ := ⟨⟨1, Subgroup.one_mem H_W9⟩, rfl⟩
          rw [dif_pos hex, Finset.mem_singleton]
          exact (hcode_ker hex.choose ⟨1, Subgroup.one_mem H_W9⟩ hex.choose_spec).symm
        exact ⟨_, Finset.mem_image_of_mem _ h1_in⟩
      have hHq_card : Hq.card ≤ Fintype.card Code := by
        calc Hq.card ≤ ∑ c : Code, (if h : ∃ g : ↥H_W9, encodeW9 g = c then ({q h.choose.val} : Finset _).card else 0) :=
              (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun c _ => by split_ifs <;> simp)
          _ ≤ ∑ _c : Code, 1 := Finset.sum_le_sum fun c _ => by split_ifs <;> simp
          _ = Fintype.card Code := by simp
      have hS_le : S_out.card ≤ Fintype.card Code := Finset.card_image_le.trans hHq_card
      have hCode_card_nat : Fintype.card Code ≤
          ∏ j ∈ J, ∏ y ∈ Tset j,
            2 ^ ((dimW j + 1) * Module.finrank (ZMod 2) ↥(Vy j y)) := by
        have hpi1 : Fintype.card Code = ∏ j : ↥J, Fintype.card (Π y : ↥(Tset j.val),
            ↥(Vy j.val y.val) × (↥(subspaceW (L j.val).dim m) →ₗ[ZMod 2] ↥(Vy j.val y.val))) := by
          convert Fintype.card_pi (α := fun j : ↥J => Π y : ↥(Tset j.val),
            ↥(Vy j.val y.val) × (↥(subspaceW (L j.val).dim m) →ₗ[ZMod 2] ↥(Vy j.val y.val)))
        rw [hpi1, Finset.prod_coe_sort J (fun j => Fintype.card (Π y : ↥(Tset j),
          ↥(Vy j y.val) × (↥(subspaceW (L j).dim m) →ₗ[ZMod 2] ↥(Vy j y.val))))]
        refine Finset.prod_le_prod' fun j _ => ?_
        have hpi2 : Fintype.card (Π y : ↥(Tset j),
            ↥(Vy j y.val) × (↥(subspaceW (L j).dim m) →ₗ[ZMod 2] ↥(Vy j y.val))) =
            ∏ y : ↥(Tset j), Fintype.card
              (↥(Vy j y.val) × (↥(subspaceW (L j).dim m) →ₗ[ZMod 2] ↥(Vy j y.val))) := by
          convert Fintype.card_pi (α := fun y : ↥(Tset j) =>
            ↥(Vy j y.val) × (↥(subspaceW (L j).dim m) →ₗ[ZMod 2] ↥(Vy j y.val)))
        rw [hpi2, Finset.prod_coe_sort (Tset j) (fun y => Fintype.card
          (↥(Vy j y) × (↥(subspaceW (L j).dim m) →ₗ[ZMod 2] ↥(Vy j y))))]
        refine Finset.prod_le_prod' fun y _ => ?_
        have hlin_card : Fintype.card (↥(subspaceW (L j).dim m) →ₗ[ZMod 2] ↥(Vy j y)) ≤
            (Fintype.card ↥(Vy j y)) ^ (dimW j) :=
          card_addHom_le_pow (V := ↥(subspaceW (L j).dim m)) (W := ↥(Vy j y))
            (↥(subspaceW (L j).dim m) →ₗ[ZMod 2] ↥(Vy j y)) DFunLike.coe
            DFunLike.coe_injective (fun f x y => map_add f x y) (fun f => map_zero f)
        calc Fintype.card (↥(Vy j y) × (↥(subspaceW (L j).dim m) →ₗ[ZMod 2] ↥(Vy j y)))
            = Fintype.card ↥(Vy j y) * Fintype.card (↥(subspaceW (L j).dim m) →ₗ[ZMod 2] ↥(Vy j y)) :=
              Fintype.card_prod _ _
          _ ≤ Fintype.card ↥(Vy j y) * (Fintype.card ↥(Vy j y)) ^ (dimW j) :=
              Nat.mul_le_mul_left _ hlin_card
          _ = 2 ^ ((dimW j + 1) * Module.finrank (ZMod 2) ↥(Vy j y)) := by
              rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(Vy j y)), ZMod.card,
                ← pow_mul, ← pow_add]
              congr 1; ring
      have hCode_card : (Fintype.card Code : ℝ) ≤
          ∏ j ∈ J, ∏ y ∈ Tset j,
            (2 : ℝ) ^ ((dimW j + 1) * Module.finrank (ZMod 2) ↥(Vy j y)) := by
        exact_mod_cast hCode_card_nat
      calc Real.log (S_out.card : ℝ)
          ≤ Real.log (Fintype.card Code : ℝ) := Real.log_le_log hS_pos (by exact_mod_cast hS_le)
        _ ≤ Real.log (∏ j ∈ J, ∏ y ∈ Tset j,
              (2 : ℝ) ^ ((dimW j + 1) * Module.finrank (ZMod 2) ↥(Vy j y))) :=
            Real.log_le_log (lt_of_lt_of_le hS_pos (by exact_mod_cast hS_le)) hCode_card
        _ = ∑ j ∈ J, ∑ y ∈ Tset j,
              ((dimW j + 1 : ℕ) : ℝ) * (Module.finrank (ZMod 2) ↥(Vy j y) : ℝ) * Real.log 2 := by
            rw [Real.log_prod fun _ _ => Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Real.log_prod fun _ _ => by positivity]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Real.log_pow]; push_cast; ring
        _ = ∑ j ∈ J, ((dimW j + 1 : ℕ) : ℝ) * Real.log 2 *
              ∑ y ∈ Tset j, (Module.finrank (ZMod 2) ↥(Vy j y) : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        _ ≤ ∑ j ∈ J, ((dimW j + 1 : ℕ) : ℝ) * Real.log 2 * (Module.finrank (ZMod 2) ↥(Vwalk j n w) : ℝ) := by
            refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (by positivity)
            haveI : FiniteDimensional (ZMod 2) ↥(Vwalk j n w) := hVwalk_fd j n w
            have hle := finrank_iSup_single_le (Tset j) (Vwalk j n w)
            exact_mod_cast hle
        _ ≤ B n w := by
            refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (by positivity)
            haveI : FiniteDimensional (ZMod 2) ↥(subspaceW (L j).dim m) := subspaceW_finDim (L j).dim m
            haveI : FiniteDimensional (ZMod 2) ↥(Wroot j) := Module.Finite.map _ _
            have hrew : Vwalk j n w = (S j).sup (fun s => ⨆ t : Fin n,
                ((Wroot j).map (combLinear (L j) (reachG j s)).toLinearMap).map
                  (combLinear (L j) (finWalkPos w t.val)).toLinearMap) := by
              rw [Finset.sup_eq_iSup]
            rw [hrew]
            have hsub := finrank_finset_sup_le (S j) (fun s => ⨆ t : Fin n,
                ((Wroot j).map (combLinear (L j) (reachG j s)).toLinearMap).map
                  (combLinear (L j) (finWalkPos w t.val)).toLinearMap) (fun s _ => by
                rw [iSup_fin_eq_sup]
                exact finiteDimensional_finset_sup Finset.univ _ (fun _ _ => Module.Finite.map _ _))
            exact_mod_cast hsub
  have hB_lim : Tendsto (fun n : ℕ =>
      (∫ ω, B n (fun t : Fin n => ω t.val) ∂(pathMeasure μ)) / (n : ℝ)) atTop (𝓝 0) := by
    -- Express `∫ B n / n` as a finite sum over `j ∈ J, s ∈ S j` of `((dimW j + 1) * log 2) * rate(j, m, reachG j s, n)`!
    have heq : ∀ n : ℕ,
        (∫ ω, B n (fun t : Fin n => ω t.val) ∂(pathMeasure μ)) / (n : ℝ) =
        ∑ j ∈ J, ((dimW j + 1 : ℕ) : ℝ) * Real.log 2 *
          ∑ s ∈ S j,
            (∫ ω, (Module.finrank (ZMod 2)
              ↥(⨆ t : Fin n, ((Wroot j).map (combLinear (L j) (reachG j s)).toLinearMap).map
                (combLinear (L j) (groupWalkPos ω t.val)).toLinearMap) : ℝ)
              ∂(pathMeasure μ)) / (n : ℝ) := by
      intro n
      obtain ⟨M, hM⟩ := hB_bdd n
      rw [pathMeasure_integral_fin (B n) (hB0 n) M hM]
      have hterm_int : ∀ (j : ℕ) (s : CombSite (L j).comb),
          (∑' w : Fin n → W9, probN μ n w *
            (Module.finrank (ZMod 2)
              ↥(⨆ t : Fin n, ((Wroot j).map (combLinear (L j) (reachG j s)).toLinearMap).map
                (combLinear (L j) (finWalkPos w t.val)).toLinearMap) : ℝ)) =
          ∫ ω, (Module.finrank (ZMod 2)
            ↥(⨆ t : Fin n, ((Wroot j).map (combLinear (L j) (reachG j s)).toLinearMap).map
              (combLinear (L j) (groupWalkPos ω t.val)).toLinearMap) : ℝ)
            ∂(pathMeasure μ) := by
        intro j s
        rw [← pathMeasure_integral_fin _ (fun _ => Nat.cast_nonneg _) ((n : ℝ) * (dimW j : ℝ))
          (fun w => hfinrank_single_le j n w s)]
        congr 1; funext ω
        exact congrArg (fun S : Submodule (ZMod 2) (CombFibre (L j)) => (Module.finrank (ZMod 2) ↥S : ℝ))
          (iSup_congr fun t => by rw [finWalkPos_eq_groupWalkPos ω t.val t.isLt.le])
      have hterm_summ : ∀ (j : ℕ) (s : CombSite (L j).comb),
          Summable (fun w : Fin n → W9 => probN μ n w *
            (Module.finrank (ZMod 2)
              ↥(⨆ t : Fin n, ((Wroot j).map (combLinear (L j) (reachG j s)).toLinearMap).map
                (combLinear (L j) (finWalkPos w t.val)).toLinearMap) : ℝ)) := fun j s =>
        Summable.of_nonneg_of_le (fun w => mul_nonneg (probN_nonneg μ n w) (Nat.cast_nonneg _))
          (fun w => mul_le_mul_of_nonneg_left (hfinrank_single_le j n w s) (probN_nonneg μ n w))
          ((probN_summable μ n).mul_right _)
      have hrew : (fun w : Fin n → W9 => probN μ n w * B n w) =
          fun w => ∑ j ∈ J, ((dimW j + 1 : ℕ) : ℝ) * Real.log 2 *
            ∑ s ∈ S j, probN μ n w *
              (Module.finrank (ZMod 2)
                ↥(⨆ t : Fin n, ((Wroot j).map (combLinear (L j) (reachG j s)).toLinearMap).map
                  (combLinear (L j) (finWalkPos w t.val)).toLinearMap) : ℝ) := by
        funext w; dsimp only [B]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, mul_comm (probN μ n w), mul_assoc, Finset.mul_sum]
      rw [hrew, Summable.tsum_finsetSum (fun j _ =>
        (summable_sum fun s _ => hterm_summ j s).mul_left _)]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tsum_mul_left, Summable.tsum_finsetSum (fun s _ => hterm_summ j s),
        mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun s _ => by rw [hterm_int j s]
    simp_rw [heq]
    refine tendsto_finset_sum_zero J _ fun j _ => ?_
    simpa only [mul_zero] using (tendsto_finset_sum_zero (S j) _ fun s _ => hsmall j m (reachG j s)).const_mul
      (((dimW j + 1 : ℕ) : ℝ) * Real.log 2)
  exact walks_remove_element q μ F C hC hF hfac u B hB0 hB_bdd hB_card hB_lim

/-! ### Part 5: Step B2 — Removal of `K₂` (`Fin`) via `walks_range_comb`, and Main Assembly -/

/-- Step B2: Every `u` trivial outside finitely many combs and finitely many sites on each comb
satisfies `F (x * u) = F x` once `F` is invariant under `walksK1 L`! -/
theorem walksK2_kill
    (L : ℕ → LabelledComb ℕ) (μ : ExpTailSymmetricLaw)
    (F : W9 → ℝ) (C : ℝ) (hC : ∀ x, |F x| ≤ C)
    (hF : IsWalkHarmonic (MonoidHom.id W9) μ F)
    (hK1 : ∀ x y : W9, x⁻¹ * y ∈ walksK1 L → F x = F y)
    (u : W9)
    (hJ : { j : ℕ | combAction (L j) u ≠ 1 }.Finite)
    (hS : ∀ j : ℕ, { y : CombSite (L j).comb | ∃ f, combAction (L j) u f y ≠ f y }.Finite) :
    ∀ x : W9, F (x * u) = F x := by
  classical
  letI : (walksK1 L).Normal := walksK1_normal L
  let q1 := QuotientGroup.mk' (walksK1 L)
  have hfac : ∀ x y : W9, q1 x = q1 y → F x = F y := fun x y hxy =>
    hK1 x y (QuotientGroup.eq.mp hxy)
  let J : Finset ℕ := hJ.toFinset
  let S : ∀ j : ℕ, Finset (CombSite (L j).comb) := fun j => (hS j).toFinset
  -- Note: if `y ∉ S j`, then `combSitePerm (L j).comb u y = y`!
  have hu_site_fix : ∀ (j : ℕ) (y : CombSite (L j).comb), y ∉ S j → combSitePerm (L j).comb u y = y := by
    intro j y hy
    by_contra hne
    have hfix : ∀ f, combAction (L j) u f y = f y := fun f =>
      not_not.mp fun h => hy ((hS j).mem_toFinset.mpr ⟨f, h⟩)
    -- Test on `f = Finsupp.single (combSitePerm u⁻¹ y) rootVec`!
    let z := (combSitePerm (L j).comb u)⁻¹ y
    have hzy : z ≠ y := fun heq => hne (by
      have := congrArg (combSitePerm (L j).comb u) heq
      simpa [z] using this.symm)
    have haff := combAction_affine (L j) u 0 (Finsupp.single z (L j).rootVec)
    rw [zero_add] at haff
    have hval := congrArg (fun g : CombFibre (L j) => g y) haff
    rw [Finsupp.add_apply, hfix _, hfix 0, Finsupp.zero_apply, zero_add,
      Finsupp.single_eq_of_ne hzy.symm] at hval
    obtain ⟨T, hT, _⟩ := combLinear_single (L j) u z
    rw [hT, show combSitePerm (L j).comb u z = y from by dsimp only [z]; rw [Equiv.Perm.inv_def]; exact Equiv.apply_symm_apply _ y,
      Finsupp.single_eq_same] at hval
    have hroot0 : (L j).rootVec = 0 := T.injective (by rw [map_zero]; exact hval.symm)
    exact (L j).rootVec_ne_zero hroot0
  have hu_site_outJ : ∀ j, j ∉ J → combSitePerm (L j).comb u = 1 := by
    intro j hj
    have hu1 : combAction (L j) u = 1 := not_not.mp fun h => hj (hJ.mem_toFinset.mpr h)
    ext y
    by_contra hne
    let z := (combSitePerm (L j).comb u)⁻¹ y
    have hzy : z ≠ y := fun heq => hne (by
      have := congrArg (combSitePerm (L j).comb u) heq; simpa [z] using this.symm)
    have haff := combAction_affine (L j) u 0 (Finsupp.single z (L j).rootVec)
    rw [zero_add, hu1] at haff
    have hval := congrArg (fun g : CombFibre (L j) => g y) haff
    simp only [Equiv.Perm.coe_one, id_eq, zero_add, Finsupp.single_eq_of_ne hzy.symm] at hval
    obtain ⟨T, hT, _⟩ := combLinear_single (L j) u z
    rw [hT, show combSitePerm (L j).comb u z = y from by dsimp only [z]; rw [Equiv.Perm.inv_def]; exact Equiv.apply_symm_apply _ y,
      Finsupp.single_eq_same] at hval
    exact (L j).rootVec_ne_zero (T.injective (by rw [map_zero]; exact hval.symm))
  let Tset : ∀ (n : ℕ) (w : Fin n → W9) (j : ℕ), Finset (CombSite (L j).comb) := fun n w j =>
    (S j).biUnion fun s => Finset.image (fun t : Fin n => combSitePerm (L j).comb (finWalkPos w t.val) s) Finset.univ
  let Smax : ℕ := J.sup (fun j => (S j).card)
  let B : ∀ n : ℕ, (Fin n → W9) → ℝ := fun n w =>
    ∑ j ∈ J, ((Tset n w j).card : ℝ) * Real.log ((Smax : ℝ) * (n : ℝ) + 1)
  have h1le : ∀ n : ℕ, (1 : ℝ) ≤ (Smax : ℝ) * (n : ℝ) + 1 := fun n => by
    have : (0 : ℝ) ≤ (Smax : ℝ) * (n : ℝ) := by positivity
    linarith
  have hB0 : ∀ n w, 0 ≤ B n w := fun n w =>
    Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (h1le n))
  have hT_le : ∀ n w j, j ∈ J → (Tset n w j).card ≤ Smax * n := by
    intro n w j hj
    have h1 : (Tset n w j).card ≤ (S j).card * n := by
      calc (Tset n w j).card
          ≤ ∑ s ∈ S j, (Finset.image (fun t : Fin n => combSitePerm (L j).comb (finWalkPos w t.val) s) Finset.univ).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ S j, n := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
        _ = (S j).card * n := by simp
    have h2 : (S j).card ≤ Smax := Finset.le_sup (f := fun k => (S k).card) hj
    exact h1.trans (Nat.mul_le_mul_right n h2)
  have hB_bdd : ∀ n, ∃ M : ℝ, ∀ w, B n w ≤ M := fun n => by
    refine ⟨(J.card : ℝ) * ((Smax * n : ℕ) : ℝ) * Real.log ((Smax : ℝ) * (n : ℝ) + 1), fun w => ?_⟩
    calc B n w ≤ ∑ _j ∈ J, ((Smax * n : ℕ) : ℝ) * Real.log ((Smax : ℝ) * (n : ℝ) + 1) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (by exact_mod_cast hT_le n w j hj)
            (Real.log_nonneg (h1le n))
      _ = _ := by simp [mul_assoc]
  have hB_card : ∀ n (w : Fin n → W9), ∃ S_out : Finset (W9 ⧸ walksK1 L),
      (∀ v : Fin n → W9,
        (∀ t : Fin n, v t = w t ∨ (w t = 1 ∧ v t = u) ∨ (w t = u ∧ v t = 1)) →
        q1 (finWalkPos v n) ∈ S_out) ∧
      Real.log (S_out.card : ℝ) ≤ B n w := by
    intro n w
    let H_W9 : Subgroup W9 := Subgroup.closure
      { g : W9 | ∃ t : Fin n, g = finWalkPos w t.val * u * (finWalkPos w t.val)⁻¹ }
    have hH_prop : ∀ g ∈ H_W9,
        (∀ j, j ∉ J → combAction (L j) g = 1) ∧
        (∀ j, { y : CombSite (L j).comb | ∃ f, combAction (L j) g f y ≠ f y }.Finite) ∧
        (∀ j, j ∉ J → combSitePerm (L j).comb g = 1) ∧
        (∀ j ∈ J, ∀ y ∉ Tset n w j, combSitePerm (L j).comb g y = y) := by
      intro g hg
      refine Subgroup.closure_induction
        (p := fun g _ =>
          (∀ j, j ∉ J → combAction (L j) g = 1) ∧
          (∀ j, { y : CombSite (L j).comb | ∃ f, combAction (L j) g f y ≠ f y }.Finite) ∧
          (∀ j, j ∉ J → combSitePerm (L j).comb g = 1) ∧
          (∀ j ∈ J, ∀ y ∉ Tset n w j, combSitePerm (L j).comb g y = y))
        ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨t, rfl⟩
        set X := finWalkPos w t.val
        refine ⟨fun j hj => ?_, fun j => ?_, fun j hj => by simp [hu_site_outJ j hj],
          fun j hj y hy => ?_⟩
        · have hu1 : combAction (L j) u = 1 := not_not.mp fun h => hj (hJ.mem_toFinset.mpr h)
          simp [hu1]
        · -- `g = X * u * X⁻¹` only changes fibres at sites in `combSitePerm X '' (S j)` (finite!)
          refine ((hS j).image (combSitePerm (L j).comb X)).subset fun y hy => ?_
          by_contra hnot
          obtain ⟨f, hf⟩ := hy
          have hpre : (combSitePerm (L j).comb X)⁻¹ y ∉ S j := fun hmem => hnot
            ⟨(combSitePerm (L j).comb X)⁻¹ y, (hS j).mem_toFinset.mp hmem, by rw [Equiv.Perm.inv_def]; exact Equiv.apply_symm_apply _ y⟩
          have hfix_u : ∀ h, combAction (L j) u h ((combSitePerm (L j).comb X)⁻¹ y) =
              h ((combSitePerm (L j).comb X)⁻¹ y) := fun h =>
            not_not.mp fun hne => hpre ((hS j).mem_toFinset.mpr ⟨h, hne⟩)
          have hdep : ∀ (h₁ h₂ : CombFibre (L j)),
              h₁ ((combSitePerm (L j).comb X)⁻¹ y) = h₂ ((combSitePerm (L j).comb X)⁻¹ y) →
              combAction (L j) X h₁ y = combAction (L j) X h₂ y := by
            intro h₁ h₂ heq
            have h1 := combAction_affine (L j) X h₂ (h₁ - h₂)
            rw [add_sub_cancel] at h1
            have hdiff : combAction (L j) X h₁ y - combAction (L j) X h₂ y =
                combLinear (L j) X (h₁ - h₂) y := by rw [h1, Finsupp.add_apply]; abel
            suffices combLinear (L j) X (h₁ - h₂) y = 0 by exact sub_eq_zero.mp (hdiff.trans this)
            have hword : ∀ (w' : List (Fin 9)) (d : CombFibre (L j)) (z : CombSite (L j).comb),
                d (((w'.map (combGenPerm (L j).comb)).prod)⁻¹ z) = 0 →
                (w'.map (combLinearGen (L j))).prod d z = 0 := by
              intro w'
              induction w' with
              | nil => intro d z hz; exact hz
              | cons a w' ih =>
                intro d z hz
                simp only [List.map_cons, List.prod_cons, LinearEquiv.mul_apply, mul_inv_rev,
                  Equiv.Perm.mul_apply] at hz ⊢
                change combFibreLinearGenFun (L j) a ((w'.map (combLinearGen (L j))).prod d) z = 0
                unfold combFibreLinearGenFun
                split_ifs with h8 h7
                · have hs : combGenPerm (L j).comb a = 1 := by
                    ext x; change combGenSiteFun (L j).comb a x = x
                    have : a = 8 := Fin.ext h8; subst this; cases x <;> rfl
                  rw [hs, inv_one, Equiv.Perm.coe_one, id_eq] at hz; exact ih d z hz
                · rw [combTipAction_apply]
                  have hs : combGenPerm (L j).comb a = 1 := by
                    ext x; change combGenSiteFun (L j).comb a x = x
                    have : a = 7 := Fin.ext h7; subst this; cases x <;> rfl
                  rw [hs, inv_one, Equiv.Perm.coe_one, id_eq] at hz; rw [ih d z hz, map_zero]
                · simp only [Finsupp.equivMapDomain_apply]; exact ih d _ hz
            exact hword X.word (h₁ - h₂) y (by
              change h₁ ((combSitePerm (L j).comb X)⁻¹ y) - h₂ ((combSitePerm (L j).comb X)⁻¹ y) = 0
              rw [heq, sub_self])
          apply hf
          rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            hdep _ _ (hfix_u _), ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
        · have hpre : (combSitePerm (L j).comb X)⁻¹ y ∉ S j := fun hmem => hy
            (Finset.mem_biUnion.mpr ⟨_, hmem, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, by rw [Equiv.Perm.inv_def]; exact Equiv.apply_symm_apply _ y⟩⟩)
          simp only [map_mul, map_inv, Equiv.Perm.mul_apply]
          rw [hu_site_fix j _ hpre, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      · exact ⟨fun _ _ => rfl, fun _ => by simp, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
      · rintro a b _ _ ⟨ha1, ha2, ha3, ha4⟩ ⟨hb1, hb2, hb3, hb4⟩
        refine ⟨fun j hj => by simp [ha1 j hj, hb1 j hj], fun j => ?_,
          fun j hj => by simp [ha3 j hj, hb3 j hj],
          fun j hj y hy => by simp only [map_mul, Equiv.Perm.mul_apply, hb4 j hj y hy, ha4 j hj y hy]⟩
        refine ((ha2 j).union (hb2 j)).subset fun y hy => ?_
        by_contra hnot; obtain ⟨f, hf⟩ := hy
        have h1 : ∀ h, combAction (L j) a h y = h y := fun h => not_not.mp fun hn => hnot (Or.inl ⟨h, hn⟩)
        have h2 : ∀ h, combAction (L j) b h y = h y := fun h => not_not.mp fun hn => hnot (Or.inr ⟨h, hn⟩)
        exact hf (by rw [map_mul, Equiv.Perm.mul_apply, h1, h2])
      · rintro a _ ⟨ha1, ha2, ha3, ha4⟩
        refine ⟨fun j hj => by simp [ha1 j hj], fun j => ?_,
          fun j hj => by simp [ha3 j hj], fun j hj y hy => ?_⟩
        · refine (ha2 j).subset fun y hy => ?_
          by_contra hnot; obtain ⟨f, hf⟩ := hy
          have h1 : ∀ h, combAction (L j) a h y = h y := fun h => not_not.mp fun hn => hnot ⟨h, hn⟩
          have heq := h1 (combAction (L j) a⁻¹ f)
          rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.coe_one, id_eq] at heq
          exact hf heq.symm
        · have h1 := ha4 j hj y hy
          have := congrArg (fun z => (combSitePerm (L j).comb a)⁻¹ z) h1
          simpa using this.symm
    let Code := Π j : ↥J, Equiv.Perm ↥(Tset n w j.val)
    let encodeW9 : ↥H_W9 → Code := fun g j =>
      Equiv.Perm.subtypePerm (combSitePerm (L j.val).comb g.val) (fun y => by
        constructor
        · intro hy; by_contra hnot
          have hfix := (hH_prop g.val g.property).2.2.2 j.val j.property y hnot
          rw [hfix] at hy
          exact hnot hy
        · intro hy; by_contra hnot
          have hinv := (hH_prop g.val⁻¹ (Subgroup.inv_mem H_W9 g.property)).2.2.2 j.val j.property _ hnot
          have heq : y = combSitePerm (L j.val).comb g.val y := by
            have : combSitePerm (L j.val).comb g.val⁻¹ (combSitePerm (L j.val).comb g.val y) = y := by
              rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
            exact this.symm.trans hinv
          exact hnot (heq ▸ hy))
    have hcode_ker : ∀ g₁ g₂ : ↥H_W9, encodeW9 g₁ = encodeW9 g₂ → q1 g₁.val = q1 g₂.val := by
      intro g₁ g₂ heq
      apply QuotientGroup.eq.mpr
      have h1 := hH_prop g₁.val g₁.property
      have h2 := hH_prop g₂.val g₂.property
      have hdiff := hH_prop (g₁.val⁻¹ * g₂.val) (Subgroup.mul_mem H_W9 (Subgroup.inv_mem H_W9 g₁.property) g₂.property)
      refine ⟨fun j => ?_, ?_, hdiff.2.1⟩
      · by_cases hj : j ∈ J
        · rw [map_mul, map_inv]
          suffices combSitePerm (L j).comb g₁.val = combSitePerm (L j).comb g₂.val by
            rw [this, inv_mul_cancel]
          ext y
          by_cases hy : y ∈ Tset n w j
          · exact congrArg (fun c : Code => (c ⟨j, hj⟩ ⟨y, hy⟩).val) heq
          · exact (h1.2.2.2 j hj y hy).trans (h2.2.2.2 j hj y hy).symm
        · rw [map_mul, map_inv, h1.2.2.1 j hj, h2.2.2.1 j hj, inv_one, one_mul]
      · refine J.finite_toSet.subset fun j hj => ?_
        by_contra hnot
        exact hj (hdiff.1 j hnot)
    let Hq : Finset (W9 ⧸ walksK1 L) :=
      (Finset.univ : Finset Code).biUnion fun c =>
        if h : ∃ g : ↥H_W9, encodeW9 g = c then {q1 h.choose.val} else ∅
    let S_out : Finset (W9 ⧸ walksK1 L) := Hq.image (fun x => x * q1 (finWalkPos w n))
    refine ⟨S_out, ?_, ?_⟩
    · intro v hv
      have hmem_W9 : finWalkPos v n * (finWalkPos w n)⁻¹ ∈ H_W9 :=
        finWalkPos_flip_mem_closure (MonoidHom.id W9) u n w v hv
      let g : ↥H_W9 := ⟨finWalkPos v n * (finWalkPos w n)⁻¹, hmem_W9⟩
      have hq_in : q1 g.val ∈ Hq := by
        refine Finset.mem_biUnion.mpr ⟨encodeW9 g, Finset.mem_univ _, ?_⟩
        have hex : ∃ g' : ↥H_W9, encodeW9 g' = encodeW9 g := ⟨g, rfl⟩
        rw [dif_pos hex, Finset.mem_singleton]
        exact (hcode_ker hex.choose g hex.choose_spec).symm
      refine Finset.mem_image.mpr ⟨q1 g.val, hq_in, ?_⟩
      simp [g, map_mul, map_inv]
    · have hS_pos : (0 : ℝ) < (S_out.card : ℝ) := by
        refine Nat.cast_pos.mpr (Finset.card_pos.mpr ?_)
        have h1_in : q1 1 ∈ Hq := by
          refine Finset.mem_biUnion.mpr ⟨encodeW9 ⟨1, Subgroup.one_mem H_W9⟩, Finset.mem_univ _, ?_⟩
          have hex : ∃ g' : ↥H_W9, encodeW9 g' = encodeW9 ⟨1, Subgroup.one_mem H_W9⟩ := ⟨⟨1, Subgroup.one_mem H_W9⟩, rfl⟩
          rw [dif_pos hex, Finset.mem_singleton]
          exact (hcode_ker hex.choose ⟨1, Subgroup.one_mem H_W9⟩ hex.choose_spec).symm
        exact ⟨_, Finset.mem_image_of_mem _ h1_in⟩
      have hHq_card : Hq.card ≤ Fintype.card Code := by
        calc Hq.card ≤ ∑ c : Code, (if h : ∃ g : ↥H_W9, encodeW9 g = c then ({q1 h.choose.val} : Finset _).card else 0) :=
              (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun c _ => by split_ifs <;> simp)
          _ ≤ ∑ _c : Code, 1 := Finset.sum_le_sum fun c _ => by split_ifs <;> simp
          _ = Fintype.card Code := by simp
      have hCode_card : (Fintype.card Code : ℝ) =
          ∏ j ∈ J, ((Nat.factorial (Tset n w j).card : ℕ) : ℝ) := by
        dsimp only [Code]; rw [Fintype.card_pi]; push_cast
        rw [Finset.prod_coe_sort J (fun j => (Fintype.card (Equiv.Perm ↥(Tset n w j)) : ℝ))]
        refine Finset.prod_congr rfl fun j _ => by rw [Fintype.card_perm, Fintype.card_coe]
      calc Real.log (S_out.card : ℝ)
          ≤ Real.log (Fintype.card Code : ℝ) := Real.log_le_log hS_pos (by exact_mod_cast (Finset.card_image_le.trans hHq_card))
        _ = ∑ j ∈ J, Real.log ((Nat.factorial (Tset n w j).card : ℕ) : ℝ) := by
            rw [hCode_card, Real.log_prod fun _ _ => by exact_mod_cast (Nat.factorial_pos _).ne']
        _ ≤ B n w := Finset.sum_le_sum fun j hj => by
            refine log_factorial_le (Tset n w j).card ((Smax : ℝ) * (n : ℝ) + 1) ?_ (h1le n)
            have hle : ((Tset n w j).card : ℝ) ≤ ((Smax * n : ℕ) : ℝ) := by exact_mod_cast hT_le n w j hj
            push_cast at hle; linarith
  have hB_lim : Tendsto (fun n : ℕ =>
      (∫ ω, B n (fun t : Fin n => ω t.val) ∂(pathMeasure μ)) / (n : ℝ)) atTop (𝓝 0) := by
    -- By `walks_range_comb`, for each `j ∈ J` and `s ∈ S j`, `E[|{α (walkPos t) s}|] ≤ K_{j, s} * n^{3/4}`!
    choose Kcomb hKcomb0 hKcomb using fun (j : ℕ) (s : CombSite (L j).comb) => walks_range_comb (L j).comb μ s
    let Ktot : ℝ := ∑ j ∈ J, ∑ s ∈ S j, Kcomb j s
    refine squeeze_zero' (Eventually.of_forall fun n => ?_)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
      (sublinear_rpow_log Ktot (Smax : ℝ) (3 / 4) (Nat.cast_nonneg _) (by norm_num) (by norm_num))
    · obtain ⟨M, hM⟩ := hB_bdd n
      rw [pathMeasure_integral_fin (B n) (hB0 n) M hM]
      exact div_nonneg (tsum_nonneg fun w => mul_nonneg (probN_nonneg μ n w) (hB0 n w)) (Nat.cast_nonneg n)
    · obtain ⟨M, hM⟩ := hB_bdd n
      rw [pathMeasure_integral_fin (B n) (hB0 n) M hM]
      have hT_le_sum : ∀ (j : ℕ) (w : Fin n → W9),
          ((Tset n w j).card : ℝ) ≤
            ∑ s ∈ S j, ((Finset.image (fun t : Fin n => combSitePerm (L j).comb (finWalkPos w t.val) s) Finset.univ).card : ℝ) := by
        intro j w; exact_mod_cast Finset.card_biUnion_le
      have hterm_summ : ∀ (j : ℕ) (s : CombSite (L j).comb),
          Summable (fun w : Fin n → W9 => probN μ n w *
            ((Finset.image (fun t : Fin n => combSitePerm (L j).comb (finWalkPos w t.val) s) Finset.univ).card : ℝ)) :=
        fun j s => Summable.of_nonneg_of_le (fun w => mul_nonneg (probN_nonneg μ n w) (Nat.cast_nonneg _))
          (fun w => mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.card_image_le.trans (by simp))) (probN_nonneg μ n w))
          ((probN_summable μ n).mul_right (n : ℝ))
      have hlog_nn : 0 ≤ Real.log ((Smax : ℝ) * (n : ℝ) + 1) := Real.log_nonneg (h1le n)
      have hupper_summ : Summable (fun w : Fin n → W9 =>
          ∑ j ∈ J, (∑ s ∈ S j, probN μ n w *
            ((Finset.image (fun t : Fin n => combSitePerm (L j).comb (finWalkPos w t.val) s) Finset.univ).card : ℝ)) *
            Real.log ((Smax : ℝ) * (n : ℝ) + 1)) :=
        summable_sum fun j _ => (summable_sum fun s _ => hterm_summ j s).mul_right _
      have hB_summ : Summable (fun w : Fin n → W9 => probN μ n w * B n w) :=
        Summable.of_nonneg_of_le (fun w => mul_nonneg (probN_nonneg μ n w) (hB0 n w))
          (fun w => mul_le_mul_of_nonneg_left (hM w) (probN_nonneg μ n w)) ((probN_summable μ n).mul_right M)
      have hstep1 : (∑' w : Fin n → W9, probN μ n w * B n w) ≤
          ∑ j ∈ J, (∑ s ∈ S j, ∫ ω, ((Finset.image (fun t : Fin n => combSitePerm (L j).comb (walkPos ω t.val) s) Finset.univ).card : ℝ)
            ∂(pathMeasure μ)) * Real.log ((Smax : ℝ) * (n : ℝ) + 1) := by
        calc ∑' w : Fin n → W9, probN μ n w * B n w
            ≤ ∑' w : Fin n → W9, ∑ j ∈ J, (∑ s ∈ S j, probN μ n w *
                ((Finset.image (fun t : Fin n => combSitePerm (L j).comb (finWalkPos w t.val) s) Finset.univ).card : ℝ)) *
                Real.log ((Smax : ℝ) * (n : ℝ) + 1) := by
              refine hB_summ.tsum_le_tsum (fun w => ?_) hupper_summ
              dsimp only [B]; rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j _ => ?_
              rw [← mul_assoc, ← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hT_le_sum j w) (probN_nonneg μ n w)) hlog_nn
          _ = ∑ j ∈ J, (∑ s ∈ S j, ∑' w : Fin n → W9, probN μ n w *
                ((Finset.image (fun t : Fin n => combSitePerm (L j).comb (finWalkPos w t.val) s) Finset.univ).card : ℝ)) *
                Real.log ((Smax : ℝ) * (n : ℝ) + 1) := by
              rw [Summable.tsum_finsetSum (fun j _ => (summable_sum fun s _ => hterm_summ j s).mul_right _)]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [tsum_mul_right, Summable.tsum_finsetSum (fun s _ => hterm_summ j s)]
          _ = _ := by
              refine Finset.sum_congr rfl fun j _ => congrArg (· * _) (Finset.sum_congr rfl fun s _ => ?_)
              rw [← pathMeasure_integral_fin _ (fun _ => Nat.cast_nonneg _) (n : ℝ)
                (fun w => by exact_mod_cast (Finset.card_image_le.trans (by simp)))]
              congr 1; funext ω; congr 2; ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
              constructor <;> rintro ⟨t, rfl⟩ <;> exact ⟨t, by rw [finWalkPos_eq_walkPos ω t.val t.isLt.le]⟩
      have hstep2 : (∑ j ∈ J, (∑ s ∈ S j, ∫ ω, ((Finset.image (fun t : Fin n => combSitePerm (L j).comb (walkPos ω t.val) s) Finset.univ).card : ℝ)
            ∂(pathMeasure μ)) * Real.log ((Smax : ℝ) * (n : ℝ) + 1)) ≤
          Ktot * (n : ℝ) ^ (3 / 4 : ℝ) * Real.log ((Smax : ℝ) * (n : ℝ) + 1) := by
        calc _ ≤ ∑ j ∈ J, (∑ s ∈ S j, Kcomb j s * (n : ℝ) ^ (3 / 4 : ℝ)) * Real.log ((Smax : ℝ) * (n : ℝ) + 1) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum fun s _ => hKcomb j s n hn) hlog_nn
          _ = Ktot * (n : ℝ) ^ (3 / 4 : ℝ) * Real.log ((Smax : ℝ) * (n : ℝ) + 1) := by
              dsimp only [Ktot]
              simp_rw [← Finset.sum_mul]
      exact div_le_div_of_nonneg_right (hstep1.trans hstep2) (Nat.cast_nonneg n)
  exact walks_remove_element q1 μ F C hC hF hfac u B hB0 hB_bdd hB_card hB_lim

/-- Main theorem of the 3-step descent: under the hypotheses of `walksSpecial_invariant`,
`F (a * FreeInvolutions.gen i * b) = F (a * b)` for `i ∈ {4, 7, 8}`! -/
theorem walks_special_invariant_main
    (L : ℕ → LabelledComb ℕ)
    (hsparse : ∀ j : ℕ, (L j).comb.IsSparse)
    (hsep : ∀ j : ℕ, (L j).comb.IsMSeparated (j + 1))
    (μ : ExpTailSymmetricLaw)
    (hsmall : ∀ (j i : ℕ) (g : W9),
      Tendsto (fun n : ℕ =>
        (∫ ω, (Module.finrank (ZMod 2)
          ↥(⨆ t : Fin n, (((subspaceW (L j).dim i).map (Finsupp.lsingle CombSite.root)).map
            (combLinear (L j) g).toLinearMap).map
            (combLinear (L j) (groupWalkPos ω t.val)).toLinearMap) : ℝ)
          ∂(pathMeasure μ)) / (n : ℝ)) atTop (𝓝 0))
    (F : W9 → ℝ) (C : ℝ) (hC : ∀ x, |F x| ≤ C)
    (hF : IsWalkHarmonic (MonoidHom.id W9) μ F)
    (hker : ∀ x y : W9, x⁻¹ * y ∈ walksKernel' L → F x = F y)
    (i : Fin 9) (hi : i = 4 ∨ i = 7 ∨ i = 8)
    (a b : W9) :
    F (a * FreeInvolutions.gen i * b) = F (a * b) := by
  have hK1 : ∀ x y : W9, x⁻¹ * y ∈ walksK1 L → F x = F y := by
    intro x y hxy
    have hkill := walksK1_kill L μ hsmall F C hC hF hker (x⁻¹ * y) hxy x
    rw [mul_inv_cancel_left] at hkill
    exact hkill.symm
  have hfac_qHat : ∀ x y : W9, qHat x = qHat y → F x = F y := by
    intro x y hxy
    have h1 : qHat (x⁻¹ * y) = 1 := by rw [map_mul, map_inv, hxy, inv_mul_cancel]
    obtain ⟨hJ, hS⟩ := qHat_ker_mem_fin L hsparse hsep (x⁻¹ * y) h1
    have hkill := walksK2_kill L μ F C hC hF hK1 (x⁻¹ * y) hJ hS x
    rw [mul_inv_cancel_left] at hkill
    exact hkill.symm
  exact walks_models_kill_special μ F C hC hF hfac_qHat i hi a b

end LiouvilleRegularCovers
