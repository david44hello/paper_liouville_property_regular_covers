-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiouvilleRegularCovers.Defs
public import LiouvilleRegularCovers.Proofs.ElementaryAmenable
public import LiouvilleRegularCovers.Proofs.CombBasic
public import LiouvilleRegularCovers.Proofs.WalksEntropy
public import LiouvilleRegularCovers.Proofs.WalksDescent

@[expose] public noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology

namespace LiouvilleRegularCovers

/-!
# Section 5: The Group Construction and Theorem 2.5 (`thm:walks`)

Builds the quotient `Γ = W9 ⧸ R` acting on the countable product of combs `Y^{(j)}` from
Proposition 4.1 (`prop_dichotomy`), proving:
- Positive asymptotic entropy (hence non-Liouville) for `μ ∈ M1` via hidden bits + `DA22` + `[KV]/[De]`
- Zero entropy (hence Liouville) for `μ' ∈ M2` via removal of elements (`[DA]` Lem 2.3),
  site range bound `O(n^{3/4})` (`[DA]` Lem 3.3), `Fin_0`, `Fin`, and the nine local models `Γ̂`
  whose quotient by `⟨⟨s_5, s_8, s_9⟩⟩` is a quotient of `D_∞³`
- Structure of `Γ`: locally finite normal subgroup with virtually abelian quotient (hence
  elementary amenable by `isElementaryAmenable_of_locallyFiniteNormal_virtuallyAbelianQuotient`).
-/

private def walksKernel (L : ℕ → LabelledComb ℕ) : Subgroup W9 :=
  ⨅ j : ℕ, (combAction (L j)).ker

private theorem walksKernel_le (L : ℕ → LabelledComb ℕ) (j : ℕ) :
    walksKernel L ≤ (combAction (L j)).ker :=
  iInf_le (fun k : ℕ => (combAction (L k)).ker) j

private theorem walksKernel_normal (L : ℕ → LabelledComb ℕ) :
    (walksKernel L).Normal := by
  constructor
  intro x hx g
  unfold walksKernel
  refine Subgroup.mem_iInf.mpr fun j => ?_
  have hxj := walksKernel_le L j hx
  change combAction (L j) x = 1 at hxj
  change combAction (L j) (g * x * g⁻¹) = 1
  simp [hxj]

private abbrev WalksFibre (L : LabelledComb ℕ) :=
  CombSite L.comb →₀ GradedF2 L.dim

private theorem walksLinearGen_invol (L : LabelledComb ℕ) (i : Fin 9)
    (f : WalksFibre L) :
    combFibreLinearGenFun L i (combFibreLinearGenFun L i f) = f := by
  by_cases hi : i.val = 8
  · simp [combFibreLinearGenFun, hi]
  · have heq : ∀ g : WalksFibre L,
        combFibreLinearGenFun L i g = combFibreGenFun L i g := by
      intro g
      simp [combFibreLinearGenFun, combFibreGenFun, hi]
    rw [heq, heq]
    exact combFibreGenFun_invol L i f

private theorem walksLinearGen_tip (L : LabelledComb ℕ) (i : Fin 9)
    (h7 : i.val = 7) (f : WalksFibre L) (y : CombSite L.comb) :
    combFibreLinearGenFun L i f y = tipLabelAt L y (f y) := by
  have h8 : i.val ≠ 8 := by omega
  rw [combFibreLinearGenFun, if_neg h8, if_pos h7]
  exact combTipAction_apply L f y

private def walksLinearGen (L : LabelledComb ℕ) (i : Fin 9) :
    WalksFibre L ≃ₗ[ZMod 2] WalksFibre L where
  toFun := combFibreLinearGenFun L i
  invFun := combFibreLinearGenFun L i
  left_inv := walksLinearGen_invol L i
  right_inv := walksLinearGen_invol L i
  map_add' := by
    intro f g
    by_cases h8 : i.val = 8
    · simp [combFibreLinearGenFun, h8]
    by_cases h7 : i.val = 7
    · apply Finsupp.ext
      intro y
      simp only [walksLinearGen_tip L i h7, Finsupp.add_apply, map_add]
    · apply Finsupp.ext
      intro y
      simp [combFibreLinearGenFun, h8, h7, Finsupp.equivMapDomain_apply]
  map_smul' := by
    intro c f
    by_cases h8 : i.val = 8
    · simp [combFibreLinearGenFun, h8]
    by_cases h7 : i.val = 7
    · apply Finsupp.ext
      intro y
      simp only [walksLinearGen_tip L i h7, Finsupp.smul_apply]
      exact map_smul (tipLabelAt L y) c (f y)
    · apply Finsupp.ext
      intro y
      simp [combFibreLinearGenFun, h8, h7, Finsupp.equivMapDomain_apply]

private theorem walksLinearGen_sq (L : LabelledComb ℕ) (i : Fin 9) :
    walksLinearGen L i * walksLinearGen L i = 1 := by
  apply LinearEquiv.ext
  intro f
  exact walksLinearGen_invol L i f

private def walksLinear (L : LabelledComb ℕ) :
    W9 →* (WalksFibre L ≃ₗ[ZMod 2] WalksFibre L) :=
  FreeInvolutions.lift (walksLinearGen L) (walksLinearGen_sq L)

private theorem walksLinearGen_affine (L : LabelledComb ℕ) (i : Fin 9)
    (f g : WalksFibre L) :
    combFibreGenPerm L i (f + g) =
      combFibreGenPerm L i f + walksLinearGen L i g := by
  change combFibreGenFun L i (f + g) =
    combFibreGenFun L i f + combFibreLinearGenFun L i g
  by_cases hi : i.val = 8
  · simp [combFibreGenFun, combFibreLinearGenFun, hi, add_right_comm]
  · have heq : ∀ h : WalksFibre L,
        combFibreGenFun L i h = walksLinearGen L i h := by
      intro h
      change combFibreGenFun L i h = combFibreLinearGenFun L i h
      simp [combFibreGenFun, combFibreLinearGenFun, hi]
    rw [heq, heq]
    exact map_add (walksLinearGen L i) f g

private theorem walksWord_affine (L : LabelledComb ℕ) (w : List (Fin 9))
    (f g : WalksFibre L) :
    (w.map (combFibreGenPerm L)).prod (f + g) =
      (w.map (combFibreGenPerm L)).prod f +
        (w.map (walksLinearGen L)).prod g := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rw [ih, walksLinearGen_affine]
    rfl

private theorem walksAction_affine (L : LabelledComb ℕ) (x : W9)
    (f g : WalksFibre L) :
    combAction L x (f + g) = combAction L x f + walksLinear L x g :=
  walksWord_affine L x.word f g

private def walksTranslation (L : LabelledComb ℕ) (x : W9) : WalksFibre L :=
  combAction L x 0

private theorem walksTranslation_mul (L : LabelledComb ℕ) (x y : W9) :
    walksTranslation L (x * y) =
      walksTranslation L x + walksLinear L x (walksTranslation L y) := by
  unfold walksTranslation
  rw [map_mul, Equiv.Perm.mul_apply]
  simpa only [zero_add] using walksAction_affine L x 0 (combAction L y 0)

private def walksRootMap (L : LabelledComb ℕ) :
    GradedF2 L.dim →ₗ[ZMod 2] WalksFibre L :=
  Finsupp.lsingle CombSite.root

private theorem walksTranslation_gen (L : LabelledComb ℕ) :
    walksTranslation L (FreeInvolutions.gen 8) = walksRootMap L L.rootVec := by
  change combFibreGenFun L 8 0 = Finsupp.single CombSite.root L.rootVec
  simp [combFibreGenFun]

private theorem walksLinear_gen (L : LabelledComb ℕ) :
    walksLinear L (FreeInvolutions.gen 8) = 1 := by
  apply LinearEquiv.ext
  intro f
  change combFibreLinearGenFun L 8 f = f
  simp [combFibreLinearGenFun]

private theorem walksTranslation_gen_ne (L : LabelledComb ℕ) :
    walksTranslation L (FreeInvolutions.gen 8) ≠ 0 := by
  rw [walksTranslation_gen]
  change Finsupp.single CombSite.root L.rootVec ≠ 0
  intro h
  have he := congrArg (fun f : WalksFibre L => f CombSite.root) h
  exact L.rootVec_ne_zero (by simpa using he)

private def walksRate (L : LabelledComb ℕ) (μ : ExpTailSymmetricLaw)
    (S : Submodule (ZMod 2) (WalksFibre L)) (n : ℕ) : ℝ :=
  (∫ ω, (Module.finrank (ZMod 2)
    ↥(⨆ t : Fin n, S.map (walksLinear L (groupWalkPos ω t.val)).toLinearMap) : ℝ)
      ∂(pathMeasure μ)) / (n : ℝ)

private def walksDefect (L : LabelledComb ℕ) (μ : ExpTailSymmetricLaw)
    (S : Submodule (ZMod 2) (WalksFibre L)) : ℝ :=
  ∫ ω, ((Module.finrank (ZMod 2) ↥S : ℝ) -
    (Module.finrank (ZMod 2)
      ↥(S ⊓ ⨆ t : ℕ, S.map
        (walksLinear L (groupWalkPos ω (t + 1))).toLinearMap) : ℝ))
    ∂(pathMeasure μ)

private theorem walksDA22 (hDA22 : DA22Hypothesis)
    (L : LabelledComb ℕ) (μ : ExpTailSymmetricLaw)
    (S : Submodule (ZMod 2) (WalksFibre L))
    (hS : FiniteDimensional (ZMod 2) ↥S) :
    (∀ m n : ℕ, 1 ≤ m → m ≤ n → walksRate L μ S n ≤ walksRate L μ S m) ∧
    Tendsto (walksRate L μ S) atTop (𝓝 (walksDefect L μ S)) ∧
    (walksDefect L μ S = 0 →
      ∀ g : W9, Tendsto (walksRate L μ (S.map (walksLinear L g).toLinearMap))
        atTop (𝓝 0)) := by
  have h := hDA22 W9 μ.prob (fun g => (μ.pos g).le)
    μ.summable_prob μ.tsum_prob (WalksFibre L) (walksLinear L) S hS
  refine ⟨h.1, h.2.1, ?_⟩
  intro hz g
  have hgen : Submonoid.closure {x : W9 | 0 < μ.prob x} = ⊤ := by
    apply top_unique
    intro x _
    exact Submonoid.subset_closure (μ.pos x)
  exact h.2.2 hz hgen g

private theorem walksRate_lower (hDA22 : DA22Hypothesis)
    (L : LabelledComb ℕ) (μ : ExpTailSymmetricLaw)
    (S : Submodule (ZMod 2) (WalksFibre L))
    (hS : FiniteDimensional (ZMod 2) ↥S) (n : ℕ) (hn : 1 ≤ n) :
    walksDefect L μ S ≤ walksRate L μ S n := by
  obtain ⟨hmono, hlim, _⟩ := walksDA22 hDA22 L μ S hS
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hmono n m hn hm

private theorem walksSubspaceW_finite (d : ℕ → ℕ) (i : ℕ) :
    FiniteDimensional (ZMod 2) ↥(subspaceW d i) := by
  classical
  let f : ↥(subspaceW d i) → ((h : Fin (i + 1)) → Fin (d h.val) → ZMod 2) :=
    fun x h => x.val h.val
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply DFinsupp.ext
    intro h
    by_cases hh : h ≤ i
    · exact congrFun hxy ⟨h, by omega⟩
    · have hx : x.val h = 0 := x.property h (by omega)
      have hy : y.val h = 0 := y.property h (by omega)
      exact hx.trans hy.symm
  letI : Finite ↥(subspaceW d i) := Finite.of_injective f hf
  letI : Fintype ↥(subspaceW d i) := Fintype.ofFinite _
  refine ⟨⟨Finset.univ, ?_⟩⟩
  simp

private theorem walksLinearGen_apply (L : LabelledComb ℕ) (i : Fin 9)
    (f : WalksFibre L) (y : CombSite L.comb) :
    walksLinearGen L i f y =
      (if i.val = 7 then tipLabelAt L y else LinearEquiv.refl (ZMod 2) _)
        (f (combGenSiteFun L.comb i y)) := by
  change combFibreLinearGenFun L i f y = _
  by_cases h7 : i.val = 7
  · have hi : i = 7 := Fin.ext h7
    subst i
    have hy : combGenSiteFun L.comb 7 y = y := by cases y <;> rfl
    rw [walksLinearGen_tip L 7 (by decide), hy, if_pos (by decide)]
  by_cases h8 : i.val = 8
  · have hi : i = 8 := Fin.ext h8
    subst i
    have hy : combGenSiteFun L.comb 8 y = y := by cases y <;> rfl
    simp [combFibreLinearGenFun, hy]
  · rw [combFibreLinearGenFun, if_neg h8, if_neg h7,
      Finsupp.equivMapDomain_apply, if_neg h7]
    <;> rfl

private theorem walksWord_apply (L : LabelledComb ℕ) (w : List (Fin 9))
    (f : WalksFibre L) (y : CombSite L.comb) :
    (w.map (walksLinearGen L)).prod f y =
      traceWordLabels L w y (f ((w.map (combGenPerm L.comb)).prod.symm y)) := by
  induction w generalizing y with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons]
    change walksLinearGen L a ((w.map (walksLinearGen L)).prod f) y =
      traceWordLabels L (a :: w) y
        (f ((w.map (combGenPerm L.comb)).prod.symm
          (combGenSiteFun L.comb a y)))
    rw [walksLinearGen_apply, ih]
    cases y <;> rfl

private theorem walksLinear_apply (L : LabelledComb ℕ) (x : W9)
    (f : WalksFibre L) (y : CombSite L.comb) :
    walksLinear L x f y =
      traceWordLabels L x.word y (f (combSiteAction L.comb x⁻¹ y)) := by
  unfold combSiteAction
  rw [map_inv]
  exact walksWord_apply L x.word f y

private def walksAlong (L : LabelledComb ℕ) (ω : ℕ → W9) (n : ℕ) :
    GradedF2 L.dim ≃ₗ[ZMod 2] GradedF2 L.dim :=
  (List.range n).foldr
    (fun t acc => acc.trans (traceWordLabels L (ω t).word (siteChain L.comb ω t)))
    (LinearEquiv.refl (ZMod 2) _)

private theorem walksAlong_succ (L : LabelledComb ℕ) (ω : ℕ → W9)
    (n : ℕ) (v : GradedF2 L.dim) :
    walksAlong L ω (n + 1) v =
      walksAlong L ω n (traceWordLabels L (ω n).word (siteChain L.comb ω n) v) := by
  let a := fun t : ℕ => traceWordLabels L (ω t).word (siteChain L.comb ω t)
  let e := LinearEquiv.refl (ZMod 2) (GradedF2 L.dim)
  have aux (l : List ℕ)
      (b : GradedF2 L.dim ≃ₗ[ZMod 2] GradedF2 L.dim) :
      (l.foldr (fun t acc => acc.trans (a t)) b) v =
        (l.foldr (fun t acc => acc.trans (a t)) e) (b v) := by
    induction l with
    | nil => rfl
    | cons t l ih => exact congrArg (fun z => a t z) ih
  unfold walksAlong
  rw [List.range_succ, List.foldr_append]
  exact aux (List.range n) (e.trans (a n))

private theorem walksWalk_apply (L : LabelledComb ℕ) (ω : ℕ → W9)
    (n : ℕ) (f : WalksFibre L) :
    walksLinear L (walkPos ω n) f CombSite.root =
      walksAlong L ω n (f (siteChain L.comb ω n)) := by
  induction n generalizing f with
  | zero =>
    simp [walkPos, walksAlong, siteChain, siteChainFrom, combSiteAction]
  | succ n ih =>
    have hs : siteChain L.comb ω (n + 1) =
        combSiteAction L.comb (ω n)⁻¹ (siteChain L.comb ω n) := by
      simp only [siteChain, siteChainFrom, walkPos, mul_inv_rev,
        combSiteAction, map_mul, Equiv.Perm.mul_apply]
    rw [walkPos, map_mul]
    change walksLinear L (walkPos ω n) (walksLinear L (ω n) f) CombSite.root = _
    rw [ih, walksLinear_apply, walksAlong_succ, hs]

private theorem walksRoot_fixed (L : LabelledComb ℕ) (ω : ℕ → W9)
    (t : ℕ) (ht : siteChain L.comb ω t = CombSite.root)
    (v : GradedF2 L.dim) :
    walksLinear L (walkPos ω t) (walksRootMap L v) =
      walksRootMap L (walksAlong L ω t v) := by
  classical
  apply Finsupp.ext
  intro y
  by_cases hy : y = CombSite.root
  · subst y
    rw [walksWalk_apply, ht]
    simp [walksRootMap]
  · have hy' : combSiteAction L.comb (walkPos ω t)⁻¹ y ≠ CombSite.root := by
      intro he
      apply hy
      exact (combSitePerm L.comb (walkPos ω t)⁻¹).injective (he.trans ht.symm)
    rw [walksLinear_apply]
    simp [walksRootMap, Finsupp.single_apply, hy, Ne.symm hy, hy', Ne.symm hy']

private def walksRecurrent (C : Comb ℕ) (ω : ℕ → W9) : Prop :=
  ∀ s : ℕ, ∃ t > returnTime C ω s, siteChain C ω t = CombSite.root

private theorem walksReturn_spec (C : Comb ℕ) (ω : ℕ → W9)
    (h : walksRecurrent C ω) (s : ℕ) :
    returnTime C ω s < returnTime C ω (s + 1) ∧
    siteChain C ω (returnTime C ω (s + 1)) = CombSite.root ∧
    ∀ t : ℕ, returnTime C ω s < t → siteChain C ω t = CombSite.root →
      returnTime C ω (s + 1) ≤ t := by
  classical
  simp only [returnTime, dif_pos (h s)]
  exact ⟨(Nat.find_spec (h s)).1, (Nat.find_spec (h s)).2,
    fun t ht he => Nat.find_min' (h s) ⟨ht, he⟩⟩

private theorem walksReturn_root (C : Comb ℕ) (ω : ℕ → W9)
    (h : walksRecurrent C ω) (s : ℕ) :
    siteChain C ω (returnTime C ω s) = CombSite.root := by
  cases s with
  | zero => simp [returnTime, siteChain, siteChainFrom, walkPos, combSiteAction]
  | succ s => exact (walksReturn_spec C ω h s).2.1

private theorem walksReturn_ge (C : Comb ℕ) (ω : ℕ → W9)
    (h : walksRecurrent C ω) (s : ℕ) :
    s ≤ returnTime C ω s := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (walksReturn_spec C ω h s).1)

private theorem walksReturn_cover (C : Comb ℕ) (ω : ℕ → W9)
    (h : walksRecurrent C ω) (t : ℕ)
    (ht : siteChain C ω (t + 1) = CombSite.root) :
    ∃ s : ℕ, returnTime C ω (s + 1) = t + 1 := by
  classical
  have hex : ∃ i : ℕ, t + 1 ≤ returnTime C ω i :=
    ⟨t + 1, walksReturn_ge C ω h (t + 1)⟩
  have hmin := Nat.find_spec hex
  cases he : Nat.find hex with
  | zero =>
    rw [he, returnTime] at hmin
    omega
  | succ s =>
    have hlt : returnTime C ω s < t + 1 :=
      lt_of_not_ge (Nat.find_min hex (show s < Nat.find hex by omega))
    rw [he] at hmin
    exact ⟨s, le_antisymm ((walksReturn_spec C ω h s).2.2 _ hlt ht) hmin⟩

private theorem walksReturn_map (L : LabelledComb ℕ) (ω : ℕ → W9)
    (h : walksRecurrent L.comb ω)
    (S : Submodule (ZMod 2) (GradedF2 L.dim)) (s : ℕ) :
    (S.map (walksRootMap L)).map
        (walksLinear L (walkPos ω (returnTime L.comb ω s))).toLinearMap =
      (S.map (rootReturnMatrix L ω s).toLinearMap).map (walksRootMap L) := by
  apply le_antisymm
  · rintro f ⟨u, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨rootReturnMatrix L ω s v, ⟨v, hv, rfl⟩, ?_⟩
    exact (walksRoot_fixed L ω _ (walksReturn_root L.comb ω h s) v).symm
  · rintro f ⟨u, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨walksRootMap L v, ⟨v, hv, rfl⟩, ?_⟩
    exact walksRoot_fixed L ω _ (walksReturn_root L.comb ω h s) v

private theorem walksReturn_intersection (L : LabelledComb ℕ) (ω : ℕ → W9)
    (h : walksRecurrent L.comb ω)
    (S : Submodule (ZMod 2) (GradedF2 L.dim)) :
    let T := S.map (walksRootMap L)
    T ⊓ (⨆ s : ℕ, T.map
      (walksLinear L (walkPos ω (returnTime L.comb ω (s + 1)))).toLinearMap) =
    T ⊓ (⨆ t : ℕ, T.map (walksLinear L (walkPos ω (t + 1))).toLinearMap) := by
  classical
  let T := S.map (walksRootMap L)
  let A := fun t : ℕ => T.map (walksLinear L (walkPos ω t)).toLinearMap
  let B := fun s : ℕ => A (returnTime L.comb ω (s + 1))
  change T ⊓ (⨆ s : ℕ, B s) = T ⊓ (⨆ t : ℕ, A (t + 1))
  apply le_antisymm
  · apply inf_le_inf_left
    refine iSup_le fun s => ?_
    have hpos := walksReturn_ge L.comb ω h (s + 1)
    let t := returnTime L.comb ω (s + 1) - 1
    have he : returnTime L.comb ω (s + 1) = t + 1 := by
      dsimp [t]
      omega
    unfold B
    rw [he]
    exact le_iSup (fun k : ℕ => A (k + 1)) t
  · let P : WalksFibre L →ₗ[ZMod 2] WalksFibre L :=
      (walksRootMap L).comp (Finsupp.lapply CombSite.root)
    have hP (v : GradedF2 L.dim) : P (walksRootMap L v) = walksRootMap L v := by
      change walksRootMap L ((walksRootMap L v) CombSite.root) = _
      simp [walksRootMap]
    have hproj : (⨆ t : ℕ, A (t + 1)) ≤ (⨆ s : ℕ, B s).comap P := by
      refine iSup_le fun t => ?_
      rintro f ⟨u, hu, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hu
      change P (walksLinear L (walkPos ω (t + 1)) (walksRootMap L v)) ∈
        (⨆ s : ℕ, B s)
      by_cases ht : siteChain L.comb ω (t + 1) = CombSite.root
      · obtain ⟨s, hs⟩ := walksReturn_cover L.comb ω h t ht
        have hfix : P (walksLinear L (walkPos ω (t + 1)) (walksRootMap L v)) =
            walksLinear L (walkPos ω (t + 1)) (walksRootMap L v) := by
          rw [walksRoot_fixed L ω _ ht, hP]
        rw [hfix]
        apply (le_iSup B s)
        unfold B
        rw [hs]
        exact ⟨walksRootMap L v, ⟨v, hv, rfl⟩, rfl⟩
      · have hz : walksLinear L (walkPos ω (t + 1))
            (walksRootMap L v) CombSite.root = 0 := by
          rw [walksWalk_apply]
          simp [walksRootMap, Finsupp.single_apply, ht, Ne.symm ht]
        change walksRootMap L (walksLinear L (walkPos ω (t + 1))
          (walksRootMap L v) CombSite.root) ∈ _
        rw [hz, map_zero]
        exact Submodule.zero_mem _
    rintro f ⟨hf, hf'⟩
    refine ⟨hf, ?_⟩
    have he : P f = f := by
      obtain ⟨v, _, rfl⟩ := hf
      exact hP v
    rw [← he]
    exact hproj hf'

private def walksExcursionSteps (C : Comb ℕ) (ω : ℕ → W9) (s : ℕ) : W9 :=
  (walkPos ω (returnTime C ω s))⁻¹ * walkPos ω (returnTime C ω (s + 1))

private theorem walksExcursion_pos (C : Comb ℕ) (ω : ℕ → W9) (s : ℕ) :
    groupWalkPos (walksExcursionSteps C ω) s =
      walkPos ω (returnTime C ω s) := by
  induction s with
  | zero => simp [groupWalkPos, returnTime, walkPos]
  | succ s ih =>
    rw [groupWalkPos, ih]
    simp only [walksExcursionSteps, ← mul_assoc, mul_inv_cancel, one_mul]

private theorem walksGroup_pos (ω : ℕ → W9) (t : ℕ) :
    groupWalkPos ω t = walkPos ω t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [groupWalkPos, walkPos, ih]

private theorem walksStep_probability (μ : ExpTailSymmetricLaw) :
    IsProbabilityMeasure μ.toMeasure := by
  constructor
  unfold ExpTailSymmetricLaw.toMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun g => (μ.pos g).le) μ.summable_prob,
    μ.tsum_prob, ENNReal.ofReal_one]

private theorem walksPath_probability (μ : ExpTailSymmetricLaw) :
    IsProbabilityMeasure (pathMeasure μ) := by
  letI : IsProbabilityMeasure μ.toMeasure := walksStep_probability μ
  unfold pathMeasure
  infer_instance

private def walksDrop (n : ℕ) (ω : ℕ → W9) : ℕ → W9 :=
  fun i => ω (i + n)

private theorem walksDrop_measurable (n : ℕ) :
    Measurable (walksDrop n) :=
  measurable_pi_lambda fun i : ℕ => measurable_pi_apply (i + n)

private theorem walksDrop_pos (ω : ℕ → W9) (n t : ℕ) :
    walkPos ω (t + n) = walkPos ω n * walkPos (walksDrop n ω) t := by
  induction t with
  | zero => simp [walkPos]
  | succ t ih =>
    rw [Nat.succ_add, walkPos, ih, walkPos, mul_assoc]
    <;> rfl

private theorem walksDrop_chain (C : Comb ℕ) (ω : ℕ → W9) (n : ℕ)
    (hn : siteChain C ω n = CombSite.root) (t : ℕ) :
    siteChain C ω (t + n) = siteChain C (walksDrop n ω) t := by
  simp only [siteChain, siteChainFrom, combSiteAction] at hn ⊢
  rw [walksDrop_pos, mul_inv_rev, map_mul, Equiv.Perm.mul_apply, hn]

open Classical in
private def walksNext (C : Comb ℕ) (ω : ℕ → W9) (k : ℕ) : ℕ :=
  if h : ∃ t, k < t ∧ siteChain C ω t = CombSite.root then Nat.find h else k

private theorem walksNext_ge (C : Comb ℕ) (ω : ℕ → W9) (k : ℕ) :
    k ≤ walksNext C ω k := by
  classical
  unfold walksNext
  split
  · rename_i h
    exact (Nat.find_spec h).1.le
  · exact le_rfl

private theorem walksNext_spec (C : Comb ℕ) (ω : ℕ → W9) (k t : ℕ)
    (ht : k < t) :
    walksNext C ω k = t ↔
      siteChain C ω t = CombSite.root ∧
        ∀ u : ℕ, k < u → siteChain C ω u = CombSite.root → t ≤ u := by
  classical
  unfold walksNext
  split
  · rename_i h
    constructor
    · intro he
      rw [← he]
      exact ⟨(Nat.find_spec h).2,
        fun u hu he' => Nat.find_min' h ⟨hu, he'⟩⟩
    · rintro ⟨he, hmin⟩
      exact le_antisymm (Nat.find_min' h ⟨ht, he⟩)
        (hmin _ (Nat.find_spec h).1 (Nat.find_spec h).2)
  · rename_i h
    exact ⟨fun he => (ht.ne he).elim, fun he => (h ⟨t, ht, he.1⟩).elim⟩

private theorem walksNext_shift (C : Comb ℕ) (ω : ℕ → W9) (n : ℕ)
    (hn : siteChain C ω n = CombSite.root) (k : ℕ) :
    walksNext C ω (k + n) = walksNext C (walksDrop n ω) k + n := by
  have he (t : ℕ) (ht : k < t) :
      walksNext C ω (k + n) = t + n ↔
        walksNext C (walksDrop n ω) k = t := by
    rw [walksNext_spec C ω (k + n) (t + n) (by omega),
      walksNext_spec C (walksDrop n ω) k t ht, walksDrop_chain C ω n hn t]
    constructor
    · rintro ⟨hroot, hmin⟩
      refine ⟨hroot, ?_⟩
      intro u hu hroot'
      have hle := hmin (u + n) (by omega)
        ((walksDrop_chain C ω n hn u).trans hroot')
      omega
    · rintro ⟨hroot, hmin⟩
      refine ⟨hroot, ?_⟩
      intro u hu hroot'
      have he' := walksDrop_chain C ω n hn (u - n)
      rw [Nat.sub_add_cancel (by omega : n ≤ u)] at he'
      have hle := hmin (u - n) (by omega) (he'.symm.trans hroot')
      omega
  let a := walksNext C ω (k + n)
  let b := walksNext C (walksDrop n ω) k
  have ha : k + n ≤ a := walksNext_ge C ω _
  have hb : k ≤ b := walksNext_ge C (walksDrop n ω) _
  change a = b + n
  by_cases h : k < b
  · exact (he b h).mpr rfl
  by_cases h' : k + n < a
  · have hh : b = a - n :=
      (he (a - n) (by omega)).mp (show a = a - n + n by omega)
    omega
  omega

private def walksRestart (C : Comb ℕ) (ω : ℕ → W9) : ℕ → W9 :=
  walksDrop (returnTime C ω 1) ω

private theorem walksFirst_root (C : Comb ℕ) (ω : ℕ → W9) :
    siteChain C ω (returnTime C ω 1) = CombSite.root := by
  by_cases h : returnTime C ω 1 = 0
  · rw [h]
    simp [siteChain, siteChainFrom, walkPos, combSiteAction]
  · exact ((walksNext_spec C ω 0 (returnTime C ω 1)
      (Nat.pos_of_ne_zero h)).mp rfl).1

private theorem walksRestart_time (C : Comb ℕ) (ω : ℕ → W9) (s : ℕ) :
    returnTime C ω (s + 1) =
      returnTime C (walksRestart C ω) s + returnTime C ω 1 := by
  induction s with
  | zero =>
    change returnTime C ω 1 = 0 + returnTime C ω 1
    exact (zero_add _).symm
  | succ s ih =>
    change walksNext C ω (returnTime C ω (s + 1)) =
      walksNext C (walksRestart C ω) (returnTime C (walksRestart C ω) s) +
        returnTime C ω 1
    rw [ih]
    exact walksNext_shift C ω _ (walksFirst_root C ω) _

private theorem walksExcursionSteps_zero (C : Comb ℕ) (ω : ℕ → W9) :
    walksExcursionSteps C ω 0 = walkPos ω (returnTime C ω 1) := by
  change (1 : W9)⁻¹ * walkPos ω (returnTime C ω 1) = _
  simp

private theorem walksExcursionSteps_succ (C : Comb ℕ) (ω : ℕ → W9) (s : ℕ) :
    walksExcursionSteps C ω (s + 1) =
      walksExcursionSteps C (walksRestart C ω) s := by
  unfold walksExcursionSteps
  rw [walksRestart_time C ω s, walksRestart_time C ω (s + 1),
    walksDrop_pos, walksDrop_pos, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  <;> rfl

private def walksPrefixEvent (n : ℕ) (A : Set (ℕ → W9)) : Prop :=
  ∀ ω ω' : ℕ → W9, (∀ i < n, ω i = ω' i) → ω ∈ A → ω' ∈ A

private theorem walksFirst_prefix (C : Comb ℕ) (n : ℕ) (D : Set W9) :
    walksPrefixEvent (n + 1)
      {ω | returnTime C ω 1 = n + 1 ∧ walkPos ω (n + 1) ∈ D} := by
  intro ω ω' he hω
  have hp (t : ℕ) (ht : t ≤ n + 1) : walkPos ω t = walkPos ω' t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [walkPos, walkPos, ih (by omega), he t ht]
  have hc (t : ℕ) (ht : t ≤ n + 1) :
      siteChain C ω t = siteChain C ω' t := by
    simp only [siteChain, siteChainFrom, hp t ht]
  have h := (walksNext_spec C ω 0 (n + 1) (by omega)).mp hω.1
  refine ⟨(walksNext_spec C ω' 0 (n + 1) (by omega)).mpr ?_, ?_⟩
  · refine ⟨(hc _ le_rfl).symm.trans h.1, ?_⟩
    intro u hu hroot
    by_cases hle : n + 1 ≤ u
    · exact hle
    exact h.2 u hu ((hc u (by omega)).trans hroot)
  · rw [← hp _ le_rfl]
    exact hω.2

private theorem walksUnion_split {ι : Type} [Countable ι]
    (P : Measure (ℕ → W9)) (A D : ι → Set (ℕ → W9))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hm : ∀ i, MeasurableSet (A i)) (hm' : ∀ i, MeasurableSet (D i))
    (c : ENNReal) (h : ∀ i, P (A i ∩ D i) = P (A i) * c) :
    P (⋃ i, A i ∩ D i) = P (⋃ i, A i) * c := by
  have hd' : Pairwise (fun i j => Disjoint (A i ∩ D i) (A j ∩ D j)) := by
    intro i j hij
    exact (hd hij).mono Set.inter_subset_left Set.inter_subset_left
  rw [measure_iUnion hd' (fun i => (hm i).inter (hm' i)),
    measure_iUnion hd hm, ← ENNReal.tsum_mul_right]
  exact tsum_congr h

set_option maxHeartbeats 600000 in
private theorem walksBox_split (μ : ExpTailSymmetricLaw) (n : ℕ)
    (a : ℕ → Set W9) (ha : ∀ i, MeasurableSet (a i))
    (B : Set (ℕ → W9)) (hB : MeasurableSet B) :
    pathMeasure μ (Set.pi (Finset.range n : Set ℕ) a ∩ walksDrop n ⁻¹' B) =
      pathMeasure μ (Set.pi (Finset.range n : Set ℕ) a) * pathMeasure μ B := by
  classical
  letI : IsProbabilityMeasure μ.toMeasure := walksStep_probability μ
  let P := pathMeasure μ
  letI : IsProbabilityMeasure P := walksPath_probability μ
  let A : Set (ℕ → W9) := Set.pi (Finset.range n : Set ℕ) a
  change P (A ∩ walksDrop n ⁻¹' B) = P A * P B
  by_cases h0 : P A = 0
  · rw [h0, zero_mul]
    exact measure_mono_null Set.inter_subset_left h0
  have htop : P A ≠ ⊤ := measure_ne_top _ _
  have hQ : (P A)⁻¹ • (P.restrict A).map (walksDrop n) = P := by
    apply Measure.eq_infinitePi (fun _ : ℕ => μ.toMeasure)
    intro s t ht
    have hm : MeasurableSet (Set.pi (s : Set ℕ) t) :=
      MeasurableSet.pi s.countable_toSet ht
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (walksDrop_measurable n) hm,
      Measure.restrict_apply ((walksDrop_measurable n) hm), Set.inter_comm]
    let d := fun i : ℕ => i + n
    let v := fun i : ℕ => if i < n then a i else t (i - n)
    have hv (i : ℕ) : MeasurableSet (v i) :=
      (Set.to_countable (v i)).measurableSet
    have hd : Disjoint (Finset.range n) (s.image d) := by
      apply Finset.disjoint_left.mpr
      intro i hi hi'
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi'
      have hlt := Finset.mem_range.mp hi
      dsimp only [d] at hlt
      omega
    have he : A ∩ walksDrop n ⁻¹' (Set.pi (s : Set ℕ) t) =
        Set.pi (↑(Finset.range n ∪ s.image d) : Set ℕ) v := by
      ext ω
      change ((∀ i ∈ Finset.range n, ω i ∈ a i) ∧
          (∀ i ∈ s, ω (i + n) ∈ t i)) ↔
        ∀ i ∈ Finset.range n ∪ s.image d, ω i ∈ v i
      constructor
      · rintro ⟨h₁, h₂⟩ i hi
        rcases Finset.mem_union.mp hi with hi | hi
        · simpa only [v, if_pos (Finset.mem_range.mp hi)] using h₁ i hi
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
          simpa [v, d] using h₂ j hj
      · intro h
        constructor
        · intro i hi
          have h' := h i (Finset.mem_union.mpr (Or.inl hi))
          simpa only [v, if_pos (Finset.mem_range.mp hi)] using h'
        · intro i hi
          have h' := h (d i) (Finset.mem_union.mpr
            (Or.inr (Finset.mem_image.mpr ⟨i, hi, rfl⟩)))
          simpa [v, d] using h'
    have hwhole :
        P (Set.pi (↑(Finset.range n ∪ s.image d) : Set ℕ) v) =
          ∏ i ∈ Finset.range n ∪ s.image d, μ.toMeasure (v i) :=
      Measure.infinitePi_pi (fun _ : ℕ => μ.toMeasure)
        (s := Finset.range n ∪ s.image d) (t := v) (fun i _ => hv i)
    have hfirst : (∏ i ∈ Finset.range n, μ.toMeasure (v i)) = P A := by
      have hA : P A = ∏ i ∈ Finset.range n, μ.toMeasure (a i) :=
        Measure.infinitePi_pi (fun _ : ℕ => μ.toMeasure)
          (s := Finset.range n) (t := a) (fun i _ => ha i)
      rw [hA]
      exact Finset.prod_congr rfl fun i hi => by
        simp only [v, if_pos (Finset.mem_range.mp hi)]
    have hlast : (∏ i ∈ s.image d, μ.toMeasure (v i)) =
        ∏ i ∈ s, μ.toMeasure (t i) := by
      have hinj : Set.InjOn d (s : Set ℕ) := by
        intro i _ j _ hij
        exact Nat.add_right_cancel hij
      rw [Finset.prod_image hinj]
      exact Finset.prod_congr rfl fun i _ => by simp [v, d]
    rw [he, hwhole, Finset.prod_union hd, hfirst, hlast, ← mul_assoc,
      ENNReal.inv_mul_cancel h0 htop, one_mul]
  have heq : ((P A)⁻¹ • (P.restrict A).map (walksDrop n) :
      Measure (ℕ → W9)) B = P B :=
    congrArg (fun Q : Measure (ℕ → W9) => Q B) hQ
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (walksDrop_measurable n) hB,
    Measure.restrict_apply ((walksDrop_measurable n) hB), Set.inter_comm] at heq
  rw [← heq, ← mul_assoc, ENNReal.mul_inv_cancel h0 htop, one_mul]

private theorem walksPrefix_split (n : ℕ) (A : Set (ℕ → W9))
    (hA : walksPrefixEvent n A) :
    MeasurableSet A ∧
      ∀ (μ : ExpTailSymmetricLaw) (B : Set (ℕ → W9)), MeasurableSet B →
        pathMeasure μ (A ∩ walksDrop n ⁻¹' B) = pathMeasure μ A * pathMeasure μ B := by
  classical
  let res := fun (ω : ℕ → W9) (i : Fin n) => ω i.val
  let I := res '' A
  let f := fun (x : ↥I) (i : ℕ) =>
    if hi : i < n then ({x.val ⟨i, hi⟩} : Set W9) else Set.univ
  let D := fun x : ↥I => Set.pi (Finset.range n : Set ℕ) (f x)
  have hf (x : ↥I) (i : ℕ) : MeasurableSet (f x i) := by
    dsimp only [f]
    split
    · exact measurableSet_singleton _
    · exact MeasurableSet.univ
  have hm (x : ↥I) : MeasurableSet (D x) :=
    MeasurableSet.pi (Finset.range n).countable_toSet (fun i _ => hf x i)
  have hc (x : ↥I) (ω : ℕ → W9) : ω ∈ D x ↔ res ω = x.val := by
    constructor
    · intro h
      funext i
      have hi : ω i.val ∈ f x i.val := h i.val (Finset.mem_range.mpr i.isLt)
      simpa [f, res, i.isLt] using hi
    · intro h i hi
      have hlt := Finset.mem_range.mp hi
      have he := congrFun h ⟨i, hlt⟩
      simpa [f, res, hlt] using he
  have he : A = ⋃ x : ↥I, D x := by
    ext ω
    constructor
    · intro hω
      let x : ↥I := ⟨res ω, ω, hω, rfl⟩
      exact Set.mem_iUnion.mpr ⟨x, (hc x ω).mpr rfl⟩
    · intro hω
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hω
      obtain ⟨ω', hω', he'⟩ := x.property
      apply hA ω' ω _ hω'
      intro i hi
      exact congrFun (he'.trans ((hc x ω).mp hx).symm) ⟨i, hi⟩
  have hd : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hij (Subtype.ext (((hc i ω).mp hi).symm.trans ((hc j ω).mp hj)))
  refine ⟨he.symm ▸ MeasurableSet.iUnion hm, ?_⟩
  intro μ B hB
  rw [he, Set.iUnion_inter]
  exact walksUnion_split (pathMeasure μ) D (fun _ => walksDrop n ⁻¹' B)
    hd hm (fun _ => (walksDrop_measurable n) hB) (pathMeasure μ B)
    (fun i => walksBox_split μ n (f i) (hf i) B hB)

private theorem walksPos_measurable (t : ℕ) :
    Measurable (fun ω : ℕ → W9 => groupWalkPos ω t) := by
  induction t with
  | zero =>
    simp only [groupWalkPos]
    exact measurable_const
  | succ t ih =>
    exact (measurable_of_countable (fun p : W9 × W9 => p.1 * p.2)).comp
      (ih.prodMk (measurable_pi_apply t))

private theorem walksFirst_measurable (C : Comb ℕ) (n : ℕ) :
    MeasurableSet {ω | returnTime C ω 1 = n} := by
  have hs (k : ℕ) : MeasurableSet {ω | returnTime C ω 1 = k + 1} := by
    simpa only [Set.mem_univ, and_true] using
      (walksPrefix_split (k + 1) _ (walksFirst_prefix C k Set.univ)).1
  cases n with
  | succ n => exact hs n
  | zero =>
    have he : {ω | returnTime C ω 1 = 0} =
        (⋃ k : ℕ, {ω | returnTime C ω 1 = k + 1})ᶜ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion]
      constructor
      · rintro h ⟨k, hk⟩
        omega
      · intro h
        by_contra hne
        exact h ⟨returnTime C ω 1 - 1, by omega⟩
    rw [he]
    exact (MeasurableSet.iUnion hs).compl

private theorem walksSelect_measurable {α β : Type}
    [MeasurableSpace α] [MeasurableSpace β]
    (τ : α → ℕ) (hτ : ∀ n, MeasurableSet {ω | τ ω = n})
    (f : ℕ → α → β) (hf : ∀ n, Measurable (f n)) :
    Measurable (fun ω => f (τ ω) ω) := by
  intro s hs
  have he : (fun ω => f (τ ω) ω) ⁻¹' s =
      ⋃ n : ℕ, {ω | τ ω = n} ∩ (f n) ⁻¹' s := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_setOf_eq]
    constructor
    · intro h
      exact ⟨τ ω, rfl, h⟩
    · rintro ⟨n, hn, h⟩
      rw [hn]
      exact h
  rw [he]
  exact MeasurableSet.iUnion fun n => (hτ n).inter (hf n hs)

private theorem walksRestart_measurable (C : Comb ℕ) :
    Measurable (walksRestart C) :=
  walksSelect_measurable (fun ω => returnTime C ω 1)
    (walksFirst_measurable C) walksDrop walksDrop_measurable

private theorem walksFirstStep_measurable (C : Comb ℕ) :
    Measurable (fun ω => walksExcursionSteps C ω 0) := by
  simp only [walksExcursionSteps_zero]
  apply walksSelect_measurable (fun ω => returnTime C ω 1)
    (walksFirst_measurable C) (fun n ω => walkPos ω n)
  intro n
  simpa only [walksGroup_pos] using walksPos_measurable n

private theorem walksExcursion_measurable (C : Comb ℕ) :
    Measurable (walksExcursionSteps C) := by
  apply measurable_pi_lambda
  intro i
  change Measurable (fun ω => walksExcursionSteps C ω i)
  induction i with
  | zero => exact walksFirstStep_measurable C
  | succ i ih =>
    simp only [walksExcursionSteps_succ]
    exact ih.comp (walksRestart_measurable C)

private theorem walksRestart_split (C : Comb ℕ) (μ : ExpTailSymmetricLaw)
    (hrec : ∀ᵐ ω ∂(pathMeasure μ), walksRecurrent C ω)
    (D : Set W9) (B : Set (ℕ → W9)) (hB : MeasurableSet B) :
    pathMeasure μ ((fun ω => walksExcursionSteps C ω 0) ⁻¹' D ∩
      walksRestart C ⁻¹' B) =
    pathMeasure μ ((fun ω => walksExcursionSteps C ω 0) ⁻¹' D) *
      pathMeasure μ B := by
  let P := pathMeasure μ
  let A := fun n : ℕ =>
    {ω | returnTime C ω 1 = n + 1 ∧ walkPos ω (n + 1) ∈ D}
  have hp (n : ℕ) := walksPrefix_split (n + 1) (A n) (walksFirst_prefix C n D)
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hij (Nat.succ.inj (hi.1.symm.trans hj.1))
  have hu (T : Set (ℕ → W9)) :
      P ((fun ω => walksExcursionSteps C ω 0) ⁻¹' D ∩ walksRestart C ⁻¹' T) =
        P (⋃ n : ℕ, A n ∩ walksDrop (n + 1) ⁻¹' T) := by
    apply measure_congr
    filter_upwards [hrec] with ω hω
    change (walksExcursionSteps C ω 0 ∈ D ∧ walksRestart C ω ∈ T) ↔
      ω ∈ ⋃ n : ℕ, A n ∩ walksDrop (n + 1) ⁻¹' T
    rw [walksExcursionSteps_zero, Set.mem_iUnion]
    have hpos : 0 < returnTime C ω 1 := (walksReturn_spec C ω hω 0).1
    constructor
    · rintro ⟨hD, hT⟩
      let n := returnTime C ω 1 - 1
      have hn : returnTime C ω 1 = n + 1 := by
        dsimp only [n]
        omega
      refine ⟨n, ⟨hn, ?_⟩, ?_⟩
      · rw [← hn]
        exact hD
      · change walksDrop (n + 1) ω ∈ T
        rw [← hn]
        exact hT
    · rintro ⟨n, ⟨hn, hD⟩, hT⟩
      unfold walksRestart
      rw [hn]
      exact ⟨hD, hT⟩
  have hv := hu Set.univ
  simp only [Set.preimage_univ, Set.inter_univ] at hv
  change P ((fun ω => walksExcursionSteps C ω 0) ⁻¹' D ∩ walksRestart C ⁻¹' B) =
    P ((fun ω => walksExcursionSteps C ω 0) ⁻¹' D) * P B
  rw [hu B, hv]
  exact walksUnion_split P A (fun n => walksDrop (n + 1) ⁻¹' B)
    hd (fun n => (hp n).1) (fun n => (walksDrop_measurable (n + 1)) hB)
    (P B) (fun n => (hp n).2 μ B hB)

set_option maxHeartbeats 600000 in
private theorem walksExcursion_box (C : Comb ℕ) (μ : ExpTailSymmetricLaw)
    (hrec : ∀ᵐ ω ∂(pathMeasure μ), walksRecurrent C ω)
    (Q : Measure W9) [IsProbabilityMeasure Q]
    (hq : ∀ D : Set W9, MeasurableSet D →
      pathMeasure μ ((fun ω => walksExcursionSteps C ω 0) ⁻¹' D) = Q D)
    (n : ℕ) :
    ∀ (s : Finset ℕ), (∀ i ∈ s, i < n) →
    ∀ (t : ℕ → Set W9), (∀ i, MeasurableSet (t i)) →
      pathMeasure μ (walksExcursionSteps C ⁻¹' Set.pi (s : Set ℕ) t) =
        ∏ i ∈ s, Q (t i) := by
  classical
  letI : IsProbabilityMeasure (pathMeasure μ) := walksPath_probability μ
  induction n with
  | zero =>
    intro s hs t ht
    have he : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact Nat.not_lt_zero i (hs i hi)
    subst s
    simp
  | succ n ih =>
    intro s hs t ht
    let r := (Finset.range n).filter (fun i => i + 1 ∈ s)
    let u := fun i : ℕ => t (i + 1)
    let D := if (0 : ℕ) ∈ s then t 0 else Set.univ
    let B := walksExcursionSteps C ⁻¹' Set.pi (r : Set ℕ) u
    have hr (i : ℕ) : i ∈ r ↔ i + 1 ∈ s := by
      simp only [r, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨by have := hs _ h; omega, h⟩⟩
    have hrn : ∀ i ∈ r, i < n := by
      intro i hi
      exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hD : MeasurableSet D := by
      dsimp only [D]
      split
      · exact ht 0
      · exact MeasurableSet.univ
    have hB : MeasurableSet B :=
      (walksExcursion_measurable C)
        (MeasurableSet.pi r.countable_toSet (fun i _ => ht (i + 1)))
    have he : walksExcursionSteps C ⁻¹' Set.pi (s : Set ℕ) t =
        (fun ω => walksExcursionSteps C ω 0) ⁻¹' D ∩ walksRestart C ⁻¹' B := by
      ext ω
      change (∀ i ∈ s, walksExcursionSteps C ω i ∈ t i) ↔
        walksExcursionSteps C ω 0 ∈ D ∧
          ∀ i ∈ r, walksExcursionSteps C (walksRestart C ω) i ∈ t (i + 1)
      constructor
      · intro h
        constructor
        · dsimp only [D]
          split
          · rename_i h0
            exact h 0 h0
          · exact Set.mem_univ _
        · intro i hi
          rw [← walksExcursionSteps_succ]
          exact h _ ((hr i).mp hi)
      · rintro ⟨h0, htail⟩ i hi
        cases i with
        | zero => simpa only [D, if_pos hi] using h0
        | succ i =>
          rw [walksExcursionSteps_succ]
          exact htail i ((hr i).mpr hi)
    have hp : (∏ i ∈ r.image Nat.succ, Q (t i)) = ∏ i ∈ r, Q (u i) := by
      have hinj : Set.InjOn Nat.succ (r : Set ℕ) :=
        fun _ _ _ _ h => Nat.succ.inj h
      rw [Finset.prod_image hinj]
      <;> rfl
    have hprod : (∏ i ∈ s, Q (t i)) = Q D * ∏ i ∈ r, Q (u i) := by
      by_cases h0 : (0 : ℕ) ∈ s
      · have hs' : s = insert 0 (r.image Nat.succ) := by
          ext i
          cases i with
          | zero => simp [h0]
          | succ i => simp [hr]
        have hd : (0 : ℕ) ∉ r.image Nat.succ := by simp
        calc
          (∏ i ∈ s, Q (t i)) =
              ∏ i ∈ insert 0 (r.image Nat.succ), Q (t i) := by rw [hs']
          _ = Q D * ∏ i ∈ r, Q (u i) := by
            rw [Finset.prod_insert hd, hp]
            simp only [D, if_pos h0]
      · have hs' : s = r.image Nat.succ := by
          ext i
          cases i with
          | zero => simp [h0]
          | succ i => simp [hr]
        calc
          (∏ i ∈ s, Q (t i)) =
              ∏ i ∈ r.image Nat.succ, Q (t i) := by rw [hs']
          _ = Q D * ∏ i ∈ r, Q (u i) := by
            rw [hp]
            simp only [D, if_neg h0, measure_univ, one_mul]
    rw [he, walksRestart_split C μ hrec D B hB, hq D hD, hprod]
    exact congrArg (fun z : ENNReal => Q D * z)
      (ih r hrn u (fun i => ht (i + 1)))

private theorem walksDiscrete_law (Q : Measure W9) [IsProbabilityMeasure Q] :
    ∃ ν : W9 → ℝ, (∀ g, 0 ≤ ν g) ∧ Summable ν ∧ (∑' g, ν g = 1) ∧
      Measure.sum (fun g : W9 => ENNReal.ofReal (ν g) • Measure.dirac g) = Q := by
  classical
  let ν := fun g : W9 => (Q {g}).toReal
  have he (s : Set W9) (hs : MeasurableSet s) :
      (∑' g : W9, Q ({g} ∩ s)) = Q s := by
    have hd : Pairwise (fun i j : W9 =>
        Disjoint (({i} : Set W9) ∩ s) ({j} ∩ s)) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro x hi hj
      exact hij ((Set.mem_singleton_iff.mp hi.1).symm.trans
        (Set.mem_singleton_iff.mp hj.1))
    have hu : (⋃ g : W9, ({g} : Set W9) ∩ s) = s := by
      ext x
      simp
    rw [← measure_iUnion hd (fun g => (measurableSet_singleton g).inter hs), hu]
  have ht : (∑' g : W9, Q {g}) = 1 := by
    simpa only [Set.inter_univ, measure_univ] using he Set.univ MeasurableSet.univ
  have hs : Summable ν := by
    apply ENNReal.summable_toReal
    rw [ht]
    exact ENNReal.one_ne_top
  have hsum : ∑' g, ν g = 1 := by
    have ho : ENNReal.ofReal (∑' g, ν g) = 1 := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun g => ENNReal.toReal_nonneg) hs]
      calc
        (∑' g, ENNReal.ofReal (ν g)) = ∑' g : W9, Q {g} :=
          tsum_congr fun g => ENNReal.ofReal_toReal (measure_ne_top Q _)
        _ = 1 := ht
    have hn : 0 ≤ ∑' g, ν g := tsum_nonneg fun _ => ENNReal.toReal_nonneg
    simpa only [ENNReal.toReal_ofReal hn, ENNReal.toReal_one] using
      congrArg ENNReal.toReal ho
  refine ⟨ν, fun g => ENNReal.toReal_nonneg, hs, hsum, ?_⟩
  ext s hsm
  rw [Measure.sum_apply _ hsm, ← he s hsm]
  refine tsum_congr fun g => ?_
  have hv : ENNReal.ofReal (ν g) = Q {g} :=
    ENNReal.ofReal_toReal (measure_ne_top Q _)
  rw [Measure.smul_apply, smul_eq_mul, hv, Measure.dirac_apply' _ hsm]
  by_cases hg : g ∈ s
  · have hi : ({g} : Set W9) ∩ s = {g} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, h.symm ▸ hg⟩⟩
    simp [hg, hi]
  · have hi : ({g} : Set W9) ∩ s = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, h⟩
      exact hg h
    simp [hg, hi]

private theorem walksExcursion_iid (C : Comb ℕ) (μ : ExpTailSymmetricLaw)
    (hrec : ∀ᵐ ω ∂(pathMeasure μ), walksRecurrent C ω) :
    ∃ ν : W9 → ℝ, (∀ g, 0 ≤ ν g) ∧ Summable ν ∧ (∑' g, ν g = 1) ∧
      MeasurePreserving (walksExcursionSteps C) (pathMeasure μ)
        (Measure.infinitePi (fun _ : ℕ =>
          Measure.sum (fun g : W9 => ENNReal.ofReal (ν g) • Measure.dirac g))) := by
  classical
  letI : IsProbabilityMeasure (pathMeasure μ) := walksPath_probability μ
  let Q := (pathMeasure μ).map (fun ω => walksExcursionSteps C ω 0)
  letI : IsProbabilityMeasure Q := by
    constructor
    unfold Q
    rw [Measure.map_apply (walksFirstStep_measurable C) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  have hq (D : Set W9) (hD : MeasurableSet D) :
      pathMeasure μ ((fun ω => walksExcursionSteps C ω 0) ⁻¹' D) = Q D :=
    (Measure.map_apply (walksFirstStep_measurable C) hD).symm
  obtain ⟨ν, hν, hs, hp, he⟩ := walksDiscrete_law Q
  refine ⟨ν, hν, hs, hp, ?_⟩
  rw [he]
  refine ⟨walksExcursion_measurable C, ?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  have hm : MeasurableSet (Set.pi (s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet ht
  rw [Measure.map_apply (walksExcursion_measurable C) hm]
  apply walksExcursion_box C μ hrec Q hq (s.sup id + 1) s _ t
    (fun i => (Set.to_countable (t i)).measurableSet)
  intro i hi
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)

private theorem walksFinite_measurable (n k : ℕ) (f : (Fin n → W9) → ℝ) :
    Measurable (fun ω : ℕ → W9 => f (fun i => groupWalkPos ω (i.val + k))) := by
  exact (measurable_of_countable f).comp
    (measurable_pi_lambda fun i : Fin n => walksPos_measurable (i.val + k))

private theorem walksEventually_measurable
    (f : (ℕ → W9) → ℝ) (F : ℕ → (ℕ → W9) → ℝ)
    (hF : ∀ n, Measurable (F n))
    (h : ∀ ω, ∀ᶠ n : ℕ in atTop, F n ω = f ω) :
    Measurable f := by
  intro s hs
  have he : f ⁻¹' s = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), (F n) ⁻¹' s := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter]
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h ω)
    constructor
    · intro hf
      exact ⟨N, fun n hn => by rw [hN n hn]; exact hf⟩
    · rintro ⟨M, hM⟩
      have hm := hM (max M N) (le_max_left _ _)
      rw [hN _ (le_max_right _ _)] at hm
      exact hm
  rw [he]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => hF n hs

private theorem walksIntersection_stable {V : Type} [AddCommGroup V]
    [Module (ZMod 2) V] (T : Submodule (ZMod 2) V)
    (hT : FiniteDimensional (ZMod 2) ↥T)
    (A : ℕ → Submodule (ZMod 2) V) :
    ∀ᶠ n : ℕ in atTop,
      T ⊓ (⨆ i : Fin n, A i.val) = T ⊓ (⨆ i : ℕ, A i) := by
  classical
  letI : FiniteDimensional (ZMod 2) ↥T := hT
  let e := (Module.finBasis (ZMod 2) ↥T).equivFun
  letI : Finite ↥T := Finite.of_injective e e.injective
  let B := fun n : ℕ => ⨆ i : Fin n, A i.val
  have hm : Monotone B := by
    intro m n hmn
    refine iSup_le fun i => ?_
    exact le_iSup (fun j : Fin n => A j.val) ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
  have he : (⨆ i : ℕ, A i) = ⨆ n : ℕ, B n := by
    apply le_antisymm
    · refine iSup_le fun i => le_trans ?_ (le_iSup B (i + 1))
      exact le_iSup (fun j : Fin (i + 1) => A j.val) ⟨i, Nat.lt_succ_self i⟩
    · exact iSup_le fun n => iSup_le fun i => le_iSup A i.val
  have hx (x : ↥T) :
      ∀ᶠ n : ℕ in atTop, x.val ∈ (⨆ i : ℕ, A i) → x.val ∈ B n := by
    by_cases hx' : x.val ∈ (⨆ i : ℕ, A i)
    · rw [he] at hx'
      obtain ⟨m, hm'⟩ := (Submodule.mem_iSup_of_directed B hm.directed_le).mp hx'
      filter_upwards [eventually_ge_atTop m] with n hn
      exact fun _ => hm hn hm'
    · exact Eventually.of_forall fun _ hmem => (hx' hmem).elim
  filter_upwards [eventually_all.mpr hx] with n hn
  apply le_antisymm
  · exact inf_le_inf_left _ (iSup_le fun i => le_iSup A i.val)
  · rintro x ⟨hxt, hxa⟩
    exact ⟨hxt, hn ⟨x, hxt⟩ hxa⟩

private def walksLoss (L : LabelledComb ℕ)
    (T : Submodule (ZMod 2) (WalksFibre L)) (ω : ℕ → W9) : ℝ :=
  (Module.finrank (ZMod 2) ↥T : ℝ) -
    (Module.finrank (ZMod 2)
      ↥(T ⊓ ⨆ t : ℕ, T.map
        (walksLinear L (groupWalkPos ω (t + 1))).toLinearMap) : ℝ)

private theorem walksLoss_measurable (L : LabelledComb ℕ)
    (T : Submodule (ZMod 2) (WalksFibre L))
    (hT : FiniteDimensional (ZMod 2) ↥T) :
    Measurable (walksLoss L T) := by
  let d := fun U : Submodule (ZMod 2) (WalksFibre L) =>
    (Module.finrank (ZMod 2) ↥T : ℝ) - (Module.finrank (ZMod 2) ↥U : ℝ)
  let A := fun (ω : ℕ → W9) (t : ℕ) =>
    T.map (walksLinear L (groupWalkPos ω (t + 1))).toLinearMap
  let F := fun (n : ℕ) (ω : ℕ → W9) => d (T ⊓ ⨆ i : Fin n, A ω i.val)
  apply walksEventually_measurable (walksLoss L T) F
  · intro n
    exact walksFinite_measurable n 1 (fun x =>
      d (T ⊓ ⨆ i : Fin n, T.map (walksLinear L (x i)).toLinearMap))
  · intro ω
    filter_upwards [walksIntersection_stable T hT (A ω)] with n hn
    exact congrArg d hn

set_option maxHeartbeats 600000 in
private theorem walksReturn_rank (L : LabelledComb ℕ) (ω : ℕ → W9)
    (h : walksRecurrent L.comb ω)
    (S : Submodule (ZMod 2) (GradedF2 L.dim)) (n : ℕ) :
    (Module.finrank (ZMod 2)
      ↥(⨆ s : Fin n, (S.map (walksRootMap L)).map
        (walksLinear L (groupWalkPos (walksExcursionSteps L.comb ω) s.val)).toLinearMap) : ℝ) =
    (Module.finrank (ZMod 2)
      ↥(⨆ s : Fin n, S.map (rootReturnMatrix L ω s.val).toLinearMap) : ℝ) := by
  let U := ⨆ s : Fin n, S.map (rootReturnMatrix L ω s.val).toLinearMap
  have he : (⨆ s : Fin n, (S.map (walksRootMap L)).map
        (walksLinear L (groupWalkPos (walksExcursionSteps L.comb ω) s.val)).toLinearMap) =
      U.map (walksRootMap L) := by
    unfold U
    rw [Submodule.map_iSup]
    refine iSup_congr fun s => ?_
    rw [walksExcursion_pos]
    exact walksReturn_map L ω h S s.val
  have hinj : Function.Injective (walksRootMap L) := by
    intro x y hxy
    simpa [walksRootMap] using
      congrArg (fun f : WalksFibre L => f CombSite.root) hxy
  have hd : Module.finrank (ZMod 2) ↥(U.map (walksRootMap L)) =
      Module.finrank (ZMod 2) ↥U :=
    (Submodule.equivMapOfInjective (walksRootMap L) hinj U).finrank_eq.symm
  exact (congrArg (fun V : Submodule (ZMod 2) (WalksFibre L) =>
    (Module.finrank (ZMod 2) ↥V : ℝ)) he).trans
      (congrArg (fun k : ℕ => (k : ℝ)) hd)

private theorem walksReturn_loss (L : LabelledComb ℕ) (ω : ℕ → W9)
    (h : walksRecurrent L.comb ω)
    (S : Submodule (ZMod 2) (GradedF2 L.dim)) :
    walksLoss L (S.map (walksRootMap L)) (walksExcursionSteps L.comb ω) =
      walksLoss L (S.map (walksRootMap L)) ω := by
  let T := S.map (walksRootMap L)
  let d := fun U : Submodule (ZMod 2) (WalksFibre L) =>
    (Module.finrank (ZMod 2) ↥T : ℝ) - (Module.finrank (ZMod 2) ↥U : ℝ)
  have he := walksReturn_intersection L ω h S
  have h₁ :
      (⨆ s : ℕ, T.map (walksLinear L
        (groupWalkPos (walksExcursionSteps L.comb ω) (s + 1))).toLinearMap) =
      (⨆ s : ℕ, T.map (walksLinear L
        (walkPos ω (returnTime L.comb ω (s + 1)))).toLinearMap) := by
    refine iSup_congr fun s => ?_
    rw [walksExcursion_pos]
  have h₂ :
      (⨆ t : ℕ, T.map (walksLinear L (groupWalkPos ω (t + 1))).toLinearMap) =
      (⨆ t : ℕ, T.map (walksLinear L (walkPos ω (t + 1))).toLinearMap) := by
    refine iSup_congr fun t => ?_
    rw [walksGroup_pos]
  exact congrArg d ((congrArg (fun U => T ⊓ U) h₁).trans
    (he.trans (congrArg (fun U => T ⊓ U) h₂).symm))

private theorem walksReturn_limit (hDA22 : DA22Hypothesis)
    (L : LabelledComb ℕ) (μ : ExpTailSymmetricLaw)
    (S : Submodule (ZMod 2) (GradedF2 L.dim))
    (hS : FiniteDimensional (ZMod 2) ↥S) :
    Tendsto (fun n : ℕ =>
      (∫ ω, (Module.finrank (ZMod 2)
        ↥(⨆ s : Fin n, S.map (rootReturnMatrix L ω s.val).toLinearMap) : ℝ)
          ∂(pathMeasure μ)) / (n : ℝ))
      atTop (𝓝 (walksDefect L μ (S.map (walksRootMap L)))) := by
  classical
  let T := S.map (walksRootMap L)
  letI : FiniteDimensional (ZMod 2) ↥S := hS
  have hT : FiniteDimensional (ZMod 2) ↥T := by
    dsimp [T]
    infer_instance
  have hrec : ∀ᵐ ω ∂(pathMeasure μ), walksRecurrent L.comb ω :=
    (lem_basic_a L.comb μ).1
  obtain ⟨ν, hν, hs, hp, hmap⟩ := walksExcursion_iid L.comb μ hrec
  let P := Measure.infinitePi (fun _ : ℕ =>
    Measure.sum (fun g : W9 => ENNReal.ofReal (ν g) • Measure.dirac g))
  let F := fun (n : ℕ) (ω : ℕ → W9) =>
    (Module.finrank (ZMod 2)
      ↥(⨆ t : Fin n, T.map (walksLinear L (groupWalkPos ω t.val)).toLinearMap) : ℝ)
  have hF (n : ℕ) : Measurable (F n) :=
    walksFinite_measurable n 0 (fun x =>
      (Module.finrank (ZMod 2)
        ↥(⨆ t : Fin n, T.map (walksLinear L (x t)).toLinearMap) : ℝ))
  have hint (f : (ℕ → W9) → ℝ) (hf : Measurable f) :
      (∫ ω, f ω ∂P) =
        ∫ ω, f (walksExcursionSteps L.comb ω) ∂(pathMeasure μ) := by
    have he : Measure.map (walksExcursionSteps L.comb) (pathMeasure μ) = P :=
      hmap.map_eq
    rw [← he]
    exact integral_map hmap.measurable.aemeasurable hf.aestronglyMeasurable
  have hd : (∫ ω, walksLoss L T ω ∂P) = walksDefect L μ T := by
    rw [hint _ (walksLoss_measurable L T hT)]
    apply integral_congr_ae
    filter_upwards [hrec] with ω hω
    exact walksReturn_loss L ω hω S
  have hlim := (hDA22 W9 ν hν hs hp (WalksFibre L) (walksLinear L) T hT).2.1
  change Tendsto (fun n : ℕ => (∫ ω, F n ω ∂P) / (n : ℝ))
    atTop (𝓝 (∫ ω, walksLoss L T ω ∂P)) at hlim
  rw [hd] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  rw [hint _ (hF n)]
  apply congrArg (fun r : ℝ => r / (n : ℝ))
  apply integral_congr_ae
  filter_upwards [hrec] with ω hω
  exact walksReturn_rank L ω hω S n

private theorem walksSpan_singletons {V : Type} [AddCommGroup V]
    [Module (ZMod 2) V] {α : Type} (v : α → V) :
    (⨆ a : α, Submodule.span (ZMod 2) ({v a} : Set V)) =
      Submodule.span (ZMod 2) (Set.image v Set.univ) := by
  apply le_antisymm
  · refine iSup_le fun a => Submodule.span_le.mpr ?_
    intro x hx
    obtain rfl : x = v a := Set.mem_singleton_iff.mp hx
    exact Submodule.subset_span ⟨a, Set.mem_univ _, rfl⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨a, _, rfl⟩
    exact (le_iSup (fun b : α =>
      Submodule.span (ZMod 2) ({v b} : Set V)) a)
        (Submodule.subset_span (Set.mem_singleton _))

private theorem walksVector_limit (hDA22 : DA22Hypothesis)
    (L : LabelledComb ℕ) (μ : ExpTailSymmetricLaw) :
    Tendsto (fun n : ℕ => expectedVectorSpan L μ n / (n : ℝ))
      atTop (𝓝 (walksDefect L μ
        (Submodule.span (ZMod 2) ({walksRootMap L L.rootVec} : Set (WalksFibre L))))) := by
  let S := Submodule.span (ZMod 2) ({L.rootVec} : Set (GradedF2 L.dim))
  have hS : FiniteDimensional (ZMod 2) ↥S := by
    dsimp [S]
    infer_instance
  have h := walksReturn_limit hDA22 L μ S hS
  have he (n : ℕ) (ω : ℕ → W9) :
      (⨆ s : Fin n, S.map (rootReturnMatrix L ω s.val).toLinearMap) =
        Submodule.span (ZMod 2)
          (Set.image (fun s : Fin n => rootReturnMatrix L ω s.val L.rootVec) Set.univ) := by
    simp only [S, Submodule.map_span, Set.image_singleton]
    exact walksSpan_singletons (fun s : Fin n => rootReturnMatrix L ω s.val L.rootVec)
  have hr : S.map (walksRootMap L) =
      Submodule.span (ZMod 2) ({walksRootMap L L.rootVec} : Set (WalksFibre L)) := by
    simp only [S, Submodule.map_span, Set.image_singleton]
  rw [← hr]
  refine h.congr' (Eventually.of_forall fun n => ?_)
  unfold expectedVectorSpan
  apply congrArg (fun r : ℝ => r / (n : ℝ))
  apply integral_congr_ae
  filter_upwards with ω
  exact congrArg (fun U : Submodule (ZMod 2) (GradedF2 L.dim) =>
    (Module.finrank (ZMod 2) ↥U : ℝ)) (he n ω)

private theorem walksVector_lower (hDA22 : DA22Hypothesis)
    (L : LabelledComb ℕ) (μ : ExpTailSymmetricLaw)
    (ζ : ℝ) (hζ : ∀ n : ℕ, 1 ≤ n → ζ * (n : ℝ) ≤ expectedVectorSpan L μ n)
    (n : ℕ) (hn : 1 ≤ n) :
    ζ ≤ walksRate L μ
      (Submodule.span (ZMod 2) ({walksRootMap L L.rootVec} : Set (WalksFibre L))) n := by
  let S := Submodule.span (ZMod 2) ({walksRootMap L L.rootVec} : Set (WalksFibre L))
  have hS : FiniteDimensional (ZMod 2) ↥S := by
    dsimp [S]
    infer_instance
  refine le_trans ?_ (walksRate_lower hDA22 L μ S hS n hn)
  apply ge_of_tendsto (walksVector_limit hDA22 L μ)
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  exact (le_div_iff₀ hm').mpr (hζ m hm)

private theorem walksSubspace_zero (hDA22 : DA22Hypothesis)
    (L : LabelledComb ℕ) (μ : ExpTailSymmetricLaw) (i : ℕ)
    (hi : Tendsto (fun n : ℕ => expectedSubspaceSpan L μ i n / (n : ℝ))
      atTop (𝓝 0)) (g : W9) :
    Tendsto (walksRate L μ
      (((subspaceW L.dim i).map (walksRootMap L)).map (walksLinear L g).toLinearMap))
      atTop (𝓝 0) := by
  letI : FiniteDimensional (ZMod 2) ↥(subspaceW L.dim i) :=
    walksSubspaceW_finite L.dim i
  have h := walksReturn_limit hDA22 L μ (subspaceW L.dim i) inferInstance
  have hz : walksDefect L μ ((subspaceW L.dim i).map (walksRootMap L)) = 0 :=
    tendsto_nhds_unique h hi
  exact (walksDA22 hDA22 L μ ((subspaceW L.dim i).map (walksRootMap L))
    inferInstance).2.2 hz g

private theorem walksEntropy_lower
    {Γ : Type} [Group Γ] [DecidableEq Γ] [Countable Γ]
    (π : W9 →* Γ) (hDA22 : DA22Hypothesis)
    (L : LabelledComb ℕ) (μ : ExpTailSymmetricLaw)
    (hker : π.ker ≤ (combAction L).ker)
    (ζ : ℝ) (hζ : ∀ n : ℕ, 1 ≤ n → ζ * (n : ℝ) ≤ expectedVectorSpan L μ n)
    (n : ℕ) (hn : 1 ≤ n) :
    (min (μ.prob 1) (μ.prob (FreeInvolutions.gen 8)) * Real.log 2) * ζ ≤
      shannonEntropy (convPow π μ n) / (n : ℝ) := by
  have hbker : ∀ x : W9, π x = 1 → walksTranslation L x = 0 := by
    intro x hx
    have hx' : x ∈ π.ker := hx
    have hx'' : combAction L x = 1 := hker hx'
    simp [walksTranslation, hx'']
  have he := walksMarked_entropy π μ (walksLinear L) (walksTranslation L)
    (walksTranslation_mul L) hbker (FreeInvolutions.gen 8)
    (walksLinear_gen L) (walksTranslation_gen_ne L) n
  rw [walksTranslation_gen] at he
  have hc : 0 ≤ min (μ.prob 1) (μ.prob (FreeInvolutions.gen 8)) * Real.log 2 :=
    mul_nonneg (le_min (μ.pos _).le (μ.pos _).le)
      (Real.log_nonneg (by norm_num))
  have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  refine le_trans
    (mul_le_mul_of_nonneg_left (walksVector_lower hDA22 L μ ζ hζ n hn) hc) ?_
  unfold walksRate
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right he hn'

private theorem walks_nonLiouville
    {Γ : Type} [Group Γ] [DecidableEq Γ] [Countable Γ]
    (π : W9 →* Γ) (hπ : Function.Surjective π)
    (hDA22 : DA22Hypothesis) (hKV : EntropyCriterion)
    (L : LabelledComb ℕ) (μ : ExpTailSymmetricLaw)
    (hker : π.ker ≤ (combAction L).ker)
    (hgrowth : ∃ ζ : ℝ, 0 < ζ ∧
      ∀ n : ℕ, 1 ≤ n → ζ * (n : ℝ) ≤ expectedVectorSpan L μ n) :
    ¬ IsWalkLiouville π μ := by
  rintro hL
  obtain ⟨ζ, hζ0, hζ⟩ := hgrowth
  have hlim := (walk_entropy_criterion hKV π hπ μ).mp hL
  have hc : 0 < (min (μ.prob 1) (μ.prob (FreeInvolutions.gen 8)) *
      Real.log 2) * ζ :=
    mul_pos (mul_pos (lt_min (μ.pos _) (μ.pos _))
      (Real.log_pos (by norm_num))) hζ0
  apply (not_le_of_gt hc)
  unfold HasAsymptoticEntropy at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact walksEntropy_lower π hDA22 L μ hker ζ hζ n hn

private def walksReflection (b : ℤ) : Equiv.Perm ℤ where
  toFun z := b - z
  invFun z := b - z
  left_inv z := sub_sub_cancel b z
  right_inv z := sub_sub_cancel b z

private def walksCoordinate (i : Fin 9) : Option (Fin 3) :=
  match i.val with
  | 0 | 1 => some 0
  | 2 | 3 => some 1
  | 5 | 6 => some 2
  | _ => none

private def walksBaseGen (i : Fin 9) (j : Fin 3) : Equiv.Perm ℤ :=
  if walksCoordinate i = some j then walksReflection (i.val : ℤ) else 1

private theorem walksBaseGen_sq (i : Fin 9) :
    walksBaseGen i * walksBaseGen i = 1 := by
  funext j
  apply Equiv.ext
  intro z
  by_cases h : walksCoordinate i = some j
  · simp [walksBaseGen, h, walksReflection]
  · simp [walksBaseGen, h]

private def walksBase : W9 →* (Fin 3 → Equiv.Perm ℤ) :=
  FreeInvolutions.lift walksBaseGen walksBaseGen_sq

private theorem walksBase_word (w : List (Fin 9)) :
    ∃ s : Fin 3 → Bool, ∀ (j : Fin 3) (z : ℤ),
      (w.map walksBaseGen).prod j z =
        if s j = true then (w.map walksBaseGen).prod j 0 - z
        else (w.map walksBaseGen).prod j 0 + z := by
  induction w with
  | nil =>
    refine ⟨fun _ => false, ?_⟩
    intro j z
    simp
  | cons a w ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨fun j => if walksCoordinate a = some j then !(s j) else s j, ?_⟩
    intro j z
    simp only [List.map_cons, List.prod_cons, Pi.mul_apply, Equiv.Perm.mul_apply]
    rw [hs j z]
    by_cases h : walksCoordinate a = some j
    · cases hj : s j <;>
        simp [walksBaseGen, h, hj, walksReflection] <;> omega
    · simp [walksBaseGen, h]

private theorem walksBase_shape (x : W9) :
    ∃ s : Fin 3 → Bool, ∀ (j : Fin 3) (z : ℤ),
      walksBase x j z =
        if s j = true then walksBase x j 0 - z else walksBase x j 0 + z :=
  walksBase_word x.word

private def walksSigns (x : W9) : Fin 3 → Bool :=
  Classical.choose (walksBase_shape x)

private theorem walksSigns_spec (x : W9) (j : Fin 3) (z : ℤ) :
    walksBase x j z =
      if walksSigns x j = true then walksBase x j 0 - z else walksBase x j 0 + z :=
  Classical.choose_spec (walksBase_shape x) j z

private theorem walksBase_inv_apply (x : W9) (j : Fin 3) (z : ℤ) :
    walksBase x j (walksBase x⁻¹ j z) = z := by
  rw [map_inv]
  exact (walksBase x j).apply_symm_apply z

private def walksTranslations : Subgroup W9 where
  carrier := {x | ∀ (j : Fin 3) (z : ℤ),
    walksBase x j z = walksBase x j 0 + z}
  one_mem' := by
    intro j z
    simp
  mul_mem' := by
    intro x y hx hy j z
    simp only [map_mul, Pi.mul_apply, Equiv.Perm.mul_apply]
    rw [hx j (walksBase y j z), hx j (walksBase y j 0), hy j z, add_assoc]
  inv_mem' := by
    intro x hx j z
    apply (walksBase x j).injective
    have h0 := walksBase_inv_apply x j 0
    rw [hx j (walksBase x⁻¹ j 0)] at h0
    rw [walksBase_inv_apply, hx j (walksBase x⁻¹ j 0 + z)]
    omega

private theorem walksSigns_diff (x y : W9) (h : walksSigns x = walksSigns y) :
    x⁻¹ * y ∈ walksTranslations := by
  intro j z
  simp only [map_mul, Pi.mul_apply, Equiv.Perm.mul_apply]
  apply (walksBase x j).injective
  rw [walksBase_inv_apply]
  have h0 := walksBase_inv_apply x j (walksBase y j 0)
  rw [walksSigns_spec x j (walksBase x⁻¹ j (walksBase y j 0))] at h0
  rw [walksSigns_spec x j (walksBase x⁻¹ j (walksBase y j 0) + z)]
  have hy := walksSigns_spec y j z
  rw [← h] at hy
  by_cases hs : walksSigns x j = true
  · simp only [if_pos hs] at h0 hy ⊢
    omega
  · simp only [if_neg hs] at h0 hy ⊢
    omega

private theorem walksTranslations_comm {x y : W9}
    (hx : x ∈ walksTranslations) (hy : y ∈ walksTranslations) :
    walksBase x * walksBase y = walksBase y * walksBase x := by
  funext j
  apply Equiv.ext
  intro z
  simp only [Pi.mul_apply, Equiv.Perm.mul_apply]
  rw [hx j (walksBase y j z), hy j (walksBase x j z), hx j z, hy j z]
  omega

private theorem walksBase_virtuallyAbelian {G : Type} [Group G]
    (q : W9 →* G) (hq : Function.Surjective q)
    (hfactor : ∀ x y : W9, walksBase x = walksBase y → q x = q y) :
    IsVirtuallyAbelian G := by
  classical
  let H := walksTranslations.map q
  refine ⟨H, ?_, ?_⟩
  · let I := Set.range walksSigns
    let rep : ↥I → W9 := fun i => Classical.choose i.property
    have hrep (i : ↥I) : walksSigns (rep i) = i.val :=
      Classical.choose_spec i.property
    let f : ↥I → G ⧸ H := fun i => ↑(q (rep i))
    have hf : Function.Surjective f := by
      intro z
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
      obtain ⟨x, rfl⟩ := hq g
      let i : ↥I := ⟨walksSigns x, x, rfl⟩
      refine ⟨i, ?_⟩
      change (↑(q (rep i)) : G ⧸ H) = ↑(q x)
      apply QuotientGroup.eq.mpr
      refine ⟨(rep i)⁻¹ * x, walksSigns_diff (rep i) x (hrep i), ?_⟩
      simp
    letI : Finite (G ⧸ H) := Finite.of_surjective f hf
    constructor
    change Nat.card (G ⧸ H) ≠ 0
    exact Nat.card_pos.ne'
  · intro x y
    obtain ⟨u, hu, hux⟩ := x.property
    obtain ⟨v, hv, hvy⟩ := y.property
    apply Subtype.ext
    change x.val * y.val = y.val * x.val
    rw [← hux, ← hvy, ← map_mul, ← map_mul]
    apply hfactor
    rw [map_mul, map_mul]
    exact walksTranslations_comm hu hv

private theorem walksBase_image_normal {G : Type} [Group G]
    (q : W9 →* G) (hq : Function.Surjective q) :
    (walksBase.ker.map q).Normal := by
  constructor
  intro x hx g
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hq g
  refine ⟨b * a * b⁻¹, ?_, by simp⟩
  change walksBase a = 1 at ha
  change walksBase (b * a * b⁻¹) = 1
  simp [ha]

private theorem walksBase_quotient {G : Type} [Group G]
    (q : W9 →* G) (hq : Function.Surjective q)
    [(walksBase.ker.map q).Normal] :
    IsVirtuallyAbelian (G ⧸ walksBase.ker.map q) := by
  let N := walksBase.ker.map q
  let p := (QuotientGroup.mk' N).comp q
  have hp : Function.Surjective p :=
    (QuotientGroup.mk'_surjective N).comp hq
  apply walksBase_virtuallyAbelian p hp
  intro x y hxy
  change (↑(q x) : G ⧸ N) = ↑(q y)
  apply QuotientGroup.eq.mpr
  refine ⟨x⁻¹ * y, ?_, by simp⟩
  change walksBase (x⁻¹ * y) = 1
  simp [hxy]

private theorem walksHarmonic_sum (μ : ExpTailSymmetricLaw) (F : W9 → ℝ)
    (C : ℝ) (hC : ∀ x, |F x| ≤ C)
    (hF : IsWalkHarmonic (MonoidHom.id W9) μ F) (x : W9) :
    HasSum (fun y : W9 => μ.prob y * F (x * y)) (F x) := by
  have hs : Summable (fun y : W9 => μ.prob y * F (x * y)) := by
    refine Summable.of_norm_bounded (μ.summable_prob.mul_right C) ?_
    intro y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (μ.pos y)]
    exact mul_le_mul_of_nonneg_left (hC _) (μ.pos y).le
  have he : F x = ∑' y : W9, μ.prob y * F (x * y) := hF x
  rw [he]
  exact hs.hasSum

private theorem walksHarmonic_shift (μ : ExpTailSymmetricLaw) (F : W9 → ℝ)
    (hF : IsWalkHarmonic (MonoidHom.id W9) μ F) (g : W9) :
    IsWalkHarmonic (MonoidHom.id W9) μ (fun x => F (g * x)) := by
  intro x
  simpa only [mul_assoc] using hF (g * x)

private theorem walksHarmonic_energy (μ : ExpTailSymmetricLaw)
    (F G : W9 → ℝ) (C : ℝ)
    (hCF : ∀ x, |F x| ≤ C) (hCG : ∀ x, |G x| ≤ C)
    (hF : IsWalkHarmonic (MonoidHom.id W9) μ F)
    (hG : IsWalkHarmonic (MonoidHom.id W9) μ G)
    (a : ℝ) (ha : 0 < a)
    (hstep : ∀ x : W9, ∃ s : W9, a ≤ μ.prob s ∧ F (x * s) = G x)
    (n : ℕ) (x : W9) :
    F x ^ 2 + (n : ℝ) * a * (G x - F x) ^ 2 ≤ C ^ 2 := by
  induction n generalizing x with
  | zero =>
    have hx := hCF x
    have h0 := abs_nonneg (F x)
    simp only [Nat.cast_zero, zero_mul, add_zero]
    nlinarith [sq_abs (F x)]
  | succ n ih =>
    let m := (n : ℝ) * a
    let d := G x - F x
    have hm : 0 ≤ m := mul_nonneg (Nat.cast_nonneg _) ha.le
    have hp : HasSum μ.prob 1 := by
      simpa only [μ.tsum_prob] using μ.summable_prob.hasSum
    have hf := walksHarmonic_sum μ F C hCF hF x
    have hg := walksHarmonic_sum μ G C hCG hG x
    let K := C ^ 2 + F x ^ 2 + m * d ^ 2
    let D : W9 → ℝ := fun y =>
      μ.prob y * K - μ.prob y * F (x * y) * (2 * F x) -
        (μ.prob y * G (x * y) - μ.prob y * F (x * y)) * (2 * m * d)
    have hsum : HasSum D
        (1 * K - F x * (2 * F x) - (G x - F x) * (2 * m * d)) := by
      exact ((hp.mul_right K).sub (hf.mul_right (2 * F x))).sub
        ((hg.sub hf).mul_right (2 * m * d))
    have hpoint (y : W9) :
        μ.prob y * (F (x * y) - F x) ^ 2 ≤ D y := by
      have hi : F (x * y) ^ 2 + m * (G (x * y) - F (x * y)) ^ 2 ≤ C ^ 2 :=
        ih (x * y)
      have h1 := mul_le_mul_of_nonneg_left hi (μ.pos y).le
      have h2 := mul_nonneg (mul_nonneg (μ.pos y).le hm)
        (sq_nonneg (G (x * y) - F (x * y) - d))
      dsimp only [D, K]
      linarith only [h1, h2]
    obtain ⟨s, hs, hval⟩ := hstep x
    have hnonneg (y : W9) : 0 ≤ D y :=
      le_trans (mul_nonneg (μ.pos y).le (sq_nonneg _)) (hpoint y)
    have htotal : D s ≤ ∑' y : W9, D y :=
      hsum.summable.le_tsum s (fun y _ => hnonneg y)
    have hbound := (mul_le_mul_of_nonneg_right hs
      (sq_nonneg (F (x * s) - F x))).trans ((hpoint s).trans htotal)
    rw [hsum.tsum_eq, hval] at hbound
    dsimp only [K, m, d] at hbound
    rw [Nat.cast_succ]
    linarith only [hbound]

private theorem walksHarmonic_equal (μ : ExpTailSymmetricLaw)
    (F G : W9 → ℝ) (C : ℝ)
    (hCF : ∀ x, |F x| ≤ C) (hCG : ∀ x, |G x| ≤ C)
    (hF : IsWalkHarmonic (MonoidHom.id W9) μ F)
    (hG : IsWalkHarmonic (MonoidHom.id W9) μ G)
    (a : ℝ) (ha : 0 < a)
    (hstep : ∀ x : W9, ∃ s : W9, a ≤ μ.prob s ∧ F (x * s) = G x) :
    ∀ x : W9, F x = G x := by
  intro x
  by_contra hne
  have hd : 0 < a * (G x - F x) ^ 2 :=
    mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne)))
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2 / (a * (G x - F x) ^ 2))
  have hlt := (div_lt_iff₀ hd).mp hn
  have hle := walksHarmonic_energy μ F G C hCF hCG hF hG a ha hstep n x
  linarith [sq_nonneg (F x)]

private theorem walksFinite_choices (μ : ExpTailSymmetricLaw)
    {I : Type} [Finite I] (code : W9 → I) (pick : W9 → W9) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : W9, ∃ y : W9,
      a ≤ μ.prob (pick y) ∧ code x = code y := by
  classical
  let R := Set.range code
  let r : ↥R → W9 := fun i => Classical.choose i.property
  have hr (i : ↥R) : code (r i) = i.val :=
    Classical.choose_spec i.property
  letI : Fintype ↥R := Fintype.ofFinite _
  let i0 : ↥R := ⟨code 1, 1, rfl⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image (Finset.univ : Finset ↥R)
    (fun j => μ.prob (pick (r j))) ⟨i0, Finset.mem_univ _⟩
  refine ⟨μ.prob (pick (r i)), μ.pos _, ?_⟩
  intro x
  let j : ↥R := ⟨code x, x, rfl⟩
  exact ⟨r j, hi j (Finset.mem_univ _), (hr j).symm⟩

private theorem walksBase_translation_invariant (μ : ExpTailSymmetricLaw)
    (F : W9 → ℝ) (C : ℝ) (hC : ∀ x, |F x| ≤ C)
    (hF : IsWalkHarmonic (MonoidHom.id W9) μ F)
    (hdesc : ∀ x y : W9, walksBase x = walksBase y → F x = F y)
    (t : W9) (ht : t ∈ walksTranslations) :
    ∀ x : W9, F x = F (t * x) := by
  obtain ⟨a, ha, hchoice⟩ := walksFinite_choices μ
    (fun x => walksSigns x⁻¹) (fun y => y⁻¹ * t * y)
  apply walksHarmonic_equal μ F (fun x => F (t * x)) C hC
    (fun x => hC (t * x)) hF (walksHarmonic_shift μ F hF t) a ha
  intro x
  obtain ⟨y, hy, hxy⟩ := hchoice x
  refine ⟨y⁻¹ * t * y, hy, ?_⟩
  have hd : x * y⁻¹ ∈ walksTranslations := by
    simpa only [inv_inv] using walksSigns_diff x⁻¹ y⁻¹ hxy
  have hc := walksTranslations_comm ht hd
  rw [map_mul, map_inv] at hc
  apply hdesc
  simp only [map_mul, map_inv]
  have he := congrArg (fun p => p * walksBase y) hc
  simp only [mul_assoc, inv_mul_cancel, mul_one] at he
  simpa only [mul_assoc] using he.symm

private theorem walksBase_right_invariant (μ : ExpTailSymmetricLaw)
    (F : W9 → ℝ) (C : ℝ) (hC : ∀ x, |F x| ≤ C)
    (hF : IsWalkHarmonic (MonoidHom.id W9) μ F)
    (hdesc : ∀ x y : W9, walksBase x = walksBase y → F x = F y)
    (x t : W9) (ht : t ∈ walksTranslations) :
    F x = F (x * t) := by
  have hd : ∀ u v : W9, walksBase u = walksBase v →
      F (x * u) = F (x * v) := by
    intro u v huv
    apply hdesc
    simp only [map_mul, huv]
  have h := walksBase_translation_invariant μ (fun u => F (x * u)) C
    (fun u => hC (x * u)) (walksHarmonic_shift μ F hF x) hd t ht 1
  simpa using h

private theorem walksBase_constant (μ : ExpTailSymmetricLaw)
    (F : W9 → ℝ) (C : ℝ) (hC : ∀ x, |F x| ≤ C)
    (hF : IsWalkHarmonic (MonoidHom.id W9) μ F)
    (hdesc : ∀ x y : W9, walksBase x = walksBase y → F x = F y) :
    ∀ x y : W9, F x = F y := by
  have hsign : ∀ x y : W9, walksSigns x = walksSigns y → F x = F y := by
    intro x y hxy
    have h := walksBase_right_invariant μ F C hC hF hdesc x (x⁻¹ * y)
      (walksSigns_diff x y hxy)
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using h
  have hinv (g : W9) : ∀ x : W9, F x = F (g * x) := by
    obtain ⟨a, ha, hchoice⟩ := walksFinite_choices μ
      (fun x => walksSigns (x⁻¹ * g * x)) (fun y => y⁻¹ * g * y)
    apply walksHarmonic_equal μ F (fun x => F (g * x)) C hC
      (fun x => hC (g * x)) hF (walksHarmonic_shift μ F hF g) a ha
    intro x
    obtain ⟨y, hy, hxy⟩ := hchoice x
    refine ⟨y⁻¹ * g * y, hy, ?_⟩
    have hd := walksSigns_diff (x⁻¹ * g * x) (y⁻¹ * g * y) hxy
    have he := walksBase_right_invariant μ F C hC hF hdesc
      (x * (x⁻¹ * g * x)) ((x⁻¹ * g * x)⁻¹ * (y⁻¹ * g * y)) hd
    have he' : F (x * (x⁻¹ * g * x)) = F (x * (y⁻¹ * g * y)) := by
      rw [mul_assoc x (x⁻¹ * g * x), mul_inv_cancel_left] at he
      exact he
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using he'.symm
  intro x y
  have h := hinv (y * x⁻¹) x
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using h

private def walksAxis (C : Comb ℕ) : CombSite C → Fin 3
  | .spine _ => 2
  | .tooth t _ _ _ => if C.colour t = .red then 0 else 1

private def walksHorizontal (C : Comb ℕ) : CombSite C → ℤ
  | .spine z => z
  | .tooth t _ _ _ => C.attach t

private def walksVertical (C : Comb ℕ) : CombSite C → ℕ
  | .spine _ => 0
  | .tooth _ k _ _ => k

private theorem walksSite_ext (C : Comb ℕ) (y z : CombSite C)
    (hx : walksHorizontal C y = walksHorizontal C z)
    (hy : walksVertical C y = walksVertical C z) :
    y = z := by
  cases y with
  | spine a =>
    cases z with
    | spine b =>
      change a = b at hx
      subst b
      rfl
    | tooth t k hk1 hkl =>
      change 0 = k at hy
      omega
  | tooth t k hk1 hkl =>
    cases z with
    | spine b =>
      change k = 0 at hy
      omega
    | tooth u l hl1 hll =>
      change C.attach t = C.attach u at hx
      change k = l at hy
      obtain rfl := C.attach_inj hx
      subst l
      rfl

private def walksCentre (C : Comb ℕ) (z : ℤ) : Prop :=
  z = 0 ∨ ∃ t, C.attach t = z

private def walksNear (C : Comb ℕ) (m : ℕ) (z : ℤ) : Prop :=
  ∃ c : ℤ, walksCentre C c ∧ (z - c).natAbs ≤ m

private def walksIsolated (C : Comb ℕ) (m : ℕ) (z : ℤ) : Prop :=
  ∀ d : ℤ, walksCentre C d → d ≠ z → 4 * m < (z - d).natAbs

private theorem walksSeparated_isolated (C : Comb ℕ) (m r : ℕ)
    (hr : 4 * m ≤ r) (hsep : C.IsMSeparated r)
    (z : ℤ) (hz : walksCentre C z) :
    walksIsolated C m z := by
  intro d hd hne
  rcases hz with rfl | ⟨t, rfl⟩
  · rcases hd with rfl | ⟨u, rfl⟩
    · exact (hne rfl).elim
    · have hu := hsep.2.1 u
      omega
  · rcases hd with rfl | ⟨u, rfl⟩
    · have ht := hsep.2.1 t
      omega
    · have htu : t ≠ u := by
        intro he
        subst u
        exact hne rfl
      have h := hsep.2.2 t u htu
      rcases le_total 0 (C.attach t - C.attach u) with hpos | hneg
      · rw [abs_of_nonneg hpos] at h
        omega
      · rw [abs_of_nonpos hneg] at h
        omega

private theorem walksSparse_bound (C : Comb ℕ) (m : ℕ)
    (hs : C.IsSparse) :
    ∃ K : ℕ, ∀ z : ℤ, walksCentre C z → ¬ walksIsolated C m z →
      z.natAbs ≤ K := by
  classical
  obtain ⟨F, hF, _, hroot, hdist⟩ := hs (4 * m)
  let B := hF.toFinset.sup (fun t => (C.attach t).natAbs)
  have hb (t : ℕ) (ht : t ∈ F) : (C.attach t).natAbs ≤ B :=
    Finset.le_sup (f := fun u => (C.attach u).natAbs)
      (hF.mem_toFinset.mpr ht)
  refine ⟨B + 4 * m, ?_⟩
  intro z hz hbad
  by_contra hlarge
  apply hbad
  intro d hd hne
  rcases hz with rfl | ⟨t, rfl⟩
  · simp at hlarge
  have ht : t ∉ F := by
    intro h
    have := hb t h
    omega
  rcases hd with rfl | ⟨u, rfl⟩
  · have := hroot t ht
    omega
  by_cases hu : u ∈ F
  · have := hb u hu
    omega
  have htu : t ≠ u := by
    intro he
    subst u
    exact hne rfl
  have h := hdist t u ht hu htu
  rcases le_total 0 (C.attach t - C.attach u) with hpos | hneg
  · rw [abs_of_nonneg hpos] at h
    omega
  · rw [abs_of_nonpos hneg] at h
    omega

private theorem walksFamily_bound (L : ℕ → LabelledComb ℕ)
    (hsparse : ∀ j : ℕ, (L j).comb.IsSparse)
    (hsep : ∀ j : ℕ, (L j).comb.IsMSeparated (j + 1))
    (m : ℕ) :
    ∃ K : ℕ, ∀ (j : ℕ) (z : ℤ), walksCentre (L j).comb z →
      ¬ walksIsolated (L j).comb m z →
      j < 4 * m ∧ z.natAbs ≤ K := by
  classical
  let B := fun j => Classical.choose (walksSparse_bound (L j).comb m (hsparse j))
  refine ⟨(Finset.range (4 * m)).sup B, ?_⟩
  intro j z hz hbad
  have hj : j < 4 * m := by
    by_contra h
    exact hbad (walksSeparated_isolated (L j).comb m (j + 1)
      (by omega) (hsep j) z hz)
  have hb : z.natAbs ≤ B j :=
    Classical.choose_spec (walksSparse_bound (L j).comb m (hsparse j)) z hz hbad
  exact ⟨hj, hb.trans (Finset.le_sup (f := B) (Finset.mem_range.mpr hj))⟩

private theorem walksNineCases (i : Fin 9) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 := by
  omega

private theorem walksHorizontal_step (C : Comb ℕ) (i : Fin 9)
    (y : CombSite C) :
    (walksHorizontal C (combGenSiteFun C i y) - walksHorizontal C y).natAbs ≤ 1 := by
  classical
  cases y with
  | spine z =>
    rcases walksNineCases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [combGenSiteFun, walksHorizontal, swapEvenOdd, swapOddEven]
    all_goals split_ifs with h
    all_goals first
      | omega
      | simp [walksHorizontal, h.choose_spec]
      | simp [walksHorizontal]
  | tooth t k hk hl =>
    rcases walksNineCases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [combGenSiteFun, walksHorizontal]
    all_goals split_ifs <;> simp [walksHorizontal]

private theorem walksVertical_step (C : Comb ℕ) (i : Fin 9)
    (y : CombSite C) :
    walksVertical C (combGenSiteFun C i y) ≤ walksVertical C y + 1 ∧
    walksVertical C y ≤ walksVertical C (combGenSiteFun C i y) + 1 := by
  classical
  cases y with
  | spine z =>
    rcases walksNineCases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [combGenSiteFun, walksVertical]
    all_goals split_ifs <;> simp [walksVertical]
  | tooth t k hk hl =>
    rcases walksNineCases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [combGenSiteFun, walksVertical]
    all_goals split_ifs <;> simp [walksVertical, toothSwapOdd, toothSwapEven]
    all_goals try split_ifs
    all_goals omega

private def walksFollow (C : Comb ℕ) (w : List (Fin 9)) (y : CombSite C) :
    CombSite C :=
  (w.map (combGenPerm C)).prod.symm y

private theorem walksFollow_cons (C : Comb ℕ) (i : Fin 9)
    (w : List (Fin 9)) (y : CombSite C) :
    walksFollow C (i :: w) y = walksFollow C w (combGenSiteFun C i y) := by
  simp only [walksFollow, List.map_cons, List.prod_cons]
  rfl

private theorem walksFollow_bound (C : Comb ℕ) (w : List (Fin 9))
    (y : CombSite C) :
    (walksHorizontal C (walksFollow C w y) - walksHorizontal C y).natAbs ≤
      w.length ∧
    walksVertical C (walksFollow C w y) ≤ walksVertical C y + w.length ∧
    walksVertical C y ≤ walksVertical C (walksFollow C w y) + w.length := by
  induction w generalizing y with
  | nil =>
    change (walksHorizontal C y - walksHorizontal C y).natAbs ≤ 0 ∧
      walksVertical C y ≤ walksVertical C y + 0 ∧
      walksVertical C y ≤ walksVertical C y + 0
    simp
  | cons i w ih =>
    rw [walksFollow_cons, List.length_cons]
    have h := ih (combGenSiteFun C i y)
    have hx := walksHorizontal_step C i y
    have hy := walksVertical_step C i y
    omega

private def walksPairFirst (j : Fin 3) : Fin 9 :=
  if j = 0 then 0 else if j = 1 then 2 else 5

private def walksPairLast (j : Fin 3) : Fin 9 :=
  if j = 0 then 1 else if j = 1 then 3 else 6

private theorem walksPair_val (j : Fin 3) :
    (walksPairLast j).val = (walksPairFirst j).val + 1 := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl <;> decide

private theorem walksPair_mem (i : Fin 9) (j : Fin 3)
    (h : walksCoordinate i = some j) :
    i = walksPairFirst j ∨ i = walksPairLast j := by
  rcases walksNineCases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [walksCoordinate] at h
  all_goals subst j <;> decide

private def walksPlain (C : Comb ℕ) (j : Fin 3) (i : Fin 9) :
    Equiv.Perm (CombSite C) :=
  if walksCoordinate i = some j then combGenPerm C i else 1

private theorem walksPlain_normalForm (C : Comb ℕ) (j : Fin 3)
    (w : List (Fin 9)) :
    let A := combGenPerm C (walksPairFirst j)
    let B := combGenPerm C (walksPairLast j)
    let b := ((walksPairFirst j).val : ℤ)
    ∃ n : ℤ,
      ((∀ z : ℤ, (w.map walksBaseGen).prod j z = n + z) ∧
        (w.map (walksPlain C j)).prod = (B * A) ^ n) ∨
      ((∀ z : ℤ, (w.map walksBaseGen).prod j z = n + b - z) ∧
        (w.map (walksPlain C j)).prod = (B * A) ^ n * A) := by
  let A := combGenPerm C (walksPairFirst j)
  let B := combGenPerm C (walksPairLast j)
  let b := ((walksPairFirst j).val : ℤ)
  have ha : A * A = 1 := combGenPerm_sq C _
  have hb : B * B = 1 := combGenPerm_sq C _
  have hai : A⁻¹ = A := inv_eq_of_mul_eq_one_right ha
  have hbi : B⁻¹ = B := inv_eq_of_mul_eq_one_right hb
  change ∃ n : ℤ,
    ((∀ z : ℤ, (w.map walksBaseGen).prod j z = n + z) ∧
      (w.map (walksPlain C j)).prod = (B * A) ^ n) ∨
    ((∀ z : ℤ, (w.map walksBaseGen).prod j z = n + b - z) ∧
      (w.map (walksPlain C j)).prod = (B * A) ^ n * A)
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨0, Or.inl ⟨?_, ?_⟩⟩
    · intro z
      simp
    · simp
  | append_singleton w i ih =>
    obtain ⟨n, hn⟩ := ih
    simp only [List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, Pi.mul_apply, Equiv.Perm.mul_apply]
    by_cases hi : walksCoordinate i = some j
    · have he : walksBaseGen i j = walksReflection (i.val : ℤ) :=
        if_pos hi
      have hp : walksPlain C j i = combGenPerm C i := if_pos hi
      rw [hp]
      simp only [he]
      rcases walksPair_mem i j hi with hfirst | hlast
      · subst i
        rcases hn with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · refine ⟨n, Or.inr ⟨?_, ?_⟩⟩
          · intro z
            rw [hs]
            change n + (b - z) = n + b - z
            omega
          · rw [ht]
        · refine ⟨n, Or.inl ⟨?_, ?_⟩⟩
          · intro z
            rw [hs]
            change n + b - (b - z) = n + z
            omega
          · rw [ht]
            change (B * A) ^ n * A * A = _
            rw [mul_assoc, ha, mul_one]
      · subst i
        have hval : ((walksPairLast j).val : ℤ) = b + 1 := by
          simp [b, walksPair_val]
        rcases hn with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · refine ⟨n + 1, Or.inr ⟨?_, ?_⟩⟩
          · intro z
            rw [hs]
            change n + (((walksPairLast j).val : ℤ) - z) = n + 1 + b - z
            omega
          · rw [ht]
            change (B * A) ^ n * B = (B * A) ^ (n + 1) * A
            rw [zpow_add, zpow_one, mul_assoc, mul_assoc, ha, mul_one]
        · refine ⟨n + (-1), Or.inl ⟨?_, ?_⟩⟩
          · intro z
            rw [hs]
            change n + b - (((walksPairLast j).val : ℤ) - z) = n + -1 + z
            omega
          · rw [ht]
            change (B * A) ^ n * A * B = (B * A) ^ (n + -1)
            rw [zpow_add, zpow_neg, zpow_one, mul_inv_rev, hai, hbi, mul_assoc]
    · have he : walksBaseGen i j = 1 := if_neg hi
      have hp : walksPlain C j i = 1 := if_neg hi
      simp only [he, hp, Equiv.Perm.one_apply, mul_one]
      exact ⟨n, hn⟩

private theorem walksPlain_trivial (C : Comb ℕ) (j : Fin 3)
    (x : W9) (hx : walksBase x = 1) :
    (x.word.map (walksPlain C j)).prod = 1 := by
  have he (z : ℤ) : (x.word.map walksBaseGen).prod j z = z := by
    change walksBase x j z = z
    rw [hx]
    rfl
  obtain ⟨n, hn⟩ := walksPlain_normalForm C j x.word
  rcases hn with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · have h0 := hs 0
    rw [he] at h0
    have hn0 : n = 0 := by omega
    rw [ht, hn0, zpow_zero]
  · have h0 := hs 0
    have h1 := hs 1
    rw [he] at h0 h1
    omega

private theorem walksPlain_step (C : Comb ℕ) (i : Fin 9)
    (y : CombSite C)
    (h : 1 < walksVertical C y ∨ ¬ walksCentre C (walksHorizontal C y)) :
    combGenSiteFun C i y = (walksPlain C (walksAxis C y) i).symm y ∧
      walksAxis C (combGenSiteFun C i y) = walksAxis C y := by
  classical
  cases y with
  | spine z =>
    have hn : ¬ ∃ t, C.attach t = z := by
      intro he
      rcases h with h | h
      · simp [walksVertical] at h
      · exact h (Or.inr he)
    rcases walksNineCases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [walksPlain, walksCoordinate, walksAxis, combGenPerm,
      combGenSiteFun, hn] <;> rfl
  | tooth t k hk hl =>
    have hne : k ≠ 1 := by
      rcases h with h | h
      · change 1 < k at h
        omega
      · exact (h (Or.inr ⟨t, rfl⟩)).elim
    cases hc : C.colour t <;>
      rcases walksNineCases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [walksPlain, walksCoordinate, walksAxis, combGenPerm,
      combGenSiteFun, hc, hne] <;> rfl

private theorem walksFollow_plain (C : Comb ℕ) (w : List (Fin 9))
    (y : CombSite C)
    (h : w.length < walksVertical C y ∨
      ¬ walksNear C w.length (walksHorizontal C y)) :
    walksFollow C w y = (w.map (walksPlain C (walksAxis C y))).prod.symm y := by
  induction w generalizing y with
  | nil => rfl
  | cons i w ih =>
    have hstep : 1 < walksVertical C y ∨
        ¬ walksCentre C (walksHorizontal C y) := by
      rcases h with h | h
      · left
        simp only [List.length_cons] at h
        omega
      · right
        intro hc
        exact h ⟨_, hc, by simp⟩
    have hnext : w.length < walksVertical C (combGenSiteFun C i y) ∨
        ¬ walksNear C w.length (walksHorizontal C (combGenSiteFun C i y)) := by
      rcases h with h | h
      · left
        have hv := walksVertical_step C i y
        simp only [List.length_cons] at h
        omega
      · right
        rintro ⟨c, hc, hd⟩
        apply h
        refine ⟨c, hc, ?_⟩
        have hx := walksHorizontal_step C i y
        rw [List.length_cons]
        omega
    obtain ⟨he, ha⟩ := walksPlain_step C i y hstep
    rw [walksFollow_cons, ih _ hnext, ha]
    simp only [List.map_cons, List.prod_cons]
    change (w.map (walksPlain C (walksAxis C y))).prod.symm
        (combGenSiteFun C i y) =
      (w.map (walksPlain C (walksAxis C y))).prod.symm
        ((walksPlain C (walksAxis C y) i).symm y)
    rw [he]

private theorem walksFollow_fixed (C : Comb ℕ) (x : W9)
    (hx : walksBase x = 1) (m : ℕ) (hm : x.wordLength ≤ m)
    (y : CombSite C)
    (h : m < walksVertical C y ∨
      ¬ walksNear C m (walksHorizontal C y)) :
    combSiteAction C x⁻¹ y = y := by
  have h' : x.word.length < walksVertical C y ∨
      ¬ walksNear C x.word.length (walksHorizontal C y) := by
    change x.word.length ≤ m at hm
    rcases h with h | h
    · exact Or.inl (lt_of_le_of_lt hm h)
    · right
      rintro ⟨c, hc, hd⟩
      exact h ⟨c, hc, hd.trans hm⟩
  unfold combSiteAction
  rw [map_inv]
  change walksFollow C x.word y = y
  rw [walksFollow_plain C x.word y h', walksPlain_trivial C _ x hx]
  rfl

private theorem walksFollow_moved (C : Comb ℕ) (x : W9)
    (hx : walksBase x = 1) (m : ℕ) (hm : x.wordLength ≤ m)
    (y : CombSite C) (hne : combSiteAction C x⁻¹ y ≠ y) :
    walksVertical C y ≤ m ∧
    walksNear C m (walksHorizontal C y) ∧
    walksVertical C (combSiteAction C x⁻¹ y) ≤ m ∧
    walksNear C m (walksHorizontal C (combSiteAction C x⁻¹ y)) := by
  have hback : combSiteAction C (x⁻¹)⁻¹ (combSiteAction C x⁻¹ y) = y := by
    unfold combSiteAction
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have hi : walksBase x⁻¹ = 1 := by simp [hx]
  have hmi : x⁻¹.wordLength ≤ m := by
    change x.word.reverse.length ≤ m
    rw [List.length_reverse]
    exact hm
  have hf : ¬ (m < walksVertical C y ∨
      ¬ walksNear C m (walksHorizontal C y)) :=
    fun h => hne (walksFollow_fixed C x hx m hm y h)
  have hb : ¬ (m < walksVertical C (combSiteAction C x⁻¹ y) ∨
      ¬ walksNear C m (walksHorizontal C (combSiteAction C x⁻¹ y))) := by
    intro h
    have he := walksFollow_fixed C x⁻¹ hi m hmi (combSiteAction C x⁻¹ y) h
    exact hne (he.symm.trans hback)
  exact ⟨le_of_not_gt (fun h => hf (Or.inl h)),
    Classical.byContradiction (fun h => hf (Or.inr h)),
    le_of_not_gt (fun h => hb (Or.inl h)),
    Classical.byContradiction (fun h => hb (Or.inr h))⟩

private def walksCluster (C : Comb ℕ) (m : ℕ) (c z : ℤ) : Prop :=
  ∃ d : ℤ, walksCentre C d ∧ (z - d).natAbs ≤ m ∧
    (d = c ∨ (¬ walksIsolated C m c ∧ ¬ walksIsolated C m d))

private theorem walksCluster_stable (C : Comb ℕ) (m : ℕ)
    (c : ℤ) (hc : walksCentre C c)
    (x : W9) (hx : walksBase x = 1) (hm : x.wordLength ≤ m)
    (y : CombSite C) (hy : walksCluster C m c (walksHorizontal C y)) :
    walksCluster C m c (walksHorizontal C (combSiteAction C x⁻¹ y)) := by
  by_cases he : combSiteAction C x⁻¹ y = y
  · rwa [he]
  obtain ⟨d, hd, hdy, hdc⟩ := hy
  obtain ⟨e, hec, hey⟩ := (walksFollow_moved C x hx m hm y he).2.2.2
  have hmove :
      (walksHorizontal C (combSiteAction C x⁻¹ y) - walksHorizontal C y).natAbs ≤ m := by
    unfold combSiteAction
    rw [map_inv]
    exact (walksFollow_bound C x.word y).1.trans hm
  refine ⟨e, hec, hey, ?_⟩
  by_cases hed : e = d
  · subst e
    exact hdc
  have hdi : ¬ walksIsolated C m d := by
    intro h
    have := h e hec hed
    omega
  have hei : ¬ walksIsolated C m e := by
    intro h
    have := h d hd (Ne.symm hed)
    omega
  right
  refine ⟨?_, hei⟩
  rcases hdc with rfl | hdc
  · exact hdi
  · exact hdc.1

private theorem walksCluster_bound (C : Comb ℕ) (m K : ℕ)
    (hK : ∀ z : ℤ, walksCentre C z → ¬ walksIsolated C m z → z.natAbs ≤ K)
    (c : ℤ) (hc : walksCentre C c) (z : ℤ)
    (hz : walksCluster C m c z) :
    (z - c).natAbs ≤ 2 * K + m := by
  obtain ⟨d, hd, hdz, hdc⟩ := hz
  rcases hdc with rfl | ⟨hci, hdi⟩
  · omega
  · have h₁ := hK c hc hci
    have h₂ := hK d hd hdi
    omega

private theorem walksCluster_unique (C : Comb ℕ) (m : ℕ)
    (c : ℤ) (hi : walksIsolated C m c)
    (z d : ℤ) (hz : walksCluster C m c z)
    (hd : walksCentre C d) (hdz : (z - d).natAbs ≤ m) :
    d = c := by
  obtain ⟨e, _, he, hec⟩ := hz
  have heq : e = c := hec.resolve_right (fun h => h.1 hi)
  subst e
  by_contra hne
  have := hi d hd hne
  omega

private theorem walksCluster_small (C : Comb ℕ) (m K : ℕ)
    (hK : ∀ z : ℤ, walksCentre C z → ¬ walksIsolated C m z → z.natAbs ≤ K)
    (c : ℤ) (hc : walksCentre C c) (hi : ¬ walksIsolated C m c)
    (z d : ℤ) (hz : walksCluster C m c z)
    (hdz : (z - d).natAbs ≤ m) :
    d.natAbs ≤ K + 2 * m := by
  obtain ⟨e, he, hez, hec⟩ := hz
  have hei : ¬ walksIsolated C m e := by
    rcases hec with rfl | h
    · exact hi
    · exact h.2
  have := hK e he hei
  omega

private abbrev WalksProbe (L : LabelledComb ℕ) :=
  CombSite L.comb × GradedF2 L.dim

private def walksTurn (L : LabelledComb ℕ) (i : Fin 9)
    (y : CombSite L.comb) (v : GradedF2 L.dim) : GradedF2 L.dim :=
  if i.val = 8 then v + (walksRootMap L L.rootVec) y
  else if i.val = 7 then tipLabelAt L y v
  else v

private theorem walksGen_eval (L : LabelledComb ℕ) (i : Fin 9)
    (f : WalksFibre L) (y : CombSite L.comb) :
    combFibreGenPerm L i f y =
      walksTurn L i y (f (combGenSiteFun L.comb i y)) := by
  change combFibreGenFun L i f y = _
  by_cases h8 : i.val = 8
  · have hi : i = 8 := Fin.ext h8
    subst i
    have hy : combGenSiteFun L.comb 8 y = y := by cases y <;> rfl
    simp [combFibreGenFun, walksTurn, walksRootMap, hy]
  by_cases h7 : i.val = 7
  · have hi : i = 7 := Fin.ext h7
    subst i
    have hy : combGenSiteFun L.comb 7 y = y := by cases y <;> rfl
    rw [combFibreGenFun, if_neg h8, if_pos h7, combTipAction_apply,
      walksTurn, if_neg h8, if_pos h7, hy]
  · rw [combFibreGenFun, if_neg h8, if_neg h7, Finsupp.equivMapDomain_apply]
    simp only [walksTurn, if_neg h8, if_neg h7]
    rfl

private theorem walksTurn_cancel (L : LabelledComb ℕ) (i : Fin 9)
    (y : CombSite L.comb) (v : GradedF2 L.dim) :
    walksTurn L i y (walksTurn L i (combGenSiteFun L.comb i y) v) = v := by
  let f : WalksFibre L := Finsupp.single y v
  have hf : f y = v := by simp [f]
  have he : combFibreGenPerm L i (combFibreGenPerm L i f) y = f y :=
    congrArg (fun g : WalksFibre L => g y) (combFibreGenFun_invol L i f)
  rw [walksGen_eval, walksGen_eval, combGenSiteFun_invol, hf] at he
  exact he

private def walksProbeStep (L : LabelledComb ℕ) (p : WalksProbe L)
    (i : Fin 9) : WalksProbe L :=
  let y := combGenSiteFun L.comb i p.1
  (y, walksTurn L i y p.2)

private def walksProbeWord (L : LabelledComb ℕ) (w : List (Fin 9))
    (p : WalksProbe L) : WalksProbe L :=
  w.foldl (walksProbeStep L) p

private theorem walksProbe_site (L : LabelledComb ℕ) (w : List (Fin 9))
    (p : WalksProbe L) :
    (walksProbeWord L w p).1 = walksFollow L.comb w p.1 := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih =>
    rw [walksFollow_cons]
    exact ih (walksProbeStep L p i)

private theorem walksProbe_eval (L : LabelledComb ℕ) (w : List (Fin 9))
    (p : WalksProbe L) (f : WalksFibre L) :
    (w.map (combFibreGenPerm L)).prod f p.1 = p.2 ↔
      f (walksProbeWord L w p).1 = (walksProbeWord L w p).2 := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rw [walksGen_eval]
    change _ ↔ f (walksProbeWord L w (walksProbeStep L p i)).1 =
      (walksProbeWord L w (walksProbeStep L p i)).2
    rw [← ih]
    let y := combGenSiteFun L.comb i p.1
    let v := (w.map (combFibreGenPerm L)).prod f y
    change walksTurn L i p.1 v = p.2 ↔ v = walksTurn L i y p.2
    constructor
    · intro h
      rw [← h]
      have he := walksTurn_cancel L i y v
      have hy : combGenSiteFun L.comb i y = p.1 :=
        combGenSiteFun_invol L.comb i p.1
      rw [hy] at he
      exact he.symm
    · intro h
      rw [h]
      exact walksTurn_cancel L i p.1 p.2

private theorem walksProbe_action (L : LabelledComb ℕ) (x : W9)
    (p : WalksProbe L) (f : WalksFibre L) :
    combAction L x f p.1 = p.2 ↔
      f (walksProbeWord L x.word p).1 = (walksProbeWord L x.word p).2 :=
  walksProbe_eval L x.word p f

private theorem walksProbe_preserves (L : LabelledComb ℕ)
    (P : GradedF2 L.dim → Prop) (z : ℤ) (m : ℕ)
    (hP : ∀ (i : Fin 9) (y : CombSite L.comb) (v : GradedF2 L.dim),
      (walksHorizontal L.comb y - z).natAbs ≤ m →
      P v → P (walksTurn L i y v))
    (w : List (Fin 9)) (p : WalksProbe L)
    (hbound : (walksHorizontal L.comb p.1 - z).natAbs + w.length ≤ m)
    (hp : P p.2) :
    P (walksProbeWord L w p).2 := by
  induction w generalizing p with
  | nil => exact hp
  | cons i w ih =>
    have hx := walksHorizontal_step L.comb i p.1
    rw [List.length_cons] at hbound
    have hd : (walksHorizontal L.comb (combGenSiteFun L.comb i p.1) - z).natAbs +
        w.length ≤ m := by omega
    exact ih (walksProbeStep L p i) hd (hP i _ _ (by omega) hp)

private theorem walksTurn_off (L : LabelledComb ℕ) (i : Fin 9)
    (y : CombSite L.comb) (v : GradedF2 L.dim)
    (h : ¬ walksCentre L.comb (walksHorizontal L.comb y)) :
    walksTurn L i y v = v := by
  classical
  cases y with
  | spine z =>
    have hz : z ≠ 0 := fun he => h (Or.inl he)
    simp [walksTurn, walksRootMap, Finsupp.single_apply, CombSite.root,
      hz, Ne.symm hz, tipLabelAt]
  | tooth t k hk hl =>
    exact (h (Or.inr ⟨t, rfl⟩)).elim

private theorem walksProbe_far (L : LabelledComb ℕ) (x : W9)
    (hx : walksBase x = 1) (m : ℕ) (hm : x.wordLength ≤ m)
    (p : WalksProbe L)
    (h : ¬ walksNear L.comb m (walksHorizontal L.comb p.1)) :
    walksProbeWord L x.word p = p := by
  apply Prod.ext
  · rw [walksProbe_site]
    have he := walksFollow_fixed L.comb x hx m hm p.1 (Or.inr h)
    unfold combSiteAction at he
    rw [map_inv] at he
    exact he
  · apply walksProbe_preserves L (fun v => v = p.2)
      (walksHorizontal L.comb p.1) m _ x.word p _ rfl
    · intro i y v hd hv
      have hn : ¬ walksCentre L.comb (walksHorizontal L.comb y) := by
        intro hc
        exact h ⟨_, hc, by omega⟩
      exact (walksTurn_off L i y v hn).trans hv
    · simpa only [sub_self, Int.natAbs_zero, zero_add,
        FreeInvolutions.wordLength] using hm

private theorem walksFinite_tables
    {I T : Type} [Finite I] [Finite T]
    (L : ℕ → LabelledComb ℕ) (a : I → W9)
    (hcode : ∀ (j : ℕ) (p : WalksProbe (L j)),
      ∃ (D : Set (WalksProbe (L j))) (e : WalksProbe (L j) → T),
        p ∈ D ∧ Set.InjOn e D ∧
        ∀ i : I, ∀ q ∈ D, walksProbeWord (L j) (a i).word q ∈ D)
    [(walksKernel L).Normal] :
    (Set.range (fun w : List I =>
      QuotientGroup.mk' (walksKernel L) (w.map a).prod)).Finite := by
  classical
  let π := QuotientGroup.mk' (walksKernel L)
  let code := fun (w : List I) (r : I → T → T) (t : T) =>
    w.foldl (fun z i => r i z) t
  let run := fun (j : ℕ) (w : List I) (p : WalksProbe (L j)) =>
    w.foldl (fun q i => walksProbeWord (L j) (a i).word q) p
  have hrun (j : ℕ) (w : List I) (p : WalksProbe (L j))
      (f : WalksFibre (L j)) :
      combAction (L j) (w.map a).prod f p.1 = p.2 ↔
        f (run j w p).1 = (run j w p).2 := by
    induction w generalizing p with
    | nil => simp [run]
    | cons i w ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, Equiv.Perm.mul_apply]
      rw [walksProbe_action]
      exact ih (walksProbeWord (L j) (a i).word p)
  have heq (u v : List I) (huv : code u = code v) :
      π (u.map a).prod = π (v.map a).prod := by
    apply QuotientGroup.eq.mpr
    apply Subgroup.mem_iInf.mpr
    intro j
    have hs (p : WalksProbe (L j)) : run j u p = run j v p := by
      obtain ⟨D, e, hp, hinj, hstable⟩ := hcode j p
      let r := fun (i : I) (t : T) =>
        if h : ∃ q ∈ D, e q = t then
          e (walksProbeWord (L j) (a i).word h.choose)
        else t
      have hr (i : I) (q : WalksProbe (L j)) (hq : q ∈ D) :
          r i (e q) = e (walksProbeWord (L j) (a i).word q) := by
        have h : ∃ z ∈ D, e z = e q := ⟨q, hq, rfl⟩
        have hq' : h.choose = q := hinj h.choose_spec.1 hq h.choose_spec.2
        simp only [r, dif_pos h, hq']
      have hc (w : List I) (q : WalksProbe (L j)) (hq : q ∈ D) :
          run j w q ∈ D ∧ e (run j w q) = code w r (e q) := by
        induction w generalizing q with
        | nil => exact ⟨hq, rfl⟩
        | cons i w ih =>
          have ht := ih _ (hstable i q hq)
          refine ⟨ht.1, ?_⟩
          change e (run j w (walksProbeWord (L j) (a i).word q)) =
            code w r (r i (e q))
          rw [hr i q hq]
          exact ht.2
      apply hinj (hc u p hp).1 (hc v p hp).1
      rw [(hc u p hp).2, (hc v p hp).2, huv]
    have ha : combAction (L j) (u.map a).prod =
        combAction (L j) (v.map a).prod := by
      apply Equiv.ext
      intro f
      apply Finsupp.ext
      intro y
      let p : WalksProbe (L j) :=
        (y, combAction (L j) (v.map a).prod f y)
      apply (hrun j u p f).mpr
      rw [hs p]
      exact (hrun j v p f).mp rfl
    change combAction (L j) ((u.map a).prod⁻¹ * (v.map a).prod) = 1
    simp [ha]
  let R := Set.range code
  let rep : ↥R → List I := fun t => Classical.choose t.property
  let f : ↥R → W9 ⧸ walksKernel L := fun t => π ((rep t).map a).prod
  apply (Set.finite_range f).subset
  rintro z ⟨w, rfl⟩
  let t : ↥R := ⟨code w, w, rfl⟩
  exact ⟨t, heq (rep t) w (Classical.choose_spec t.property)⟩

private theorem walksStage_bound (L : LabelledComb ℕ) (B : ℕ) :
    ∃ n : ℕ, ∀ t : ℕ, (L.comb.attach t).natAbs ≤ B →
      L.labelStage t ≤ n := by
  classical
  let I := {t : ℕ // (L.comb.attach t).natAbs ≤ B}
  let f : I → Fin (B + 1) :=
    fun t => ⟨(L.comb.attach t.val).natAbs, Nat.lt_succ_of_le t.property⟩
  have hf : Function.Injective f := by
    intro a b hab
    have he := congrArg Fin.val hab
    change (L.comb.attach a.val).natAbs = (L.comb.attach b.val).natAbs at he
    have ha := L.comb.attach_pos a.val
    have hb := L.comb.attach_pos b.val
    apply Subtype.ext
    apply L.comb.attach_inj
    omega
  letI : Finite I := Finite.of_injective f hf
  letI : Fintype I := Fintype.ofFinite _
  refine ⟨Finset.univ.sup (fun t : I => L.labelStage t.val), ?_⟩
  intro t ht
  exact Finset.le_sup (f := fun u : I => L.labelStage u.val)
    (Finset.mem_univ (⟨t, ht⟩ : I))

private theorem walksLabel_high (L : LabelledComb ℕ) (t k : ℕ)
    (hk : L.labelStage t < k) (v : GradedF2 L.dim) :
    L.label t v k = v k := by
  let u : GradedF2 L.dim :=
    DFinsupp.filter (fun i => i ≤ L.labelStage t) v
  have hu : u ∈ subspaceW L.dim (L.labelStage t) := by
    intro i hi
    simp only [u, DFinsupp.filter_apply, if_neg (not_le.mpr hi)]
  have hd : v - u ∈ subspaceDgt L.dim (L.labelStage t) := by
    intro i hi
    change v i - u i = 0
    simp only [u, DFinsupp.filter_apply, if_pos hi, sub_self]
  have he := L.label_id_Dgt t (v - u) hd
  rw [map_sub] at he
  have he' := congrArg (fun w : GradedF2 L.dim => w k) he
  change L.label t v k - L.label t u k = v k - u k at he'
  rw [L.label_preserves_W t u hu k hk, hu k hk, sub_zero, sub_zero] at he'
  exact he'

private theorem walksTurn_high (L : LabelledComb ℕ) (B n : ℕ)
    (hn : ∀ t : ℕ, (L.comb.attach t).natAbs ≤ B → L.labelStage t ≤ n)
    (i : Fin 9) (y : CombSite L.comb) (v : GradedF2 L.dim)
    (hy : (walksHorizontal L.comb y).natAbs ≤ B)
    (k : ℕ) (hk : n < k) :
    walksTurn L i y v k = v k := by
  classical
  by_cases h8 : i.val = 8
  · have hz : (walksRootMap L L.rootVec) y k = 0 := by
      by_cases he : y = CombSite.root
      · subst y
        have hv : L.rootVec k = 0 := L.rootVec_mem_D0 k (by omega)
        simp [walksRootMap, hv]
      · simp [walksRootMap, Finsupp.single_apply, he, Ne.symm he]
    rw [walksTurn, if_pos h8]
    change v k + (walksRootMap L L.rootVec) y k = v k
    rw [hz, add_zero]
  by_cases h7 : i.val = 7
  · rw [walksTurn, if_neg h8, if_pos h7]
    cases y with
    | spine z => rfl
    | tooth t l hl hlt =>
      change (L.comb.attach t).natAbs ≤ B at hy
      by_cases he : l = L.comb.len t
      · simp only [tipLabelAt, if_pos he]
        exact walksLabel_high L t k (lt_of_le_of_lt (hn t hy) hk) v
      · simp [tipLabelAt, he]
  · rw [walksTurn, if_neg h8, if_neg h7]

open Classical in
private def walksToggle (L : LabelledComb ℕ) (c : ℤ)
    (v : GradedF2 L.dim) : GradedF2 L.dim :=
  if c = 0 then v + L.rootVec
  else if h : ∃ t, L.comb.attach t = c then L.label h.choose v
  else v

private theorem walksToggle_invol (L : LabelledComb ℕ) (c : ℤ)
    (v : GradedF2 L.dim) :
    walksToggle L c (walksToggle L c v) = v := by
  classical
  by_cases hc : c = 0
  · simp only [walksToggle, if_pos hc]
    simpa [walksTurn, walksRootMap, CombSite.root, combGenSiteFun] using
      walksTurn_cancel L 8 CombSite.root v
  by_cases ht : ∃ t, L.comb.attach t = c
  · simp only [walksToggle, if_neg hc, dif_pos ht, L.label_invol]
  · simp only [walksToggle, if_neg hc, dif_neg ht]

private theorem walksToggle_attach (L : LabelledComb ℕ) (t : ℕ)
    (v : GradedF2 L.dim) :
    walksToggle L (L.comb.attach t) v = L.label t v := by
  classical
  have hp := L.comb.attach_pos t
  have h0 : L.comb.attach t ≠ 0 := by omega
  have ht : ∃ u, L.comb.attach u = L.comb.attach t := ⟨t, rfl⟩
  have he : ht.choose = t := L.comb.attach_inj ht.choose_spec
  simp only [walksToggle, if_neg h0, dif_pos ht, he]

private theorem walksTurn_isolated (L : LabelledComb ℕ) (m : ℕ)
    (c : ℤ) (hc : walksIsolated L.comb m c)
    (z : ℤ) (hz : walksCluster L.comb m c z)
    (i : Fin 9) (y : CombSite L.comb) (v : GradedF2 L.dim)
    (hy : (walksHorizontal L.comb y - z).natAbs ≤ m) :
    walksTurn L i y v = v ∨ walksTurn L i y v = walksToggle L c v := by
  classical
  by_cases h : walksCentre L.comb (walksHorizontal L.comb y)
  · have he := walksCluster_unique L.comb m c hc z
      (walksHorizontal L.comb y) hz h (by omega)
    cases y with
    | spine a =>
      change a = c at he
      subst a
      by_cases h0 : c = 0
      · subst c
        by_cases h8 : i.val = 8
        · right
          simp [walksTurn, walksToggle, h8, walksRootMap, CombSite.root]
        · left
          simp [walksTurn, h8, tipLabelAt]
      · left
        simp [walksTurn, walksRootMap, Finsupp.single_apply, CombSite.root,
          h0, Ne.symm h0, tipLabelAt]
    | tooth t k hk hl =>
      change L.comb.attach t = c at he
      subst c
      by_cases h8 : i.val = 8
      · left
        simp [walksTurn, h8, walksRootMap, Finsupp.single_apply, CombSite.root]
      by_cases h7 : i.val = 7
      · by_cases htip : k = L.comb.len t
        · right
          rw [walksToggle_attach]
          simp [walksTurn, h8, h7, tipLabelAt, htip]
        · left
          simp [walksTurn, h8, h7, tipLabelAt, htip]
      · left
        simp [walksTurn, h8, h7]
  · exact Or.inl (walksTurn_off L i y v h)

private abbrev WalksLowCode (L : LabelledComb ℕ) (n : ℕ) :=
  (k : Fin (n + 1)) → Fin (L.dim k.val) → ZMod 2

set_option maxHeartbeats 600000 in
private theorem walksFibre_codes (L : ℕ → LabelledComb ℕ) (m K : ℕ)
    (hK : ∀ (j : ℕ) (z : ℤ), walksCentre (L j).comb z →
      ¬ walksIsolated (L j).comb m z → j < 4 * m ∧ z.natAbs ≤ K) :
    ∃ U : Type, Finite U ∧ Nonempty U ∧
      ∀ (j : ℕ) (c : ℤ), walksCentre (L j).comb c →
        ∀ v : GradedF2 (L j).dim,
          ∃ (P : GradedF2 (L j).dim → Prop) (e : GradedF2 (L j).dim → U),
            P v ∧ Set.InjOn e {u | P u} ∧
            ∀ z : ℤ, walksCluster (L j).comb m c z →
              ∀ (i : Fin 9) (y : CombSite (L j).comb) (u : GradedF2 (L j).dim),
                (walksHorizontal (L j).comb y - z).natAbs ≤ m →
                P u → P (walksTurn (L j) i y u) := by
  classical
  let B := K + 2 * m
  let n := fun j : ℕ => Classical.choose (walksStage_bound (L j) B)
  have hn (j t : ℕ) (ht : ((L j).comb.attach t).natAbs ≤ B) :
      (L j).labelStage t ≤ n j :=
    Classical.choose_spec (walksStage_bound (L j) B) t ht
  let A := fun j : Fin (4 * m) => WalksLowCode (L j.val) (n j.val)
  let U := Bool ⊕ (Σ j : Fin (4 * m), A j)
  refine ⟨U, ?_, ⟨Sum.inl false⟩, ?_⟩
  · dsimp only [U, A, WalksLowCode]
    infer_instance
  intro j c hc v
  by_cases hi : walksIsolated (L j).comb m c
  · let P := fun u : GradedF2 (L j).dim =>
      u = v ∨ u = walksToggle (L j) c v
    let f := fun u : GradedF2 (L j).dim =>
      if u = v then true else false
    refine ⟨P, fun u => Sum.inl (f u), Or.inl rfl, ?_, ?_⟩
    · intro a ha b hb hab
      have he : f a = f b := Sum.inl.inj hab
      change a = v ∨ a = walksToggle (L j) c v at ha
      change b = v ∨ b = walksToggle (L j) c v at hb
      by_cases h₁ : a = v
      · by_cases h₂ : b = v
        · exact h₁.trans h₂.symm
        · simp [f, h₁, h₂] at he
      · by_cases h₂ : b = v
        · simp [f, h₁, h₂] at he
        · exact (ha.resolve_left h₁).trans (hb.resolve_left h₂).symm
    · intro z hz i y u hy hu
      rcases walksTurn_isolated (L j) m c hi z hz i y u hy with he | he
      · rw [he]
        exact hu
      · rw [he]
        change u = v ∨ u = walksToggle (L j) c v at hu
        rcases hu with hu | hu
        · rw [hu]
          exact Or.inr rfl
        · rw [hu, walksToggle_invol]
          exact Or.inl rfl
  · let a : Fin (4 * m) := ⟨j, (hK j c hc hi).1⟩
    let P := fun u : GradedF2 (L j).dim => ∀ k : ℕ, n j < k → u k = v k
    let f : GradedF2 (L j).dim → A a := fun u k => u k.val
    let e : GradedF2 (L j).dim → U :=
      fun u => Sum.inr ⟨a, f u⟩
    refine ⟨P, e, fun _ _ => rfl, ?_, ?_⟩
    · intro u hu w hw he
      have hs : (⟨a, f u⟩ : Σ r : Fin (4 * m), A r) = ⟨a, f w⟩ :=
        Sum.inr.inj he
      have hf : f u = f w := eq_of_heq (Sigma.mk.inj hs).2
      apply DFinsupp.ext
      intro k
      by_cases hk : k ≤ n j
      · exact congrFun hf ⟨k, by change k < n j + 1; omega⟩
      · exact (hu k (by omega)).trans (hw k (by omega)).symm
    · intro z hz i y u hy hu k hk
      have hy' : (walksHorizontal (L j).comb y).natAbs ≤ B :=
        walksCluster_small (L j).comb m K
          (fun d hd hdi => (hK j d hd hdi).2)
          c hc hi z _ hz (by omega)
      exact (walksTurn_high (L j) B (n j) (hn j) i y u hy' k hk).trans
        (hu k hk)

private def walksClip (N k : ℕ) : Fin (N + 1) :=
  ⟨min k N, Nat.lt_succ_of_le (min_le_right _ _)⟩

private def walksSiteCode (C : Comb ℕ) (m R : ℕ) (c : ℤ)
    (y : CombSite C) : Fin (2 * R + 1) × Fin (m + 1 + 1) :=
  (walksClip (2 * R) (walksHorizontal C y - c + (R : ℤ)).toNat,
    walksClip (m + 1) (walksVertical C y))

private theorem walksSiteCode_injective (C : Comb ℕ) (m R : ℕ)
    (c : ℤ) (k : ℕ) (y z : CombSite C)
    (hy : (walksHorizontal C y - c).natAbs ≤ R)
    (hz : (walksHorizontal C z - c).natAbs ≤ R)
    (hy' : walksVertical C y ≤ m ∨ walksVertical C y = k)
    (hz' : walksVertical C z ≤ m ∨ walksVertical C z = k)
    (he : walksSiteCode C m R c y = walksSiteCode C m R c z) :
    y = z := by
  apply walksSite_ext C y z
  · have hx := congrArg
      (fun t : Fin (2 * R + 1) × Fin (m + 1 + 1) => t.1.val) he
    change min (walksHorizontal C y - c + (R : ℤ)).toNat (2 * R) =
      min (walksHorizontal C z - c + (R : ℤ)).toNat (2 * R) at hx
    omega
  · have hx := congrArg
      (fun t : Fin (2 * R + 1) × Fin (m + 1 + 1) => t.2.val) he
    change min (walksVertical C y) (m + 1) =
      min (walksVertical C z) (m + 1) at hx
    omega

set_option maxHeartbeats 800000 in
private theorem walksProbe_codes
    (L : ℕ → LabelledComb ℕ)
    (hsparse : ∀ j : ℕ, (L j).comb.IsSparse)
    (hsep : ∀ j : ℕ, (L j).comb.IsMSeparated (j + 1))
    (m : ℕ) :
    ∃ T : Type, Finite T ∧
      ∀ (j : ℕ) (p : WalksProbe (L j)),
        ∃ (D : Set (WalksProbe (L j))) (e : WalksProbe (L j) → T),
          p ∈ D ∧ Set.InjOn e D ∧
          ∀ x : W9, walksBase x = 1 → x.wordLength ≤ m →
            ∀ q ∈ D, walksProbeWord (L j) x.word q ∈ D := by
  classical
  obtain ⟨K, hK⟩ := walksFamily_bound L hsparse hsep m
  obtain ⟨U, hU, hUne, hUcode⟩ := walksFibre_codes L m K hK
  letI : Finite U := hU
  let R := 2 * K + m
  let X := Fin (2 * R + 1) × Fin (m + 1 + 1)
  let T := X × U
  refine ⟨T, ?_, ?_⟩
  · dsimp only [T, X]
    infer_instance
  intro j p
  let C := (L j).comb
  by_cases hnear : walksNear C m (walksHorizontal C p.1)
  · obtain ⟨c, hc, hd⟩ := hnear
    obtain ⟨P, f, hp, hf, hturn⟩ := hUcode j c hc p.2
    let D : Set (WalksProbe (L j)) :=
      {q | walksCluster C m c (walksHorizontal C q.1) ∧
        (walksVertical C q.1 ≤ m ∨ walksVertical C q.1 = walksVertical C p.1) ∧
        P q.2}
    let e : WalksProbe (L j) → T :=
      fun q => (walksSiteCode C m R c q.1, f q.2)
    have hbound (q : WalksProbe (L j)) (hq : q ∈ D) :
        (walksHorizontal C q.1 - c).natAbs ≤ R :=
      walksCluster_bound C m K (fun z hz hi => (hK j z hz hi).2)
        c hc _ hq.1
    refine ⟨D, e, ⟨⟨c, hc, hd, Or.inl rfl⟩, Or.inr rfl, hp⟩, ?_, ?_⟩
    · intro q hq r hr he
      have he₁ : walksSiteCode C m R c q.1 = walksSiteCode C m R c r.1 :=
        congrArg Prod.fst he
      have he₂ : f q.2 = f r.2 := congrArg Prod.snd he
      exact Prod.ext
        (walksSiteCode_injective C m R c (walksVertical C p.1) q.1 r.1
          (hbound q hq) (hbound r hr) hq.2.1 hr.2.1 he₁)
        (hf hq.2.2 hr.2.2 he₂)
    · intro x hx hm q hq
      have hsite : (walksProbeWord (L j) x.word q).1 =
          combSiteAction C x⁻¹ q.1 := by
        rw [walksProbe_site]
        unfold combSiteAction
        rw [map_inv]
        rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [hsite]
        exact walksCluster_stable C m c hc x hx hm q.1 hq.1
      · rw [hsite]
        by_cases he : combSiteAction C x⁻¹ q.1 = q.1
        · rw [he]
          exact hq.2.1
        · exact Or.inl (walksFollow_moved C x hx m hm q.1 he).2.2.1
      · apply walksProbe_preserves (L j) P (walksHorizontal C q.1) m
          (hturn _ hq.1) x.word q _ hq.2.2
        change (walksHorizontal C q.1 - walksHorizontal C q.1).natAbs +
          x.word.length ≤ m
        rw [sub_self, Int.natAbs_zero, zero_add]
        exact hm
  · let t : T := ((0, 0), Classical.choice hUne)
    refine ⟨{p}, fun _ => t, Set.mem_singleton _, ?_, ?_⟩
    · intro q hq r hr _
      exact (Set.mem_singleton_iff.mp hq).trans (Set.mem_singleton_iff.mp hr).symm
    · intro x hx hm q hq
      obtain rfl : q = p := Set.mem_singleton_iff.mp hq
      exact Set.mem_singleton_iff.mpr (walksProbe_far (L j) x hx m hm q hnear)

private theorem walksBase_locallyFinite
    (L : ℕ → LabelledComb ℕ)
    (hsparse : ∀ j : ℕ, (L j).comb.IsSparse)
    (hsep : ∀ j : ℕ, (L j).comb.IsMSeparated (j + 1))
    [(walksKernel L).Normal] :
    IsLocallyFinite (walksBase.ker.map (QuotientGroup.mk' (walksKernel L))) := by
  classical
  let π := QuotientGroup.mk' (walksKernel L)
  let N := walksBase.ker.map π
  intro S
  let I := ↥S × Bool
  have hex (s : ↥S) : ∃ x : W9, walksBase x = 1 ∧ π x = s.val.val := by
    obtain ⟨x, hx, he⟩ := s.val.property
    exact ⟨x, hx, he⟩
  let lift : ↥S → W9 := fun s => Classical.choose (hex s)
  have hlift (s : ↥S) : walksBase (lift s) = 1 ∧ π (lift s) = s.val.val :=
    Classical.choose_spec (hex s)
  let a : I → W9 := fun i => if i.2 then (lift i.1)⁻¹ else lift i.1
  have ha (i : I) : walksBase (a i) = 1 := by
    dsimp only [a]
    split <;> simp [(hlift i.1).1]
  let m := Finset.univ.sup (fun i : I => (a i).wordLength)
  have hm (i : I) : (a i).wordLength ≤ m :=
    Finset.le_sup (f := fun k : I => (a k).wordLength) (Finset.mem_univ i)
  obtain ⟨T, hT, hcode⟩ := walksProbe_codes L hsparse hsep m
  letI : Finite T := hT
  have hfin : (Set.range (fun w : List I => π (w.map a).prod)).Finite := by
    apply walksFinite_tables (T := T) L a
    intro j p
    obtain ⟨D, e, hp, he, hd⟩ := hcode j p
    exact ⟨D, e, hp, he, fun i => hd (a i) (ha i) (hm i)⟩
  let R := Set.range (fun w : List I => π (w.map a).prod)
  have hmul (x y : W9 ⧸ walksKernel L) (hx : x ∈ R) (hy : y ∈ R) :
      x * y ∈ R := by
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u ++ v, by simp [List.map_append, List.prod_append]⟩
  have hone : (1 : W9 ⧸ walksKernel L) ∈ R :=
    ⟨[], by simp⟩
  let H : Subgroup N :=
    { carrier := {x | x.val ∈ R ∧ x.val⁻¹ ∈ R}
      one_mem' := by
        change (1 : W9 ⧸ walksKernel L) ∈ R ∧ (1 : W9 ⧸ walksKernel L)⁻¹ ∈ R
        simp only [inv_one]
        exact ⟨hone, hone⟩
      mul_mem' := by
        intro x y hx hy
        change x.val * y.val ∈ R ∧ (x.val * y.val)⁻¹ ∈ R
        rw [mul_inv_rev]
        exact ⟨hmul _ _ hx.1 hy.1, hmul _ _ hy.2 hx.2⟩
      inv_mem' := by
        intro x hx
        change x.val⁻¹ ∈ R ∧ (x.val⁻¹)⁻¹ ∈ R
        rw [inv_inv]
        exact ⟨hx.2, hx.1⟩ }
  have hle : Subgroup.closure (S : Set N) ≤ H := by
    intro z hz
    refine Subgroup.closure_induction (p := fun g _ => g ∈ H) ?_ H.one_mem
      (fun _ _ _ _ ha hb => H.mul_mem ha hb)
      (fun _ _ ha => H.inv_mem ha) hz
    intro x hx
    let s : ↥S := ⟨x, hx⟩
    have he : π (lift s) = x.val := (hlift s).2
    change x.val ∈ R ∧ x.val⁻¹ ∈ R
    constructor
    · exact ⟨[(s, false)], by simp [a, he]⟩
    · exact ⟨[(s, true)], by simp [a, he]⟩
  letI : Finite ↥R := hfin
  let f : ↥(Subgroup.closure (S : Set N)) → ↥R :=
    fun x => ⟨x.val.val, (hle x.property).1⟩
  apply Finite.of_injective f
  intro x y hxy
  have he : x.val.val = y.val.val :=
    congrArg (fun t : ↥R => t.val) hxy
  exact Subtype.ext (Subtype.ext he)

private def walksErase (i : Fin 9) : W9 :=
  if i = 4 ∨ i = 7 ∨ i = 8 then 1 else FreeInvolutions.gen i

private theorem walksGen_prod (x : W9) :
    (x.word.map (fun i => FreeInvolutions.gen i)).prod = x := by
  have he (w : List (Fin 9)) :
      (w.map (fun i => FreeInvolutions.gen i)).prod.word = reduceAppend w [] := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      simp only [List.map_cons, List.prod_cons]
      change reduceCons i (w.map (fun a => FreeInvolutions.gen a)).prod.word =
        reduceCons i (reduceAppend w [])
      rw [ih]
  exact FreeInvolutions.ext ((he x.word).trans (reduceAppend_nil_right x.reduced))

set_option maxHeartbeats 600000 in
private theorem walksErase_letter (L : LabelledComb ℕ) (i : Fin 9)
    (f : WalksFibre L) (y : CombSite L.comb) :
    combAction L (walksErase i) f y =
      f ((walksPlain L.comb (walksAxis L.comb y) i).symm y) ∧
    walksAxis L.comb ((walksPlain L.comb (walksAxis L.comb y) i).symm y) =
      walksAxis L.comb y := by
  classical
  have hg (a : Fin 9) (z : CombSite L.comb) :
      combAction L (FreeInvolutions.gen a) f z =
        walksTurn L a z (f (combGenSiteFun L.comb a z)) :=
    walksGen_eval L a f z
  have ho (z : CombSite L.comb) :
      (1 : Equiv.Perm (CombSite L.comb)).symm z = z := rfl
  cases y with
  | spine z =>
    rcases walksNineCases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [walksErase, hg, walksTurn, walksPlain, walksCoordinate,
      walksAxis, combGenPerm, combGenSiteFun, ho]
  | tooth t k hk hl =>
    cases hc : L.comb.colour t <;>
      rcases walksNineCases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [walksErase, hg, walksTurn, walksPlain, walksCoordinate,
      walksAxis, combGenPerm, combGenSiteFun, hc, ho]

private theorem walksErase_apply (L : LabelledComb ℕ) (w : List (Fin 9))
    (f : WalksFibre L) (y : CombSite L.comb) :
    combAction L (w.map walksErase).prod f y =
      f ((w.map (walksPlain L.comb (walksAxis L.comb y))).prod.symm y) := by
  induction w generalizing y with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one]
    rfl
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, Equiv.Perm.mul_apply]
    obtain ⟨he, ha⟩ := walksErase_letter L i
      (combAction L (w.map walksErase).prod f) y
    rw [he, ih, ha]
    rfl

private theorem walksErase_kernel (L : ℕ → LabelledComb ℕ)
    (x : W9) (hx : walksBase x = 1) :
    (x.word.map walksErase).prod ∈ walksKernel L := by
  apply Subgroup.mem_iInf.mpr
  intro j
  change combAction (L j) (x.word.map walksErase).prod = 1
  apply Equiv.ext
  intro f
  apply Finsupp.ext
  intro y
  rw [walksErase_apply, walksPlain_trivial (L j).comb _ x hx]
  rfl

private theorem walksErase_value (F : W9 → ℝ)
    (hinv : ∀ i : Fin 9, i = 4 ∨ i = 7 ∨ i = 8 →
      ∀ a b : W9, F (a * FreeInvolutions.gen i * b) = F (a * b))
    (a : W9) (w : List (Fin 9)) :
    F (a * (w.map (fun i => FreeInvolutions.gen i)).prod) =
      F (a * (w.map walksErase).prod) := by
  induction w generalizing a with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    rw [ih]
    by_cases hi : i = 4 ∨ i = 7 ∨ i = 8
    · rw [walksErase, if_pos hi, mul_one]
      exact hinv i hi a _
    · rw [walksErase, if_neg hi]

private theorem walksSpecial_invariant
    (L : ℕ → LabelledComb ℕ)
    (hsparse : ∀ j : ℕ, (L j).comb.IsSparse)
    (hsep : ∀ j : ℕ, (L j).comb.IsMSeparated (j + 1))
    (μ : ExpTailSymmetricLaw)
    (hsmall : ∀ (j i : ℕ) (g : W9),
      Tendsto (walksRate (L j) μ
        (((subspaceW (L j).dim i).map (walksRootMap (L j))).map
          (walksLinear (L j) g).toLinearMap)) atTop (𝓝 0))
    (F : W9 → ℝ) (C : ℝ) (hC : ∀ x, |F x| ≤ C)
    (hF : IsWalkHarmonic (MonoidHom.id W9) μ F)
    (hker : ∀ x y : W9, x⁻¹ * y ∈ walksKernel L → F x = F y)
    (i : Fin 9) (hi : i = 4 ∨ i = 7 ∨ i = 8)
    (a b : W9) :
    F (a * FreeInvolutions.gen i * b) = F (a * b) := by
  have hlin : ∀ j : ℕ, walksLinear (L j) = combLinear (L j) := by
    intro j
    apply MonoidHom.ext; intro g
    have hgen : ∀ k : Fin 9, walksLinearGen (L j) k = combLinearGen (L j) k := fun k => by
      apply LinearEquiv.ext; intro f; rfl
    have hword : ∀ w : List (Fin 9), (w.map (walksLinearGen (L j))).prod = (w.map (combLinearGen (L j))).prod := by
      intro w; exact congrArg List.prod (List.map_congr_left fun k _ => hgen k)
    exact hword g.word
  have hsmall' : ∀ (j i : ℕ) (g : W9),
      Tendsto (fun n : ℕ =>
        (∫ ω, (Module.finrank (ZMod 2)
          ↥(⨆ t : Fin n, (((subspaceW (L j).dim i).map (Finsupp.lsingle CombSite.root)).map
            (combLinear (L j) g).toLinearMap).map
            (combLinear (L j) (groupWalkPos ω t.val)).toLinearMap) : ℝ)
          ∂(pathMeasure μ)) / (n : ℝ)) atTop (𝓝 0) := by
    intro j i g
    have h := hsmall j i g
    unfold walksRate walksRootMap at h
    rw [hlin j] at h
    exact h
  exact walks_special_invariant_main L hsparse hsep μ hsmall' F C hC hF hker i hi a b

private theorem walksBase_descent
    (L : ℕ → LabelledComb ℕ)
    (hsparse : ∀ j : ℕ, (L j).comb.IsSparse)
    (hsep : ∀ j : ℕ, (L j).comb.IsMSeparated (j + 1))
    (μ : ExpTailSymmetricLaw)
    (hsmall : ∀ (j i : ℕ) (g : W9),
      Tendsto (walksRate (L j) μ
        (((subspaceW (L j).dim i).map (walksRootMap (L j))).map
          (walksLinear (L j) g).toLinearMap)) atTop (𝓝 0))
    (F : W9 → ℝ) (C : ℝ) (hC : ∀ x, |F x| ≤ C)
    (hF : IsWalkHarmonic (MonoidHom.id W9) μ F)
    (hker : ∀ x y : W9, x⁻¹ * y ∈ walksKernel L → F x = F y) :
    ∀ x y : W9, walksBase x = walksBase y → F x = F y := by
  intro x y hxy
  let z := x⁻¹ * y
  have hz : walksBase z = 1 := by
    simp [z, hxy]
  have hk := walksErase_kernel L z hz
  have he := walksErase_value F
    (walksSpecial_invariant L hsparse hsep μ hsmall F C hC hF hker)
    x z.word
  rw [walksGen_prod] at he
  have hx : F x = F (x * (z.word.map walksErase).prod) := by
    apply hker
    rw [inv_mul_cancel_left]
    exact hk
  have hxy' : x * z = y := by
    simp [z]
  rw [hxy'] at he
  exact hx.trans he.symm

private theorem walks_liouville
    (hDA22 : DA22Hypothesis)
    (L : ℕ → LabelledComb ℕ)
    (hsparse : ∀ j : ℕ, (L j).comb.IsSparse)
    (hsep : ∀ j : ℕ, (L j).comb.IsMSeparated (j + 1))
    [(walksKernel L).Normal]
    (μ : ExpTailSymmetricLaw)
    (hsmall : ∀ j i : ℕ,
      Tendsto (fun n : ℕ => expectedSubspaceSpan (L j) μ i n / (n : ℝ))
        atTop (𝓝 0)) :
    IsWalkLiouville (QuotientGroup.mk' (walksKernel L)) μ := by
  let π := QuotientGroup.mk' (walksKernel L)
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  intro F hbounded hF x y
  obtain ⟨C, hC⟩ := hbounded
  let f : W9 → ℝ := fun z => F (π z)
  have hcf : ∀ z, |f z| ≤ C := fun z => hC (π z)
  have hf : IsWalkHarmonic (MonoidHom.id W9) μ f := by
    intro z
    change F (π z) = ∑' g : W9, μ.prob g * F (π (z * g))
    simp only [map_mul]
    exact hF (π z)
  have hk : ∀ u v : W9, u⁻¹ * v ∈ walksKernel L → f u = f v := by
    intro u v huv
    apply congrArg F
    exact QuotientGroup.eq.mpr huv
  have hsmall' : ∀ (j i : ℕ) (g : W9),
      Tendsto (walksRate (L j) μ
        (((subspaceW (L j).dim i).map (walksRootMap (L j))).map
          (walksLinear (L j) g).toLinearMap)) atTop (𝓝 0) :=
    fun j i g => walksSubspace_zero hDA22 (L j) μ i (hsmall j i) g
  have hd := walksBase_descent L hsparse hsep μ hsmall' f C hcf hf hk
  obtain ⟨u, rfl⟩ := hπ x
  obtain ⟨v, rfl⟩ := hπ y
  exact walksBase_constant μ f C hcf hf hd u v

private theorem walks_structure
    (L : ℕ → LabelledComb ℕ)
    (hsparse : ∀ j : ℕ, (L j).comb.IsSparse)
    (hsep : ∀ j : ℕ, (L j).comb.IsMSeparated (j + 1))
    [(walksKernel L).Normal] :
    HasLocallyFiniteNormalVirtuallyAbelianQuotient (W9 ⧸ walksKernel L) := by
  let π := QuotientGroup.mk' (walksKernel L)
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  letI : (walksBase.ker.map π).Normal := walksBase_image_normal π hπ
  exact ⟨walksBase.ker.map π, inferInstance,
    walksBase_locallyFinite L hsparse hsep, walksBase_quotient π hπ⟩

/-- Theorem 2.5 (`thm:walks`): for nonempty countable `M1, M2 ⊂ ℳ` with `ψ(μ) ≠ ψ(μ')` for all
`μ ∈ M1`, `μ' ∈ M2`, there exists a normal subgroup `R ⊴ W9` (giving quotient `Γ = W9 ⧸ R`)
such that `(Γ, μ)` is not Liouville for `μ ∈ M1`, `(Γ, μ')` is Liouville for `μ' ∈ M2`, and
`Γ` has a locally finite normal subgroup with virtually abelian quotient (hence is elementary
amenable). -/
theorem thm_walks (hDich : PropDichotomyHypothesis) (hDA22 : DA22Hypothesis) (hKV : EntropyCriterion)
    (M1 M2 : Set ExpTailSymmetricLaw)
    (hM1_ne : M1.Nonempty) (hM1_cnt : M1.Countable)
    (hM2_ne : M2.Nonempty) (hM2_cnt : M2.Countable)
    (hdiff : ∀ μ ∈ M1, ∀ μ' ∈ M2, conductanceRatio μ ≠ conductanceRatio μ') :
    ∃ (R : Subgroup W9) (_ : R.Normal),
      (∀ μ ∈ M1, ¬ IsWalkLiouville (QuotientGroup.mk' R) μ) ∧
      (∀ μ' ∈ M2, IsWalkLiouville (QuotientGroup.mk' R) μ') ∧
      HasLocallyFiniteNormalVirtuallyAbelianQuotient (W9 ⧸ R) ∧
      IsElementaryAmenable (W9 ⧸ R) := by
  classical
  obtain ⟨ν, hν⟩ := hM1_cnt.exists_eq_range hM1_ne
  have hνmem (j : ℕ) : ν j ∈ M1 := by
    rw [hν]
    exact ⟨j, rfl⟩
  have hex (j : ℕ) :=
    hDich (ν j) M2 hM2_ne hM2_cnt
      (fun μ' hμ' => (hdiff (ν j) (hνmem j) μ' hμ').symm)
      (j + 1) (by omega)
  let L : ℕ → LabelledComb ℕ := fun j => Classical.choose (hex j)
  have hL (j : ℕ) :
      (L j).comb.IsSparse ∧
      (L j).comb.IsMSeparated (j + 1) ∧
      (∃ k, (L j).comb.colour k = .red) ∧
      (∃ k, (L j).comb.colour k = .blue) ∧
      (∃ ζ : ℝ, 0 < ζ ∧ ∀ n : ℕ, 1 ≤ n →
        ζ * (n : ℝ) ≤ expectedVectorSpan (L j) (ν j) n) ∧
      (∀ μ' ∈ M2, ∀ i : ℕ,
        Tendsto (fun n : ℕ => expectedSubspaceSpan (L j) μ' i n / (n : ℝ))
          atTop (𝓝 0)) :=
    Classical.choose_spec (hex j)
  have hsparse : ∀ j : ℕ, (L j).comb.IsSparse :=
    fun j => (hL j).1
  have hsep : ∀ j : ℕ, (L j).comb.IsMSeparated (j + 1) :=
    fun j => (hL j).2.1
  letI : (walksKernel L).Normal := walksKernel_normal L
  let π := QuotientGroup.mk' (walksKernel L)
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  letI : Countable (W9 ⧸ walksKernel L) := hπ.countable
  have hstruct := walks_structure L hsparse hsep
  refine ⟨walksKernel L, inferInstance, ?_, ?_, hstruct,
    isElementaryAmenable_of_locallyFiniteNormal_virtuallyAbelianQuotient hstruct⟩
  · intro μ hμ
    rw [hν] at hμ
    obtain ⟨j, rfl⟩ := hμ
    have hk : π.ker ≤ (combAction (L j)).ker := by
      intro x hx
      apply walksKernel_le L j
      change π x = 1 at hx
      exact (QuotientGroup.eq_one_iff x).mp hx
    exact walks_nonLiouville π hπ hDA22 hKV (L j) (ν j) hk
      (hL j).2.2.2.2.1
  · intro μ' hμ'
    exact walks_liouville hDA22 L hsparse hsep μ'
      (fun j i => (hL j).2.2.2.2.2 μ' hμ' i)

end LiouvilleRegularCovers
