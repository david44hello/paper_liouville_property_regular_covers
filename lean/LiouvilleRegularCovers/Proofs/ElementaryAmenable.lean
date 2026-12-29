-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiouvilleRegularCovers.Defs
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology

universe u

namespace LiouvilleRegularCovers

/-!
# Self-Contained Foundations: Elementary Amenability, `[DA]` Lemma 5.3, Kesten `2√2/3` on `T3`, and Finite McDiarmid

All four results are proved from Lean's three standard axioms alone (no custom axioms).
-/

/-! ## Part 1: Locally finite normal subgroup with virtually abelian quotient ⟹ Elementary amenable -/

/-- Every locally finite group is elementary amenable (directed union of its finite
finitely generated subgroups). -/
theorem isElementaryAmenable_of_isLocallyFinite {G : Type u} [Group G]
    (hlf : IsLocallyFinite G) : IsElementaryAmenable G := by
  classical
  let H : Finset G → Subgroup G := fun S => Subgroup.closure (S : Set G)
  have : Nonempty (Finset G) := ⟨∅⟩
  have hdir : Directed (· ≤ ·) H := by
    intro S₁ S₂
    refine ⟨S₁ ∪ S₂, ?_, ?_⟩
    · exact Subgroup.closure_mono (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_union_left S₂ (Finset.mem_coe.mp hx)))
    · exact Subgroup.closure_mono (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_union_right S₁ (Finset.mem_coe.mp hx)))
  have hcov : ∀ g : G, ∃ S : Finset G, g ∈ H S := fun g =>
    ⟨{g}, Subgroup.subset_closure (by simp)⟩
  have hH : ∀ S : Finset G, IsElementaryAmenable (H S) := fun S => by
    have : Finite (H S) := hlf S
    exact IsElementaryAmenable.of_finite (H S)
  exact IsElementaryAmenable.of_directed_union H hdir hcov hH

/-- Every virtually abelian group is elementary amenable. -/
theorem isElementaryAmenable_of_isVirtuallyAbelian {G : Type u} [Group G]
    (hva : IsVirtuallyAbelian G) : IsElementaryAmenable G := by
  rcases hva with ⟨H, hfin, hcomm⟩
  -- Pass to the normal core `N = H.normalCore`, which is still abelian and of finite index.
  let N : Subgroup G := H.normalCore
  have : N.Normal := Subgroup.normalCore_normal H
  have hNle : N ≤ H := Subgroup.normalCore_le H
  have : N.FiniteIndex := Subgroup.finiteIndex_normalCore H
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  have hNcomm : ∀ x y : N, x * y = y * x := by
    intro x y
    apply Subtype.ext
    have := hcomm ⟨x.1, hNle x.2⟩ ⟨y.1, hNle y.2⟩
    simpa using congrArg Subtype.val this
  let cN : CommGroup N := { (inferInstance : Group N) with mul_comm := hNcomm }
  have hN_ea : IsElementaryAmenable N := @IsElementaryAmenable.of_commGroup N cN
  have hQ_ea : IsElementaryAmenable (G ⧸ N) := IsElementaryAmenable.of_finite (G ⧸ N)
  exact IsElementaryAmenable.of_extension N hN_ea hQ_ea

/-- Theorem 2.5 ⟹ Theorem 1.1 deck group property: any group with a locally finite normal
subgroup and virtually abelian quotient is elementary amenable. -/
theorem isElementaryAmenable_of_locallyFiniteNormal_virtuallyAbelianQuotient
    {G : Type u} [Group G] (h : HasLocallyFiniteNormalVirtuallyAbelianQuotient G) :
    IsElementaryAmenable G := by
  rcases h with ⟨N, hN, hlf, hva⟩
  exact IsElementaryAmenable.of_extension N
    (isElementaryAmenable_of_isLocallyFinite hlf)
    (isElementaryAmenable_of_isVirtuallyAbelian hva)

/-! ## Part 2: D'Ambrosio `[DA]` Lemma 5.3 (pure linear algebra over `𝔽₂`) -/

private theorem da53_dimension_transfer
    {X : Type*} {Y : Type*} {Z : Type*}
    [AddCommGroup X] [Module (ZMod 2) X] [FiniteDimensional (ZMod 2) X]
    [AddCommGroup Y] [Module (ZMod 2) Y] [FiniteDimensional (ZMod 2) Y]
    [AddCommGroup Z] [Module (ZMod 2) Z] [FiniteDimensional (ZMod 2) Z]
    (P : X →ₗ[ZMod 2] Y) (Ψ : Y →ₗ[ZMod 2] Z)
    (hP : Function.Injective P)
    (A B : Submodule (ZMod 2) Z)
    (hA : A ≤ LinearMap.range Ψ)
    (hB : LinearMap.range (Ψ.comp P) ≤ B) :
    Module.finrank (ZMod 2) X + Module.finrank (ZMod 2) ↥A ≤
      Module.finrank (ZMod 2) Y + Module.finrank (ZMod 2) ↥B := by
  let Q : ↥(LinearMap.ker (Ψ.comp P)) →ₗ[ZMod 2] ↥(LinearMap.ker Ψ) :=
    (P.comp (LinearMap.ker (Ψ.comp P)).subtype).codRestrict
      (LinearMap.ker Ψ) (by
        intro x
        exact x.property)
  have hQ : Function.Injective Q := by
    intro x y hxy
    apply Subtype.ext
    apply hP
    exact congrArg (fun z : ↥(LinearMap.ker Ψ) => (z : Y)) hxy
  have hk := LinearMap.finrank_le_finrank_of_injective hQ
  have ha := Submodule.finrank_mono hA
  have hb := Submodule.finrank_mono hB
  have h₁ := LinearMap.finrank_range_add_finrank_ker Ψ
  have h₂ := LinearMap.finrank_range_add_finrank_ker (Ψ.comp P)
  omega

set_option maxHeartbeats 1000000 in
/-- `[DA]` Lemma 5.3 (exact linear-algebraic rank lower bound over `𝔽₂`):
for `R₀, …, Rₖ ∈ GL(D')`, linear maps `β₁, …, βₖ : W' → S_* ⊆ D'`,
`M_i = ∑_{h ≤ i} (R_{h-1} + R_h) ∘ β_h`, and subspaces `F_i ⊆ W'` on which `β_i` is injective,
we have
`dim (∑_{i=1}^k M_i F_i) ≥ ∑_{i=1}^k dim F_i - ((k + 1) dim S_* - dim (∑_{i=0}^k R_i S_*))`. -/
theorem da53_rank_bound
    {W' D' : Type*} [AddCommGroup W'] [Module (ZMod 2) W'] [FiniteDimensional (ZMod 2) W']
    [AddCommGroup D'] [Module (ZMod 2) D'] [FiniteDimensional (ZMod 2) D']
    (k : ℕ)
    (R : Fin (k + 1) → (D' ≃ₗ[ZMod 2] D'))
    (S_star : Submodule (ZMod 2) D')
    (β : Fin k → (W' →ₗ[ZMod 2] D'))
    (hβ_range : ∀ i, LinearMap.range (β i) ≤ S_star)
    (F : Fin k → Submodule (ZMod 2) W')
    (hβ_inj : ∀ i, Set.InjOn (β i) (F i)) :
    let M : Fin k → (W' →ₗ[ZMod 2] D') := fun i =>
      ∑ h ∈ Finset.univ.filter (fun h : Fin k => h.val ≤ i.val),
        ((R h.castSucc).toLinearMap + (R h.succ).toLinearMap).comp (β h)
    (∑ i : Fin k, Module.finrank (ZMod 2) ↥(F i) : ℤ) -
      (((k + 1) * Module.finrank (ZMod 2) ↥S_star : ℤ) -
        (Module.finrank (ZMod 2) ↥(⨆ i : Fin (k + 1), S_star.map (R i).toLinearMap) : ℤ)) ≤
      (Module.finrank (ZMod 2) ↥(⨆ i : Fin k, (F i).map (M i)) : ℤ) := by
  classical
  intro M
  let B : Fin k → (W' →ₗ[ZMod 2] ↥S_star) := fun i =>
    (β i).codRestrict S_star (fun w => hβ_range i ⟨w, rfl⟩)
  let e : Fin (k + 1) →
      (↥S_star →ₗ[ZMod 2] (Fin (k + 1) → ↥S_star)) := fun j =>
    { toFun := fun v a => if a = j then v else 0
      map_add' := by
        intro v w
        funext a
        by_cases ha : a = j <;> simp [ha]
      map_smul' := by
        intro c v
        funext a
        by_cases ha : a = j <;> simp [ha] }
  have he (j : Fin (k + 1)) (v : ↥S_star) (a : Fin (k + 1)) :
      e j v a = if a = j then v else 0 := rfl
  let Ψ : (Fin (k + 1) → ↥S_star) →ₗ[ZMod 2] D' :=
    { toFun := fun u => ∑ j, R j (u j : D')
      map_add' := by
        intro u v
        simp [Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        simp [Finset.smul_sum] }
  have hΨ (j : Fin (k + 1)) (v : ↥S_star) :
      Ψ (e j v) = R j (v : D') := by
    change (∑ a, R a (e j v a : D')) = _
    rw [Finset.sum_eq_single j]
    · simp [he]
    · intro a _ ha
      simp [he, ha]
    · simp
  let L : Fin k → (W' →ₗ[ZMod 2] (Fin (k + 1) → ↥S_star)) :=
    fun i => ∑ h ∈ Finset.univ.filter (fun h : Fin k => h.val ≤ i.val),
      (e h.castSucc + e h.succ).comp (B h)
  let P : ((i : Fin k) → ↥(F i)) →ₗ[ZMod 2] (Fin (k + 1) → ↥S_star) :=
    { toFun := fun x => ∑ i, L i (x i : W')
      map_add' := by
        intro x y
        simp [Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp [Finset.smul_sum] }
  have hL (i j : Fin k) (hj : j.val ≤ i.val) (w : W') :
      L j w i.succ = if i.val ≤ j.val then B i w else 0 := by
    dsimp only [L]
    rw [LinearMap.sum_apply, Finset.sum_apply]
    calc
      _ = ∑ h ∈ Finset.univ.filter (fun h : Fin k => h.val ≤ j.val),
            if i = h then B i w else 0 := by
          refine Finset.sum_congr rfl ?_
          intro h hh
          have hhj := (Finset.mem_filter.mp hh).2
          have hn : i.succ ≠ h.castSucc := by
            intro heq
            have hv : i.val + 1 = h.val :=
              congrArg (fun a : Fin (k + 1) => a.val) heq
            omega
          by_cases hi : i = h
          · subst h
            simp [he, hn]
          · have hn' : i.succ ≠ h.succ := by
              intro heq
              have hv : i.val + 1 = h.val + 1 :=
                congrArg (fun a : Fin (k + 1) => a.val) heq
              exact hi (Fin.ext (Nat.add_right_cancel hv))
            simp [he, hn, hn', hi]
      _ = _ := by
          rw [Finset.sum_ite_eq]
          simp
  have hPzero : ∀ x : (i : Fin k) → ↥(F i), P x = 0 → x = 0 := by
    intro x hx
    by_contra hne
    have hs : (Finset.univ.filter (fun i : Fin k => x i ≠ 0)).Nonempty := by
      by_contra hempty
      apply hne
      funext i
      by_contra hi
      exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    obtain ⟨i, hi, hmax⟩ :=
      Finset.exists_max_image _ (fun j : Fin k => j.val) hs
    have hx' := congrFun hx i.succ
    change (∑ j : Fin k, L j (x j : W')) i.succ = (0 : ↥S_star) at hx'
    rw [Finset.sum_apply, Finset.sum_eq_single i] at hx'
    · rw [hL i i le_rfl, if_pos le_rfl] at hx'
      apply (Finset.mem_filter.mp hi).2
      apply Subtype.ext
      apply hβ_inj i (x i).property (F i).zero_mem
      change β i (x i : W') = β i (0 : W')
      rw [map_zero]
      exact congrArg (fun z : ↥S_star => (z : D')) hx'
    · intro j _ hji
      by_cases hz : x j = 0
      · simp [hz]
      · have hle := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
        rw [hL i j hle, if_neg (by omega)]
    · simp
  have hP : Function.Injective P := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hPzero
    rw [map_sub, hxy, sub_self]
  have hΨL (i : Fin k) (w : W') : Ψ (L i w) = M i w := by
    dsimp only [L, M]
    rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl ?_
    intro h _
    rw [LinearMap.comp_apply, LinearMap.add_apply, map_add, hΨ, hΨ]
    rfl
  have hA : (⨆ j : Fin (k + 1), S_star.map (R j).toLinearMap) ≤
      LinearMap.range Ψ := by
    apply iSup_le
    intro j
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨e j ⟨w, hw⟩, hΨ j ⟨w, hw⟩⟩
  have hB : LinearMap.range (Ψ.comp P) ≤
      (⨆ i : Fin k, (F i).map (M i)) := by
    rintro _ ⟨x, rfl⟩
    change Ψ (∑ i, L i (x i : W')) ∈ _
    rw [map_sum]
    refine Submodule.sum_mem _ ?_
    intro i _
    rw [hΨL]
    have hmem : M i (x i : W') ∈ (F i).map (M i) :=
      ⟨(x i : W'), (x i).property, rfl⟩
    exact (le_iSup (fun j => (F j).map (M j)) i) hmem
  have hd := da53_dimension_transfer P Ψ hP _ _ hA hB
  have hX : Module.finrank (ZMod 2) ((i : Fin k) → ↥(F i)) =
      ∑ i : Fin k, Module.finrank (ZMod 2) ↥(F i) := by
    rw [Module.finrank_pi_fintype]
  have hY : Module.finrank (ZMod 2) (Fin (k + 1) → ↥S_star) =
      (k + 1) * Module.finrank (ZMod 2) ↥S_star := by
    rw [Module.finrank_pi_fintype]
    simp
  rw [hX, hY] at hd
  have hz :
      (∑ i : Fin k, (Module.finrank (ZMod 2) ↥(F i) : ℤ)) +
        (Module.finrank (ZMod 2)
          ↥(⨆ i : Fin (k + 1), S_star.map (R i).toLinearMap) : ℤ) ≤
      ((k : ℤ) + 1) * (Module.finrank (ZMod 2) ↥S_star : ℤ) +
        (Module.finrank (ZMod 2) ↥(⨆ i : Fin k, (F i).map (M i)) : ℤ) := by
    exact_mod_cast hd
  try push_cast
  linarith only [hz]

/-! ## Part 3: Kesten's `2√2 / 3` convolution norm bound on `T3 = ℤ/2 * ℤ/2 * ℤ/2` -/

private theorem t3_step_twice (i : Fin 3) (x : T3) :
    FreeInvolutions.gen i * (FreeInvolutions.gen i * x) = x := by
  apply FreeInvolutions.ext
  exact reduceCons_cancel i x.reduced

private def t3_cost (i : Fin 3) (x : T3) : ℝ :=
  if (FreeInvolutions.gen i * x).wordLength < x.wordLength
  then Real.sqrt 2 else Real.sqrt 2 / 2

private theorem t3_cost_nonneg (i : Fin 3) (x : T3) :
    0 ≤ t3_cost i x := by
  unfold t3_cost
  split
  · exact Real.sqrt_nonneg _
  · exact div_nonneg (Real.sqrt_nonneg _) (by norm_num)

private theorem t3_cost_mul (i : Fin 3) (x : T3) :
    t3_cost i x * t3_cost i (FreeInvolutions.gen i * x) = 1 := by
  have hn : (FreeInvolutions.gen i * x).wordLength ≠ x.wordLength := by
    change (reduceCons i x.word).length ≠ x.word.length
    cases x.word with
    | nil => simp [reduceCons]
    | cons j l =>
      by_cases h : i = j <;> simp [reduceCons, h] <;> omega
  unfold t3_cost
  rw [t3_step_twice]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rcases lt_or_gt_of_ne hn with h | h
  · rw [if_pos h, if_neg (not_lt.mpr h.le)]
    nlinarith only [hs]
  · rw [if_neg (not_lt.mpr h.le), if_pos h]
    nlinarith only [hs]

private theorem t3_cost_sum (x : T3) :
    (∑ i : Fin 3, t3_cost i x) ≤ 2 * Real.sqrt 2 := by
  change (∑ i : Fin 3,
    if (reduceCons i x.word).length < x.word.length
    then Real.sqrt 2 else Real.sqrt 2 / 2) ≤ _
  cases x.word with
  | nil =>
    simp [reduceCons] <;> linarith [Real.sqrt_nonneg 2]
  | cons j l =>
    calc
      _ = ∑ i : Fin 3,
          (Real.sqrt 2 / 2 + if j = i then Real.sqrt 2 / 2 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        by_cases h : i = j
        · subst i
          simp [reduceCons] <;> ring
        · have hn : ¬ l.length + 1 + 1 < l.length + 1 := by omega
          simp [reduceCons, h, Ne.symm h, hn]
      _ = 2 * Real.sqrt 2 := by
        simp [Finset.sum_add_distrib] <;> ring
      _ ≤ 2 * Real.sqrt 2 := le_rfl

private theorem t3_weighted_amgm (a b u v : ℝ)
    (hb : 0 ≤ b) (hab : a * b = 1) :
    2 * (u * v) ≤ a * u ^ 2 + b * v ^ 2 := by
  have he : a * b * (a * u ^ 2 - 2 * u * v) = a * u ^ 2 - 2 * u * v := by
    rw [hab, one_mul]
  nlinarith only [he, mul_nonneg hb (sq_nonneg (a * u - v))]

private theorem t3_one_generator (f : T3 →₀ ℝ) (i : Fin 3) :
    (∑ x ∈ f.support, f x * f (FreeInvolutions.gen i * x)) ≤
      ∑ x ∈ f.support, t3_cost i x * (f x) ^ 2 := by
  classical
  let τ : T3 → T3 := fun x => FreeInvolutions.gen i * x
  have hinv : Function.Involutive τ := fun x => t3_step_twice i x
  let s := f.support.filter (fun x => τ x ∈ f.support)
  let g : T3 → ℝ := fun x => t3_cost i x * (f x) ^ 2
  have hsub : s ⊆ f.support := Finset.filter_subset _ _
  have hs (x : T3) (hx : x ∈ s) : τ x ∈ s := by
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx₂, by rw [hinv x]; exact hx₁⟩
  have hsmall :
      (∑ x ∈ s, f x * f (τ x)) =
        ∑ x ∈ f.support, f x * f (τ x) := by
    apply Finset.sum_subset hsub
    intro x hx hxs
    have hzero : f (τ x) = 0 := by
      by_contra hn
      exact hxs (Finset.mem_filter.mpr ⟨hx, Finsupp.mem_support_iff.mpr hn⟩)
    rw [hzero, mul_zero]
  have hperm : (∑ x ∈ s, g (τ x)) = ∑ x ∈ s, g x := by
    refine Finset.sum_bij (fun x _ => τ x) hs ?_ ?_ ?_
    · intro a _ b _ he
      exact hinv.injective he
    · intro b hb
      exact ⟨τ b, hs b hb, hinv b⟩
    · intro x _
      rfl
  have hpair :
      (∑ x ∈ s, 2 * (f x * f (τ x))) ≤
        ∑ x ∈ s, (g x + g (τ x)) := by
    refine Finset.sum_le_sum ?_
    intro x _
    exact t3_weighted_amgm (t3_cost i x) (t3_cost i (τ x))
      (f x) (f (τ x)) (t3_cost_nonneg i (τ x)) (t3_cost_mul i x)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hperm] at hpair
  change (∑ x ∈ f.support, f x * f (τ x)) ≤ ∑ x ∈ f.support, g x
  rw [← hsmall]
  calc
    _ ≤ ∑ x ∈ s, g x := by linarith only [hpair]
    _ ≤ ∑ x ∈ f.support, g x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro x _ _
      exact mul_nonneg (t3_cost_nonneg i x) (sq_nonneg (f x))

/-- Direct spherical-weight proof of Kesten's theorem [Ke] on `T3 = ℤ/2 * ℤ/2 * ℤ/2`:
for any finitely supported `f : T3 → ℝ`,
`∑_x f(x) · ((1/3) ∑_{i : Fin 3} f(t_i * x)) ≤ (2 √2 / 3) ∑_x f(x)²`. -/
theorem kesten_T3_quadratic_form (f : T3 →₀ ℝ) :
    ∑ x ∈ f.support, f x * ((1 / 3 : ℝ) * ∑ i : Fin 3, f (FreeInvolutions.gen i * x)) ≤
      (2 * Real.sqrt 2 / 3) * ∑ x ∈ f.support, (f x) ^ 2 := by
  calc
    _ = (1 / 3 : ℝ) *
        ∑ i : Fin 3, ∑ x ∈ f.support, f x * f (FreeInvolutions.gen i * x) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [← Finset.mul_sum]
      ring
    _ ≤ (1 / 3 : ℝ) *
        ∑ i : Fin 3, ∑ x ∈ f.support, t3_cost i x * (f x) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum (fun i _ => t3_one_generator f i)
    _ = (1 / 3 : ℝ) *
        ∑ x ∈ f.support, (∑ i : Fin 3, t3_cost i x) * (f x) ^ 2 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ (2 * Real.sqrt 2 / 3) * ∑ x ∈ f.support, (f x) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro x _
      have h := mul_le_mul_of_nonneg_right (t3_cost_sum x) (sq_nonneg (f x))
      linarith only [h]

/-! ## Part 4: Finite-space McDiarmid bounded-differences inequality -/

private theorem mc_decreasing {G D : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt G (D x) x)
    (hn : ∀ x, 0 ≤ x → D x ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) : G t ≤ G 0 := by
  have h : AntitoneOn G (Set.Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · intro x _
      exact (hd x).continuousAt.continuousWithinAt
    · intro x _
      exact (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x).deriv]
      exact hn x (Set.mem_Ici.mp (interior_subset hx))
  exact h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht

private def mcMoment {α : Type*} [Fintype α]
    (q g : α → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ∑ a, q a * Real.exp (x * g a) * g a ^ j

private theorem mcMoment_deriv {α : Type*} [Fintype α]
    (q g : α → ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (mcMoment q g j) (mcMoment q g (j + 1) x) x := by
  classical
  suffices hs : ∀ s : Finset α,
      HasDerivAt (fun y => ∑ a ∈ s, q a * Real.exp (y * g a) * g a ^ j)
        (∑ a ∈ s, q a * Real.exp (x * g a) * g a ^ (j + 1)) x from
    hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa using (hasDerivAt_const x (0 : ℝ))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h : HasDerivAt (fun y => q a * Real.exp (y * g a) * g a ^ j)
        (q a * Real.exp (x * g a) * g a ^ (j + 1)) x := by
      simpa only [one_mul, pow_succ', mul_assoc] using
        ((((hasDerivAt_id' x).mul_const (g a)).exp.const_mul (q a)).mul_const (g a ^ j))
    exact h.add ih

private theorem mc_variance {α : Type*} [Fintype α]
    (r g : α → ℝ) (hr : ∀ a, 0 ≤ r a) (m c : ℝ)
    (hb : ∀ a, (g a - m) ^ 2 ≤ c ^ 2 / 4) :
    (∑ a, r a * g a ^ 2) * (∑ a, r a) -
      (∑ a, r a * g a) * (∑ a, r a * g a) ≤
        c ^ 2 / 4 * (∑ a, r a) ^ 2 := by
  have h :
      (∑ a, r a * g a ^ 2) - (2 * m) * (∑ a, r a * g a) +
        m ^ 2 * (∑ a, r a) ≤ c ^ 2 / 4 * (∑ a, r a) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro a _
    nlinarith only [mul_le_mul_of_nonneg_left (hb a) (hr a)]
  have hsum : 0 ≤ ∑ a, r a := Finset.sum_nonneg (fun a _ => hr a)
  have hmul := mul_le_mul_of_nonneg_right h hsum
  have hsq := sq_nonneg ((∑ a, r a * g a) - m * (∑ a, r a))
  nlinarith only [hmul, hsq]

set_option maxHeartbeats 800000 in
private theorem mc_hoeffding {α : Type*} [Fintype α]
    (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a = 1)
    (g : α → ℝ) (c : ℝ)
    (hmean : ∑ a, q a * g a = 0)
    (hosc : ∀ a b, g a - g b ≤ c)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ a, q a * Real.exp (t * g a)) ≤ Real.exp (t ^ 2 * c ^ 2 / 8) := by
  classical
  obtain ⟨a₀, ha₀⟩ : ∃ a, 0 < q a := by
    by_contra! hn
    have h : (∑ a, q a) ≤ 0 := Finset.sum_nonpos (fun a _ => hn a)
    rw [hsum] at h
    exact (not_le_of_gt one_pos) h
  obtain ⟨a, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ g ⟨a₀, Finset.mem_univ _⟩
  let m := g a + c / 2
  have hsq (b : α) : (g b - m) ^ 2 ≤ c ^ 2 / 4 := by
    have h₁ := hmin b (Finset.mem_univ _)
    have h₂ := hosc b a
    have h₃ := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
    dsimp only [m]
    nlinarith only [h₃]
  let M := mcMoment q g
  have hpos (x : ℝ) : 0 < M 0 x := by
    simp only [M, mcMoment, pow_zero, mul_one]
    exact Finset.sum_pos'
      (fun b _ => mul_nonneg (hq b) (Real.exp_pos _).le)
      ⟨a₀, Finset.mem_univ _, mul_pos ha₀ (Real.exp_pos _)⟩
  have hzero : M 0 0 = 1 := by
    simp [M, mcMoment, hsum]
  have hone : M 1 0 = 0 := by
    simp [M, mcMoment, hmean]
  have hd (j : ℕ) (x : ℝ) : HasDerivAt (M j) (M (j + 1) x) x :=
    mcMoment_deriv q g j x
  have hvar (x : ℝ) :
      M 2 x * M 0 x - M 1 x * M 1 x ≤ c ^ 2 / 4 * (M 0 x) ^ 2 := by
    simpa only [M, mcMoment, pow_zero, pow_one, mul_one] using
      (mc_variance (fun b => q b * Real.exp (x * g b)) g
        (fun b => mul_nonneg (hq b) (Real.exp_pos _).le) m c hsq)
  have hd₁ (x : ℝ) :
      HasDerivAt (fun y => M 1 y / M 0 y - y * (c ^ 2 / 4))
        ((M 2 x * M 0 x - M 1 x * M 1 x) / (M 0 x) ^ 2 -
          1 * (c ^ 2 / 4)) x := by
    exact ((hd 1 x).div (hd 0 x) (hpos x).ne').sub
      ((hasDerivAt_id' x).mul_const (c ^ 2 / 4))
  have hbound (x : ℝ) (hx : 0 ≤ x) :
      M 1 x / M 0 x - x * (c ^ 2 / 4) ≤ 0 := by
    have hi := mc_decreasing hd₁ (by
      intro y _
      rw [sub_nonpos, one_mul, div_le_iff₀ (pow_pos (hpos y) 2)]
      exact hvar y) hx
    simpa only [hone, hzero, zero_div, zero_mul, sub_zero] using hi
  have hd₂ (x : ℝ) :
      HasDerivAt (fun y => Real.log (M 0 y) - y * y * (c ^ 2 / 8))
        (M 1 x / M 0 x - x * (c ^ 2 / 4)) x := by
    rw [show x * (c ^ 2 / 4) =
      (1 * x + x * 1) * (c ^ 2 / 8) by ring]
    exact ((hd 0 x).log (hpos x).ne').sub
      (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).mul_const (c ^ 2 / 8))
  have hlog := mc_decreasing hd₂ hbound ht
  rw [hzero, Real.log_one] at hlog
  calc
    _ = M 0 t := by simp [M, mcMoment]
    _ = Real.exp (Real.log (M 0 t)) := (Real.exp_log (hpos t)).symm
    _ ≤ Real.exp (t ^ 2 * c ^ 2 / 8) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hlog]

private def mcCons {n : ℕ} {α : Type*} (a : α) (x : Fin n → α) :
    Fin (n + 1) → α :=
  fun i => Fin.cases (motive := fun _ => α) a x i

private theorem mc_split {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : Fin (n + 1) → α → ℝ) (g : (Fin (n + 1) → α) → ℝ) :
    (∑ x : Fin (n + 1) → α, (∏ i, p i (x i)) * g x) =
      ∑ y : Fin n → α, (∏ i : Fin n, p i.succ (y i)) *
        ∑ a : α, p 0 a * g (mcCons a y) := by
  let e : ((Fin n → α) × α) ≃ (Fin (n + 1) → α) :=
    { toFun := fun z => mcCons z.2 z.1
      invFun := fun x => ((fun i => x i.succ), x 0)
      left_inv := by
        rintro ⟨x, a⟩
        rfl
      right_inv := by
        intro x
        funext i
        cases i using Fin.cases <;> rfl }
  let G : (Fin (n + 1) → α) → ℝ := fun x => (∏ i, p i (x i)) * g x
  calc
    _ = ∑ z : (Fin n → α) × α, G (e z) := (Equiv.sum_comp e G).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro a _
      change (∏ i, p i (mcCons a y i)) * g (mcCons a y) = _
      rw [Fin.prod_univ_succ]
      change (p 0 a * (∏ i : Fin n, p i.succ (y i))) * g (mcCons a y) = _
      ring

set_option maxHeartbeats 1000000 in
private theorem mc_mgf {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) (p : Fin n → α → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1)
    (f : (Fin n → α) → ℝ) (c : Fin n → ℝ)
    (hbd : ∀ (i : Fin n) (x y : Fin n → α),
      (∀ j, j ≠ i → x j = y j) → f x - f y ≤ c i) :
    (∑ x : Fin n → α, (∏ i, p i (x i)) *
      Real.exp (t * (f x - ∑ y : Fin n → α, (∏ i, p i (y i)) * f y))) ≤
        Real.exp (t ^ 2 * (∑ i : Fin n, (c i) ^ 2) / 8) := by
  induction n with
  | zero =>
    have hu : (Finset.univ : Finset (Fin 0 → α)) = {Fin.elim0} := by
      ext x
      have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
      exact iff_of_true (Finset.mem_univ x) (Finset.mem_singleton.mpr hx)
    simp [hu]
  | succ n ih =>
    let q : Fin n → α → ℝ := fun i => p i.succ
    let d : Fin n → ℝ := fun i => c i.succ
    let b : (Fin n → α) → ℝ := fun x =>
      ∑ a : α, p 0 a * f (mcCons a x)
    let w : (Fin n → α) → ℝ := fun x => ∏ i, q i (x i)
    let m : ℝ := ∑ x : Fin n → α, w x * b x
    have hw (x : Fin n → α) : 0 ≤ w x :=
      Finset.prod_nonneg (fun i _ => hp i.succ (x i))
    have hm : (∑ x : Fin (n + 1) → α, (∏ i, p i (x i)) * f x) = m :=
      mc_split p f
    have hb : ∀ (i : Fin n) (x y : Fin n → α),
        (∀ j, j ≠ i → x j = y j) → b x - b y ≤ d i := by
      intro i x y hxy
      have hmatch (a : α) :
          ∀ j : Fin (n + 1), j ≠ i.succ → mcCons a x j = mcCons a y j := by
        intro j hj
        cases j using Fin.cases with
        | zero => rfl
        | succ j =>
          exact hxy j (fun h => hj (congrArg Fin.succ h))
      calc
        _ = ∑ a : α, p 0 a * (f (mcCons a x) - f (mcCons a y)) := by
          simp only [b, mul_sub, Finset.sum_sub_distrib]
        _ ≤ ∑ a : α, p 0 a * c i.succ := by
          refine Finset.sum_le_sum ?_
          intro a _
          exact mul_le_mul_of_nonneg_left
            (hbd i.succ (mcCons a x) (mcCons a y) (hmatch a)) (hp 0 a)
        _ = d i := by
          rw [← Finset.sum_mul, hs, one_mul]
    have hhead (x : Fin n → α) :
        (∑ a : α, p 0 a * Real.exp (t * (f (mcCons a x) - b x))) ≤
          Real.exp (t ^ 2 * (c 0) ^ 2 / 8) := by
      refine mc_hoeffding (p 0) (hp 0) (hs 0)
        (fun a => f (mcCons a x) - b x) (c 0) ?_ ?_ ht
      · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          hs, one_mul, b, sub_self]
      · intro a a'
        have he : ∀ j : Fin (n + 1), j ≠ 0 →
            mcCons a x j = mcCons a' x j := by
          intro j hj
          cases j using Fin.cases with
          | zero => exact (hj rfl).elim
          | succ j => rfl
        have hh := hbd 0 (mcCons a x) (mcCons a' x) he
        linarith only [hh]
    have hi : (∑ x : Fin n → α, w x * Real.exp (t * (b x - m))) ≤
        Real.exp (t ^ 2 * (∑ i : Fin n, (d i) ^ 2) / 8) :=
      ih q (fun i a => hp i.succ a) (fun i => hs i.succ) b d hb
    rw [hm, mc_split, Fin.sum_univ_succ]
    change (∑ x : Fin n → α, w x *
        ∑ a : α, p 0 a * Real.exp (t * (f (mcCons a x) - m))) ≤
      Real.exp (t ^ 2 * ((c 0) ^ 2 + ∑ i : Fin n, (d i) ^ 2) / 8)
    calc
      _ ≤ (∑ x : Fin n → α, w x * Real.exp (t * (b x - m))) *
          Real.exp (t ^ 2 * (c 0) ^ 2 / 8) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum ?_
        intro x _
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (hw x)
        calc
          _ = Real.exp (t * (b x - m)) *
              ∑ a : α, p 0 a * Real.exp (t * (f (mcCons a x) - b x)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro a _
            rw [show t * (f (mcCons a x) - m) =
              t * (b x - m) + t * (f (mcCons a x) - b x) by ring,
              Real.exp_add]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hhead x) (Real.exp_pos _).le
      _ ≤ Real.exp (t ^ 2 * (∑ i : Fin n, (d i) ^ 2) / 8) *
          Real.exp (t ^ 2 * (c 0) ^ 2 / 8) :=
        mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        ring

set_option maxHeartbeats 600000 in
/-- McDiarmid's bounded-differences inequality [McD] on a finite product probability space:
if `f : (Fin n → α) → ℝ` changes by at most `c i` when coordinate `i` changes, then for `t ≥ 0`
under a product probability mass `∏ i, p i (x i)`,
`P(f(X) - E[f(X)] ≥ t) ≤ exp(-2 t² / ∑ i, c_i²)`. -/
theorem finite_mcdiarmid {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : Fin n → α → ℝ) (hp_nonneg : ∀ i a, 0 ≤ p i a) (hp_sum : ∀ i, ∑ a, p i a = 1)
    (f : (Fin n → α) → ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hc_pos : 0 < ∑ i : Fin n, (c i) ^ 2)
    (hbd : ∀ (i : Fin n) (x : Fin n → α) (a : α), |f x - f (Function.update x i a)| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) :
    let w : (Fin n → α) → ℝ := fun x => ∏ i : Fin n, p i (x i)
    let mean : ℝ := ∑ x : Fin n → α, w x * f x
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → α => t ≤ f x - mean), w x ≤
      Real.exp (-2 * t ^ 2 / ∑ i : Fin n, (c i) ^ 2) := by
  intro w mean
  let S : ℝ := ∑ i : Fin n, (c i) ^ 2
  have hS : 0 < S := hc_pos
  let r : ℝ := 4 * t / S
  have hr : 0 ≤ r :=
    div_nonneg (mul_nonneg (by norm_num) ht) hS.le
  have hw (x : Fin n → α) : 0 ≤ w x :=
    Finset.prod_nonneg (fun i _ => hp_nonneg i (x i))
  have hb : ∀ (i : Fin n) (x y : Fin n → α),
      (∀ j, j ≠ i → x j = y j) → f x - f y ≤ c i := by
    intro i x y hxy
    have he : Function.update x i (y i) = y := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · rw [Function.update_of_ne hj]
        exact hxy j hj
    have h := (le_abs_self _).trans (hbd i x (y i))
    rw [he] at h
    exact h
  have hmgf : (∑ x : Fin n → α, w x * Real.exp (r * (f x - mean))) ≤
      Real.exp (r ^ 2 * S / 8) :=
    mc_mgf hr n p hp_nonneg hp_sum f c hb
  have hexp : -2 * t ^ 2 / S = r ^ 2 * S / 8 - r * t := by
    dsimp only [r]
    field_simp [hS.ne'] <;> ring
  let A := Finset.univ.filter (fun x : Fin n → α => t ≤ f x - mean)
  change (∑ x ∈ A, w x) ≤ Real.exp (-2 * t ^ 2 / S)
  rw [hexp, Real.exp_sub, le_div_iff₀ (Real.exp_pos _), Finset.sum_mul]
  calc
    _ ≤ ∑ x ∈ A, w x * Real.exp (r * (f x - mean)) := by
      refine Finset.sum_le_sum ?_
      intro x hx
      apply mul_le_mul_of_nonneg_left _ (hw x)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hx).2 hr
    _ ≤ ∑ x : Fin n → α, w x * Real.exp (r * (f x - mean)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro x _ _
      exact mul_nonneg (hw x) (Real.exp_pos _).le
    _ ≤ Real.exp (r ^ 2 * S / 8) := hmgf

/-! ## Part 5: Finite Shannon entropy of pushforwards of `ExpTailSymmetricLaw` (`[KV]/[De]` bridge) -/

/-- Pushforward step law `ν(g) = ∑_{π γ = g} μ(γ)` on a quotient group `Γ`. -/
def pushforwardLaw {Γ : Type*} [Group Γ] [DecidableEq Γ] (π : W9 →* Γ) (μ : ExpTailSymmetricLaw) (g : Γ) : ℝ :=
  ∑' γ : W9, if π γ = g then μ.prob γ else 0

private theorem pf_card_wordLength_le (k : ℕ) :
    ∃ s : Finset W9, (∀ γ : W9, γ.wordLength = k ↔ γ ∈ s) ∧ s.card ≤ 9 ^ k := by
  classical
  let embed : {γ : W9 // γ.wordLength = k} → (Fin k → Fin 9) :=
    fun γ i => γ.val.word[i.val]'(by have := γ.property; unfold FreeInvolutions.wordLength at this; omega)
  have hinj : Function.Injective embed := by
    intro a b hab
    apply Subtype.ext; apply FreeInvolutions.ext
    apply List.ext_getElem (a.property.trans b.property.symm)
    intro i hi1 hi2
    simpa [embed] using congrFun hab ⟨i, by have := a.property; unfold FreeInvolutions.wordLength at this; omega⟩
  have : Finite {γ : W9 // γ.wordLength = k} := Finite.of_injective embed hinj
  let _inst : Fintype {γ : W9 // γ.wordLength = k} := Fintype.ofFinite _
  refine ⟨(Finset.univ : Finset {γ : W9 // γ.wordLength = k}).map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_⟩
  · intro γ
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
    exact ⟨fun h => ⟨⟨γ, h⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.property⟩
  · rw [Finset.card_map, Finset.card_univ]
    calc Fintype.card {γ : W9 // γ.wordLength = k}
        ≤ Fintype.card (Fin k → Fin 9) := Fintype.card_le_of_injective embed hinj
      _ = 9 ^ k := by simp

private theorem pf_summable_tenth_pow :
    Summable (fun γ : W9 => (1 / 10 : ℝ) ^ γ.wordLength) := by
  classical
  have hgeom : Summable (fun k : ℕ => (9 * (1 / 10 : ℝ)) ^ k) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine summable_of_sum_le (c := ∑' k : ℕ, (9 * (1 / 10 : ℝ)) ^ k) (fun _ => by positivity) ?_
  intro F
  let K := F.sup FreeInvolutions.wordLength + 1
  have hle : ∑ γ ∈ F, (1 / 10 : ℝ) ^ γ.wordLength ≤ ∑ k ∈ Finset.range K, (9 * (1 / 10 : ℝ)) ^ k := by
    have hpart : ∑ γ ∈ F, (1 / 10 : ℝ) ^ γ.wordLength =
        ∑ k ∈ Finset.range K, ∑ γ ∈ F.filter (fun g => g.wordLength = k), (1 / 10 : ℝ) ^ γ.wordLength := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := FreeInvolutions.wordLength)]
      intro γ hγ
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := FreeInvolutions.wordLength) hγ))
    rw [hpart]
    refine Finset.sum_le_sum (fun k _ => ?_)
    obtain ⟨S, hS, hScard⟩ := pf_card_wordLength_le k
    have hsub : F.filter (fun g => g.wordLength = k) ⊆ S := fun γ hγ =>
      (hS γ).mp (Finset.mem_filter.mp hγ).2
    calc ∑ γ ∈ F.filter (fun g => g.wordLength = k), (1 / 10 : ℝ) ^ γ.wordLength
        = ∑ _γ ∈ F.filter (fun g => g.wordLength = k), (1 / 10 : ℝ) ^ k :=
          Finset.sum_congr rfl (fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2])
      _ = ((F.filter (fun g => g.wordLength = k)).card : ℝ) * (1 / 10 : ℝ) ^ k := by simp
      _ ≤ (S.card : ℝ) * (1 / 10 : ℝ) ^ k := by gcongr
      _ ≤ ((9 ^ k : ℕ) : ℝ) * (1 / 10 : ℝ) ^ k := by gcongr
      _ = (9 * (1 / 10 : ℝ)) ^ k := by push_cast; rw [mul_pow]
  exact hle.trans (hgeom.sum_le_tsum (Finset.range K) (fun k _ => by positivity))

private theorem pf_negMulLog_le_of_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.negMulLog p ≤ p * (-Real.log q) + q := by
  have hlog : Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div (ne_of_gt hq) (ne_of_gt hp)] at hlog
  have hmul : p * (Real.log q - Real.log p) ≤ p * (q / p - 1) :=
    mul_le_mul_of_nonneg_left hlog (le_of_lt hp)
  have hrhs : p * (q / p - 1) = q - p := by field_simp [ne_of_gt hp]
  rw [hrhs] at hmul
  unfold Real.negMulLog
  linarith

theorem expTail_prob_le_one (μ : ExpTailSymmetricLaw) (γ : W9) : μ.prob γ ≤ 1 := by
  calc μ.prob γ ≤ ∑' x : W9, μ.prob x :=
        μ.summable_prob.le_tsum γ (fun x _ => le_of_lt (μ.pos x))
    _ = 1 := μ.tsum_prob

theorem expTail_summable_negMulLog (μ : ExpTailSymmetricLaw) :
    Summable (fun γ : W9 => Real.negMulLog (μ.prob γ)) := by
  obtain ⟨a, ha, hexp⟩ := μ.exp_moment
  have hdom : Summable (fun γ : W9 =>
      (Real.log 10 / a) * (Real.exp (a * (γ.wordLength : ℝ)) * μ.prob γ) + (1 / 10 : ℝ) ^ γ.wordLength) :=
    (hexp.mul_left (Real.log 10 / a)).add pf_summable_tenth_pow
  refine Summable.of_nonneg_of_le (fun γ => Real.negMulLog_nonneg (le_of_lt (μ.pos γ)) (expTail_prob_le_one μ γ))
    (fun γ => ?_) hdom
  have hq : 0 < (1 / 10 : ℝ) ^ γ.wordLength := by positivity
  have h1 := pf_negMulLog_le_of_pos (μ.pos γ) hq
  have hlogq : -Real.log ((1 / 10 : ℝ) ^ γ.wordLength) = Real.log 10 * (γ.wordLength : ℝ) := by
    rw [Real.log_pow, one_div, Real.log_inv]
    ring
  rw [hlogq] at h1
  have hlin : (γ.wordLength : ℝ) ≤ (1 / a) * Real.exp (a * (γ.wordLength : ℝ)) := by
    have hadd := Real.add_one_le_exp (a * (γ.wordLength : ℝ))
    rw [one_div_mul_eq_div, le_div_iff₀ ha]
    linarith
  have hlog10 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hp : 0 ≤ μ.prob γ := le_of_lt (μ.pos γ)
  have h2 : μ.prob γ * (Real.log 10 * (γ.wordLength : ℝ)) ≤
      (Real.log 10 / a) * (Real.exp (a * (γ.wordLength : ℝ)) * μ.prob γ) := by
    calc μ.prob γ * (Real.log 10 * (γ.wordLength : ℝ))
        ≤ μ.prob γ * (Real.log 10 * ((1 / a) * Real.exp (a * (γ.wordLength : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlin hlog10) hp
      _ = (Real.log 10 / a) * (Real.exp (a * (γ.wordLength : ℝ)) * μ.prob γ) := by ring
  linarith

private theorem pf_tsum_fiber_sum {Γ : Type*} [DecidableEq Γ] (π : W9 → Γ) (f : W9 → ℝ) (hf : Summable f) :
    Summable (fun g : Γ => ∑' γ : W9, if π γ = g then f γ else 0) ∧
    (∑' g : Γ, ∑' γ : W9, if π γ = g then f γ else 0) = ∑' γ : W9, f γ := by
  let ef : (Σ g : Γ, {γ : W9 // π γ = g}) ≃ W9 := Equiv.sigmaFiberEquiv π
  have hsig : Summable (fun q : Σ g : Γ, {γ : W9 // π γ = g} => f q.2.1) :=
    (ef.summable_iff).mpr hf
  have hfib : ∀ g : Γ, (∑' γ : {γ : W9 // π γ = g}, f γ.1) = ∑' γ : W9, if π γ = g then f γ else 0 := by
    intro g
    change (∑' γ : ↑{γ : W9 | π γ = g}, f γ.1) = _
    rw [tsum_subtype ({γ : W9 | π γ = g}) f]
    congr 1; ext γ
    simp only [Set.indicator, Set.mem_ofPred_eq]
    by_cases h : π γ = g <;> simp [h]
  have hsum : Summable (fun g : Γ => ∑' γ : {γ : W9 // π γ = g}, f γ.1) :=
    hsig.sigma
  refine ⟨by simpa only [hfib] using hsum, ?_⟩
  simp_rw [← hfib]
  rw [← hsig.tsum_sigma' (fun g => hsig.comp_injective sigma_mk_injective)]
  exact ef.tsum_eq f

theorem pushforwardLaw_nonneg {Γ : Type*} [Group Γ] [DecidableEq Γ] (π : W9 →* Γ) (μ : ExpTailSymmetricLaw) (g : Γ) :
    0 ≤ pushforwardLaw π μ g :=
  tsum_nonneg (fun γ => by split_ifs; exact le_of_lt (μ.pos γ); exact le_rfl)

theorem pushforwardLaw_pos_of_surj {Γ : Type*} [Group Γ] [DecidableEq Γ] (π : W9 →* Γ)
    (hsurj : Function.Surjective π) (μ : ExpTailSymmetricLaw) (g : Γ) :
    0 < pushforwardLaw π μ g := by
  obtain ⟨γ₀, rfl⟩ := hsurj g
  have hs : Summable (fun γ : W9 => if π γ = π γ₀ then μ.prob γ else 0) :=
    Summable.of_nonneg_of_le
      (fun γ => by split_ifs; exact le_of_lt (μ.pos γ); exact le_rfl)
      (fun γ => by split_ifs; exact le_rfl; exact le_of_lt (μ.pos γ))
      μ.summable_prob
  have hle : (if π γ₀ = π γ₀ then μ.prob γ₀ else 0) ≤ pushforwardLaw π μ (π γ₀) :=
    hs.le_tsum γ₀ (fun γ _ => by split_ifs; exact le_of_lt (μ.pos γ); exact le_rfl)
  simp only [↓reduceIte] at hle
  exact lt_of_lt_of_le (μ.pos γ₀) hle

theorem pushforwardLaw_summable_and_tsum {Γ : Type*} [Group Γ] [DecidableEq Γ] (π : W9 →* Γ) (μ : ExpTailSymmetricLaw) :
    Summable (pushforwardLaw π μ) ∧ ∑' g : Γ, pushforwardLaw π μ g = 1 := by
  have h := pf_tsum_fiber_sum π μ.prob μ.summable_prob
  exact ⟨h.1, h.2.trans μ.tsum_prob⟩

theorem pushforwardLaw_le_one {Γ : Type*} [Group Γ] [DecidableEq Γ] (π : W9 →* Γ) (μ : ExpTailSymmetricLaw) (g : Γ) :
    pushforwardLaw π μ g ≤ 1 := by
  have h := pushforwardLaw_summable_and_tsum π μ
  calc pushforwardLaw π μ g ≤ ∑' x : Γ, pushforwardLaw π μ x :=
        h.1.le_tsum g (fun x _ => pushforwardLaw_nonneg π μ x)
    _ = 1 := h.2

theorem pushforwardLaw_summable_negMulLog {Γ : Type*} [Group Γ] [DecidableEq Γ] (π : W9 →* Γ) (μ : ExpTailSymmetricLaw) :
    Summable (fun g : Γ => Real.negMulLog (pushforwardLaw π μ g)) := by
  have hfib := pf_tsum_fiber_sum π (fun γ => Real.negMulLog (μ.prob γ)) (expTail_summable_negMulLog μ)
  refine Summable.of_nonneg_of_le
    (fun g => Real.negMulLog_nonneg (pushforwardLaw_nonneg π μ g) (pushforwardLaw_le_one π μ g))
    (fun g => ?_) hfib.1
  by_cases hg : pushforwardLaw π μ g = 0
  · rw [hg, Real.negMulLog_zero]
    exact tsum_nonneg (fun γ => by
      split_ifs
      · exact Real.negMulLog_nonneg (le_of_lt (μ.pos γ)) (expTail_prob_le_one μ γ)
      · exact le_rfl)
  · have hgpos : 0 < pushforwardLaw π μ g := lt_of_le_of_ne (pushforwardLaw_nonneg π μ g) (Ne.symm hg)
    have hsfib : Summable (fun γ : W9 => if π γ = g then μ.prob γ else 0) :=
      Summable.of_nonneg_of_le
        (fun γ => by split_ifs; exact le_of_lt (μ.pos γ); exact le_rfl)
        (fun γ => by split_ifs; exact le_rfl; exact le_of_lt (μ.pos γ))
        μ.summable_prob
    have hsent : Summable (fun γ : W9 => if π γ = g then Real.negMulLog (μ.prob γ) else 0) :=
      Summable.of_nonneg_of_le
        (fun γ => by
          split_ifs
          · exact Real.negMulLog_nonneg (le_of_lt (μ.pos γ)) (expTail_prob_le_one μ γ)
          · exact le_rfl)
        (fun γ => by
          split_ifs
          · exact le_rfl
          · exact Real.negMulLog_nonneg (le_of_lt (μ.pos γ)) (expTail_prob_le_one μ γ))
        (expTail_summable_negMulLog μ)
    have hlhs : Real.negMulLog (pushforwardLaw π μ g) =
        ∑' γ : W9, (if π γ = g then μ.prob γ else 0) * (-Real.log (pushforwardLaw π μ g)) := by
      rw [tsum_mul_right]
      unfold Real.negMulLog pushforwardLaw
      ring
    rw [hlhs]
    refine (hsfib.mul_right (-Real.log (pushforwardLaw π μ g))).tsum_le_tsum (fun γ => ?_) hsent
    split_ifs with hγ
    · have hle : μ.prob γ ≤ pushforwardLaw π μ g := by
        have h1 := hsfib.le_tsum γ (fun x _ => by split_ifs; exact le_of_lt (μ.pos x); exact le_rfl)
        unfold pushforwardLaw
        simpa [hγ] using h1
      have hlog : Real.log (μ.prob γ) ≤ Real.log (pushforwardLaw π μ g) :=
        Real.log_le_log (μ.pos γ) hle
      unfold Real.negMulLog
      have hp : 0 ≤ μ.prob γ := le_of_lt (μ.pos γ)
      nlinarith
    · simp

private theorem pf_convPowLaw_bounds {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (ν : Γ → ℝ) (hnonneg : ∀ g, 0 ≤ ν g) (hsum : Summable ν) (htsum : ∑' g, ν g = 1) :
    ∀ n : ℕ, (∀ x : Γ, 0 ≤ convPowLaw ν n x) ∧ (∀ x : Γ, convPowLaw ν n x ≤ 1) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun x => by change (0 : ℝ) ≤ if x = 1 then 1 else 0; split_ifs <;> norm_num,
            fun x => by change (if x = 1 then (1 : ℝ) else 0) ≤ 1; split_ifs <;> norm_num⟩
  | succ n ih =>
    refine ⟨fun x => tsum_nonneg (fun g => mul_nonneg (hnonneg g) (ih.1 _)), fun x => ?_⟩
    have hs : Summable (fun g : Γ => ν g * convPowLaw ν n (x * g⁻¹)) :=
      Summable.of_nonneg_of_le (fun g => mul_nonneg (hnonneg g) (ih.1 _))
        (fun g => by simpa using mul_le_mul_of_nonneg_left (ih.2 (x * g⁻¹)) (hnonneg g)) hsum
    calc ∑' g : Γ, ν g * convPowLaw ν n (x * g⁻¹)
        ≤ ∑' g : Γ, ν g := hs.tsum_le_tsum (fun g => by
            simpa using mul_le_mul_of_nonneg_left (ih.2 (x * g⁻¹)) (hnonneg g)) hsum
      _ = 1 := htsum

theorem convPow_eq_convPowLaw_pushforward {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (π : W9 →* Γ) (μ : ExpTailSymmetricLaw) :
    ∀ n : ℕ, convPow π μ n = convPowLaw (pushforwardLaw π μ) n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x
    change (∑' γ : W9, μ.prob γ * convPow π μ n (x * (π γ)⁻¹)) =
      ∑' g : Γ, pushforwardLaw π μ g * convPowLaw (pushforwardLaw π μ) n (x * g⁻¹)
    rw [ih]
    set ν := pushforwardLaw π μ
    have hν := pushforwardLaw_summable_and_tsum π μ
    have hbd := pf_convPowLaw_bounds ν (pushforwardLaw_nonneg π μ) hν.1 hν.2 n
    have hsumγ : Summable (fun γ : W9 => μ.prob γ * convPowLaw ν n (x * (π γ)⁻¹)) :=
      Summable.of_nonneg_of_le (fun γ => mul_nonneg (le_of_lt (μ.pos γ)) (hbd.1 _))
        (fun γ => by simpa using mul_le_mul_of_nonneg_left (hbd.2 _) (le_of_lt (μ.pos γ)))
        μ.summable_prob
    rw [← (pf_tsum_fiber_sum π (fun γ => μ.prob γ * convPowLaw ν n (x * (π γ)⁻¹)) hsumγ).2]
    congr 1; ext g
    unfold ν pushforwardLaw
    rw [← tsum_mul_right]
    congr 1; ext γ
    split_ifs with hγ
    · rw [hγ]
    · simp

theorem isWalkLiouville_iff_isLawLiouville_pushforward {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (π : W9 →* Γ) (μ : ExpTailSymmetricLaw) :
    IsWalkLiouville π μ ↔ IsLawLiouville (pushforwardLaw π μ) := by
  have hharm : ∀ (F : Γ → ℝ), (∃ C : ℝ, ∀ x : Γ, |F x| ≤ C) →
      (IsWalkHarmonic π μ F ↔ IsLawHarmonic (pushforwardLaw π μ) F) := by
    intro F ⟨C, hC⟩
    have hC0 : 0 ≤ C := le_trans (abs_nonneg (F 1)) (hC 1)
    have hsumγ : ∀ x : Γ, Summable (fun γ : W9 => μ.prob γ * F (x * π γ)) := by
      intro x
      refine Summable.of_norm_bounded (g := fun γ => μ.prob γ * C) (μ.summable_prob.mul_right C) (fun γ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (μ.pos γ)]
      exact mul_le_mul_of_nonneg_left (hC _) (le_of_lt (μ.pos γ))
    have heq : ∀ x : Γ, (∑' γ : W9, μ.prob γ * F (x * π γ)) =
        ∑' g : Γ, pushforwardLaw π μ g * F (x * g) := by
      intro x
      rw [← (pf_tsum_fiber_sum π (fun γ => μ.prob γ * F (x * π γ)) (hsumγ x)).2]
      congr 1; ext g
      unfold pushforwardLaw
      rw [← tsum_mul_right]
      congr 1; ext γ
      split_ifs with hγ
      · rw [hγ]
      · simp
    exact ⟨fun h x => by rw [← heq x]; exact h x, fun h x => by rw [heq x]; exact h x⟩
  exact ⟨fun h F hbd hF => h F hbd ((hharm F hbd).mpr hF),
         fun h F hbd hF => h F hbd ((hharm F hbd).mp hF)⟩

/-- Specialization of the general finite-entropy `EntropyCriterion` (`[KV]/[De]`) to the
surjective image of any exponential-tail symmetric law `μ ∈ ℳ` on `W9`. -/
theorem walk_entropy_criterion (hKV : EntropyCriterion)
    {Γ : Type} [Group Γ] [DecidableEq Γ] [Countable Γ]
    (π : W9 →* Γ) (hsurj : Function.Surjective π) (μ : ExpTailSymmetricLaw) :
    IsWalkLiouville π μ ↔ HasAsymptoticEntropy π μ 0 := by
  have hν := pushforwardLaw_summable_and_tsum π μ
  have hgen : Submonoid.closure {g : Γ | 0 < pushforwardLaw π μ g} = ⊤ := by
    rw [eq_top_iff]
    intro g _
    exact Submonoid.subset_closure (pushforwardLaw_pos_of_surj π hsurj μ g)
  have hcrit := hKV Γ (pushforwardLaw π μ) (pushforwardLaw_nonneg π μ) hν.1 hν.2
    (pushforwardLaw_summable_negMulLog π μ) hgen
  rw [isWalkLiouville_iff_isLawLiouville_pushforward π μ, hcrit]
  unfold HasAsymptoticEntropy
  simp_rw [convPow_eq_convPowLaw_pushforward π μ]

end LiouvilleRegularCovers
