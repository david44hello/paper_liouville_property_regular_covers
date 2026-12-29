-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.ProductMeasure

@[expose] public noncomputable section

open scoped BigOperators DirectSum
open MeasureTheory Filter Topology

universe u

namespace LiouvilleRegularCovers

/-!
# Core Definitions

*The Liouville Property of a Regular Cover Can Depend on the Metric:
Answering a Question of Saloff-Coste (2004)* (version 1).

All definitions used by the compared main statements live in this single file.
-/

/-! ## Section 1: The free product of `n` groups of order two (`W9` and `T3`) -/

/-- A list of generators in `Fin n` is reduced if no two consecutive letters coincide. -/
def IsReduced {n : ℕ} : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => a ≠ b ∧ IsReduced (b :: l)

/-- Cons a generator `a` onto a reduced word, cancelling if it equals the head. -/
def reduceCons {n : ℕ} (a : Fin n) : List (Fin n) → List (Fin n)
  | [] => [a]
  | b :: l => if a = b then l else a :: b :: l

/-- Append a list to a reduced word by repeated cons-reduction from right to left. -/
def reduceAppend {n : ℕ} : List (Fin n) → List (Fin n) → List (Fin n)
  | [], v => v
  | a :: u, v => reduceCons a (reduceAppend u v)

/-- Reduce an arbitrary word over `Fin n` by cancelling adjacent identical generators. -/
def reduceWord {n : ℕ} (l : List (Fin n)) : List (Fin n) :=
  reduceAppend l []

theorem isReduced_tail {n : ℕ} {a : Fin n} {l : List (Fin n)}
    (h : IsReduced (a :: l)) : IsReduced l := by
  cases l with
  | nil => trivial
  | cons b t => exact h.2

theorem isReduced_reduceCons {n : ℕ} (a : Fin n) {l : List (Fin n)}
    (h : IsReduced l) : IsReduced (reduceCons a l) := by
  cases l with
  | nil => trivial
  | cons b t =>
    simp only [reduceCons]
    split_ifs with hab
    · exact isReduced_tail h
    · exact ⟨hab, h⟩

theorem isReduced_reduceAppend {n : ℕ} (u : List (Fin n)) {v : List (Fin n)}
    (hv : IsReduced v) : IsReduced (reduceAppend u v) := by
  induction u with
  | nil => exact hv
  | cons a t ih => exact isReduced_reduceCons a ih

theorem reduceCons_cancel {n : ℕ} (a : Fin n) {l : List (Fin n)}
    (h : IsReduced l) : reduceCons a (reduceCons a l) = l := by
  cases l with
  | nil => simp [reduceCons]
  | cons b t =>
    simp only [reduceCons]
    split_ifs with hab
    · subst hab
      cases t with
      | nil => simp
      | cons c u =>
        have hbc : a ≠ c := h.1
        simp [hbc]
    · simp

theorem reduceAppend_append {n : ℕ} (u v w : List (Fin n)) :
    reduceAppend (u ++ v) w = reduceAppend u (reduceAppend v w) := by
  induction u with
  | nil => rfl
  | cons a t ih => simp [reduceAppend, ih]

theorem reduceAppend_nil_right {n : ℕ} {u : List (Fin n)} (hu : IsReduced u) :
    reduceAppend u [] = u := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      have h1 : a ≠ b := hu.1
      have h2 : reduceAppend (b :: r) [] = b :: r := ih hu.2
      change reduceCons a (reduceAppend (b :: r) []) = a :: b :: r
      rw [h2]
      simp [reduceCons, h1]

theorem reduceAppend_reduceCons {n : ℕ} (a : Fin n) (r : List (Fin n))
    {w : List (Fin n)} (hw : IsReduced w) :
    reduceAppend (reduceCons a r) w = reduceCons a (reduceAppend r w) := by
  cases r with
  | nil => rfl
  | cons b t =>
    simp only [reduceCons]
    split_ifs with hab
    · subst hab
      exact (reduceCons_cancel a (isReduced_reduceAppend t hw)).symm
    · rfl

theorem reduceAppend_eq_reduceAppend_of_reduced {n : ℕ} (u v : List (Fin n))
    {w : List (Fin n)} (hw : IsReduced w) :
    reduceAppend (reduceAppend u v) w = reduceAppend u (reduceAppend v w) := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    simp only [reduceAppend]
    rw [reduceAppend_reduceCons a _ hw, ih]

/-- Free product of `n` cyclic groups of order two, represented by reduced words over `Fin n`. -/
structure FreeInvolutions (n : ℕ) where
  word : List (Fin n)
  reduced : IsReduced word

@[ext]
theorem FreeInvolutions.ext {n : ℕ} {a b : FreeInvolutions n} (h : a.word = b.word) : a = b := by
  cases a; cases b; simp only [FreeInvolutions.mk.injEq]; exact h

/-- The free product `W = ⟨s₁⟩ * ⋯ * ⟨s₉⟩` of nine groups of order two. -/
abbrev W9 : Type := FreeInvolutions 9

/-- The free product `𝕋 = ℤ/2 * ℤ/2 * ℤ/2` used for the seed in Section 4.3. -/
abbrev T3 : Type := FreeInvolutions 3

/-- Word length `|γ|` of an element of `FreeInvolutions n`. -/
def FreeInvolutions.wordLength {n : ℕ} (γ : FreeInvolutions n) : ℕ :=
  γ.word.length

/-- The `i`-th involution generator `sᵢ` (0-indexed: `s 0 = s₁`, …, `s 8 = s₉`). -/
def FreeInvolutions.gen {n : ℕ} (i : Fin n) : FreeInvolutions n :=
  ⟨[i], trivial⟩

theorem isReduced_append_singleton {n : ℕ} {l : List (Fin n)} {a : Fin n}
    (hl : IsReduced l) (hlast : ∀ b, l.getLast? = some b → b ≠ a) :
    IsReduced (l ++ [a]) := by
  induction l with
  | nil => trivial
  | cons x t ih =>
    cases t with
    | nil =>
      refine ⟨hlast x rfl, trivial⟩
    | cons y r =>
      refine ⟨hl.1, ih hl.2 ?_⟩
      intro b hb
      exact hlast b (by simpa using hb)

theorem isReduced_reverse {n : ℕ} {l : List (Fin n)} (h : IsReduced l) :
    IsReduced l.reverse := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    simp only [List.reverse_cons]
    refine isReduced_append_singleton (ih (isReduced_tail h)) ?_
    intro b hb
    cases t with
    | nil => simp at hb
    | cons c r =>
      rw [List.getLast?_reverse] at hb
      simp at hb
      subst hb
      exact h.1.symm

theorem reduceAppend_reverse_self {n : ℕ} {u : List (Fin n)} (hu : IsReduced u) :
    reduceAppend u.reverse u = [] := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    have ht : IsReduced t := isReduced_tail hu
    simp only [List.reverse_cons]
    rw [reduceAppend_append]
    simp only [reduceAppend, reduceCons, ↓reduceIte]
    exact ih ht

instance {n : ℕ} : DecidableEq (FreeInvolutions n) := fun a b =>
  decidable_of_iff (a.word = b.word) FreeInvolutions.ext_iff.symm

instance {n : ℕ} : Countable (FreeInvolutions n) :=
  Function.Injective.countable (f := FreeInvolutions.word) (fun _ _ h => FreeInvolutions.ext h)

instance {n : ℕ} : MeasurableSpace (FreeInvolutions n) := ⊤

instance {n : ℕ} : DiscreteMeasurableSpace (FreeInvolutions n) := ⟨fun _ => trivial⟩

instance {n : ℕ} : Group (FreeInvolutions n) where
  mul u v := ⟨reduceAppend u.word v.word, isReduced_reduceAppend u.word v.reduced⟩
  one := ⟨[], trivial⟩
  inv u := ⟨u.word.reverse, isReduced_reverse u.reduced⟩
  mul_assoc u v w := FreeInvolutions.ext (reduceAppend_eq_reduceAppend_of_reduced u.word v.word w.reduced)
  one_mul u := FreeInvolutions.ext rfl
  mul_one u := FreeInvolutions.ext (reduceAppend_nil_right u.reduced)
  inv_mul_cancel u := FreeInvolutions.ext (reduceAppend_reverse_self u.reduced)

/-- Universal property of `FreeInvolutions n`: any `n` involutions in a group `G` induce a
homomorphism `FreeInvolutions n →* G`. -/
def FreeInvolutions.liftFun {n : ℕ} {G : Type*} [Group G] (f : Fin n → G) (γ : FreeInvolutions n) : G :=
  (γ.word.map f).prod

theorem list_prod_reduceCons {n : ℕ} {G : Type*} [Group G]
    (f : Fin n → G) (hf : ∀ i, f i * f i = 1) (a : Fin n) (l : List (Fin n)) :
    ((reduceCons a l).map f).prod = f a * (l.map f).prod := by
  cases l with
  | nil => simp only [reduceCons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  | cons b t =>
    dsimp only [reduceCons]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, List.map_cons, List.prod_cons, ← mul_assoc, hf a, one_mul]
    · rw [if_neg hab, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]

theorem list_prod_reduceAppend {n : ℕ} {G : Type*} [Group G]
    (f : Fin n → G) (hf : ∀ i, f i * f i = 1) (u v : List (Fin n)) :
    ((reduceAppend u v).map f).prod = (u.map f).prod * (v.map f).prod := by
  induction u with
  | nil => simp [reduceAppend]
  | cons a t ih =>
    simp only [reduceAppend, list_prod_reduceCons f hf, ih, List.map_cons, List.prod_cons, mul_assoc]

theorem FreeInvolutions.liftFun_mul {n : ℕ} {G : Type*} [Group G]
    (f : Fin n → G) (hf : ∀ i, f i * f i = 1) (u v : FreeInvolutions n) :
    liftFun f (u * v) = liftFun f u * liftFun f v :=
  list_prod_reduceAppend f hf u.word v.word

/-- Group homomorphism `FreeInvolutions n →* G` induced by `n` involutions `f : Fin n → G`. -/
def FreeInvolutions.lift {n : ℕ} {G : Type*} [Group G]
    (f : Fin n → G) (hf : ∀ i, f i * f i = 1) : FreeInvolutions n →* G where
  toFun := liftFun f
  map_one' := rfl
  map_mul' := liftFun_mul f hf

/-! ## Section 2: Elementary amenable, locally finite, and virtually abelian groups -/

/-- A group is locally finite if every finitely generated subgroup is finite. -/
def IsLocallyFinite (G : Type*) [Group G] : Prop :=
  ∀ S : Finset G, Finite (Subgroup.closure (S : Set G))

/-- A group is virtually abelian if it has a finite-index abelian subgroup. -/
def IsVirtuallyAbelian (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ x y : H, x * y = y * x

/-- A group has a locally finite normal subgroup with virtually abelian quotient
(the structural conclusion of Theorem 2.5). -/
def HasLocallyFiniteNormalVirtuallyAbelianQuotient (G : Type*) [Group G] : Prop :=
  ∃ (N : Subgroup G) (_ : N.Normal), IsLocallyFinite N ∧ IsVirtuallyAbelian (G ⧸ N)

/-- Elementary amenable groups (Day's class `EG`): built from finite and abelian groups
by subgroups, quotients, extensions, directed unions, and group isomorphisms (paper L70). -/
inductive IsElementaryAmenable : ∀ (G : Type u) [Group G], Prop
  | of_finite (G : Type u) [Group G] [Finite G] : IsElementaryAmenable G
  | of_commGroup (G : Type u) [CommGroup G] : IsElementaryAmenable G
  | of_mulEquiv {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
      IsElementaryAmenable G → IsElementaryAmenable H
  | of_subgroup {G : Type u} [Group G] (H : Subgroup G) :
      IsElementaryAmenable G → IsElementaryAmenable H
  | of_quotient {G : Type u} [Group G] (N : Subgroup G) [N.Normal] :
      IsElementaryAmenable G → IsElementaryAmenable (G ⧸ N)
  | of_extension {G : Type u} [Group G] (N : Subgroup G) [N.Normal] :
      IsElementaryAmenable N → IsElementaryAmenable (G ⧸ N) → IsElementaryAmenable G
  | of_directed_union {G : Type u} [Group G] {ι : Type u} [Nonempty ι]
      (H : ι → Subgroup G) (hdir : Directed (· ≤ ·) H) (hcov : ∀ g : G, ∃ i, g ∈ H i) :
      (∀ i, IsElementaryAmenable (H i)) → IsElementaryAmenable G

/-! ## Section 3: The class `ℳ` of symmetric exponential-tail laws on `W9`, Liouville property, and entropy -/

/-- The class `ℳ` of symmetric probability measures on `W9` with full support and
an exponential moment `∑ γ, exp(a |γ|) μ(γ) < ∞` for some `a > 0`. -/
structure ExpTailSymmetricLaw where
  prob : W9 → ℝ
  pos : ∀ γ, 0 < prob γ
  summable_prob : Summable prob
  tsum_prob : ∑' γ, prob γ = 1
  symm : ∀ γ, prob γ⁻¹ = prob γ
  exp_moment : ∃ a : ℝ, 0 < a ∧ Summable (fun γ : W9 => Real.exp (a * (γ.wordLength : ℝ)) * prob γ)

/-- Minimum probability `η(μ) = min(μ(1), μ(s₁), …, μ(s₉)) > 0`. -/
def ExpTailSymmetricLaw.eta (μ : ExpTailSymmetricLaw) : ℝ :=
  min (μ.prob 1) (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 9 => μ.prob (FreeInvolutions.gen i)))

/-- Second moment `M₂(μ) = ∑ γ, μ(γ) |γ|²`. -/
def ExpTailSymmetricLaw.secondMoment (μ : ExpTailSymmetricLaw) : ℝ :=
  ∑' γ : W9, μ.prob γ * (γ.wordLength : ℝ) ^ 2

/-- A function `F : Γ → ℝ` is `μ`-harmonic for the quotient walk `(Γ, π_* μ)` if
`F(x) = ∑' γ, μ(γ) F(x * π(γ))` for all `x : Γ`. -/
def IsWalkHarmonic {Γ : Type*} [Group Γ] (π : W9 →* Γ) (μ : ExpTailSymmetricLaw)
    (F : Γ → ℝ) : Prop :=
  ∀ x : Γ, F x = ∑' γ : W9, μ.prob γ * F (x * π γ)

/-- The random walk `(Γ, μ)` is Liouville if every bounded `μ`-harmonic function on `Γ` is constant. -/
def IsWalkLiouville {Γ : Type*} [Group Γ] (π : W9 →* Γ) (μ : ExpTailSymmetricLaw) : Prop :=
  ∀ F : Γ → ℝ, (∃ C : ℝ, ∀ x : Γ, |F x| ≤ C) → IsWalkHarmonic π μ F → ∀ x y : Γ, F x = F y

/-- `n`-step distribution `μ^{*n}` of the image random walk `X_n = π(g₁ ⋯ gₙ)` on `Γ`. -/
def convPow {Γ : Type*} [Group Γ] [DecidableEq Γ] (π : W9 →* Γ) (μ : ExpTailSymmetricLaw) :
    ℕ → Γ → ℝ
  | 0, x => if x = 1 then 1 else 0
  | n + 1, x => ∑' γ : W9, μ.prob γ * convPow π μ n (x * (π γ)⁻¹)

/-- Shannon entropy `H(p) = ∑' x, -p(x) log p(x)` of a discrete distribution `p : α → ℝ`. -/
def shannonEntropy {α : Type*} (p : α → ℝ) : ℝ :=
  ∑' x : α, Real.negMulLog (p x)

/-- Asymptotic entropy `h(μ) = lim_{n→∞} H(X_n) / n`. -/
def HasAsymptoticEntropy {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (π : W9 →* Γ) (μ : ExpTailSymmetricLaw) (h : ℝ) : Prop :=
  Tendsto (fun n : ℕ => shannonEntropy (convPow π μ n) / (n : ℝ)) atTop (𝓝 h)

/-- `n`-step distribution `ν^{*n}` of the random walk `X_n = g₁ ⋯ gₙ` on a group `Γ`
with discrete step law `ν : Γ → ℝ`. -/
def convPowLaw {Γ : Type*} [Group Γ] [DecidableEq Γ] (ν : Γ → ℝ) (n : ℕ) (x : Γ) : ℝ :=
  Nat.rec (motive := fun _ => Γ → ℝ)
    (fun z => if z = 1 then 1 else 0)
    (fun _ ih z => ∑' g : Γ, ν g * ih (z * g⁻¹))
    n x

/-- A function `F : Γ → ℝ` is `ν`-harmonic for a discrete step law `ν : Γ → ℝ`. -/
def IsLawHarmonic {Γ : Type*} [Group Γ] (ν : Γ → ℝ) (F : Γ → ℝ) : Prop :=
  ∀ x : Γ, F x = ∑' g : Γ, ν g * F (x * g)

/-- The random walk `(Γ, ν)` is Liouville if every bounded `ν`-harmonic function on `Γ` is constant. -/
def IsLawLiouville {Γ : Type*} [Group Γ] (ν : Γ → ℝ) : Prop :=
  ∀ F : Γ → ℝ, (∃ C : ℝ, ∀ x : Γ, |F x| ≤ C) → IsLawHarmonic ν F → ∀ x y : Γ, F x = F y

/-- External cited theorem (Kaimanovich–Vershik 1983 [KV]; Derriennic 1980 [De]):
for any probability measure `ν` of finite Shannon entropy on a countable group `Γ` whose support
generates `Γ` as a semigroup, `(Γ, ν)` is Liouville if and only if its asymptotic entropy
`lim_{n → ∞} H(ν^{*n}) / n` is zero. -/
def EntropyCriterion : Prop :=
  ∀ (Γ : Type) [Group Γ] [DecidableEq Γ] [Countable Γ]
    (ν : Γ → ℝ),
    (∀ g, 0 ≤ ν g) →
    Summable ν →
    (∑' g, ν g = 1) →
    Summable (fun g => Real.negMulLog (ν g)) →
    Submonoid.closure {g : Γ | 0 < ν g} = ⊤ →
    (IsLawLiouville ν ↔
      Tendsto (fun n : ℕ => shannonEntropy (convPowLaw ν n) / (n : ℝ)) atTop (𝓝 0))

/-! ## Section 4: Two lines `Λ_red`, `Λ_blue`, harmonic coordinate `h`, and conductance ratio `ψ(μ)` -/

/-- The two colours of teeth and lines. -/
inductive Colour : Type
  | red
  | blue
  deriving DecidableEq, Fintype

/-- Action of `s_a` (`2i-1 ↔ 2i`) on `ℤ`. -/
def swapOddEven (y : ℤ) : ℤ :=
  if Even y then y - 1 else y + 1

/-- Action of `s_b` (`2i ↔ 2i+1`) on `ℤ`. -/
def swapEvenOdd (y : ℤ) : ℤ :=
  if Even y then y + 1 else y - 1

/-- Generator permutations on the line `Λ_c` (`s₁, s₂` for red; `s₃, s₄` for blue; others trivial). -/
def lineGenFun (c : Colour) (i : Fin 9) (y : ℤ) : ℤ :=
  Colour.rec
    (if i.val = 0 then swapOddEven y else if i.val = 1 then swapEvenOdd y else y)
    (if i.val = 2 then swapOddEven y else if i.val = 3 then swapEvenOdd y else y)
    c

theorem swapOddEven_invol (y : ℤ) : swapOddEven (swapOddEven y) = y := by
  unfold swapOddEven
  by_cases hy : Even y
  · have hnot : ¬ Even (y - 1) := by rw [Int.even_sub]; simp [hy]
    simp [hy, hnot]
  · have hev : Even (y + 1) := by rw [Int.even_add_one]; exact hy
    simp [hy, hev]

theorem swapEvenOdd_invol (y : ℤ) : swapEvenOdd (swapEvenOdd y) = y := by
  unfold swapEvenOdd
  by_cases hy : Even y
  · have hnot : ¬ Even (y + 1) := by rw [Int.even_add_one]; exact not_not.mpr hy
    simp [hy, hnot]
  · have hev : Even (y - 1) := by rw [Int.even_sub]; simp [hy]
    simp [hy, hev]

theorem lineGenFun_invol (c : Colour) (i : Fin 9) (y : ℤ) :
    lineGenFun c i (lineGenFun c i y) = y := by
  cases c <;> dsimp only [lineGenFun]
  · by_cases h0 : i.val = 0
    · rw [if_pos h0, if_pos h0, swapOddEven_invol]
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : i.val = 1
      · rw [if_pos h1, if_pos h1, swapEvenOdd_invol]
      · rw [if_neg h1, if_neg h1]
  · by_cases h2 : i.val = 2
    · rw [if_pos h2, if_pos h2, swapOddEven_invol]
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : i.val = 3
      · rw [if_pos h3, if_pos h3, swapEvenOdd_invol]
      · rw [if_neg h3, if_neg h3]

/-- Generator involution `lineGenPerm c i : Equiv.Perm ℤ`. -/
def lineGenPerm (c : Colour) (i : Fin 9) : Equiv.Perm ℤ where
  toFun := lineGenFun c i
  invFun := lineGenFun c i
  left_inv := lineGenFun_invol c i
  right_inv := lineGenFun_invol c i

theorem lineGenPerm_sq (c : Colour) (i : Fin 9) :
    lineGenPerm c i * lineGenPerm c i = 1 := by
  ext y; exact lineGenFun_invol c i y

/-- Group homomorphism `W9 →* Equiv.Perm ℤ` defining the action of `W9` on `Λ_c`. -/
def linePerm (c : Colour) : W9 →* Equiv.Perm ℤ :=
  FreeInvolutions.lift (lineGenPerm c) (lineGenPerm_sq c)

/-- Action of `γ ∈ W9` on `y ∈ ℤ` in `Λ_c`. -/
def lineAction (c : Colour) (γ : W9) (y : ℤ) : ℤ :=
  linePerm c γ y

/-- Transition matrix `P(y, y') = μ{γ : γ y = y'}` of the site chain on `Λ_c`. -/
def lineP (c : Colour) (μ : ExpTailSymmetricLaw) (y y' : ℤ) : ℝ :=
  ∑' γ : W9, if lineAction c γ y = y' then μ.prob γ else 0

/-- Drift at `0` for the site chain on `Λ_c`: `β = E_0[S_1 - 0]`. -/
def lineDrift (c : Colour) (μ : ExpTailSymmetricLaw) : ℝ :=
  ∑' γ : W9, μ.prob γ * (lineAction c γ 0 : ℝ)

/-- One-step parity-flip probability `ϖ = P_0(S_1 is odd)` on `Λ_c`. -/
def lineParityFlip (c : Colour) (μ : ExpTailSymmetricLaw) : ℝ :=
  ∑' γ : W9, if Odd (lineAction c γ 0) then μ.prob γ else 0

/-- The harmonic correction constant `b_c = β / (2 ϖ)` of Lemma 2.2. -/
def lineB (c : Colour) (μ : ExpTailSymmetricLaw) : ℝ :=
  lineDrift c μ / (2 * lineParityFlip c μ)

/-- The harmonic function `h(y) = y + b_c (-1)^y` on `Λ_c` of Lemma 2.2. -/
def lineH (c : Colour) (μ : ExpTailSymmetricLaw) (y : ℤ) : ℝ :=
  (y : ℝ) + lineB c μ * (-1 : ℝ) ^ y

/-- One-step variance `σ_c² = E_0[(h(S_1) - h(0))²]` on `Λ_c`. -/
def lineSigmaSq (c : Colour) (μ : ExpTailSymmetricLaw) : ℝ :=
  ∑' γ : W9, μ.prob γ * (lineH c μ (lineAction c γ 0) - lineH c μ 0) ^ 2

/-- Effective conductance `D_c(μ) = (1/2) σ_c²` (Lemma 2.2). -/
def conductanceD (c : Colour) (μ : ExpTailSymmetricLaw) : ℝ :=
  (1 / 2 : ℝ) * lineSigmaSq c μ

/-- Conductance ratio `ψ(μ) = D_red(μ) / (D_red(μ) + D_blue(μ))` (Proposition 2.3). -/
def conductanceRatio (μ : ExpTailSymmetricLaw) : ℝ :=
  conductanceD .red μ / (conductanceD .red μ + conductanceD .blue μ)

/-- Mean conductance `ω(μ) = (1/2)(D_red(μ) + D_blue(μ))` (Lemma 3.3). -/
def omegaLaw (μ : ExpTailSymmetricLaw) : ℝ :=
  (1 / 2 : ℝ) * (conductanceD .red μ + conductanceD .blue μ)

/-- The affine isometry action `A^c_γ : ℝ → ℝ` of `W9` on `ℝ` (Section 1, L80):
in `A^red`, `s₁` acts by `x ↦ 3 - x`, `s₂` by `x ↦ 1 - x`; in `A^blue`, `s₃, s₄` do. -/
def affineGenFun (c : Colour) (i : Fin 9) (x : ℝ) : ℝ :=
  Colour.rec
    (if i.val = 0 then 3 - x else if i.val = 1 then 1 - x else x)
    (if i.val = 2 then 3 - x else if i.val = 3 then 1 - x else x)
    c

theorem affineGenFun_invol (c : Colour) (i : Fin 9) (x : ℝ) :
    affineGenFun c i (affineGenFun c i x) = x := by
  cases c <;> dsimp only [affineGenFun]
  · by_cases h0 : i.val = 0
    · rw [if_pos h0, if_pos h0, sub_sub_cancel]
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : i.val = 1
      · rw [if_pos h1, if_pos h1, sub_sub_cancel]
      · rw [if_neg h1, if_neg h1]
  · by_cases h2 : i.val = 2
    · rw [if_pos h2, if_pos h2, sub_sub_cancel]
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : i.val = 3
      · rw [if_pos h3, if_pos h3, sub_sub_cancel]
      · rw [if_neg h3, if_neg h3]

def affineGenPerm (c : Colour) (i : Fin 9) : Equiv.Perm ℝ where
  toFun := affineGenFun c i
  invFun := affineGenFun c i
  left_inv := affineGenFun_invol c i
  right_inv := affineGenFun_invol c i

theorem affineGenPerm_sq (c : Colour) (i : Fin 9) :
    affineGenPerm c i * affineGenPerm c i = 1 := by
  ext x; exact affineGenFun_invol c i x

/-- The affine isometry action `A^c : W9 →* Equiv.Perm ℝ`. -/
def affineAction (c : Colour) : W9 →* Equiv.Perm ℝ :=
  FreeInvolutions.lift (affineGenPerm c) (affineGenPerm_sq c)

/-! ## Section 5: Combs, sites, labels over `𝔽₂`, site chain, and excursions -/

/-- A comb: spine `ℤ` with teeth indexed by `ι` of length `l_j ≥ 3`, distinct attachment
points `a_j ≥ 1`, and colours `red` or `blue` (Section 3.1). -/
structure Comb (ι : Type) where
  len : ι → ℕ
  len_ge_three : ∀ j, 3 ≤ len j
  attach : ι → ℤ
  attach_pos : ∀ j, 1 ≤ attach j
  attach_inj : Function.Injective attach
  colour : ι → Colour

/-- A comb is `m`-separated if all lengths, attachment points, and pairwise distances
between attachment points are strictly greater than `m` (Section 4). -/
def Comb.IsMSeparated {ι : Type} (C : Comb ι) (m : ℕ) : Prop :=
  (∀ j, m < C.len j) ∧
  (∀ j, (m : ℤ) < C.attach j) ∧
  (∀ j₁ j₂, j₁ ≠ j₂ → (m : ℤ) < |C.attach j₁ - C.attach j₂|)

/-- A comb is sparse if for every `m` it becomes `m`-separated after removing finitely many teeth. -/
def Comb.IsSparse {ι : Type} (C : Comb ι) : Prop :=
  ∀ m : ℕ, ∃ F : Set ι, F.Finite ∧
    (∀ j, j ∉ F → m < C.len j) ∧
    (∀ j, j ∉ F → (m : ℤ) < C.attach j) ∧
    (∀ j₁ j₂, j₁ ∉ F → j₂ ∉ F → j₁ ≠ j₂ → (m : ℤ) < |C.attach j₁ - C.attach j₂|)

/-- Sites of a comb: spine vertices `spine z` (`z ∈ ℤ`) and tooth vertices `(j, k)` with `1 ≤ k ≤ l_j`
(identifying `(j, 0)` with `spine (a_j)`). -/
inductive CombSite {ι : Type} (C : Comb ι) : Type
  | spine (z : ℤ)
  | tooth (j : ι) (k : ℕ) (hk1 : 1 ≤ k) (hkl : k ≤ C.len j)

/-- The root `0 ∈ ℤ` of a comb. -/
def CombSite.root {ι : Type} {C : Comb ι} : CombSite C := .spine 0

/-- The tip `z_j = (j, l_j)` of tooth `j`. -/
def CombSite.tip {ι : Type} {C : Comb ι} (j : ι) : CombSite C :=
  .tooth j (C.len j) (Nat.le_trans (by decide : 1 ≤ 3) (C.len_ge_three j)) le_rfl

/-- Exact tree graph distance `dist(y, y')` on a comb. -/
def combDist {ι : Type} [DecidableEq ι] {C : Comb ι} : CombSite C → CombSite C → ℕ
  | .spine z₁, .spine z₂ => (z₁ - z₂).natAbs
  | .spine z, .tooth j k _ _ => (z - C.attach j).natAbs + k
  | .tooth j k _ _, .spine z => k + (C.attach j - z).natAbs
  | .tooth j₁ k₁ _ _, .tooth j₂ k₂ _ _ =>
      if j₁ = j₂ then (k₁ : ℤ) - (k₂ : ℤ) |>.natAbs
      else k₁ + (C.attach j₁ - C.attach j₂).natAbs + k₂

/-- Swap `1↔2, 3↔4, …` on `{1, …, l}`, fixing `l` if `l` is odd. -/
def toothSwapOdd (l k : ℕ) : ℕ :=
  if k % 2 = 1 then (if k + 1 ≤ l then k + 1 else k) else k - 1

/-- Swap `2↔3, 4↔5, …` on `{1, …, l}`, fixing `1` and fixing `l` if `l` is even. -/
def toothSwapEven (l k : ℕ) : ℕ :=
  if k = 1 then 1
  else if k % 2 = 0 then (if k + 1 ≤ l then k + 1 else k) else k - 1

theorem toothSwapOdd_ge_one {l k : ℕ} (hk1 : 1 ≤ k) : 1 ≤ toothSwapOdd l k := by
  unfold toothSwapOdd
  by_cases h1 : k % 2 = 1
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact Nat.le_trans hk1 (Nat.le_succ k)
    · exact hk1
  · simp only [h1, ↓reduceIte]
    have hne1 : k ≠ 1 := fun heq => h1 (by rw [heq])
    have h2 : 2 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk1 hne1.symm)
    exact Nat.le_sub_of_add_le h2

theorem toothSwapOdd_le {l k : ℕ} (hkl : k ≤ l) : toothSwapOdd l k ≤ l := by
  unfold toothSwapOdd
  split_ifs with h1 h2
  · exact h2
  · exact hkl
  · exact Nat.le_trans (Nat.sub_le k 1) hkl

theorem toothSwapEven_ge_one {l k : ℕ} (hk1 : 1 ≤ k) : 1 ≤ toothSwapEven l k := by
  unfold toothSwapEven
  by_cases hk : k = 1
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    split_ifs
    · exact Nat.le_trans hk1 (Nat.le_succ k)
    · exact hk1
    · have h2 : 2 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk1 (Ne.symm hk))
      exact Nat.le_sub_of_add_le h2

theorem toothSwapEven_le {l k : ℕ} (_hk1 : 1 ≤ k) (hkl : k ≤ l) : toothSwapEven l k ≤ l := by
  unfold toothSwapEven
  split_ifs with h1 h2 h3
  · exact Nat.le_trans _hk1 hkl
  · exact h3
  · exact hkl
  · exact Nat.le_trans (Nat.sub_le k 1) hkl

open Classical in
/-- Action of generator `i : Fin 9` on sites of a comb `C`. -/
def combGenSiteFun {ι : Type} (C : Comb ι) (i : Fin 9) (y : CombSite C) : CombSite C :=
  CombSite.rec
    (fun z =>
      if i.val = 4 then
        if h : ∃ j, C.attach j = z then
          .tooth h.choose 1 le_rfl (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) (C.len_ge_three h.choose))
        else .spine z
      else if i.val = 5 then .spine (swapEvenOdd z)
      else if i.val = 6 then .spine (swapOddEven z)
      else .spine z)
    (fun j k hk1 hkl =>
      if i.val = 0 then
        if C.colour j = .red then
          .tooth j (toothSwapOdd (C.len j) k) (toothSwapOdd_ge_one hk1) (toothSwapOdd_le hkl)
        else .tooth j k hk1 hkl
      else if i.val = 1 then
        if C.colour j = .red then
          .tooth j (toothSwapEven (C.len j) k) (toothSwapEven_ge_one hk1) (toothSwapEven_le hk1 hkl)
        else .tooth j k hk1 hkl
      else if i.val = 2 then
        if C.colour j = .blue then
          .tooth j (toothSwapOdd (C.len j) k) (toothSwapOdd_ge_one hk1) (toothSwapOdd_le hkl)
        else .tooth j k hk1 hkl
      else if i.val = 3 then
        if C.colour j = .blue then
          .tooth j (toothSwapEven (C.len j) k) (toothSwapEven_ge_one hk1) (toothSwapEven_le hk1 hkl)
        else .tooth j k hk1 hkl
      else if i.val = 4 then
        if k = 1 then .spine (C.attach j) else .tooth j k hk1 hkl
      else .tooth j k hk1 hkl)
    y

theorem toothSwapOdd_invol {l k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ l) :
    toothSwapOdd l (toothSwapOdd l k) = k := by
  unfold toothSwapOdd
  by_cases h1 : k % 2 = 1
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k + 1 ≤ l
    · simp only [h2, ↓reduceIte]
      have hmod : (k + 1) % 2 ≠ 1 := by
        rw [Nat.add_mod, h1]; exact Nat.zero_ne_one
      simp [hmod]
    · simp [h1, h2]
  · simp only [h1, ↓reduceIte]
    have h0 : k % 2 = 0 := Nat.mod_two_eq_zero_or_one k |>.resolve_right h1
    have hne1 : k ≠ 1 := fun heq => h1 (by rw [heq])
    have h2 : 2 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk1 hne1.symm)
    have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    have hmod : (k - 1) % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (k - 1) with hm | hm
      · exfalso
        have : k % 2 = 1 := by rw [← hsub, Nat.add_mod, hm]
        exact h1 this
      · exact hm
    simp [hmod, hsub, hkl]

theorem toothSwapEven_invol {l k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ l) :
    toothSwapEven l (toothSwapEven l k) = k := by
  unfold toothSwapEven
  by_cases hk : k = 1
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    by_cases h0 : k % 2 = 0
    · simp only [h0, ↓reduceIte]
      by_cases h2 : k + 1 ≤ l
      · simp only [h2, ↓reduceIte]
        have hne0 : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1)
        have hmod : (k + 1) % 2 ≠ 0 := by
          rw [Nat.add_mod, h0]; exact Nat.one_ne_zero
        simp [hne0, hmod]
      · simp [hk, h0, h2]
    · simp only [h0, ↓reduceIte]
      have h1 : k % 2 = 1 := Nat.mod_two_eq_zero_or_one k |>.resolve_left h0
      have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
      have hmod : (k - 1) % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one (k - 1) with hm | hm
        · exact hm
        · exfalso
          have : k % 2 = 0 := by rw [← hsub, Nat.add_mod, hm]
          exact h0 this
      have hsub_ne1 : k - 1 ≠ 1 := fun heq => by
        rw [heq] at hmod
        exact Nat.one_ne_zero hmod
      simp [hsub_ne1, hmod, hsub, hkl]

theorem combGenSiteFun_invol {ι : Type} (C : Comb ι) (i : Fin 9) (y : CombSite C) :
    combGenSiteFun C i (combGenSiteFun C i y) = y := by
  fin_cases i
  · cases y with
    | spine z => rfl
    | tooth j k hk1 hkl =>
      dsimp only [combGenSiteFun]
      by_cases h1 : C.colour j = .red
      · simp [h1, toothSwapOdd_invol hk1 hkl]
      · simp [h1]
  · cases y with
    | spine z => rfl
    | tooth j k hk1 hkl =>
      dsimp only [combGenSiteFun]
      by_cases h1 : C.colour j = .red
      · simp [h1, toothSwapEven_invol hk1 hkl]
      · simp [h1]
  · cases y with
    | spine z => rfl
    | tooth j k hk1 hkl =>
      dsimp only [combGenSiteFun]
      by_cases h1 : C.colour j = .blue
      · simp [h1, toothSwapOdd_invol hk1 hkl]
      · simp [h1]
  · cases y with
    | spine z => rfl
    | tooth j k hk1 hkl =>
      dsimp only [combGenSiteFun]
      by_cases h1 : C.colour j = .blue
      · simp [h1, toothSwapEven_invol hk1 hkl]
      · simp [h1]
  · cases y with
    | spine z =>
      dsimp only [combGenSiteFun]
      by_cases h1 : ∃ j, C.attach j = z
      · simp [h1, h1.choose_spec]
      · simp [h1]
    | tooth j k hk1 hkl =>
      dsimp only [combGenSiteFun]
      by_cases h1 : k = 1
      · subst h1
        have hex : ∃ j', C.attach j' = C.attach j := ⟨j, rfl⟩
        have huniq : hex.choose = j := C.attach_inj hex.choose_spec
        simp [hex, huniq]
      · simp [h1]
  · cases y with
    | spine z => dsimp only [combGenSiteFun]; simp [swapEvenOdd_invol]
    | tooth j k hk1 hkl => rfl
  · cases y with
    | spine z => dsimp only [combGenSiteFun]; simp [swapOddEven_invol]
    | tooth j k hk1 hkl => rfl
  · cases y <;> rfl
  · cases y <;> rfl

/-- Generator permutation of comb sites. -/
def combGenPerm {ι : Type} (C : Comb ι) (i : Fin 9) : Equiv.Perm (CombSite C) where
  toFun := combGenSiteFun C i
  invFun := combGenSiteFun C i
  left_inv := combGenSiteFun_invol C i
  right_inv := combGenSiteFun_invol C i

theorem combGenPerm_sq {ι : Type} (C : Comb ι) (i : Fin 9) :
    combGenPerm C i * combGenPerm C i = 1 := by
  ext y; exact combGenSiteFun_invol C i y

/-- Group homomorphism `W9 →* Equiv.Perm (CombSite C)` for the site action on a comb. -/
def combSitePerm {ι : Type} (C : Comb ι) : W9 →* Equiv.Perm (CombSite C) :=
  FreeInvolutions.lift (combGenPerm C) (combGenPerm_sq C)

/-- Action of `γ ∈ W9` on `y : CombSite C`. -/
def combSiteAction {ι : Type} (C : Comb ι) (γ : W9) (y : CombSite C) : CombSite C :=
  combSitePerm C γ y

/-! ### Graded `𝔽₂`-vector space `D = ⨁_{i ≥ 0} D_i` and labelled combs -/

/-- A graded vector space `D = ⨁_{i : ℕ} D_i` over `𝔽₂ = ZMod 2` with `dim D_i = dim i < ∞`. -/
abbrev GradedF2 (dim : ℕ → ℕ) : Type :=
  ⨁ i : ℕ, (Fin (dim i) → ZMod 2)

/-- The finite-dimensional subspace `W_i = D_0 ⊕ ⋯ ⊕ D_i ⊆ D`. -/
def subspaceW (dim : ℕ → ℕ) (i : ℕ) : Submodule (ZMod 2) (GradedF2 dim) where
  carrier := {x | ∀ h, i < h → x h = 0}
  add_mem' hx hy h hi := by simp [hx h hi, hy h hi]
  zero_mem' h _ := by simp
  smul_mem' c x hx h hi := by
    show c • x h = 0
    rw [hx h hi, smul_zero]

/-- The tail subspace `D_{>i} = ⨁_{h > i} D_h ⊆ D`. -/
def subspaceDgt (dim : ℕ → ℕ) (i : ℕ) : Submodule (ZMod 2) (GradedF2 dim) where
  carrier := {x | ∀ h, h ≤ i → x h = 0}
  add_mem' hx hy h hi := by simp [hx h hi, hy h hi]
  zero_mem' h _ := by simp
  smul_mem' c x hx h hi := by
    show c • x h = 0
    rw [hx h hi, smul_zero]

/-- A labelled comb over `𝔽₂` (Section 3.1): a comb `C`, graded fibre `D = ⨁_i D_i`,
a nonzero root vector `v ∈ D_0`, and linear involution labels `L_j ∈ GL(D)` preserving every
`D_{>i}` such that each `L_j` preserves some `W_{stage j}` and acts as identity on `D_{>stage j}`. -/
structure LabelledComb (ι : Type) where
  comb : Comb ι
  dim : ℕ → ℕ
  rootVec : GradedF2 dim
  rootVec_ne_zero : rootVec ≠ 0
  rootVec_mem_D0 : rootVec ∈ subspaceW dim 0
  label : ι → (GradedF2 dim ≃ₗ[ZMod 2] GradedF2 dim)
  label_invol : ∀ j x, label j (label j x) = x
  label_preserves_Dgt : ∀ j i x, x ∈ subspaceDgt dim i → label j x ∈ subspaceDgt dim i
  labelStage : ι → ℕ
  label_preserves_W : ∀ j x, x ∈ subspaceW dim (labelStage j) → label j x ∈ subspaceW dim (labelStage j)
  label_id_Dgt : ∀ j x, x ∈ subspaceDgt dim (labelStage j) → label j x = x

/-! ## Section 6: Finite linear-involution systems and the four D'Ambrosio `[DA]` inputs -/

/-- The entropy-like function `φ_λ(x) = x^λ (1 - x)^(1 - λ)` for `0 < λ, x < 1` (Section 4.1). -/
def phiLambda (lam x : ℝ) : ℝ :=
  x ^ lam * (1 - x) ^ (1 - lam)

/-- A finite linear-involution system `(V, S, ρ_red, ρ_blue)` over `𝔽_2` (coming from `𝔽_q`
with `q = 2^k` by restriction of scalars, Section 4.1). We model `V = Fin dimV → ZMod 2`
and `ρ_red, ρ_blue` as finite probability measures on involutions in `V ≃ₗ[ZMod 2] V`. -/
structure FiniteSystem where
  qExp : ℕ
  qExp_pos : 1 ≤ qExp
  dimS_Fq : ℕ
  dimS_pos : 1 ≤ dimS_Fq
  dimV_Fq : ℕ
  subspaceS : Submodule (ZMod 2) (Fin (qExp * dimV_Fq) → ZMod 2)
  finrank_S : Module.finrank (ZMod 2) subspaceS = qExp * dimS_Fq
  -- Finite-support probability distributions on involutions of `V`
  invList : List ((Fin (qExp * dimV_Fq) → ZMod 2) ≃ₗ[ZMod 2] (Fin (qExp * dimV_Fq) → ZMod 2))
  invList_invol : ∀ g ∈ invList, ∀ v, g (g v) = v
  rhoRed : Fin invList.length → ℝ
  rhoBlue : Fin invList.length → ℝ
  rhoRed_nonneg : ∀ i, 0 ≤ rhoRed i
  rhoBlue_nonneg : ∀ i, 0 ≤ rhoBlue i
  rhoRed_sum : ∑ i, rhoRed i = 1
  rhoBlue_sum : ∑ i, rhoBlue i = 1

/-- Normalized expected span rank `r_x(n) = (1 / (n · dim S)) E[dim ∑_{t < n} X_t S]`
for the finite-support i.i.d. walk `X_t = g₁ ⋯ gₜ` (chronological left-to-right product,
matching D'Ambrosio [DA] and Section 4.1–4.2) with step law `x ρ_red + (1 - x) ρ_blue`. -/
def FiniteSystem.normalizedRank (sys : FiniteSystem) (x : ℝ) (n : ℕ) : ℝ :=
  let stepProb : Fin sys.invList.length → ℝ :=
    fun i => x * sys.rhoRed i + (1 - x) * sys.rhoBlue i
  let walkProd : (Fin n → Fin sys.invList.length) → Fin n →
      ((Fin (sys.qExp * sys.dimV_Fq) → ZMod 2) ≃ₗ[ZMod 2] (Fin (sys.qExp * sys.dimV_Fq) → ZMod 2)) :=
    fun seq t => (List.ofFn (fun k : Fin t.val => sys.invList.get (seq ⟨k.val, Nat.lt_trans k.isLt t.isLt⟩))).foldl
      (fun acc g => g.trans acc) (LinearEquiv.refl (ZMod 2) _)
  (∑ seq : Fin n → Fin sys.invList.length,
    (∏ k : Fin n, stepProb (seq k)) *
      (Module.finrank (ZMod 2) ↥(⨆ t : Fin n, sys.subspaceS.map (walkProd seq t).toLinearMap) : ℝ)) /
    ((n : ℝ) * (sys.qExp * sys.dimS_Fq : ℝ))

/-- External cited input `[DA]` Proposition 4.1 (D'Ambrosio, `2612.08566v1`). -/
def DA41Hypothesis : Prop :=
  ∀ (lam : ℚ), (0 : ℝ) < lam → (lam : ℝ) < 1 →
  ∀ (θ α δ : ℝ), 0 < θ → θ < α → α ≤ 1 → 0 < δ →
  ∃ m0 n0 N0 : ℕ, 1 ≤ m0 ∧ 1 ≤ n0 ∧ 1 ≤ N0 ∧
    ∀ (N : ℕ), N0 ≤ N →
    ∀ (k : ℕ), 1 ≤ k → N ^ 2 ≤ 2 ^ k →
      ∃ sys : FiniteSystem,
        sys.qExp = k ∧
        sys.dimS_Fq = m0 ∧
        sys.dimV_Fq = 8 * N * m0 ∧
        (∀ x : ℝ, 0 < x → x < 1 → phiLambda lam x ≤ θ → 1 - δ ≤ sys.normalizedRank x N) ∧
        (∀ x : ℝ, 0 < x → x < 1 → α ≤ phiLambda lam x →
          ∀ n : ℕ, n0 ≤ n → n ≤ N → sys.normalizedRank x n ≤ δ)

/-- External cited input `[DA]` Lemma 4.2 (D'Ambrosio, `2612.08566v1`). -/
def DA42Hypothesis : Prop :=
  ∀ (N : ℕ), 1 ≤ N →
  ∀ (k : ℕ), 1 ≤ k →
    ∃ sys : FiniteSystem,
      sys.qExp = k ∧
      sys.dimS_Fq = 1 ∧
      sys.dimV_Fq = 8 * N ∧
      ∀ x : ℝ, 0 < x → x < 1 → 1 - ((2 : ℝ) ^ k) ^ (-(3 * (N : ℤ))) ≤ sys.normalizedRank x N

/-- Bundle of the D'Ambrosio `[DA]` (`2612.08566v1`) finite-system inputs.
(Note: `[DA]` Lemma 5.3 is proved directly in Lean, and `[DA]` Lemma 2.2 is stated/proved on
linear walks below.) -/
structure DAmbrosioInputs : Prop where
  da41 : DA41Hypothesis
  da42 : DA42Hypothesis

/-! ## Section 7: Probability space of i.i.d. `W9`-steps and return matrices `Z_s` -/

/-- Discrete probability measure on `W9` corresponding to `μ ∈ ℳ`. -/
def ExpTailSymmetricLaw.toMeasure (μ : ExpTailSymmetricLaw) : Measure W9 :=
  Measure.sum (fun γ : W9 => ENNReal.ofReal (μ.prob γ) • Measure.dirac γ)

/-- Product probability space `(ℕ → W9, pathMeasure μ)` of i.i.d. steps `g₁, g₂, …` with law `μ`. -/
def pathMeasure (μ : ExpTailSymmetricLaw) : Measure (ℕ → W9) :=
  Measure.infinitePi (fun _ : ℕ => μ.toMeasure)

/-- Walk position `X_t(ω) = g₁ ⋯ gₜ` at time `t : ℕ`. -/
def walkPos (ω : ℕ → W9) : ℕ → W9
  | 0 => 1
  | t + 1 => walkPos ω t * ω t

/-- The site chain `S_t = X_t⁻¹ y` on a comb `C` starting at site `y` (Section 2.1, eq. (2.2)). -/
def siteChainFrom {ι : Type} (C : Comb ι) (y : CombSite C) (ω : ℕ → W9) (t : ℕ) : CombSite C :=
  combSiteAction C (walkPos ω t)⁻¹ y

/-- The site chain `S_t = X_t⁻¹ 0` starting at the root `0 ∈ ℤ`. -/
def siteChain {ι : Type} (C : Comb ι) (ω : ℕ → W9) (t : ℕ) : CombSite C :=
  siteChainFrom C CombSite.root ω t

open Classical in
/-- `s`-th return time `τ_s` of the site chain to the root (`τ_0 = 0`, `τ_{s+1} = min {t > τ_s | S_t = 0}`,
with fallback `τ_s` on the null event of non-return). -/
def returnTime {ι : Type} (C : Comb ι) (ω : ℕ → W9) : ℕ → ℕ
  | 0 => 0
  | s + 1 =>
      let prev := returnTime C ω s
      if h : ∃ t, prev < t ∧ siteChain C ω t = CombSite.root then Nat.find h else prev

/-- Trace a single reduced generator list `α₁ ⋯ αₖ` starting from site `y`, returning the
chronological left-to-right product of tip labels applied when `αᵢ = s₈` at tip `z_j`. -/
def traceWordLabels {ι : Type} (L : LabelledComb ι) :
    List (Fin 9) → CombSite L.comb → (GradedF2 L.dim ≃ₗ[ZMod 2] GradedF2 L.dim)
  | [], _ => LinearEquiv.refl (ZMod 2) _
  | a :: rest, y =>
      let stepMap : GradedF2 L.dim ≃ₗ[ZMod 2] GradedF2 L.dim :=
        if a.val = 7 then
          match y with
          | .tooth j k _ _ =>
              if k = L.comb.len j then L.label j else LinearEquiv.refl (ZMod 2) _
          | .spine _ => LinearEquiv.refl (ZMod 2) _
        else LinearEquiv.refl (ZMod 2) _
      (traceWordLabels L rest (combGenSiteFun L.comb a y)).trans stepMap

/-- Product `Z_s ∈ GL(D)` of all labels applied in chronological left-to-right order along
the first `s` excursions (equivalently, the fibre restriction of `X̄_{τ_s}` over the root,
Section 3.3 L262). -/
def rootReturnMatrix {ι : Type} (L : LabelledComb ι) (ω : ℕ → W9) (s : ℕ) :
    GradedF2 L.dim ≃ₗ[ZMod 2] GradedF2 L.dim :=
  let n := returnTime L.comb ω s
  (List.range n).foldr
    (fun t acc => acc.trans (traceWordLabels L (ω t).word (siteChain L.comb ω t)))
    (LinearEquiv.refl (ZMod 2) _)

/-- Expected dimension of `span {Z_s v : 0 ≤ s < n}` on a labelled comb `L` under law `μ`. -/
def expectedVectorSpan {ι : Type} (L : LabelledComb ι) (μ : ExpTailSymmetricLaw) (n : ℕ) : ℝ :=
  ∫ ω, (Module.finrank (ZMod 2)
    ↥(Submodule.span (ZMod 2) (Set.image (fun s : Fin n => rootReturnMatrix L ω s.val L.rootVec) Set.univ)) : ℝ)
    ∂(pathMeasure μ)

/-- Expected dimension of `∑_{0 ≤ s < n} Z_s W_i` on a labelled comb `L` under law `μ`. -/
def expectedSubspaceSpan {ι : Type} (L : LabelledComb ι) (μ : ExpTailSymmetricLaw) (i n : ℕ) : ℝ :=
  ∫ ω, (Module.finrank (ZMod 2)
    ↥(⨆ s : Fin n, (subspaceW L.dim i).map (rootReturnMatrix L ω s.val).toLinearMap) : ℝ)
    ∂(pathMeasure μ)

/-- General walk position `X_t(ω) = g_1 ⋯ g_t` for an i.i.d. walk on an arbitrary group `G`. -/
def groupWalkPos {G : Type*} [Group G] (ω : ℕ → G) : ℕ → G
  | 0 => 1
  | t + 1 => groupWalkPos ω t * ω t

/-- External cited input `[DA]` Lemma 2.2 (D'Ambrosio, `2612.08566v1`, exact printed form L286):
for any random walk `(X_t)` on a countable group `G` acting linearly on a vector space `V` over
`𝔽₂` with `X_0 = 1` and any discrete step law `ν`, and any finite-dimensional subspace `S ≤ V`:
1. `n ↦ (1/n) E[dim ∑_{0 ≤ t < n} X_t S]` is nonincreasing on `n ≥ 1`;
2. It tends as `n → ∞` to `E[dim S - dim(S ∩ ∑_{t ≥ 1} X_t S)]`;
3. If the limit is `0` and the support `{g | ν g > 0}` generates `G` as a submonoid, then the limit
   is `0` for `g S` for every `g ∈ G`. -/
def DA22Hypothesis : Prop :=
  ∀ (G : Type) [Group G] [Countable G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (ν : G → ℝ), (∀ g, 0 ≤ ν g) → Summable ν → (∑' g, ν g = 1) →
    ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
      (act : G →* (V ≃ₗ[ZMod 2] V)) (S : Submodule (ZMod 2) V),
      FiniteDimensional (ZMod 2) ↥S →
      let P : Measure (ℕ → G) :=
        Measure.infinitePi (fun _ : ℕ => Measure.sum (fun g : G => ENNReal.ofReal (ν g) • Measure.dirac g))
      let rate : ℕ → ℝ := fun n =>
        (∫ ω, (Module.finrank (ZMod 2)
          ↥(⨆ t : Fin n, S.map (act (groupWalkPos ω t.val)).toLinearMap) : ℝ) ∂P) / (n : ℝ)
      let limVal : ℝ :=
        ∫ ω, ((Module.finrank (ZMod 2) ↥S : ℝ) -
          (Module.finrank (ZMod 2)
            ↥(S ⊓ ⨆ t : ℕ, S.map (act (groupWalkPos ω (t + 1))).toLinearMap) : ℝ)) ∂P
      (∀ m n : ℕ, 1 ≤ m → m ≤ n → rate n ≤ rate m) ∧
      Tendsto rate atTop (𝓝 limVal) ∧
      (limVal = 0 → Submonoid.closure {g : G | 0 < ν g} = ⊤ →
        ∀ g : G,
          Tendsto (fun n : ℕ =>
            (∫ ω, (Module.finrank (ZMod 2)
              ↥(⨆ t : Fin n, (S.map (act g).toLinearMap).map (act (groupWalkPos ω t.val)).toLinearMap) : ℝ)
              ∂P) / (n : ℝ)) atTop (𝓝 0))

/-- Fibre involution applied by `s₈` at site `y`: `L_j` at each tip `z_j`, identity elsewhere. -/
def tipLabelAt {ι : Type} (L : LabelledComb ι) (y : CombSite L.comb) :
    GradedF2 L.dim ≃ₗ[ZMod 2] GradedF2 L.dim :=
  match y with
  | .tooth j k _ _ =>
      if k = L.comb.len j then L.label j else LinearEquiv.refl (ZMod 2) _
  | .spine _ => LinearEquiv.refl (ZMod 2) _

theorem tipLabelAt_invol {ι : Type} (L : LabelledComb ι) (y : CombSite L.comb) (d : GradedF2 L.dim) :
    tipLabelAt L y (tipLabelAt L y d) = d := by
  cases y with
  | spine z => rfl
  | tooth j k hk1 hkl =>
    dsimp only [tipLabelAt]
    split_ifs
    · exact L.label_invol j d
    · rfl

open Classical in
/-- Action of generator `i : Fin 9` on finitely supported functions `CombSite L.comb →₀ GradedF2 L.dim`
(Section 3.1: `s₁..s₇` permute sites carrying fibres along; `s₈` applies `L_j` at each tip `z_j`;
`s₉` adds the root vector `v` in the fibre over `root`). -/
def combFibreGenFun {ι : Type} (L : LabelledComb ι) (i : Fin 9)
    (f : CombSite L.comb →₀ GradedF2 L.dim) : CombSite L.comb →₀ GradedF2 L.dim :=
  if i.val = 8 then
    f + Finsupp.single CombSite.root L.rootVec
  else if i.val = 7 then
    f.sum (fun y d => Finsupp.single y (tipLabelAt L y d))
  else
    f.equivMapDomain (combGenPerm L.comb i)

open Classical in
/-- Linear part of generator `i : Fin 9` on `CombSite L.comb →₀ GradedF2 L.dim`
(identical to `combFibreGenFun` on `s₁..s₈` and identity on `s₉`). -/
def combFibreLinearGenFun {ι : Type} (L : LabelledComb ι) (i : Fin 9)
    (f : CombSite L.comb →₀ GradedF2 L.dim) : CombSite L.comb →₀ GradedF2 L.dim :=
  if i.val = 8 then
    f
  else if i.val = 7 then
    f.sum (fun y d => Finsupp.single y (tipLabelAt L y d))
  else
    f.equivMapDomain (combGenPerm L.comb i)

theorem combTipAction_apply {ι : Type} (L : LabelledComb ι)
    (f : CombSite L.comb →₀ GradedF2 L.dim) (y : CombSite L.comb) :
    (f.sum (fun z d => Finsupp.single z (tipLabelAt L z d))) y = tipLabelAt L y (f y) := by
  classical
  rw [Finsupp.sum_apply]
  unfold Finsupp.sum
  simp only [Finsupp.single_apply]
  by_cases hy : y ∈ f.support
  · rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hzy; simp [hzy.symm]
    · intro h; exact absurd hy h
  · rw [Finset.sum_eq_zero]
    · rw [Finsupp.notMem_support_iff.mp hy, map_zero]
    · intro z hz
      have hzy : z ≠ y := fun h => hy (h ▸ hz)
      simp [hzy.symm]

theorem combFibreGenFun_invol {ι : Type} (L : LabelledComb ι) (i : Fin 9)
    (f : CombSite L.comb →₀ GradedF2 L.dim) :
    combFibreGenFun L i (combFibreGenFun L i f) = f := by
  classical
  unfold combFibreGenFun
  split_ifs with h8 h7
  · ext y k j
    simp only [FunLike.coe_add, DirectSum.add_apply, Pi.add_apply, add_assoc]
    have h2 : (Finsupp.single CombSite.root L.rootVec y k j) +
        (Finsupp.single CombSite.root L.rootVec y k j) = 0 := by
      have : (2 : ZMod 2) = 0 := rfl
      calc _ = (2 : ZMod 2) * Finsupp.single CombSite.root L.rootVec y k j := by ring
        _ = 0 := by rw [this, zero_mul]
    rw [h2, add_zero]
  · ext y
    rw [combTipAction_apply, combTipAction_apply, tipLabelAt_invol]
  · ext y
    simp only [Finsupp.equivMapDomain_apply]
    have hinv : (combGenPerm L.comb i).symm ((combGenPerm L.comb i).symm y) = y :=
      combGenSiteFun_invol L.comb i y
    rw [hinv]

/-- Generator permutation of `CombSite L.comb →₀ GradedF2 L.dim`. -/
def combFibreGenPerm {ι : Type} (L : LabelledComb ι) (i : Fin 9) :
    Equiv.Perm (CombSite L.comb →₀ GradedF2 L.dim) where
  toFun := combFibreGenFun L i
  invFun := combFibreGenFun L i
  left_inv := combFibreGenFun_invol L i
  right_inv := combFibreGenFun_invol L i

theorem combFibreGenPerm_sq {ι : Type} (L : LabelledComb ι) (i : Fin 9) :
    combFibreGenPerm L i * combFibreGenPerm L i = 1 :=
  Equiv.ext (fun f => combFibreGenFun_invol L i f)

/-- Full affine action of `W9` on finitely supported functions `CombSite L.comb →₀ GradedF2 L.dim`. -/
def combAction {ι : Type} (L : LabelledComb ι) :
    W9 →* Equiv.Perm (CombSite L.comb →₀ GradedF2 L.dim) :=
  FreeInvolutions.lift (combFibreGenPerm L) (combFibreGenPerm_sq L)

/-! ## Section 8: Riemannian cover resolvent discretization & Dirichlet energy interface (Section 2) -/

/-- Concrete measure-theoretic interface for a regular cover `M_W → M` with deck group `W9`,
fundamental domain `P`, quasi-isometry distance `distX`, and symmetric `W9`-invariant resolvent
Markov kernel `u(x, y)` (Section 2, eq. (2.1)). The cell minorization `u_lower_P` and uniform
exponential distance moment `u_exp_moment` (proved in the paper inside Section 2 / Prop 2.1
from Brownian exit times on a compact manifold) are assumed as explicit interface fields here. -/
structure CoverResolventSystem where
  X : Type
  [mX : MeasurableSpace X]
  ν : Measure X
  [sigmaFinite : SigmaFinite ν]
  act : W9 → X → X
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ γ δ x, act (γ * δ) x = act γ (act δ x)
  act_measurable : ∀ γ, Measurable (act γ)
  act_measurePreserving : ∀ γ, MeasurePreserving (act γ) ν ν
  P : Set X
  P_measurable : MeasurableSet P
  volP : ℝ
  volP_pos : 0 < volP
  volP_eq : ν P = ENNReal.ofReal volP
  cell : X → W9
  cell_measurable : Measurable cell
  cell_eq : ∀ γ x, x ∈ P → cell (act γ x) = γ
  ae_cover : ∀ᵐ x ∂ν, act (cell x)⁻¹ x ∈ P
  distX : X → X → ℝ
  distX_measurable : Measurable (Function.uncurry distX)
  distX_nonneg : ∀ x y, 0 ≤ distX x y
  distX_symm : ∀ x y, distX x y = distX y x
  distX_triangle : ∀ x y z, distX x z ≤ distX x y + distX y z
  distX_inv : ∀ γ x y, distX (act γ x) (act γ y) = distX x y
  diamP : ℝ
  P_bdd : ∀ x ∈ P, ∀ y ∈ P, distX x y ≤ diamP
  qi_C1 : ℝ
  qi_C2 : ℝ
  qi_C1_pos : 0 < qi_C1
  qi_lower : ∀ γ x, x ∈ P → qi_C1 * (γ.wordLength : ℝ) - qi_C2 ≤ distX x (act γ x)
  u : X → X → ℝ
  u_pos : ∀ x y, 0 < u x y
  u_symm : ∀ x y, u x y = u y x
  u_inv : ∀ γ x y, u (act γ x) (act γ y) = u x y
  u_measurable : Measurable (Function.uncurry u)
  u_markov : ∀ x, Integrable (u x) ν ∧ ∫ y, u x y ∂ν = 1
  eps : ℝ
  eps_pos : 0 < eps
  eps_lt_one : eps < 1
  u_lower_P : ∀ x ∈ P, ∀ y ∈ P, eps / volP < u x y
  u_exp_moment : ∃ b > 0, ∃ M_u : ℝ,
    ∀ x, Integrable (fun y => u x y * Real.exp (b * distX x y)) ν ∧
         ∫ y, u x y * Real.exp (b * distX x y) ∂ν ≤ M_u

attribute [instance] CoverResolventSystem.mX CoverResolventSystem.sigmaFinite

/-- The cell-averaging operator `(Q f)(x) = (1 / volP) ∫_{y ∈ cell(x) • P} f(y) dν`. -/
def cellAvgOp (S : CoverResolventSystem) (f : S.X → ℝ) (x : S.X) : ℝ :=
  (1 / S.volP) * ∫ y in (S.act (S.cell x) '' S.P), f y ∂S.ν

/-- The resolvent operator `(U f)(x) = ∫ u(x, y) f(y) dν`. -/
def resolventOp (S : CoverResolventSystem) (f : S.X → ℝ) (x : S.X) : ℝ :=
  ∫ y, S.u x y * f y ∂S.ν

/-- The non-renewal Markov operator `K = (1 - ε)⁻¹ (U - ε Q)` of eq. (2.1). -/
def nonRenewalOp (S : CoverResolventSystem) (f : S.X → ℝ) (x : S.X) : ℝ :=
  (1 - S.eps)⁻¹ * (resolventOp S f x - S.eps * cellAvgOp S f x)

/-- The renewal step-law probability `μ_g(γ) = ∑' n, ε (1 - ε)^n volP⁻¹ ∫_{x ∈ P} (K^n 1_{γ P})(x) dν`. -/
def renewalLawProb (S : CoverResolventSystem) (γ : W9) : ℝ :=
  ∑' n : ℕ, S.eps * (1 - S.eps) ^ n * (1 / S.volP) *
    ∫ x in S.P, ((nonRenewalOp S)^[n] (Set.indicator (S.act γ '' S.P) (fun _ => (1 : ℝ)))) x ∂S.ν

/-- Interface supplying a `W9`-equivariant `U`-harmonic Dirichlet energy minimizer `H` on `M_W`
for colour `c`, together with its bounded cell oscillation `H_bdd_cell`, positive Dirichlet
energy `energy_pos`, and Brownian-stationarity variance identity `green_variance` (proved in the
paper in Section 1 and Proposition 2.3; assumed as explicit interface fields here). -/
structure DirichletMinimizerData (S : CoverResolventSystem) (c : Colour) where
  H : S.X → ℝ
  H_measurable : Measurable H
  H_equiv : ∀ γ x, H (S.act γ x) = affineAction c γ (H x)
  H_bdd_cell : ∃ B : ℝ, ∀ x ∈ S.P, ∀ y ∈ S.P, |H x - H y| ≤ B
  H_harmonic : ∀ x, Integrable (fun y => S.u x y * H y) S.ν ∧ ∫ y, S.u x y * H y ∂S.ν = H x
  energy : ℝ
  energy_pos : 0 < energy
  green_variance :
    (1 / S.volP) * ∫ x in S.P, (∫ y, S.u x y * (H y - H x) ^ 2 ∂S.ν) ∂S.ν =
      2 * energy / S.volP

/-- The Dirichlet energy ratio `Ψ = E_red / (E_red + E_blue)` (Section 1, eq. (1.1)). -/
def energyRatio (E_red E_blue : ℝ) : ℝ :=
  E_red / (E_red + E_blue)

/-- Abstract Riemannian manifold / metric bridge for Theorem 1.4 (`general`), Theorem 1.1 (`main`),
and Corollary 1.2: takes as abstract interface data a type `Metric`, resolvent systems
`sys : Metric → CoverResolventSystem`, red/blue `DirichletMinimizerData`, the elliptic regularity
equivalence `liouville_iff_U_liouville` (proved in the paper inside Proposition 2.1), and the
Brownian-speed predicate linked to Liouville via Karlsson–Ledrappier (`[KL]`, Thm 0.1). Does not
construct `M = #_{i=1}^9 ℝP^d` or prove `π₁(M) ↠ W9` in Lean. -/
structure ManifoldCoverBridge where
  Metric : Type
  sys : Metric → CoverResolventSystem
  minRed : ∀ g, DirichletMinimizerData (sys g) .red
  minBlue : ∀ g, DirichletMinimizerData (sys g) .blue
  IsCoverLiouville : (R : Subgroup W9) → [R.Normal] → Metric → Prop
  /-- Elliptic regularity / resolvent equivalence on `N = M_W / R`: a bounded function on `N`
  is harmonic iff it is `U`-invariant (`Uf = f`, i.e. `(1 - Δ)f = f`). -/
  liouville_iff_U_liouville :
    ∀ (R : Subgroup W9) [R.Normal] (g : Metric),
      IsCoverLiouville R g ↔
        ∀ f : (sys g).X → ℝ,
          Measurable f →
          (∀ r ∈ R, ∀ x, f ((sys g).act r x) = f x) →
          (∃ C : ℝ, ∀ x, |f x| ≤ C) →
          (∀ x, ∫ y, (sys g).u x y * f y ∂(sys g).ν = f x) →
          ∀ x y, f x = f y
  /-- Brownian motion on `(N, g)` has speed zero (Section 1, L71). -/
  HasZeroBrownianSpeed : (R : Subgroup W9) → [R.Normal] → Metric → Prop
  /-- External cited theorem: Karlsson–Ledrappier [KL, Theorem 0.1]: a regular cover `N` of a
  closed manifold is Liouville iff Brownian motion on `N` has speed zero. -/
  karlsson_ledrappier :
    ∀ (R : Subgroup W9) [R.Normal] (g : Metric),
      IsCoverLiouville R g ↔ HasZeroBrownianSpeed R g

/-- The Dirichlet energy ratio `Ψ(g)` of a metric `g` in a `ManifoldCoverBridge`. -/
def ManifoldCoverBridge.Psi (B : ManifoldCoverBridge) (g : B.Metric) : ℝ :=
  energyRatio (B.minRed g).energy (B.minBlue g).energy

/-- Proposition 4.1 (`prop:dichotomy`, Section 4 of the paper): existence of a sparse
`m`-separated labelled comb `L` with teeth of both colours separating `μ` (linear vector-span
growth) from a nonempty countable set `M2` with distinct conductance ratios (sublinear
subspace-span growth). Left as an explicit typed hypothesis in this partial formalization;
all Section 3 comb/mark-coupling lemmas (`lemma_comb_basic`, `lemma_comb_hit`, `lemma_comb_marks`)
and the full Section 5 group construction and Liouville descent (`theorem_walks`) are proved
completely in Lean. -/
def PropDichotomyHypothesis : Prop :=
  ∀ (μ : ExpTailSymmetricLaw) (M2 : Set ExpTailSymmetricLaw),
    M2.Nonempty → M2.Countable →
    (∀ μ' ∈ M2, conductanceRatio μ' ≠ conductanceRatio μ) →
    ∀ m : ℕ, 1 ≤ m →
      ∃ L : LabelledComb ℕ,
        L.comb.IsSparse ∧
        L.comb.IsMSeparated m ∧
        (∃ j, L.comb.colour j = .red) ∧
        (∃ j, L.comb.colour j = .blue) ∧
        (∃ ζ : ℝ, 0 < ζ ∧ ∀ n : ℕ, 1 ≤ n → ζ * (n : ℝ) ≤ expectedVectorSpan L μ n) ∧
        (∀ μ' ∈ M2, ∀ i : ℕ,
          Tendsto (fun n : ℕ => expectedSubspaceSpan L μ' i n / (n : ℝ)) atTop (𝓝 0))


section Section3Defs
open scoped Classical

/-- Green function `G_0(y, y')`: expected number of visits to `y'` before first visit to `0`
for the site chain started at `y`. -/
def combGreen {ι : Type} (C : Comb ι) (μ : ExpTailSymmetricLaw) (y y' : CombSite C) : ℝ :=
  ∫ ω, (∑' t : ℕ, if (∀ s ≤ t, siteChainFrom C y ω s ≠ CombSite.root) ∧
      siteChainFrom C y ω t = y' then (1 : ℝ) else 0) ∂(pathMeasure μ)

/-- Expected number of visits to `y` during the first excursion from the root `0`. -/
def excursionVisits {ι : Type} (C : Comb ι) (μ : ExpTailSymmetricLaw) (y : CombSite C) : ℝ :=
  ∫ ω, ((Finset.range (returnTime C ω 1)).filter (fun t => siteChain C ω t = y)).card ∂(pathMeasure μ)

/-- Number of label applications at tip `z_j` during step `γ` started from site `y`
if `dist(y, z_j) ≥ r`. -/
def stepTipApps {ι : Type} [DecidableEq ι] (C : Comb ι) (j : ι) (r : ℕ)
    (y : CombSite C) (γ : W9) : ℕ :=
  if r ≤ combDist y (CombSite.tip j) then
    let rec go : List (Fin 9) → CombSite C → ℕ
      | [], _ => 0
      | a :: rest, cur =>
          (if a.val = 7 ∧ cur = CombSite.tip j then 1 else 0) +
          go rest (combGenSiteFun C a cur)
    go γ.word y
  else 0

/-- The tip neighbourhood `B(j, r)` of sites on tooth `j` at distance at most `r` from tip `z_j`. -/
def tipBall {ι : Type} [DecidableEq ι] (C : Comb ι) (j : ι) (r : ℕ) : Set (CombSite C) :=
  {y | ∃ k hk1 hkl, y = CombSite.tooth j k hk1 hkl ∧ C.len j - k ≤ r}

/-- Event that the first excursion from `0` visits a set `B` of sites. -/
def excursionVisitsSet {ι : Type} (C : Comb ι) (B : Set (CombSite C)) : Set (ℕ → W9) :=
  {ω | ∃ t < returnTime C ω 1, siteChain C ω t ∈ B}

/-- Parameters of a batch `(T, u)` on a comb (Section 3.3):
`T^+ = ⌊T^{11/10}⌋`, `T^* = ⌊T^{21/20}⌋`, `J = ⌈T^{1/3}⌉`, `l = ⌈J T / u⌉`. -/
def batchTPlus (T : ℕ) : ℕ := Nat.floor ((T : ℝ) ^ (11 / 10 : ℝ))
def batchTStar (T : ℕ) : ℕ := Nat.floor ((T : ℝ) ^ (21 / 20 : ℝ))
def batchJ (T : ℕ) : ℕ := Nat.ceil ((T : ℝ) ^ (1 / 3 : ℝ))
def batchLen (T : ℕ) (u : ℝ) : ℕ := Nat.ceil ((batchJ T : ℝ) * (T : ℝ) / u)

/-- A batch configuration `(T, u)` inside a comb `C`: `J` red and `J` blue teeth of length `l`
with attachment points in `[T^{3/4}/2, T^{3/4}]`, plus a set `old` of at most `T` old teeth
whose attachment points are `≤ T^{3/4}/2` and at distance `≥ ⌊T^{1/4}⌋` from the batch. -/
structure BatchConfig {ι : Type} [DecidableEq ι] (C : Comb ι) (T : ℕ) (u : ℝ) where
  redTeeth : Fin (batchJ T) ↪ ι
  blueTeeth : Fin (batchJ T) ↪ ι
  disjoint_colours : ∀ i₁ i₂, redTeeth i₁ ≠ blueTeeth i₂
  red_colour : ∀ i, C.colour (redTeeth i) = .red
  blue_colour : ∀ i, C.colour (blueTeeth i) = .blue
  red_len : ∀ i, C.len (redTeeth i) = batchLen T u
  blue_len : ∀ i, C.len (blueTeeth i) = batchLen T u
  red_attach : ∀ i, ((T : ℝ) ^ (3 / 4 : ℝ)) / 2 ≤ (C.attach (redTeeth i) : ℝ) ∧
    (C.attach (redTeeth i) : ℝ) ≤ (T : ℝ) ^ (3 / 4 : ℝ)
  blue_attach : ∀ i, ((T : ℝ) ^ (3 / 4 : ℝ)) / 2 ≤ (C.attach (blueTeeth i) : ℝ) ∧
    (C.attach (blueTeeth i) : ℝ) ≤ (T : ℝ) ^ (3 / 4 : ℝ)
  oldTeeth : Finset ι
  old_card : oldTeeth.card ≤ T
  old_disjoint_red : ∀ i, redTeeth i ∉ oldTeeth
  old_disjoint_blue : ∀ i, blueTeeth i ∉ oldTeeth
  old_attach_le : ∀ j ∈ oldTeeth, (C.attach j : ℝ) ≤ ((T : ℝ) ^ (3 / 4 : ℝ)) / 2
  old_sep_red : ∀ j ∈ oldTeeth, ∀ i,
    (Nat.floor ((T : ℝ) ^ (1 / 4 : ℝ)) : ℤ) ≤ |C.attach (redTeeth i) - C.attach j|
  old_sep_blue : ∀ j ∈ oldTeeth, ∀ i,
    (Nat.floor ((T : ℝ) ^ (1 / 4 : ℝ)) : ℤ) ≤ |C.attach (blueTeeth i) - C.attach j|

/-- The finite index type of a batch: `Sum (Fin J) (Fin J)` (red or blue tooth of the batch). -/
abbrev BatchIdx (T : ℕ) : Type := Fin (batchJ T) ⊕ Fin (batchJ T)

/-- Map a batch index to its tooth in `ι`. -/
def BatchConfig.toothOf {ι : Type} [DecidableEq ι] {C : Comb ι} {T : ℕ} {u : ℝ}
    (B : BatchConfig C T u) : BatchIdx T → ι
  | .inl i => B.redTeeth i
  | .inr i => B.blueTeeth i

/-- Single-excursion word of tip labels (restricted to `oldTeeth ∪ batch`) applied in chronological
order along excursion `s` (between `returnTime C ω s` and `returnTime C ω (s + 1)`). -/
def excursionWord {ι : Type} [DecidableEq ι] {C : Comb ι} {T : ℕ} {u : ℝ}
    (B : BatchConfig C T u) (ω : ℕ → W9) (s : ℕ) : List ι :=
  let rec stepWord : List (Fin 9) → CombSite C → List ι
    | [], _ => []
    | a :: rest, y =>
        let head : List ι :=
          if a.val = 7 then
            match y with
            | .tooth j k _ _ =>
                if k = C.len j ∧ (j ∈ B.oldTeeth ∨ ∃ b : BatchIdx T, B.toothOf b = j) then [j] else []
            | .spine _ => []
          else []
        head ++ stepWord rest (combGenSiteFun C a y)
  let t0 := returnTime C ω s
  let t1 := returnTime C ω (s + 1)
  (List.range (t1 - t0)).flatMap (fun dt => stepWord (ω (t0 + dt)).word (siteChain C ω (t0 + dt)))

/-- Target probability mass on `Option (BatchIdx T)` for a single excursion mark in Lemma 3.3(a):
`none` with probability `1 - ω' u / T`, red tooth `i` with `D_red / (2 l)`, blue tooth `i` with
`D_blue / (2 l)`. -/
def markProb {T : ℕ} (μ : ExpTailSymmetricLaw) (u : ℝ) : Option (BatchIdx T) → ℝ
  | none => 1 - (batchJ T : ℝ) * (conductanceD .red μ + conductanceD .blue μ) / (2 * (batchLen T u : ℝ))
  | some (.inl _) => conductanceD .red μ / (2 * (batchLen T u : ℝ))
  | some (.inr _) => conductanceD .blue μ / (2 * (batchLen T u : ℝ))

/-- Condition of Lemma 3.3(b) on a single excursion word `w` and a mark `m : Option (BatchIdx T)`:
all batch letters in `w` are equal to one letter `j` and consecutive, and their parity matches `m`. -/
def GoodExcursionWord {ι : Type} [DecidableEq ι] {C : Comb ι} {T : ℕ} {u : ℝ}
    (B : BatchConfig C T u) (w : List ι) (m : Option (BatchIdx T)) : Prop :=
  ∃ w1 w2 : List ι,
    (∀ j ∈ w1, j ∈ B.oldTeeth) ∧
    (∀ j ∈ w2, j ∈ B.oldTeeth) ∧
    match m with
    | some b => ∃ r : ℕ, w = w1 ++ List.replicate (2 * r + 1) (B.toothOf b) ++ w2
    | none =>
        (w = w1 ++ w2) ∨
        (∃ (b : BatchIdx T) (r : ℕ), w = w1 ++ List.replicate (2 * r) (B.toothOf b) ++ w2)

end Section3Defs


namespace Paper
theorem theorem_general (B : ManifoldCoverBridge)
    (hDich : PropDichotomyHypothesis) (hDA22 : DA22Hypothesis) (hKV : EntropyCriterion)
    (A A' : Set B.Metric)
    (hA_ne : A.Nonempty) (hA_cnt : A.Countable)
    (hA'_ne : A'.Nonempty) (hA'_cnt : A'.Countable)
    (hdiff : ∀ g ∈ A, ∀ g' ∈ A', B.Psi g ≠ B.Psi g') :
    ∃ (R : Subgroup W9) (_ : R.Normal),
      (∀ g ∈ A, ¬ B.IsCoverLiouville R g) ∧
      (∀ g' ∈ A', B.IsCoverLiouville R g') ∧
      HasLocallyFiniteNormalVirtuallyAbelianQuotient (W9 ⧸ R) ∧
      IsElementaryAmenable (W9 ⧸ R) := by
  sorry
theorem theorem_main_and_corollary (B : ManifoldCoverBridge)
    (hDich : PropDichotomyHypothesis) (hDA22 : DA22Hypothesis) (hKV : EntropyCriterion)
    (family : ℝ → B.Metric)
    (C_red c_blue : ℝ) (hC_red : 0 ≤ C_red) (hc_blue : 0 < c_blue)
    (hred : ∀ Λ : ℝ, 1 ≤ Λ → (B.minRed (family Λ)).energy ≤ C_red / Λ)
    (hblue : ∀ Λ : ℝ, 1 ≤ Λ → c_blue ≤ (B.minBlue (family Λ)).energy) :
    ∃ (g g' : B.Metric) (R : Subgroup W9) (_ : R.Normal),
      ¬ B.IsCoverLiouville R g ∧
      B.IsCoverLiouville R g' ∧
      IsElementaryAmenable (W9 ⧸ R) ∧
      ¬ B.HasZeroBrownianSpeed R g ∧
      B.HasZeroBrownianSpeed R g' := by
  sorry
theorem theorem_walks (hDich : PropDichotomyHypothesis) (hDA22 : DA22Hypothesis) (hKV : EntropyCriterion)
    (M1 M2 : Set ExpTailSymmetricLaw)
    (hM1_ne : M1.Nonempty) (hM1_cnt : M1.Countable)
    (hM2_ne : M2.Nonempty) (hM2_cnt : M2.Countable)
    (hdiff : ∀ μ ∈ M1, ∀ μ' ∈ M2, conductanceRatio μ ≠ conductanceRatio μ') :
    ∃ (R : Subgroup W9) (_ : R.Normal),
      (∀ μ ∈ M1, ¬ IsWalkLiouville (QuotientGroup.mk' R) μ) ∧
      (∀ μ' ∈ M2, IsWalkLiouville (QuotientGroup.mk' R) μ') ∧
      HasLocallyFiniteNormalVirtuallyAbelianQuotient (W9 ⧸ R) ∧
      IsElementaryAmenable (W9 ⧸ R) := by
  sorry
theorem proposition_discrete (S : CoverResolventSystem) (R : Subgroup W9) [R.Normal] :
    ∃ μ : ExpTailSymmetricLaw,
      (∀ γ, μ.prob γ = renewalLawProb S γ) ∧
      ((∀ f : S.X → ℝ,
        Measurable f →
        (∀ r ∈ R, ∀ x, f (S.act r x) = f x) →
        (∃ C : ℝ, ∀ x, |f x| ≤ C) →
        (∀ x, ∫ y, S.u x y * f y ∂S.ν = f x) →
        ∀ x y, f x = f y) ↔
      IsWalkLiouville (QuotientGroup.mk' R) μ) := by
  sorry
theorem lemma_line (c : Colour) (μ : ExpTailSymmetricLaw) :
    0 < lineParityFlip c μ ∧
    (∀ y : ℤ, Summable (fun y' : ℤ => lineP c μ y y' * lineH c μ y') ∧
      ∑' y' : ℤ, lineP c μ y y' * lineH c μ y' = lineH c μ y) ∧
    0 < lineSigmaSq c μ ∧
    (∀ y : ℤ, ∑' y' : ℤ, lineP c μ y y' * (lineH c μ y' - lineH c μ y) ^ 2 = lineSigmaSq c μ) ∧
    (∀ m : ℤ, ∑' p : {y : ℤ // y ≤ m} × {y' : ℤ // m < y'},
      lineP c μ p.1.val p.2.val * (lineH c μ p.2.val - lineH c μ p.1.val) = conductanceD c μ) := by
  sorry
theorem proposition_conductance (S : CoverResolventSystem)
    (minRed : DirichletMinimizerData S .red)
    (minBlue : DirichletMinimizerData S .blue) :
    ∀ μ : ExpTailSymmetricLaw, (∀ γ, μ.prob γ = renewalLawProb S γ) →
      conductanceD .red μ = minRed.energy / (S.eps * S.volP) ∧
      conductanceD .blue μ = minBlue.energy / (S.eps * S.volP) ∧
      conductanceRatio μ = energyRatio minRed.energy minBlue.energy := by
  sorry
theorem lemma_metrics (B : ManifoldCoverBridge)
    (family : ℝ → B.Metric)
    (C_red c_blue : ℝ) (hC_red : 0 ≤ C_red) (hc_blue : 0 < c_blue)
    (hred : ∀ Λ : ℝ, 1 ≤ Λ → (B.minRed (family Λ)).energy ≤ C_red / Λ)
    (hblue : ∀ Λ : ℝ, 1 ≤ Λ → c_blue ≤ (B.minBlue (family Λ)).energy) :
    ∃ g g' : B.Metric, B.Psi g ≠ B.Psi g' := by
  sorry
theorem lemma_comb_basic (μ : ExpTailSymmetricLaw) :
    (∀ {ι : Type} [Countable ι] [DecidableEq ι] (C : Comb ι),
      (∀ᵐ ω ∂(pathMeasure μ), ∀ s : ℕ, ∃ t > returnTime C ω s, siteChain C ω t = CombSite.root) ∧
      ∀ y : CombSite C, excursionVisits C μ y = 1) ∧
    (∃ C_const c_const : ℝ, 0 < C_const ∧ 0 < c_const ∧
      ∀ {ι : Type} [Countable ι] [DecidableEq ι] (C : Comb ι) (j : ι) (r : ℕ),
        (∫ ω, (∑ t ∈ Finset.range (returnTime C ω 1),
          (stepTipApps C j r (siteChain C ω t) (ω t) : ℝ)) ∂(pathMeasure μ)) ≤
          C_const * Real.exp (-c_const * (r : ℝ))) ∧
    (∀ {ι : Type} [Countable ι] [DecidableEq ι] (C : Comb ι) (y y' z : CombSite C),
      y ≠ CombSite.root → z ≠ CombSite.root →
        (combDist CombSite.root y : ℝ) / μ.secondMoment ≤ combGreen C μ y y ∧
        combGreen C μ y y ≤ (combDist CombSite.root y : ℝ) / μ.eta ∧
        combGreen C μ y y' ≤ combGreen C μ y' y' ∧
        (pathMeasure μ).real {ω | ∃ t, siteChainFrom C y ω t = z ∧
            ∀ s ≤ t, siteChainFrom C y ω s ≠ CombSite.root} =
          combGreen C μ y z / combGreen C μ z z ∧
        1 - μ.secondMoment * (combDist y z : ℝ) / (μ.eta * (combDist CombSite.root z : ℝ)) ≤
          combGreen C μ y z / combGreen C μ z z) := by
  sorry
theorem lemma_comb_hit (μ : ExpTailSymmetricLaw) :
    ∃ l0 : ℕ, ∃ C_hit : ℝ, 0 < C_hit ∧
      ∀ {ι : Type} [Countable ι] [DecidableEq ι] (C : Comb ι) (j : ι) (r : ℕ),
        l0 ≤ C.len j →
        (C.attach j : ℝ) ≤ (C.len j : ℝ) →
        (Real.log (C.len j : ℝ)) ^ 2 ≤ (r : ℝ) →
        4 * r ≤ C.len j →
        |(pathMeasure μ).real (excursionVisitsSet C (tipBall C j r)) -
          conductanceD (C.colour j) μ / (C.len j : ℝ)| ≤
          C_hit * (conductanceD (C.colour j) μ / (C.len j : ℝ)) *
            (((r : ℝ) + (C.attach j : ℝ)) / (C.len j : ℝ)) := by
  sorry
theorem lemma_comb_marks (μ : ExpTailSymmetricLaw) :
    ∃ T0 : ℕ, ∃ C_m : ℝ, 0 < C_m ∧
      ∀ {ι : Type} [Countable ι] [DecidableEq ι] (C : Comb ι)
        (T : ℕ) (u : ℝ) (B : BatchConfig C T u),
        T0 ≤ T →
        1 ≤ u →
        u ≤ (T : ℝ) ^ (1 / 100 : ℝ) →
        ∃ (Ω_c : Type) (_ : MeasurableSpace Ω_c) (P_c : Measure Ω_c) (_ : IsProbabilityMeasure P_c)
          (Φ : Ω_c → (ℕ → W9)) (M : Ω_c → Fin (batchTPlus T) → Option (BatchIdx T)),
          Measurable Φ ∧
          Measure.map Φ P_c = pathMeasure μ ∧
          (∀ seq : Fin (batchTPlus T) → Option (BatchIdx T),
            P_c.real {ω | M ω = seq} = ∏ s : Fin (batchTPlus T), markProb μ u (seq s)) ∧
          1 - C_m * u ^ 2 * (T : ℝ) ^ (-(3 / 20 : ℝ)) ≤
            P_c.real {ω | ∀ s : Fin (batchTPlus T), GoodExcursionWord B (excursionWord B (Φ ω) s.val) (M ω s)} := by
  sorry
end Paper

end LiouvilleRegularCovers
