-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiouvilleRegularCovers.Defs
public import LiouvilleRegularCovers.Proofs.WalksEntropy

@[expose] public noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology

namespace LiouvilleRegularCovers

/-!
# Site Range Bound (`[DA]` Lemma 3.3) via Variational Resolvent Inequality

For any countable `X` with a `W9`-action `α : W9 →* Equiv.Perm X`, symmetric exponential-tail
law `μ : ExpTailSymmetricLaw`, starting point `y₀ : X`, and `n ≥ 2`:
1. The expected number of distinct points in `{ α (walkPos ω t) y₀ : t < n }` equals
   `∑_{m < n} q_m`, where `q_m = P(∀ r ∈ {1, …, m}, α (walkPos ω r)⁻¹ y₀ ≠ y₀)`.
2. Last-visit decomposition gives `∑_{t ≤ k} p_t * q_{k - t} = 1`, hence
   `G_z(y₀, y₀) * (∑_{m < n} z^m * q_m) ≤ 1 / (1 - z)`.
3. The variational resolvent inequality gives for every finitely supported `f : X →₀ ℝ`:
   `f(y₀)^2 ≤ G_z(y₀, y₀) * ((1 - z) ‖f‖₂² + (z / 2) M₂(μ) E₁(f))`.
4. Instantiating with 1-scale bumps gives `O(n^{1/2})` on linear-growth graphs (`ℤ`, `ℕ`, `ℤ ⊕ ℕ`),
   and 2-scale bumps `(R₁ = ⌈n^{1/4}⌉, R₂ = ⌈n^{1/2}⌉)` give `O(n^{3/4})` on any `CombSite C`.
-/

/-! ### Part 1: Second moment summability and basic helpers -/

lemma walkPos_eq_groupWalkPos (ω : ℕ → W9) : ∀ t : ℕ, walkPos ω t = groupWalkPos ω t
  | 0 => rfl
  | t + 1 => by simp only [walkPos, groupWalkPos, walkPos_eq_groupWalkPos ω t]

lemma finWalkPos_eq_walkPos {n : ℕ} (ω : ℕ → W9) (t : ℕ) (ht : t ≤ n) :
    finWalkPos (fun i : Fin n => ω i.val) t = walkPos ω t :=
  (finWalkPos_eq_groupWalkPos ω t ht).trans (walkPos_eq_groupWalkPos ω t).symm

lemma secondMoment_summable (μ : ExpTailSymmetricLaw) :
    Summable (fun g : W9 => μ.prob g * (g.wordLength : ℝ) ^ 2) := by
  obtain ⟨a, ha, hexp⟩ := μ.exp_moment
  refine Summable.of_nonneg_of_le
    (fun g => mul_nonneg (μ.pos g).le (sq_nonneg _))
    (fun g => ?_)
    (hexp.mul_left (2 / a ^ 2))
  have hx : 0 ≤ a * (g.wordLength : ℝ) := mul_nonneg ha.le (Nat.cast_nonneg _)
  have hquad : (a * (g.wordLength : ℝ)) ^ 2 / 2 ≤ Real.exp (a * (g.wordLength : ℝ)) := by
    have h := Real.sum_le_exp_of_nonneg hx 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    linarith
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hlen : (g.wordLength : ℝ) ^ 2 ≤ (2 / a ^ 2) * Real.exp (a * (g.wordLength : ℝ)) := by
    have hmul : a ^ 2 * (g.wordLength : ℝ) ^ 2 ≤ 2 * Real.exp (a * (g.wordLength : ℝ)) := by
      have : (a * (g.wordLength : ℝ)) ^ 2 = a ^ 2 * (g.wordLength : ℝ) ^ 2 := mul_pow a _ 2
      linarith
    calc (g.wordLength : ℝ) ^ 2
        = (a ^ 2 * (g.wordLength : ℝ) ^ 2) / a ^ 2 := by field_simp [ha2.ne']
      _ ≤ (2 * Real.exp (a * (g.wordLength : ℝ))) / a ^ 2 :=
          div_le_div_of_nonneg_right hmul ha2.le
      _ = (2 / a ^ 2) * Real.exp (a * (g.wordLength : ℝ)) := by ring
  calc μ.prob g * (g.wordLength : ℝ) ^ 2
      ≤ μ.prob g * ((2 / a ^ 2) * Real.exp (a * (g.wordLength : ℝ))) :=
        mul_le_mul_of_nonneg_left hlen (μ.pos g).le
    _ = (2 / a ^ 2) * (Real.exp (a * (g.wordLength : ℝ)) * μ.prob g) := by ring

lemma secondMoment_nonneg (μ : ExpTailSymmetricLaw) : 0 ≤ μ.secondMoment :=
  tsum_nonneg fun g => mul_nonneg (μ.pos g).le (sq_nonneg _)

private lemma freeInv_gen_mul_self (i : Fin 9) :
    FreeInvolutions.gen i * FreeInvolutions.gen i = 1 :=
  FreeInvolutions.ext (by
    change reduceAppend [i] [i] = []
    simp [reduceAppend, reduceCons])

private lemma exp_neg_two_le_one_sub_inv_pow (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : m ≤ n) :
    Real.exp (-2) ≤ (1 - 1 / (n : ℝ)) ^ m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hu0 : 0 ≤ 1 / (n : ℝ) := by positivity
  have hu_half : 1 / (n : ℝ) ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact one_div_le_one_div_of_le (by norm_num) this
  have h1 : Real.exp (-2 / (n : ℝ)) ≤ 1 - 1 / (n : ℝ) := by
    have hadd := Real.add_one_le_exp (2 / (n : ℝ))
    have hpoly : (1 : ℝ) ≤ (1 + 2 / (n : ℝ)) * (1 - 1 / (n : ℝ)) := by
      have hdiff : (1 + 2 / (n : ℝ)) * (1 - 1 / (n : ℝ)) - 1 = (1 / (n : ℝ)) * (1 - 2 * (1 / (n : ℝ))) := by ring
      have hnn : 0 ≤ (1 / (n : ℝ)) * (1 - 2 * (1 / (n : ℝ))) := mul_nonneg hu0 (by linarith)
      linarith
    have hexp_mul : (1 : ℝ) ≤ Real.exp (2 / (n : ℝ)) * (1 - 1 / (n : ℝ)) :=
      hpoly.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have hpos : 0 < Real.exp (-2 / (n : ℝ)) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hexp_mul hpos.le
    rw [mul_one, ← mul_assoc, ← Real.exp_add] at hmul
    have hzero : -2 / (n : ℝ) + 2 / (n : ℝ) = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul] at hmul
    exact hmul
  have hpow_n : Real.exp (-2) ≤ (1 - 1 / (n : ℝ)) ^ n := by
    have hrew : Real.exp (-2) = (Real.exp (-2 / (n : ℝ))) ^ n := by
      rw [← Real.exp_natCast_mul]
      congr 1
      field_simp [hn_pos.ne']
    rw [hrew]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h1 n
  have hbase_le : 1 - 1 / (n : ℝ) ≤ 1 := by linarith
  have hbase_nn : 0 ≤ 1 - 1 / (n : ℝ) := by linarith
  exact hpow_n.trans (pow_le_pow_of_le_one hbase_nn hbase_le hm)

private lemma summable_tsum_prod_nonneg {α β : Type*} [Countable α] [Countable β]
    {f : α → β → ℝ} (hf0 : ∀ a b, 0 ≤ f a b)
    (hfS : Summable (fun p : α × β => f p.1 p.2)) :
    (∀ a, Summable (fun b => f a b)) ∧
    Summable (fun a => ∑' b, f a b) ∧
    (∑' p : α × β, f p.1 p.2) = ∑' a, ∑' b, f a b := by
  classical
  have h1 : ∀ a, Summable (fun b => f a b) := fun a =>
    hfS.comp_injective (Prod.mk_right_injective a)
  have hsum_eq := hfS.tsum_prod' h1
  have h2 : Summable (fun a => ∑' b, f a b) := by
    refine summable_of_sum_le (fun a => tsum_nonneg (fun b => hf0 a b)) (c := ∑' p : α × β, f p.1 p.2) ?_
    intro s
    rw [← Summable.tsum_finsetSum (fun a _ => h1 a)]
    have hS_sub : Summable (fun p : α × β => if p.1 ∈ s then f p.1 p.2 else 0) :=
      Summable.of_nonneg_of_le (fun p => by split_ifs <;> [exact hf0 _ _; exact le_rfl])
        (fun p => by split_ifs <;> [exact le_rfl; exact hf0 _ _]) hfS
    have heq : (∑' b, ∑ a ∈ s, f a b) = ∑' p : α × β, (if p.1 ∈ s then f p.1 p.2 else 0) := by
      rw [hS_sub.tsum_prod' (fun a => hS_sub.comp_injective (Prod.mk_right_injective a))]
      have hfin : (∑' a, ∑' b, if a ∈ s then f a b else 0) =
          ∑ a ∈ s, ∑' b, f a b := by
        rw [tsum_eq_sum (s := s)]
        · refine Finset.sum_congr rfl fun a ha => by simp [ha]
        · intro a ha; simp [ha]
      rw [hfin, ← Summable.tsum_finsetSum (fun a _ => h1 a)]
    rw [heq]
    exact hS_sub.tsum_le_tsum (fun p => by split_ifs <;> [exact le_rfl; exact hf0 _ _]) hfS
  exact ⟨h1, h2, hsum_eq⟩

private lemma tsum_swap_nonneg {α β : Type*} [Countable α] [Countable β]
    {f : α → β → ℝ} (hf0 : ∀ a b, 0 ≤ f a b)
    (hfS : Summable (fun p : α × β => f p.1 p.2)) :
    (∑' a, ∑' b, f a b) = ∑' b, ∑' a, f a b := by
  have h1 := summable_tsum_prod_nonneg hf0 hfS
  have hfS' : Summable (fun p : β × α => f p.2 p.1) :=
    (Equiv.prodComm β α).summable_iff.mpr hfS
  have h2 := summable_tsum_prod_nonneg (fun b a => hf0 a b) hfS'
  rw [← h1.2.2, ← h2.2.2]
  exact ((Equiv.prodComm β α).tsum_eq (fun p : α × β => f p.1 p.2)).symm

private lemma summable_prod_of_iterated_nonneg {α β : Type*} [Countable α] [Countable β]
    {f : α → β → ℝ} (hf0 : ∀ a b, 0 ≤ f a b)
    (hinner : ∀ a, Summable (fun b => f a b))
    (houter : Summable (fun a => ∑' b, f a b)) :
    Summable (fun p : α × β => f p.1 p.2) := by
  classical
  refine summable_of_sum_le (fun p => hf0 p.1 p.2) (c := ∑' a, ∑' b, f a b) ?_
  intro s
  let sa : Finset α := s.image Prod.fst
  let sb : Finset β := s.image Prod.snd
  have hsub : s ⊆ sa ×ˢ sb := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_image_of_mem Prod.snd hp⟩
  calc ∑ p ∈ s, f p.1 p.2
      ≤ ∑ p ∈ sa ×ˢ sb, f p.1 p.2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf0 p.1 p.2)
    _ = ∑ a ∈ sa, ∑ b ∈ sb, f a b := Finset.sum_product sa sb _
    _ ≤ ∑ a ∈ sa, ∑' b, f a b := Finset.sum_le_sum fun a _ =>
        (hinner a).sum_le_tsum sb (fun b _ => hf0 a b)
    _ ≤ ∑' a, ∑' b, f a b := houter.sum_le_tsum sa (fun a _ => tsum_nonneg (fun b => hf0 a b))

/-! ### Part 2: Markov transition probabilities, non-return probabilities, and last-visit identity -/

private def markovProb {X : Type} [DecidableEq X] (α : W9 →* Equiv.Perm X)
    (μ : ExpTailSymmetricLaw) (t : ℕ) (x y : X) : ℝ :=
  ∑' w : Fin t → W9, if α (finWalkPos w t)⁻¹ x = y then probN μ t w else 0

private def nonReturnProb {X : Type} [DecidableEq X] (α : W9 →* Equiv.Perm X)
    (μ : ExpTailSymmetricLaw) (y₀ : X) (m : ℕ) : ℝ :=
  ∑' w : Fin m → W9,
    if ∀ r : Fin m, α (finWalkPos w (r.val + 1))⁻¹ y₀ ≠ y₀ then probN μ m w else 0

private lemma markovProb_nonneg {X : Type} [DecidableEq X] (α : W9 →* Equiv.Perm X)
    (μ : ExpTailSymmetricLaw) (t : ℕ) (x y : X) : 0 ≤ markovProb α μ t x y :=
  tsum_nonneg fun w => by split_ifs <;> [exact probN_nonneg μ t w; exact le_rfl]

private lemma markovProb_le_one {X : Type} [DecidableEq X] (α : W9 →* Equiv.Perm X)
    (μ : ExpTailSymmetricLaw) (t : ℕ) (x y : X) : markovProb α μ t x y ≤ 1 := by
  rw [← probN_tsum μ t]
  have hS : Summable (fun w : Fin t → W9 => if α (finWalkPos w t)⁻¹ x = y then probN μ t w else 0) :=
    Summable.of_nonneg_of_le (fun w => by split_ifs <;> [exact probN_nonneg μ t w; exact le_rfl])
      (fun w => by split_ifs <;> [exact le_rfl; exact probN_nonneg μ t w]) (probN_summable μ t)
  exact hS.tsum_le_tsum (fun w => by split_ifs <;> [exact le_rfl; exact probN_nonneg μ t w])
    (probN_summable μ t)

private lemma nonReturnProb_nonneg {X : Type} [DecidableEq X] (α : W9 →* Equiv.Perm X)
    (μ : ExpTailSymmetricLaw) (y₀ : X) (m : ℕ) : 0 ≤ nonReturnProb α μ y₀ m :=
  tsum_nonneg fun w => by split_ifs <;> [exact probN_nonneg μ m w; exact le_rfl]

private lemma markovProb_zero {X : Type} [DecidableEq X] (α : W9 →* Equiv.Perm X)
    (μ : ExpTailSymmetricLaw) (x y : X) :
    markovProb α μ 0 x y = if x = y then 1 else 0 := by
  unfold markovProb
  simp only [finWalkPos, inv_one, map_one, Equiv.Perm.coe_one, id_eq, probN,
    Finset.univ_eq_empty, Finset.prod_empty]
  rw [tsum_fintype, Fintype.sum_unique]

private lemma finWalkPos_cons {t : ℕ} (g : W9) (w' : Fin t → W9) :
    ∀ r : ℕ, r ≤ t → finWalkPos (Fin.cons g w') (r + 1) = g * finWalkPos w' r := by
  intro r
  induction r with
  | zero =>
    intro _
    simp [finWalkPos]
  | succ r ih =>
    intro hr
    have hr' : r < t := Nat.lt_of_succ_le hr
    have hr1 : r + 1 < t + 1 := Nat.succ_lt_succ hr'
    rw [finWalkPos, dif_pos hr1, ih (Nat.le_of_lt hr')]
    conv_rhs => rw [finWalkPos, dif_pos hr']
    rw [mul_assoc]
    rfl

private lemma finWalkPos_append {t m : ℕ} (pre : Fin t → W9) (suf : Fin m → W9) :
    (∀ r : ℕ, r ≤ t →
      finWalkPos (Fin.append pre suf ∘ finCongr (add_comm m t)) r = finWalkPos pre r) ∧
    (∀ r : ℕ, r ≤ m →
      finWalkPos (Fin.append pre suf ∘ finCongr (add_comm m t)) (t + r) =
        finWalkPos pre t * finWalkPos suf r) := by
  have h1 : ∀ r : ℕ, r ≤ t →
      finWalkPos (Fin.append pre suf ∘ finCongr (add_comm m t)) r = finWalkPos pre r := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      have hr' : r < t := Nat.lt_of_succ_le hr
      have hrt : r < m + t := by omega
      simp only [finWalkPos, dif_pos hr', dif_pos hrt, Function.comp_apply]
      rw [ih (Nat.le_of_lt hr')]
      congr 1
      have hadd : finCongr (add_comm m t) ⟨r, hrt⟩ = Fin.castAdd m ⟨r, hr'⟩ := by
        ext; rfl
      rw [hadd, Fin.append_left]
  refine ⟨h1, ?_⟩
  intro r
  induction r with
  | zero =>
    intro _
    simp [finWalkPos, h1 t le_rfl]
  | succ r ih =>
    intro hr
    have hr' : r < m := Nat.lt_of_succ_le hr
    have htr : t + r < m + t := by omega
    rw [← Nat.add_assoc]
    simp only [finWalkPos, dif_pos hr', dif_pos htr, Function.comp_apply]
    rw [ih (Nat.le_of_lt hr'), mul_assoc]
    congr 1
    have hnat : finCongr (add_comm m t) ⟨t + r, htr⟩ = Fin.natAdd t ⟨r, hr'⟩ := by
      ext; rfl
    rw [hnat, Fin.append_right]

private lemma finWalkPos_split_mul {n : ℕ} (w : Fin n → W9) (s t : ℕ) (hst : s ≤ t) (ht : t ≤ n) :
    finWalkPos w t = finWalkPos w s *
      finWalkPos (fun k : Fin (t - s) => w ⟨s + k.val, by omega⟩) (t - s) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  have hsub : s + d - s = d := Nat.add_sub_cancel_left s d
  suffices ∀ r : ℕ, (hr : r ≤ d) →
      finWalkPos w (s + r) = finWalkPos w s *
        finWalkPos (fun k : Fin (s + d - s) => w ⟨s + k.val, by omega⟩) r by
    simpa [hsub] using this d le_rfl
  intro r
  induction r with
  | zero => intro _; simp [finWalkPos]
  | succ r ih =>
    intro hr
    have hr' : r < d := Nat.lt_of_succ_le hr
    have hsr : s + r < n := by omega
    have hrc : r < s + d - s := by omega
    rw [← Nat.add_assoc]
    simp only [finWalkPos, dif_pos hsr, dif_pos hrc]
    rw [ih (Nat.le_of_lt hr'), mul_assoc]

private lemma finWalkPos_revInv {t : ℕ} (w : Fin t → W9) :
    ∀ r : ℕ, (hr : r ≤ t) →
      (finWalkPos (fun k : Fin t => (w ⟨t - 1 - k.val, by omega⟩)⁻¹) r)⁻¹ =
        finWalkPos (fun k : Fin r => w ⟨t - r + k.val, by omega⟩) r := by
  intro r
  induction r with
  | zero => intro _; simp [finWalkPos]
  | succ r ih =>
    intro hr
    have hr' : r < t := Nat.lt_of_succ_le hr
    conv_lhs => rw [finWalkPos, dif_pos hr']
    rw [mul_inv_rev, inv_inv, ih (Nat.le_of_lt hr')]
    have hcons : (fun k : Fin (r + 1) => w ⟨t - (r + 1) + k.val, by omega⟩) =
        Fin.cons (w ⟨t - 1 - r, by omega⟩) (fun k : Fin r => w ⟨t - r + k.val, by omega⟩) := by
      funext k
      cases k using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.val_zero, add_zero]
        congr 1; apply Fin.ext; dsimp; omega
      | succ j =>
        simp only [Fin.cons_succ, Fin.val_succ]
        congr 1; apply Fin.ext; dsimp; omega
    rw [hcons, finWalkPos_cons _ _ r le_rfl]

private lemma markovProb_succ {X : Type} [DecidableEq X] (α : W9 →* Equiv.Perm X)
    (μ : ExpTailSymmetricLaw) (t : ℕ) (x y : X) :
    markovProb α μ (t + 1) x y = ∑' g : W9, μ.prob g * markovProb α μ t (α g x) y := by
  let e : (W9 × (Fin t → W9)) ≃ (Fin (t + 1) → W9) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun w => (w 0, fun i => w i.succ)
      left_inv := fun ⟨g, w'⟩ => by ext <;> simp
      right_inv := fun w => by
        funext i
        cases i using Fin.cases <;> simp }
  have he_apply : ∀ p : W9 × (Fin t → W9), e p = Fin.cons p.1 p.2 := fun _ => rfl
  have hprob : ∀ p : W9 × (Fin t → W9), probN μ (t + 1) (e p) = μ.prob p.1 * probN μ t p.2 := by
    intro p
    rw [he_apply, probN, Fin.prod_univ_succ]
    simp [probN]
  have hpos : ∀ p : W9 × (Fin t → W9),
      α (finWalkPos (e p) (t + 1))⁻¹ x = α (finWalkPos p.2 t)⁻¹ (α p.1⁻¹ x) := by
    intro p
    rw [he_apply, finWalkPos_cons p.1 p.2 t le_rfl, mul_inv_rev, map_mul, Equiv.Perm.mul_apply]
  unfold markovProb
  rw [← e.tsum_eq]
  have hS : Summable (fun p : W9 × (Fin t → W9) =>
      if α (finWalkPos (e p) (t + 1))⁻¹ x = y then probN μ (t + 1) (e p) else 0) := by
    refine Summable.of_nonneg_of_le
      (fun p => by split_ifs <;> [exact probN_nonneg μ (t + 1) (e p); exact le_rfl])
      (fun p => by split_ifs <;> [exact le_rfl; exact probN_nonneg μ (t + 1) (e p)])
      (e.summable_iff.mpr (probN_summable μ (t + 1)))
  rw [(summable_tsum_prod_nonneg (f := fun g w' =>
      if α (finWalkPos (e (g, w')) (t + 1))⁻¹ x = y then probN μ (t + 1) (e (g, w')) else 0)
    (fun g w' => by split_ifs <;> [exact probN_nonneg μ (t + 1) (e (g, w')); exact le_rfl]) hS).2.2]
  have hinv_eq : (∑' g : W9, ∑' w' : Fin t → W9,
      if α (finWalkPos (e (g, w')) (t + 1))⁻¹ x = y then probN μ (t + 1) (e (g, w')) else 0) =
      ∑' g : W9, μ.prob g * markovProb α μ t (α g⁻¹ x) y := by
    refine tsum_congr fun g => ?_
    unfold markovProb
    rw [← tsum_mul_left]
    refine tsum_congr fun w' => ?_
    rw [hpos (g, w'), hprob (g, w')]
    split_ifs <;> ring
  rw [hinv_eq]
  rw [← (Equiv.inv W9).tsum_eq (fun g => μ.prob g * ∑' w : Fin t → W9, if α (finWalkPos w t)⁻¹ (α g x) = y then probN μ t w else 0)]
  refine tsum_congr fun g => ?_
  simp only [Equiv.inv_apply, μ.symm g, markovProb]

private lemma markovProb_tsum_left {X : Type} [Countable X] [DecidableEq X]
    (α : W9 →* Equiv.Perm X) (μ : ExpTailSymmetricLaw) (t : ℕ) (y : X) :
    Summable (fun x : X => markovProb α μ t x y) ∧
    (∑' x : X, markovProb α μ t x y) = 1 := by
  let f : (Fin t → W9) → X → ℝ := fun w x =>
    if α (finWalkPos w t)⁻¹ x = y then probN μ t w else 0
  have hf0 : ∀ w x, 0 ≤ f w x := fun w x => by
    dsimp only [f]; split_ifs <;> [exact probN_nonneg μ t w; exact le_rfl]
  have hinner : ∀ w, Summable (fun x => f w x) ∧ (∑' x, f w x) = probN μ t w := by
    intro w
    have hiff : ∀ x : X, (α (finWalkPos w t)⁻¹ x = y) ↔ (x = α (finWalkPos w t) y) := by
      intro x
      constructor
      · intro h; rw [← h, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      · intro h; rw [h, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    have heq : (fun x => f w x) = (fun x => if x = α (finWalkPos w t) y then probN μ t w else 0) := by
      ext x; simp only [f, hiff]
    rw [heq]
    refine ⟨summable_of_ne_finset_zero (s := {α (finWalkPos w t) y}) (fun x hx => by
      simp [Finset.mem_singleton.not.mp hx]), ?_⟩
    rw [tsum_eq_single (α (finWalkPos w t) y) (fun x hx => if_neg hx)]
    simp
  have houter : Summable (fun w => ∑' x, f w x) := by
    simp_rw [(hinner _).2]
    exact probN_summable μ t
  have hprod : Summable (fun p : (Fin t → W9) × X => f p.1 p.2) :=
    summable_prod_of_iterated_nonneg hf0 (fun w => (hinner w).1) houter
  have hprod' : Summable (fun p : X × (Fin t → W9) => f p.2 p.1) :=
    (Equiv.prodComm X (Fin t → W9)).summable_iff.mpr hprod
  have hsplit := summable_tsum_prod_nonneg (fun x w => hf0 w x) hprod'
  refine ⟨hsplit.2.1, ?_⟩
  change (∑' x, ∑' w, f w x) = 1
  rw [tsum_swap_nonneg (fun x w => hf0 w x) hprod']
  simp_rw [(hinner _).2]
  exact probN_tsum μ t

private lemma expected_range_eq_sum_nonReturn {X : Type} [DecidableEq X]
    (α : W9 →* Equiv.Perm X) (μ : ExpTailSymmetricLaw) (y₀ : X) (n : ℕ) :
    ∫ ω, ((Finset.image (fun t : Fin n => α (walkPos ω t.val) y₀) Finset.univ).card : ℝ)
      ∂(pathMeasure μ) = ∑ m ∈ Finset.range n, nonReturnProb α μ y₀ m := by
  let F : (Fin n → W9) → ℝ := fun w =>
    ((Finset.image (fun t : Fin n => α (finWalkPos w t.val) y₀) Finset.univ).card : ℝ)
  have hEq : (fun ω : ℕ → W9 =>
      ((Finset.image (fun t : Fin n => α (walkPos ω t.val) y₀) Finset.univ).card : ℝ)) =
      (fun ω => F (fun i : Fin n => ω i.val)) := by
    ext ω
    dsimp only [F]
    congr 2
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨t, rfl⟩ <;> exact ⟨t, by rw [finWalkPos_eq_walkPos ω t.val t.isLt.le]⟩
  rw [hEq, pathMeasure_integral_fin F (fun _ => Nat.cast_nonneg _) (n : ℝ) (fun w => by
    dsimp only [F]
    exact_mod_cast (Finset.card_image_le.trans (by simp)))]
  -- Decompose cardinality by first visit time `t : Fin n`
  have hcard_first : ∀ w : Fin n → W9,
      F w = ∑ t : Fin n,
        if ∀ s : Fin t.val, α (finWalkPos w s.val) y₀ ≠ α (finWalkPos w t.val) y₀ then (1 : ℝ) else 0 := by
    intro w
    dsimp only [F]
    let g : Fin n → X := fun t => α (finWalkPos w t.val) y₀
    let firstSet : Finset (Fin n) := Finset.univ.filter (fun t => ∀ s : Fin t.val, g ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩ ≠ g t)
    have hbij : (Finset.image g Finset.univ).card = firstSet.card := by
      symm
      refine Finset.card_bij (fun t _ => g t) ?_ ?_ ?_
      · intro t _; exact Finset.mem_image_of_mem g (Finset.mem_univ t)
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 := (Finset.mem_filter.mp ht₁).2
        have h2 := (Finset.mem_filter.mp ht₂).2
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact h2 ⟨t₁.val, hlt⟩ heq
        · exact h1 ⟨t₂.val, hgt⟩ heq.symm
      · intro y hy
        obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp hy
        let P : ℕ → Prop := fun k => ∃ hk : k < n, g ⟨k, hk⟩ = g t₀
        have hP : ∃ k, P k := ⟨t₀.val, t₀.isLt, rfl⟩
        classical
        let m := Nat.find hP
        obtain ⟨hm_lt, hm_eq⟩ := Nat.find_spec hP
        refine ⟨⟨m, hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hm_eq⟩
        intro s hs
        have hmin := Nat.find_min hP s.isLt
        exact hmin ⟨Nat.lt_trans s.isLt hm_lt, hs.trans hm_eq⟩
    rw [hbij]
    have hcast : (firstSet.card : ℝ) = ∑ t : Fin n, if ∀ s : Fin t.val, g ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩ ≠ g t then (1 : ℝ) else 0 := by
      simp [firstSet, Finset.sum_boole]
    exact hcast
  simp_rw [hcard_first, Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun t _ => Summable.of_nonneg_of_le
    (fun w => by split_ifs <;> [linarith [probN_nonneg μ n w]; linarith])
    (fun w => by
      split_ifs
      · rw [mul_one]
      · rw [mul_zero]; exact probN_nonneg μ n w)
    (probN_summable μ n))]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  -- Marginalize out coordinates `≥ t.val` and apply reverse-inverse symmetry on `Fin t.val`
  let m := n - t.val
  have htm : t.val + m = n := Nat.add_sub_of_le t.isLt.le
  let splitEquiv : (Fin t.val → W9) × (Fin m → W9) ≃ (Fin n → W9) :=
    { toFun := fun p => Fin.append p.1 p.2 ∘ finCongr htm.symm
      invFun := fun w => (fun i => w ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩,
                          fun j => w ⟨t.val + j.val, by omega⟩)
      left_inv := fun ⟨p1, p2⟩ => by
        ext i
        · simp only [Function.comp_apply]
          have : finCongr htm.symm ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩ = Fin.castAdd m i := by ext; rfl
          rw [this, Fin.append_left]
        · simp only [Function.comp_apply]
          have : finCongr htm.symm ⟨t.val + i.val, by omega⟩ = Fin.natAdd t.val i := by ext; rfl
          rw [this, Fin.append_right]
      right_inv := fun w => by
        funext k
        simp only [Function.comp_apply]
        by_cases hk : k.val < t.val
        · have : finCongr htm.symm k = Fin.castAdd m ⟨k.val, hk⟩ := by ext; rfl
          rw [this, Fin.append_left]
        · have : finCongr htm.symm k = Fin.natAdd t.val ⟨k.val - t.val, by omega⟩ := by
            ext; simp; omega
          rw [this, Fin.append_right]
          congr 1; apply Fin.ext; dsimp; omega }
  have hprob_split : ∀ p : (Fin t.val → W9) × (Fin m → W9),
      probN μ n (splitEquiv p) = probN μ t.val p.1 * probN μ m p.2 := by
    intro ⟨p1, p2⟩
    unfold probN
    change (∏ k : Fin n, μ.prob (Fin.append p1 p2 (finCongr htm.symm k))) = _
    rw [(finCongr htm.symm).prod_comp (fun x => μ.prob (Fin.append p1 p2 x))]
    rw [Fin.prod_univ_add]
    simp [Fin.append_left, Fin.append_right]
  have hpos_split : ∀ p : (Fin t.val → W9) × (Fin m → W9), ∀ r : ℕ, r ≤ t.val →
      finWalkPos (splitEquiv p) r = finWalkPos p.1 r := by
    intro ⟨p1, p2⟩ r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      have hr' : r < t.val := Nat.lt_of_succ_le hr
      have hrn : r < n := Nat.lt_trans hr' t.isLt
      simp only [finWalkPos, dif_pos hr', dif_pos hrn]
      rw [ih (Nat.le_of_lt hr')]
      congr 1
      change Fin.append p1 p2 (finCongr htm.symm ⟨r, hrn⟩) = p1 ⟨r, hr'⟩
      have : finCongr htm.symm ⟨r, hrn⟩ = Fin.castAdd m ⟨r, hr'⟩ := by ext; rfl
      rw [this, Fin.append_left]
  rw [← splitEquiv.tsum_eq]
  have hS_prod : Summable (fun p : (Fin t.val → W9) × (Fin m → W9) =>
      probN μ n (splitEquiv p) *
        if ∀ s : Fin t.val, α (finWalkPos (splitEquiv p) s.val) y₀ ≠ α (finWalkPos (splitEquiv p) t.val) y₀
        then (1 : ℝ) else 0) :=
    Summable.of_nonneg_of_le
      (fun p => mul_nonneg (probN_nonneg μ n _) (by split_ifs <;> linarith))
      (fun p => by
        dsimp only [Function.comp_apply]
        split_ifs
        · rw [mul_one]
        · rw [mul_zero]; exact probN_nonneg μ n _)
      (splitEquiv.summable_iff.mpr (probN_summable μ n))
  rw [(summable_tsum_prod_nonneg (f := fun p1 p2 =>
      probN μ n (splitEquiv (p1, p2)) *
        if ∀ s : Fin t.val, α (finWalkPos (splitEquiv (p1, p2)) s.val) y₀ ≠ α (finWalkPos (splitEquiv (p1, p2)) t.val) y₀
        then (1 : ℝ) else 0)
    (fun p1 p2 => mul_nonneg (probN_nonneg μ n _) (by split_ifs <;> linarith)) hS_prod).2.2]
  have hmarg : (∑' p1 : Fin t.val → W9, ∑' p2 : Fin m → W9,
      probN μ n (splitEquiv (p1, p2)) *
        if ∀ s : Fin t.val, α (finWalkPos (splitEquiv (p1, p2)) s.val) y₀ ≠ α (finWalkPos (splitEquiv (p1, p2)) t.val) y₀
        then (1 : ℝ) else 0) =
      ∑' p1 : Fin t.val → W9,
        if ∀ s : Fin t.val, α (finWalkPos p1 s.val) y₀ ≠ α (finWalkPos p1 t.val) y₀
        then probN μ t.val p1 else 0 := by
    refine tsum_congr fun p1 => ?_
    have hcond : ∀ p2, (∀ s : Fin t.val, α (finWalkPos (splitEquiv (p1, p2)) s.val) y₀ ≠
          α (finWalkPos (splitEquiv (p1, p2)) t.val) y₀) ↔
        (∀ s : Fin t.val, α (finWalkPos p1 s.val) y₀ ≠ α (finWalkPos p1 t.val) y₀) := by
      intro p2
      refine forall_congr' fun s => ?_
      rw [hpos_split (p1, p2) s.val s.isLt.le, hpos_split (p1, p2) t.val le_rfl]
    simp_rw [hprob_split (p1, _), hcond]
    by_cases hc : ∀ s : Fin t.val, α (finWalkPos p1 s.val) y₀ ≠ α (finWalkPos p1 t.val) y₀
    · simp only [if_pos hc, mul_one, tsum_mul_left, probN_tsum μ m]
    · simp [hc]
  rw [hmarg]
  -- Apply reverse-inverse bijection `revInv` on `Fin t.val → W9`
  let revIdx : Fin t.val ≃ Fin t.val :=
    { toFun := fun k => ⟨t.val - 1 - k.val, by omega⟩
      invFun := fun k => ⟨t.val - 1 - k.val, by omega⟩
      left_inv := fun k => by ext; dsimp; omega
      right_inv := fun k => by ext; dsimp; omega }
  let revInv : (Fin t.val → W9) ≃ (Fin t.val → W9) :=
    { toFun := fun p k => (p (revIdx k))⁻¹
      invFun := fun p k => (p (revIdx k))⁻¹
      left_inv := fun p => by funext k; simp [revIdx]; congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun p => by funext k; simp [revIdx]; congr 1; apply Fin.ext; dsimp; omega }
  have hprob_rev : ∀ p : Fin t.val → W9, probN μ t.val (revInv p) = probN μ t.val p := by
    intro p
    unfold probN
    simp_rw [revInv, Equiv.coe_fn_mk, μ.symm]
    exact revIdx.prod_comp (fun k => μ.prob (p k))
  unfold nonReturnProb
  conv_rhs => rw [← revInv.tsum_eq]
  refine tsum_congr fun p => ?_
  rw [hprob_rev p]
  have hsub_eq : ∀ (a b : ℕ) (h : a = b) (f₁ : Fin a → W9) (f₂ : Fin b → W9),
      (∀ (i : ℕ) (ha : i < a) (hb : i < b), f₁ ⟨i, ha⟩ = f₂ ⟨i, hb⟩) →
      finWalkPos f₁ a = finWalkPos f₂ b := by
    intro a b h
    subst h
    intro f₁ f₂ hf
    congr 1
    funext i
    exact hf i.val i.isLt i.isLt
  have hiff : (∀ s : Fin t.val, α (finWalkPos p s.val) y₀ ≠ α (finWalkPos p t.val) y₀) ↔
      (∀ r : Fin t.val, α (finWalkPos (revInv p) (r.val + 1))⁻¹ y₀ ≠ y₀) := by
    constructor
    · intro h r
      have hr : r.val + 1 ≤ t.val := r.isLt
      have hrev := finWalkPos_revInv p (r.val + 1) hr
      change α (finWalkPos (fun k : Fin t.val => (p ⟨t.val - 1 - k.val, by omega⟩)⁻¹) (r.val + 1))⁻¹ y₀ ≠ y₀
      rw [hrev]
      let s : Fin t.val := ⟨t.val - (r.val + 1), by omega⟩
      have hmul := finWalkPos_split_mul p s.val t.val s.isLt.le le_rfl
      have hsub : t.val - s.val = r.val + 1 := by simp [s]; omega
      have hne := h s
      intro heq
      apply hne
      rw [hmul, map_mul, Equiv.Perm.mul_apply]
      have harg : finWalkPos (fun k : Fin (t.val - s.val) => p ⟨s.val + k.val, by omega⟩) (t.val - s.val) =
          finWalkPos (fun k : Fin (r.val + 1) => p ⟨t.val - (r.val + 1) + k.val, by omega⟩) (r.val + 1) :=
        hsub_eq _ _ hsub _ _ (fun i _ _ => by congr 1)
      rw [harg, heq]
    · intro h s
      let r : Fin t.val := ⟨t.val - 1 - s.val, by omega⟩
      have hr_eq : t.val - s.val = r.val + 1 := by simp [r]; omega
      have hne := h r
      have hrev := finWalkPos_revInv p (r.val + 1) r.isLt
      change α (finWalkPos (fun k : Fin t.val => (p ⟨t.val - 1 - k.val, by omega⟩)⁻¹) (r.val + 1))⁻¹ y₀ ≠ y₀ at hne
      rw [hrev] at hne
      have hmul := finWalkPos_split_mul p s.val t.val s.isLt.le le_rfl
      intro heq
      apply hne
      rw [hmul, map_mul, Equiv.Perm.mul_apply] at heq
      have hcancel := (α (finWalkPos p s.val)).injective heq
      have harg : finWalkPos (fun k : Fin (t.val - s.val) => p ⟨s.val + k.val, by omega⟩) (t.val - s.val) =
          finWalkPos (fun k : Fin (r.val + 1) => p ⟨t.val - (r.val + 1) + k.val, by omega⟩) (r.val + 1) :=
        hsub_eq _ _ hr_eq _ _ (fun i _ _ => by congr 1; apply Fin.ext; dsimp [r]; omega)
      rw [← harg]
      exact hcancel.symm
  by_cases hc : ∀ s : Fin t.val, α (finWalkPos p s.val) y₀ ≠ α (finWalkPos p t.val) y₀
  · have hc' := hiff.mp hc
    rw [if_pos hc, if_pos hc']
  · have hc' : ¬(∀ r : Fin t.val, α (finWalkPos (revInv p) (r.val + 1))⁻¹ y₀ ≠ y₀) :=
      fun h => hc (hiff.mpr h)
    rw [if_neg hc, if_neg hc']

private lemma last_visit_identity {X : Type} [DecidableEq X]
    (α : W9 →* Equiv.Perm X) (μ : ExpTailSymmetricLaw) (y₀ : X) (k : ℕ) :
    ∑ t ∈ Finset.range (k + 1),
      markovProb α μ t y₀ y₀ * nonReturnProb α μ y₀ (k - t) = 1 := by
  let lastT : (Fin k → W9) → Fin (k + 1) := fun w =>
    have hne : (Finset.univ.filter (fun t : Fin (k + 1) => α (finWalkPos w t.val)⁻¹ y₀ = y₀)).Nonempty :=
      ⟨⟨0, Nat.zero_lt_succ k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [finWalkPos]⟩⟩
    (Finset.univ.filter (fun t : Fin (k + 1) => α (finWalkPos w t.val)⁻¹ y₀ = y₀)).max' hne
  have hpart : ∀ w : Fin k → W9,
      probN μ k w = ∑ t : Fin (k + 1), if lastT w = t then probN μ k w else 0 := by
    intro w
    rw [Finset.sum_ite_eq]
    simp
  have h1 : (1 : ℝ) = ∑ t : Fin (k + 1),
      ∑' w : Fin k → W9, if lastT w = t then probN μ k w else 0 := by
    rw [← probN_tsum μ k]
    have hrew : (∑' w : Fin k → W9, probN μ k w) =
        ∑' w : Fin k → W9, ∑ t : Fin (k + 1), if lastT w = t then probN μ k w else 0 :=
      tsum_congr hpart
    rw [hrew]
    exact Summable.tsum_finsetSum fun t _ =>
      Summable.of_nonneg_of_le (fun w => by split_ifs <;> [exact probN_nonneg μ k w; exact le_rfl])
        (fun w => by split_ifs <;> [exact le_rfl; exact probN_nonneg μ k w]) (probN_summable μ k)
  rw [h1, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  let m := k - t.val
  have htm : t.val + m = k := Nat.add_sub_of_le (Nat.le_of_lt_succ t.isLt)
  let splitEquiv : (Fin t.val → W9) × (Fin m → W9) ≃ (Fin k → W9) :=
    { toFun := fun p => Fin.append p.1 p.2 ∘ finCongr htm.symm
      invFun := fun w => (fun i => w ⟨i.val, by omega⟩, fun j => w ⟨t.val + j.val, by omega⟩)
      left_inv := fun ⟨p1, p2⟩ => by
        ext i
        · simp only [Function.comp_apply]
          have : finCongr htm.symm ⟨i.val, by omega⟩ = Fin.castAdd m i := by ext; rfl
          rw [this, Fin.append_left]
        · simp only [Function.comp_apply]
          have : finCongr htm.symm ⟨t.val + i.val, by omega⟩ = Fin.natAdd t.val i := by ext; rfl
          rw [this, Fin.append_right]
      right_inv := fun w => by
        funext idx
        simp only [Function.comp_apply]
        by_cases hidx : idx.val < t.val
        · have : finCongr htm.symm idx = Fin.castAdd m ⟨idx.val, hidx⟩ := by ext; rfl
          rw [this, Fin.append_left]
        · have : finCongr htm.symm idx = Fin.natAdd t.val ⟨idx.val - t.val, by omega⟩ := by
            ext; simp; omega
          rw [this, Fin.append_right]
          congr 1; apply Fin.ext; dsimp; omega }
  have hprob_split : ∀ p : (Fin t.val → W9) × (Fin m → W9),
      probN μ k (splitEquiv p) = probN μ t.val p.1 * probN μ m p.2 := by
    intro ⟨p1, p2⟩
    unfold probN
    change (∏ i : Fin k, μ.prob (Fin.append p1 p2 (finCongr htm.symm i))) = _
    rw [(finCongr htm.symm).prod_comp (fun x => μ.prob (Fin.append p1 p2 x))]
    rw [Fin.prod_univ_add]
    simp [Fin.append_left, Fin.append_right]
  have hpos_pre : ∀ p : (Fin t.val → W9) × (Fin m → W9), ∀ r : ℕ, r ≤ t.val →
      finWalkPos (splitEquiv p) r = finWalkPos p.1 r := by
    intro ⟨p1, p2⟩ r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      have hr' : r < t.val := Nat.lt_of_succ_le hr
      have hrk : r < k := by omega
      simp only [finWalkPos, dif_pos hr', dif_pos hrk]
      rw [ih (Nat.le_of_lt hr')]
      congr 1
      change Fin.append p1 p2 (finCongr htm.symm ⟨r, hrk⟩) = p1 ⟨r, hr'⟩
      have : finCongr htm.symm ⟨r, hrk⟩ = Fin.castAdd m ⟨r, hr'⟩ := by ext; rfl
      rw [this, Fin.append_left]
  have hpos_suf : ∀ p : (Fin t.val → W9) × (Fin m → W9), ∀ r : ℕ, r ≤ m →
      finWalkPos (splitEquiv p) (t.val + r) = finWalkPos p.1 t.val * finWalkPos p.2 r := by
    intro ⟨p1, p2⟩ r hr
    induction r with
    | zero => simp [finWalkPos, hpos_pre (p1, p2) t.val le_rfl]
    | succ r ih =>
      have hr' : r < m := Nat.lt_of_succ_le hr
      have htrk : t.val + r < k := by omega
      rw [← Nat.add_assoc]
      simp only [finWalkPos, dif_pos hr', dif_pos htrk]
      rw [ih (Nat.le_of_lt hr'), mul_assoc]
      congr 2
      change Fin.append p1 p2 (finCongr htm.symm ⟨t.val + r, htrk⟩) = p2 ⟨r, hr'⟩
      have : finCongr htm.symm ⟨t.val + r, htrk⟩ = Fin.natAdd t.val ⟨r, hr'⟩ := by ext; rfl
      rw [this, Fin.append_right]
  have hcond : ∀ p : (Fin t.val → W9) × (Fin m → W9),
      (lastT (splitEquiv p) = t) ↔
        (α (finWalkPos p.1 t.val)⁻¹ y₀ = y₀ ∧
         ∀ r : Fin m, α (finWalkPos p.2 (r.val + 1))⁻¹ y₀ ≠ y₀) := by
    intro p
    let S := Finset.univ.filter (fun s : Fin (k + 1) => α (finWalkPos (splitEquiv p) s.val)⁻¹ y₀ = y₀)
    have hmem_t : (t ∈ S) ↔ α (finWalkPos p.1 t.val)⁻¹ y₀ = y₀ := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hpos_pre p t.val le_rfl]
    constructor
    · intro hmax
      have ht_in : t ∈ S := by
        rw [← hmax]
        exact Finset.max'_mem S _
      refine ⟨hmem_t.mp ht_in, ?_⟩
      intro r heq
      let s : Fin (k + 1) := ⟨t.val + (r.val + 1), by omega⟩
      have hs_in : s ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, s]
        rw [hpos_suf p (r.val + 1) r.isLt, mul_inv_rev, map_mul, Equiv.Perm.mul_apply,
          hmem_t.mp ht_in, heq]
      have hle : s ≤ lastT (splitEquiv p) := Finset.le_max' S s hs_in
      rw [hmax] at hle
      have : s.val ≤ t.val := hle
      simp only [s] at this
      omega
    · rintro ⟨ht_eq, hsuf⟩
      have ht_in : t ∈ S := hmem_t.mpr ht_eq
      apply le_antisymm
      · refine Finset.max'_le S _ t fun s hs => ?_
        by_contra hgt
        have hlt : t.val < s.val := Nat.lt_of_not_ge hgt
        let r : Fin m := ⟨s.val - t.val - 1, by omega⟩
        have hs_val : s.val = t.val + (r.val + 1) := by simp [r]; omega
        have hs_eq := (Finset.mem_filter.mp hs).2
        rw [hs_val, hpos_suf p (r.val + 1) r.isLt, mul_inv_rev, map_mul,
          Equiv.Perm.mul_apply, ht_eq] at hs_eq
        exact hsuf r hs_eq
      · exact Finset.le_max' S t ht_in
  rw [← splitEquiv.tsum_eq]
  have hS : Summable (fun p : (Fin t.val → W9) × (Fin m → W9) =>
      if lastT (splitEquiv p) = t then probN μ k (splitEquiv p) else 0) :=
    Summable.of_nonneg_of_le
      (fun p => by split_ifs <;> [exact probN_nonneg μ k _; exact le_rfl])
      (fun p => by split_ifs <;> [exact le_rfl; exact probN_nonneg μ k _])
      (splitEquiv.summable_iff.mpr (probN_summable μ k))
  rw [(summable_tsum_prod_nonneg (f := fun p1 p2 =>
      if lastT (splitEquiv (p1, p2)) = t then probN μ k (splitEquiv (p1, p2)) else 0)
    (fun p1 p2 => by split_ifs <;> [exact probN_nonneg μ k _; exact le_rfl]) hS).2.2]
  symm
  unfold markovProb nonReturnProb
  rw [← tsum_mul_right]
  refine tsum_congr fun p1 => ?_
  by_cases h1 : α (finWalkPos p1 t.val)⁻¹ y₀ = y₀
  · rw [if_pos h1, ← tsum_mul_left]
    refine tsum_congr fun p2 => ?_
    rw [hprob_split (p1, p2)]
    by_cases h2 : ∀ r : Fin m, α (finWalkPos p2 (r.val + 1))⁻¹ y₀ ≠ y₀
    · rw [if_pos h2, if_pos ((hcond (p1, p2)).mpr ⟨h1, h2⟩)]
    · rw [if_neg h2, mul_zero, if_neg (fun h => h2 ((hcond (p1, p2)).mp h).2)]
  · rw [if_neg h1, zero_mul]
    symm
    have hzero : (fun p2 : Fin m → W9 =>
        if lastT (splitEquiv (p1, p2)) = t then probN μ k (splitEquiv (p1, p2)) else 0) =
        fun _ => (0 : ℝ) := by
      funext p2
      exact if_neg (fun h => h1 ((hcond (p1, p2)).mp h).1)
    rw [hzero, tsum_zero]

/-! ### Part 3: Green function, resolvent equation, and variational lower bound -/

private def greenFn {X : Type} [DecidableEq X] (α : W9 →* Equiv.Perm X)
    (μ : ExpTailSymmetricLaw) (z : ℝ) (x y : X) : ℝ :=
  ∑' t : ℕ, z ^ t * markovProb α μ t x y

private lemma greenFn_term_summable {X : Type} [DecidableEq X] (α : W9 →* Equiv.Perm X)
    (μ : ExpTailSymmetricLaw) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (x y : X) :
    Summable (fun t : ℕ => z ^ t * markovProb α μ t x y) :=
  Summable.of_nonneg_of_le
    (fun t => mul_nonneg (pow_nonneg hz0 t) (markovProb_nonneg α μ t x y))
    (fun t => by
      calc z ^ t * markovProb α μ t x y
          ≤ z ^ t * 1 := mul_le_mul_of_nonneg_left (markovProb_le_one α μ t x y) (pow_nonneg hz0 t)
        _ = z ^ t := mul_one _)
    (summable_geometric_of_lt_one hz0 hz1)

private lemma greenFn_nonneg {X : Type} [DecidableEq X] (α : W9 →* Equiv.Perm X)
    (μ : ExpTailSymmetricLaw) {z : ℝ} (hz0 : 0 ≤ z) (x y : X) :
    0 ≤ greenFn α μ z x y :=
  tsum_nonneg fun t => mul_nonneg (pow_nonneg hz0 t) (markovProb_nonneg α μ t x y)

private lemma greenFn_le_inv {X : Type} [DecidableEq X] (α : W9 →* Equiv.Perm X)
    (μ : ExpTailSymmetricLaw) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (x y : X) :
    greenFn α μ z x y ≤ (1 - z)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hz0 hz1]
  exact (greenFn_term_summable α μ hz0 hz1 x y).tsum_le_tsum
    (fun t => by
      calc z ^ t * markovProb α μ t x y
          ≤ z ^ t * 1 := mul_le_mul_of_nonneg_left (markovProb_le_one α μ t x y) (pow_nonneg hz0 t)
        _ = z ^ t := mul_one _)
    (summable_geometric_of_lt_one hz0 hz1)

private lemma one_le_greenFn_diag {X : Type} [DecidableEq X] (α : W9 →* Equiv.Perm X)
    (μ : ExpTailSymmetricLaw) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (y₀ : X) :
    1 ≤ greenFn α μ z y₀ y₀ := by
  have h0 : z ^ 0 * markovProb α μ 0 y₀ y₀ = 1 := by
    simp [markovProb_zero]
  rw [← h0]
  exact (greenFn_term_summable α μ hz0 hz1 y₀ y₀).le_tsum 0
    (fun t _ => mul_nonneg (pow_nonneg hz0 t) (markovProb_nonneg α μ t y₀ y₀))

private lemma greenFn_summable_left {X : Type} [Countable X] [DecidableEq X]
    (α : W9 →* Equiv.Perm X) (μ : ExpTailSymmetricLaw) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (y₀ : X) :
    Summable (fun x : X => greenFn α μ z x y₀) := by
  let f : ℕ → X → ℝ := fun t x => z ^ t * markovProb α μ t x y₀
  have hf0 : ∀ t x, 0 ≤ f t x := fun t x =>
    mul_nonneg (pow_nonneg hz0 t) (markovProb_nonneg α μ t x y₀)
  have hinner : ∀ t, Summable (fun x => f t x) ∧ (∑' x, f t x) = z ^ t := by
    intro t
    have hm := markovProb_tsum_left α μ t y₀
    refine ⟨hm.1.mul_left _, ?_⟩
    rw [tsum_mul_left, hm.2, mul_one]
  have houter : Summable (fun t => ∑' x, f t x) := by
    simp_rw [(hinner _).2]
    exact summable_geometric_of_lt_one hz0 hz1
  have hprod := summable_prod_of_iterated_nonneg hf0 (fun t => (hinner t).1) houter
  have hprod' : Summable (fun p : X × ℕ => f p.2 p.1) :=
    (Equiv.prodComm X ℕ).summable_iff.mpr hprod
  exact (summable_tsum_prod_nonneg (fun x t => hf0 t x) hprod').2.1

private lemma greenFn_mul_nonReturn_le {X : Type} [DecidableEq X]
    (α : W9 →* Equiv.Perm X) (μ : ExpTailSymmetricLaw) (y₀ : X)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (n : ℕ) :
    greenFn α μ z y₀ y₀ * (∑ m ∈ Finset.range n, z ^ m * nonReturnProb α μ y₀ m) ≤ (1 - z)⁻¹ := by
  have hS := greenFn_term_summable α μ hz0 hz1 y₀ y₀
  have hlim : Tendsto (fun K : ℕ =>
      (∑ t ∈ Finset.range K, z ^ t * markovProb α μ t y₀ y₀) *
        (∑ m ∈ Finset.range n, z ^ m * nonReturnProb α μ y₀ m))
      atTop (𝓝 (greenFn α μ z y₀ y₀ * (∑ m ∈ Finset.range n, z ^ m * nonReturnProb α μ y₀ m))) :=
    (hS.hasSum.tendsto_sum_nat).mul_const _
  refine le_of_tendsto hlim (Eventually.of_forall fun K => ?_)
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hsub : (Finset.range K ×ˢ Finset.range n) ⊆
      (Finset.range (K + n)).biUnion (fun k => (Finset.range (k + 1)).image (fun t => (t, k - t))) := by
    intro ⟨t, m⟩ hp
    rcases Finset.mem_product.mp hp with ⟨ht, hm⟩
    rw [Finset.mem_range] at ht hm
    rw [Finset.mem_biUnion]
    refine ⟨t + m, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), ?_⟩⟩
    ext <;> dsimp <;> omega
  have hterm0 : ∀ p : ℕ × ℕ, 0 ≤ (z ^ p.1 * markovProb α μ p.1 y₀ y₀) * (z ^ p.2 * nonReturnProb α μ y₀ p.2) :=
    fun p => mul_nonneg (mul_nonneg (pow_nonneg hz0 _) (markovProb_nonneg α μ _ _ _))
      (mul_nonneg (pow_nonneg hz0 _) (nonReturnProb_nonneg α μ _ _))
  calc ∑ p ∈ Finset.range K ×ˢ Finset.range n,
        (z ^ p.1 * markovProb α μ p.1 y₀ y₀) * (z ^ p.2 * nonReturnProb α μ y₀ p.2)
      ≤ ∑ p ∈ (Finset.range (K + n)).biUnion
          (fun k => (Finset.range (k + 1)).image (fun t => (t, k - t))),
        (z ^ p.1 * markovProb α μ p.1 y₀ y₀) * (z ^ p.2 * nonReturnProb α μ y₀ p.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hterm0 p)
    _ ≤ ∑ k ∈ Finset.range (K + n), ∑ p ∈ (Finset.range (k + 1)).image (fun t => (t, k - t)),
        (z ^ p.1 * markovProb α μ p.1 y₀ y₀) * (z ^ p.2 * nonReturnProb α μ y₀ p.2) := by
        have hbi : ∀ (s : Finset ℕ) (g : ℕ → Finset (ℕ × ℕ)) (h : ℕ × ℕ → ℝ),
            (∀ p, 0 ≤ h p) → ∑ p ∈ s.biUnion g, h p ≤ ∑ k ∈ s, ∑ p ∈ g k, h p := by
          intro s g h hh
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            calc ∑ p ∈ g a ∪ s.biUnion g, h p
                ≤ (∑ p ∈ g a, h p) + (∑ p ∈ s.biUnion g, h p) := by
                  have hun := Finset.sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := h)
                  have hinter : 0 ≤ ∑ p ∈ g a ∩ s.biUnion g, h p := Finset.sum_nonneg fun p _ => hh p
                  linarith
              _ ≤ (∑ p ∈ g a, h p) + ∑ k ∈ s, ∑ p ∈ g k, h p := add_le_add_right ih _
        exact hbi _ _ _ hterm0
    _ = ∑ k ∈ Finset.range (K + n), z ^ k *
        (∑ t ∈ Finset.range (k + 1), markovProb α μ t y₀ y₀ * nonReturnProb α μ y₀ (k - t)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htk : t ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
        have hpow : z ^ t * z ^ (k - t) = z ^ k := by rw [← pow_add, Nat.add_sub_of_le htk]
        calc (z ^ t * markovProb α μ t y₀ y₀) * (z ^ (k - t) * nonReturnProb α μ y₀ (k - t))
            = (z ^ t * z ^ (k - t)) * (markovProb α μ t y₀ y₀ * nonReturnProb α μ y₀ (k - t)) := by ring
          _ = z ^ k * (markovProb α μ t y₀ y₀ * nonReturnProb α μ y₀ (k - t)) := by rw [hpow]
    _ = ∑ k ∈ Finset.range (K + n), z ^ k := by
        refine Finset.sum_congr rfl fun k _ => by rw [last_visit_identity, mul_one]
    _ ≤ ∑' k : ℕ, z ^ k :=
        (summable_geometric_of_lt_one hz0 hz1).sum_le_tsum _ (fun k _ => pow_nonneg hz0 k)
    _ = (1 - z)⁻¹ := tsum_geometric_of_lt_one hz0 hz1

private lemma greenFn_resolvent {X : Type} [DecidableEq X] (α : W9 →* Equiv.Perm X)
    (μ : ExpTailSymmetricLaw) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (x y₀ : X) :
    greenFn α μ z x y₀ - z * (∑' g : W9, μ.prob g * greenFn α μ z (α g x) y₀) =
      if x = y₀ then 1 else 0 := by
  let f : W9 → ℕ → ℝ := fun g t => μ.prob g * (z ^ (t + 1) * markovProb α μ t (α g x) y₀)
  have hf0 : ∀ g t, 0 ≤ f g t := fun g t =>
    mul_nonneg (μ.pos g).le (mul_nonneg (pow_nonneg hz0 _) (markovProb_nonneg α μ _ _ _))
  have hinner : ∀ g, Summable (fun t => f g t) ∧
      (∑' t, f g t) = z * (μ.prob g * greenFn α μ z (α g x) y₀) := by
    intro g
    have hS := ((greenFn_term_summable α μ hz0 hz1 (α g x) y₀).mul_left z).mul_left (μ.prob g)
    refine ⟨Summable.congr hS (fun t => by dsimp only [f]; rw [pow_succ]; ring), ?_⟩
    unfold greenFn
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun t => by dsimp only [f]; rw [pow_succ]; ring
  have houter : Summable (fun g => ∑' t, f g t) := by
    simp_rw [(hinner _).2]
    exact (Summable.of_nonneg_of_le
      (fun g => mul_nonneg (μ.pos g).le (greenFn_nonneg α μ hz0 _ _))
      (fun g => mul_le_mul_of_nonneg_left (greenFn_le_inv α μ hz0 hz1 _ _) (μ.pos g).le)
      (μ.summable_prob.mul_right (1 - z)⁻¹)).mul_left z
  have hprod := summable_prod_of_iterated_nonneg hf0 (fun g => (hinner g).1) houter
  have hswap : z * (∑' g : W9, μ.prob g * greenFn α μ z (α g x) y₀) =
      ∑' t : ℕ, z ^ (t + 1) * markovProb α μ (t + 1) x y₀ := by
    rw [← tsum_mul_left]
    have h1 : (∑' g : W9, z * (μ.prob g * greenFn α μ z (α g x) y₀)) = ∑' g, ∑' t, f g t :=
      tsum_congr fun g => (hinner g).2.symm
    rw [h1, tsum_swap_nonneg hf0 hprod]
    refine tsum_congr fun t => ?_
    rw [markovProb_succ, ← tsum_mul_left]
    refine tsum_congr fun g => by dsimp only [f]; ring
  rw [hswap]
  have hS := greenFn_term_summable α μ hz0 hz1 x y₀
  have hsplit := hS.tsum_eq_zero_add
  unfold greenFn
  rw [hsplit, pow_zero, one_mul, markovProb_zero]
  ring

private lemma dirichlet_ibp {X : Type} [Countable X] [DecidableEq X] [Nonempty X]
    (α : W9 →* Equiv.Perm X) (μ : ExpTailSymmetricLaw)
    (u v : X → ℝ) (Mu Mv : ℝ) (hMu : ∀ x, |u x| ≤ Mu) (hMv : ∀ x, |v x| ≤ Mv)
    (hu1 : Summable (fun x => |u x|)) :
    Summable (fun p : X × W9 => μ.prob p.2 * (u (α p.2 p.1) - u p.1) * (v (α p.2 p.1) - v p.1)) ∧
    Summable (fun x : X => u x * (v x - ∑' g : W9, μ.prob g * v (α g x))) ∧
    (∑' p : X × W9, μ.prob p.2 * (u (α p.2 p.1) - u p.1) * (v (α p.2 p.1) - v p.1)) =
      2 * ∑' x : X, u x * (v x - ∑' g : W9, μ.prob g * v (α g x)) := by
  have hMv0 : 0 ≤ Mv := le_trans (abs_nonneg _) (hMv (Classical.arbitrary X))
  have hA_abs : Summable (fun p : X × W9 => |μ.prob p.2 * u p.1 * (v p.1 - v (α p.2 p.1))|) := by
    have hprod_u : Summable (fun p : X × W9 => (2 * Mv) * (|u p.1| * μ.prob p.2)) := by
      have h1 : ∀ x : X, Summable (fun g : W9 => |u x| * μ.prob g) :=
        fun x => μ.summable_prob.mul_left _
      have h2 : Summable (fun x : X => ∑' g : W9, |u x| * μ.prob g) := by
        simp_rw [tsum_mul_left, μ.tsum_prob, mul_one]
        exact hu1
      exact (summable_prod_of_iterated_nonneg (fun x g => mul_nonneg (abs_nonneg _) (μ.pos g).le) h1 h2).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun ⟨x, g⟩ => ?_) hprod_u
    rw [abs_mul, abs_mul, abs_of_pos (μ.pos g)]
    have hdiff : |v x - v (α g x)| ≤ 2 * Mv := by
      calc |v x - v (α g x)| ≤ |v x| + |v (α g x)| := abs_sub _ _
        _ ≤ Mv + Mv := add_le_add (hMv x) (hMv (α g x))
        _ = 2 * Mv := by ring
    calc μ.prob g * |u x| * |v x - v (α g x)|
        ≤ μ.prob g * |u x| * (2 * Mv) :=
          mul_le_mul_of_nonneg_left hdiff (mul_nonneg (μ.pos g).le (abs_nonneg _))
      _ = 2 * Mv * (|u x| * μ.prob g) := by ring
  have hA : Summable (fun p : X × W9 => μ.prob p.2 * u p.1 * (v p.1 - v (α p.2 p.1))) :=
    hA_abs.of_abs
  let swapE : (X × W9) ≃ (X × W9) :=
    { toFun := fun p => (α p.2 p.1, p.2⁻¹)
      invFun := fun p => (α p.2 p.1, p.2⁻¹)
      left_inv := fun ⟨x, g⟩ => by
        ext
        · simp [← Equiv.Perm.mul_apply, ← map_mul]
        · simp
      right_inv := fun ⟨x, g⟩ => by
        ext
        · simp [← Equiv.Perm.mul_apply, ← map_mul]
        · simp }
  have hB_eq : ∀ p : X × W9,
      μ.prob p.2 * u (α p.2 p.1) * (v (α p.2 p.1) - v p.1) =
        (fun q : X × W9 => μ.prob q.2 * u q.1 * (v q.1 - v (α q.2 q.1))) (swapE p) := by
    intro ⟨x, g⟩
    dsimp only [swapE, Equiv.coe_fn_mk]
    rw [μ.symm g]
    have hback : α g⁻¹ (α g x) = x := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [hback]
  have hB : Summable (fun p : X × W9 => μ.prob p.2 * u (α p.2 p.1) * (v (α p.2 p.1) - v p.1)) := by
    simp_rw [hB_eq]
    exact swapE.summable_iff.mpr hA
  have hAB : Summable (fun p : X × W9 => μ.prob p.2 * (u (α p.2 p.1) - u p.1) * (v (α p.2 p.1) - v p.1)) := by
    refine Summable.congr (hB.add hA) fun ⟨x, g⟩ => by ring
  have htsum_eq : (∑' p : X × W9, μ.prob p.2 * (u (α p.2 p.1) - u p.1) * (v (α p.2 p.1) - v p.1)) =
      2 * ∑' p : X × W9, μ.prob p.2 * u p.1 * (v p.1 - v (α p.2 p.1)) := by
    have hsplit : (fun p : X × W9 => μ.prob p.2 * (u (α p.2 p.1) - u p.1) * (v (α p.2 p.1) - v p.1)) =
        (fun p => μ.prob p.2 * u (α p.2 p.1) * (v (α p.2 p.1) - v p.1) +
                  μ.prob p.2 * u p.1 * (v p.1 - v (α p.2 p.1))) := by
      ext ⟨x, g⟩; ring
    rw [hsplit, hB.tsum_add hA]
    have hB_tsum : (∑' p : X × W9, μ.prob p.2 * u (α p.2 p.1) * (v (α p.2 p.1) - v p.1)) =
        ∑' p : X × W9, μ.prob p.2 * u p.1 * (v p.1 - v (α p.2 p.1)) := by
      simp_rw [hB_eq]
      exact swapE.tsum_eq (fun q : X × W9 => μ.prob q.2 * u q.1 * (v q.1 - v (α q.2 q.1)))
    rw [hB_tsum]; ring
  have hinner_v : ∀ x : X, Summable (fun g : W9 => μ.prob g * v (α g x)) := fun x =>
    (Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun g => by
        rw [abs_mul, abs_of_pos (μ.pos g)]
        exact mul_le_mul_of_nonneg_left (hMv _) (μ.pos g).le)
      (μ.summable_prob.mul_right Mv)).of_abs
  have hinner_A : ∀ x : X,
      (∑' g : W9, μ.prob g * u x * (v x - v (α g x))) =
        u x * (v x - ∑' g : W9, μ.prob g * v (α g x)) := by
    intro x
    have h1 : (fun g : W9 => μ.prob g * u x * (v x - v (α g x))) =
        (fun g => u x * (μ.prob g * v x - μ.prob g * v (α g x))) := by ext g; ring
    rw [h1, tsum_mul_left, (μ.summable_prob.mul_right (v x)).tsum_sub (hinner_v x),
      tsum_mul_right, μ.tsum_prob, one_mul]
  have houter_S : Summable (fun x : X => u x * (v x - ∑' g : W9, μ.prob g * v (α g x))) := by
    refine (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => ?_) (hu1.mul_right (2 * Mv))).of_abs
    rw [abs_mul]
    have hPv : |∑' g : W9, μ.prob g * v (α g x)| ≤ Mv := by
      calc |∑' g : W9, μ.prob g * v (α g x)|
          ≤ ∑' g : W9, |μ.prob g * v (α g x)| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hinner_v x).norm
        _ ≤ ∑' g : W9, μ.prob g * Mv := (hinner_v x).abs.tsum_le_tsum (fun g => by
            rw [abs_mul, abs_of_pos (μ.pos g)]
            exact mul_le_mul_of_nonneg_left (hMv _) (μ.pos g).le) (μ.summable_prob.mul_right Mv)
        _ = Mv := by rw [tsum_mul_right, μ.tsum_prob, one_mul]
    have hdiff : |v x - ∑' g : W9, μ.prob g * v (α g x)| ≤ 2 * Mv := by
      calc |v x - ∑' g : W9, μ.prob g * v (α g x)|
          ≤ |v x| + |∑' g : W9, μ.prob g * v (α g x)| := abs_sub _ _
        _ ≤ Mv + Mv := add_le_add (hMv x) hPv
        _ = 2 * Mv := by ring
    exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
  refine ⟨hAB, houter_S, ?_⟩
  rw [htsum_eq, hA.tsum_prod' (fun x => hA.comp_injective (Prod.mk_right_injective x))]
  congr 1
  exact tsum_congr hinner_A

private lemma greenFn_variational_lower {X : Type} [Countable X] [DecidableEq X]
    (α : W9 →* Equiv.Perm X) (μ : ExpTailSymmetricLaw) (y₀ : X)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (f : X →₀ ℝ) :
    (f y₀) ^ 2 ≤ greenFn α μ z y₀ y₀ *
      ((1 - z) * (∑ x ∈ f.support, (f x) ^ 2) +
        (z / 2) * ∑' p : X × W9, μ.prob p.2 * (f (α p.2 p.1) - f p.1) ^ 2) := by
  let h : X → ℝ := fun x => greenFn α μ z x y₀
  have hh0 : ∀ x, 0 ≤ h x := fun x => greenFn_nonneg α μ hz0 x y₀
  have hhM : ∀ x, |h x| ≤ (1 - z)⁻¹ := fun x => by
    rw [abs_of_nonneg (hh0 x)]; exact greenFn_le_inv α μ hz0 hz1 x y₀
  have hh1 : Summable (fun x => |h x|) := by
    simp_rw [abs_of_nonneg (hh0 _)]
    exact greenFn_summable_left α μ hz0 hz1 y₀
  let Mf : ℝ := ∑ x ∈ f.support, |f x|
  have hfM : ∀ x, |f x| ≤ Mf := fun x => by
    by_cases hx : x ∈ f.support
    · exact Finset.single_le_sum (fun y _ => abs_nonneg (f y)) hx
    · rw [Finsupp.notMem_support_iff.mp hx, abs_zero]
      exact Finset.sum_nonneg fun y _ => abs_nonneg (f y)
  have hf1 : Summable (fun x => |f x|) :=
    summable_of_ne_finset_zero (s := f.support) (fun x hx => by
      rw [Finsupp.notMem_support_iff.mp hx, abs_zero])
  haveI : Nonempty X := ⟨y₀⟩
  have hff_ibp := dirichlet_ibp α μ f f Mf Mf hfM hfM hf1
  have hfh_ibp := dirichlet_ibp α μ f h Mf (1 - z)⁻¹ hfM hhM hf1
  have hhh_ibp := dirichlet_ibp α μ h h (1 - z)⁻¹ (1 - z)⁻¹ hhM hhM hh1
  have hdiag_pos : 0 < h y₀ := lt_of_lt_of_le zero_lt_one (one_le_greenFn_diag α μ hz0 hz1 y₀)
  let t : ℝ := f y₀ / h y₀
  -- Compute B_z(f - t h, f - t h) ≥ 0
  have hl2_f : Summable (fun x => f x * f x) :=
    summable_of_ne_finset_zero (s := f.support) (fun x hx => by
      rw [Finsupp.notMem_support_iff.mp hx, zero_mul])
  have hl2_fh : Summable (fun x => f x * h x) :=
    summable_of_ne_finset_zero (s := f.support) (fun x hx => by
      rw [Finsupp.notMem_support_iff.mp hx, zero_mul])
  have hl2_h : Summable (fun x => h x * h x) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (hh0 x) (hh0 x))
      (fun x => mul_le_mul_of_nonneg_left (greenFn_le_inv α μ hz0 hz1 x y₀) (hh0 x))
      ((greenFn_summable_left α μ hz0 hz1 y₀).mul_right (1 - z)⁻¹)
  have hquad_l2 : (∑' x : X, (f x - t * h x) ^ 2) =
      (∑' x : X, f x * f x) - 2 * t * (∑' x : X, f x * h x) + t ^ 2 * (∑' x : X, h x * h x) := by
    have hrew : (fun x : X => (f x - t * h x) ^ 2) =
        fun x => (f x * f x - (2 * t) * (f x * h x)) + t ^ 2 * (h x * h x) := by ext x; ring
    rw [hrew, (hl2_f.sub (hl2_fh.mul_left _)).tsum_add (hl2_h.mul_left _),
      hl2_f.tsum_sub (hl2_fh.mul_left _), tsum_mul_left, tsum_mul_left]
  have hquad_dir :
      (∑' p : X × W9, μ.prob p.2 * ((f (α p.2 p.1) - t * h (α p.2 p.1)) - (f p.1 - t * h p.1)) ^ 2) =
      (∑' p : X × W9, μ.prob p.2 * (f (α p.2 p.1) - f p.1) ^ 2) -
      2 * t * (∑' p : X × W9, μ.prob p.2 * (f (α p.2 p.1) - f p.1) * (h (α p.2 p.1) - h p.1)) +
      t ^ 2 * (∑' p : X × W9, μ.prob p.2 * (h (α p.2 p.1) - h p.1) ^ 2) := by
    have hrew : (fun p : X × W9 => μ.prob p.2 * ((f (α p.2 p.1) - t * h (α p.2 p.1)) - (f p.1 - t * h p.1)) ^ 2) =
        fun p => (μ.prob p.2 * (f (α p.2 p.1) - f p.1) * (f (α p.2 p.1) - f p.1) -
          (2 * t) * (μ.prob p.2 * (f (α p.2 p.1) - f p.1) * (h (α p.2 p.1) - h p.1))) +
          t ^ 2 * (μ.prob p.2 * (h (α p.2 p.1) - h p.1) * (h (α p.2 p.1) - h p.1)) := by
      ext ⟨x, g⟩; ring
    rw [hrew, (hff_ibp.1.sub (hfh_ibp.1.mul_left _)).tsum_add (hhh_ibp.1.mul_left _),
      hff_ibp.1.tsum_sub (hfh_ibp.1.mul_left _), tsum_mul_left, tsum_mul_left]
    simp_rw [mul_assoc, ← sq]
  have hQ_nn : 0 ≤ (1 - z) * (∑' x : X, (f x - t * h x) ^ 2) +
      (z / 2) * (∑' p : X × W9, μ.prob p.2 * ((f (α p.2 p.1) - t * h (α p.2 p.1)) - (f p.1 - t * h p.1)) ^ 2) :=
    add_nonneg (mul_nonneg (by linarith) (tsum_nonneg fun _ => sq_nonneg _))
      (mul_nonneg (by linarith) (tsum_nonneg fun p => mul_nonneg (μ.pos p.2).le (sq_nonneg _)))
  -- Evaluate B_z(f, h) = f y₀ and B_z(h, h) = h y₀ via the resolvent equation
  have hB_fh : (1 - z) * (∑' x : X, f x * h x) +
      (z / 2) * (∑' p : X × W9, μ.prob p.2 * (f (α p.2 p.1) - f p.1) * (h (α p.2 p.1) - h p.1)) =
      f y₀ := by
    rw [hfh_ibp.2.2]
    have hcomb : (1 - z) * (∑' x : X, f x * h x) +
        (z / 2) * (2 * ∑' x : X, f x * (h x - ∑' g : W9, μ.prob g * h (α g x))) =
        ∑' x : X, ((1 - z) * (f x * h x) + z * (f x * (h x - ∑' g : W9, μ.prob g * h (α g x)))) := by
      rw [(hl2_fh.mul_left (1 - z)).tsum_add (hfh_ibp.2.1.mul_left z), tsum_mul_left, tsum_mul_left]
      ring
    rw [hcomb]
    have hpoint : ∀ x : X,
        (1 - z) * (f x * h x) + z * (f x * (h x - ∑' g : W9, μ.prob g * h (α g x))) =
          if x = y₀ then f y₀ else 0 := by
      intro x
      have hres := greenFn_resolvent α μ hz0 hz1 x y₀
      have hrew : (1 - z) * (f x * h x) + z * (f x * (h x - ∑' g : W9, μ.prob g * h (α g x))) =
          f x * (h x - z * (∑' g : W9, μ.prob g * h (α g x))) := by ring
      rw [hrew, hres]
      split_ifs with hx
      · subst hx; ring
      · ring
    simp_rw [hpoint]
    rw [tsum_eq_single y₀ (fun x hx => if_neg hx), if_pos rfl]
  have hB_hh : (1 - z) * (∑' x : X, h x * h x) +
      (z / 2) * (∑' p : X × W9, μ.prob p.2 * (h (α p.2 p.1) - h p.1) ^ 2) = h y₀ := by
    have hsq_eq : (fun p : X × W9 => μ.prob p.2 * (h (α p.2 p.1) - h p.1) ^ 2) =
        fun p => μ.prob p.2 * (h (α p.2 p.1) - h p.1) * (h (α p.2 p.1) - h p.1) := by ext p; ring
    rw [hsq_eq, hhh_ibp.2.2]
    have hcomb : (1 - z) * (∑' x : X, h x * h x) +
        (z / 2) * (2 * ∑' x : X, h x * (h x - ∑' g : W9, μ.prob g * h (α g x))) =
        ∑' x : X, ((1 - z) * (h x * h x) + z * (h x * (h x - ∑' g : W9, μ.prob g * h (α g x)))) := by
      rw [(hl2_h.mul_left (1 - z)).tsum_add (hhh_ibp.2.1.mul_left z), tsum_mul_left, tsum_mul_left]
      ring
    rw [hcomb]
    have hpoint : ∀ x : X,
        (1 - z) * (h x * h x) + z * (h x * (h x - ∑' g : W9, μ.prob g * h (α g x))) =
          if x = y₀ then h y₀ else 0 := by
      intro x
      have hres := greenFn_resolvent α μ hz0 hz1 x y₀
      have hrew : (1 - z) * (h x * h x) + z * (h x * (h x - ∑' g : W9, μ.prob g * h (α g x))) =
          h x * (h x - z * (∑' g : W9, μ.prob g * h (α g x))) := by ring
      rw [hrew, hres]
      split_ifs with hx
      · subst hx; ring
      · ring
    simp_rw [hpoint]
    rw [tsum_eq_single y₀ (fun x hx => if_neg hx), if_pos rfl]
  have hf_sq_sum : (∑' x : X, f x * f x) = ∑ x ∈ f.support, (f x) ^ 2 := by
    rw [tsum_eq_sum (s := f.support) (fun x hx => by
      rw [Finsupp.notMem_support_iff.mp hx, zero_mul])]
    refine Finset.sum_congr rfl fun x _ => (sq (f x)).symm
  rw [hquad_l2, hquad_dir] at hQ_nn
  have hQ_simp : (1 - z) * ((∑' x : X, f x * f x) - 2 * t * (∑' x : X, f x * h x) + t ^ 2 * (∑' x : X, h x * h x)) +
      (z / 2) * ((∑' p : X × W9, μ.prob p.2 * (f (α p.2 p.1) - f p.1) ^ 2) -
        2 * t * (∑' p : X × W9, μ.prob p.2 * (f (α p.2 p.1) - f p.1) * (h (α p.2 p.1) - h p.1)) +
        t ^ 2 * (∑' p : X × W9, μ.prob p.2 * (h (α p.2 p.1) - h p.1) ^ 2)) =
      ((1 - z) * (∑ x ∈ f.support, (f x) ^ 2) +
        (z / 2) * ∑' p : X × W9, μ.prob p.2 * (f (α p.2 p.1) - f p.1) ^ 2) -
      2 * t * f y₀ + t ^ 2 * h y₀ := by
    rw [← hf_sq_sum, ← hB_fh, ← hB_hh]
    ring
  rw [hQ_simp] at hQ_nn
  have hmul := mul_nonneg hdiag_pos.le hQ_nn
  have halg : h y₀ * (((1 - z) * (∑ x ∈ f.support, (f x) ^ 2) +
      (z / 2) * ∑' p : X × W9, μ.prob p.2 * (f (α p.2 p.1) - f p.1) ^ 2) -
      2 * t * f y₀ + t ^ 2 * h y₀) =
      h y₀ * ((1 - z) * (∑ x ∈ f.support, (f x) ^ 2) +
        (z / 2) * ∑' p : X × W9, μ.prob p.2 * (f (α p.2 p.1) - f p.1) ^ 2) - (f y₀) ^ 2 := by
    dsimp only [t]
    field_simp [hdiag_pos.ne']
    ring
  linarith [hmul, halg]

private lemma dirichlet_word_le {X : Type} [DecidableEq X] (α : W9 →* Equiv.Perm X)
    (f : X →₀ ℝ) (w : List (Fin 9)) :
    (∑' x : X, (f (α (w.map (fun i => FreeInvolutions.gen i)).prod x) - f x) ^ 2) ≤
      (w.length : ℝ) ^ 2 *
        ∑ i : Fin 9, ∑' x : X, (f (α (FreeInvolutions.gen i) x) - f x) ^ 2 := by
  -- For any `g : W9`, `fun x => (f (α g x) - f x)^2` is finitely supported!
  have hfin_g : ∀ g : W9, Summable (fun x : X => (f (α g x) - f x) ^ 2) := fun g =>
    summable_of_ne_finset_zero (s := f.support ∪ f.support.image (α g⁻¹)) fun x hx => by
      have hx1 : x ∉ f.support := fun h => hx (Finset.mem_union_left _ h)
      have hx2 : α g x ∉ f.support := fun h => by
        apply hx
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨α g x, h, ?_⟩)
        rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      rw [Finsupp.notMem_support_iff.mp hx1, Finsupp.notMem_support_iff.mp hx2, sub_self, zero_pow two_ne_zero]
  -- Telescoping from the right via `suf k = ((w.drop k).map gen).prod`
  let suf : ℕ → W9 := fun k => ((w.drop k).map (fun i => FreeInvolutions.gen i)).prod
  have hsuf0 : suf 0 = (w.map (fun i => FreeInvolutions.gen i)).prod := by simp [suf]
  have hsufL : suf w.length = 1 := by
    dsimp only [suf]
    rw [List.drop_length, List.map_nil, List.prod_nil]
  have hsuf_step : ∀ k : Fin w.length,
      suf k.val = FreeInvolutions.gen (w[k.val]) * suf (k.val + 1) := by
    intro k
    have hdrop : w.drop k.val = w[k.val] :: w.drop (k.val + 1) := List.drop_eq_getElem_cons k.isLt
    simp only [suf, hdrop, List.map_cons, List.prod_cons]
  have htele : ∀ x : X,
      f (α (suf 0) x) - f x =
        ∑ k : Fin w.length, (f (α (suf k.val) x) - f (α (suf (k.val + 1)) x)) := by
    intro x
    have hrev : f (α (suf w.length) x) - f (α (suf 0) x) =
        ∑ k ∈ Finset.range w.length, (f (α (suf (k + 1)) x) - f (α (suf k) x)) :=
      (Finset.sum_range_sub (fun k => f (α (suf k) x)) w.length).symm
    rw [hsufL, map_one] at hrev
    change f (α (suf 0) x) - f x = _
    rw [Fin.sum_univ_eq_sum_range (fun k => f (α (suf k) x) - f (α (suf (k + 1)) x))]
    have hneg : ∑ k ∈ Finset.range w.length, (f (α (suf k) x) - f (α (suf (k + 1)) x)) =
        -(∑ k ∈ Finset.range w.length, (f (α (suf (k + 1)) x) - f (α (suf k) x))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hneg, ← hrev]
    change f (α (suf 0) x) - f x = -(f x - f (α (suf 0) x))
    ring
  have hcs : ∀ x : X,
      (f (α (suf 0) x) - f x) ^ 2 ≤
        (w.length : ℝ) * ∑ k : Fin w.length, (f (α (suf k.val) x) - f (α (suf (k.val + 1)) x)) ^ 2 := by
    intro x
    rw [htele x]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin w.length))
      (fun _ => (1 : ℝ))
      (fun k : Fin w.length => f (α (suf k.val) x) - f (α (suf (k.val + 1)) x))
    simpa [Fintype.card_fin] using h
  have hS_step : ∀ k : Fin w.length,
      Summable (fun x : X => (f (α (suf k.val) x) - f (α (suf (k.val + 1)) x)) ^ 2) ∧
      (∑' x : X, (f (α (suf k.val) x) - f (α (suf (k.val + 1)) x)) ^ 2) =
        ∑' y : X, (f (α (FreeInvolutions.gen (w[k.val])) y) - f y) ^ 2 := by
    intro k
    let e : X ≃ X := α (suf (k.val + 1))
    have hrew : (fun x : X => (f (α (suf k.val) x) - f (α (suf (k.val + 1)) x)) ^ 2) =
        fun x => (f (α (FreeInvolutions.gen (w[k.val])) (e x)) - f (e x)) ^ 2 := by
      ext x
      rw [hsuf_step k, map_mul, Equiv.Perm.mul_apply]
    rw [hrew]
    exact ⟨e.summable_iff.mpr (hfin_g _), e.tsum_eq (fun y => (f (α (FreeInvolutions.gen (w[k.val])) y) - f y) ^ 2)⟩
  rw [← hsuf0]
  calc ∑' x : X, (f (α (suf 0) x) - f x) ^ 2
      ≤ ∑' x : X, (w.length : ℝ) * ∑ k : Fin w.length,
          (f (α (suf k.val) x) - f (α (suf (k.val + 1)) x)) ^ 2 :=
        (hfin_g (suf 0)).tsum_le_tsum hcs
          ((summable_sum (fun k _ => (hS_step k).1)).mul_left (w.length : ℝ))
    _ = (w.length : ℝ) * ∑ k : Fin w.length,
          ∑' x : X, (f (α (suf k.val) x) - f (α (suf (k.val + 1)) x)) ^ 2 := by
        rw [tsum_mul_left, Summable.tsum_finsetSum (fun k _ => (hS_step k).1)]
    _ = (w.length : ℝ) * ∑ k : Fin w.length,
          ∑' y : X, (f (α (FreeInvolutions.gen (w[k.val])) y) - f y) ^ 2 := by
        congr 1
        exact Finset.sum_congr rfl fun k _ => (hS_step k).2
    _ ≤ (w.length : ℝ) * ∑ _k : Fin w.length,
          ∑ i : Fin 9, ∑' y : X, (f (α (FreeInvolutions.gen i) y) - f y) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
        exact Finset.single_le_sum
          (f := fun i : Fin 9 => ∑' y : X, (f (α (FreeInvolutions.gen i) y) - f y) ^ 2)
          (fun i _ => tsum_nonneg fun _ => sq_nonneg _) (Finset.mem_univ (w[k.val]))
    _ = (w.length : ℝ) ^ 2 *
          ∑ i : Fin 9, ∑' x : X, (f (α (FreeInvolutions.gen i) x) - f x) ^ 2 := by
        simp [sq, mul_assoc]

/-! ### Part 4: Main variational range theorem and concrete instantiations -/

private lemma word_gen_prod (g : W9) :
    (g.word.map (fun i => FreeInvolutions.gen i)).prod = g := by
  have he : ∀ w : List (Fin 9),
      (w.map (fun a => FreeInvolutions.gen a)).prod.word = reduceAppend w [] := by
    intro w
    induction w with
    | nil => rfl
    | cons i w ih =>
      simp only [List.map_cons, List.prod_cons, reduceAppend]
      change reduceCons i (w.map (fun a => FreeInvolutions.gen a)).prod.word =
        reduceCons i (reduceAppend w [])
      rw [ih]
  exact FreeInvolutions.ext ((he g.word).trans (reduceAppend_nil_right g.reduced))

set_option maxHeartbeats 600000 in
/-- Variational resolvent range bound (`[DA]` Lemma 3.3): for any countable `X` with `W9`-action
`α`, symmetric exponential-tail law `μ`, starting point `y₀`, `n ≥ 2`, and finitely supported
test function `f : X →₀ ℝ` with `f y₀ ≠ 0`, the expected range of `{α (walkPos ω t) y₀ : t < n}`
is bounded by `e² (‖f‖₂² + (n / 2) M₂(μ) E₁(f)) / f(y₀)²`. -/
theorem walks_range_variational {X : Type} [Countable X] [DecidableEq X]
    (α : W9 →* Equiv.Perm X) (μ : ExpTailSymmetricLaw) (y₀ : X) (n : ℕ) (hn : 2 ≤ n)
    (f : X →₀ ℝ) (hf0 : f y₀ ≠ 0) :
    ∫ ω, ((Finset.image (fun t : Fin n => α (walkPos ω t.val) y₀) Finset.univ).card : ℝ)
      ∂(pathMeasure μ) ≤
      Real.exp 2 *
        ((∑ x ∈ f.support, (f x) ^ 2) +
          ((n : ℝ) / 2) * μ.secondMoment *
            ∑ i : Fin 9, ∑' x : X, (f (α (FreeInvolutions.gen i) x) - f x) ^ 2) /
        (f y₀) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let z : ℝ := 1 - 1 / (n : ℝ)
  have hz0 : 0 ≤ z := by
    have : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have hz1 : z < 1 := by
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  have h1mz : 1 - z = 1 / (n : ℝ) := by dsimp only [z]; ring
  have h1mz_inv : (1 - z)⁻¹ = (n : ℝ) := by rw [h1mz, one_div, inv_inv]
  -- Step 1: relate expected range to `∑_{m < n} z^m q_m`
  rw [expected_range_eq_sum_nonReturn]
  have hlow : Real.exp (-2) * (∑ m ∈ Finset.range n, nonReturnProb α μ y₀ m) ≤
      ∑ m ∈ Finset.range n, z ^ m * nonReturnProb α μ y₀ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    exact mul_le_mul_of_nonneg_right
      (exp_neg_two_le_one_sub_inv_pow n hn m (Nat.le_of_lt (Finset.mem_range.mp hm)))
      (nonReturnProb_nonneg α μ y₀ m)
  -- Step 2: combine `G_z(y₀, y₀) * ∑ z^m q_m ≤ n` with variational lower bound on `G_z(y₀, y₀)`
  have hprod_le := greenFn_mul_nonReturn_le α μ y₀ hz0 hz1 n
  rw [h1mz_inv] at hprod_le
  have hvar := greenFn_variational_lower α μ y₀ hz0 hz1 f
  have hG_pos : 0 < greenFn α μ z y₀ y₀ :=
    lt_of_lt_of_le zero_lt_one (one_le_greenFn_diag α μ hz0 hz1 y₀)
  -- Step 3: bound `∑'_p μ(g) (f(α g x) - f x)^2 ≤ M₂(μ) * E₁(f)`
  set E1 : ℝ := ∑ i : Fin 9, ∑' x : X, (f (α (FreeInvolutions.gen i) x) - f x) ^ 2
  have hE1_nn : 0 ≤ E1 := Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => sq_nonneg _
  have hdir_bound : (∑' p : X × W9, μ.prob p.2 * (f (α p.2 p.1) - f p.1) ^ 2) ≤
      μ.secondMoment * E1 := by
    have hinner : ∀ g : W9,
        Summable (fun x : X => μ.prob g * (f (α g x) - f x) ^ 2) ∧
        (∑' x : X, μ.prob g * (f (α g x) - f x) ^ 2) ≤ μ.prob g * (g.wordLength : ℝ) ^ 2 * E1 := by
      intro g
      have hfin : Summable (fun x : X => (f (α g x) - f x) ^ 2) :=
        summable_of_ne_finset_zero (s := f.support ∪ f.support.image (α g⁻¹)) fun x hx => by
          have hx1 : x ∉ f.support := fun h => hx (Finset.mem_union_left _ h)
          have hx2 : α g x ∉ f.support := fun h => by
            apply hx
            refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨α g x, h, ?_⟩)
            rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
          rw [Finsupp.notMem_support_iff.mp hx1, Finsupp.notMem_support_iff.mp hx2, sub_self, zero_pow two_ne_zero]
      refine ⟨hfin.mul_left _, ?_⟩
      rw [tsum_mul_left]
      have hw := dirichlet_word_le α f g.word
      rw [word_gen_prod g] at hw
      change μ.prob g * ∑' x : X, (f (α g x) - f x) ^ 2 ≤ μ.prob g * (g.word.length : ℝ) ^ 2 * E1
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hw (μ.pos g).le
    have houter : Summable (fun g : W9 => ∑' x : X, μ.prob g * (f (α g x) - f x) ^ 2) :=
      Summable.of_nonneg_of_le
        (fun g => tsum_nonneg fun x => mul_nonneg (μ.pos g).le (sq_nonneg _))
        (fun g => (hinner g).2)
        ((secondMoment_summable μ).mul_right E1)
    have hprod_gw : Summable (fun p : W9 × X => μ.prob p.1 * (f (α p.1 p.2) - f p.2) ^ 2) :=
      summable_prod_of_iterated_nonneg (f := fun g x => μ.prob g * (f (α g x) - f x) ^ 2)
        (fun g x => mul_nonneg (μ.pos g).le (sq_nonneg _))
        (fun g => (hinner g).1) houter
    have hswap : (∑' p : X × W9, μ.prob p.2 * (f (α p.2 p.1) - f p.1) ^ 2) =
        ∑' g : W9, ∑' x : X, μ.prob g * (f (α g x) - f x) ^ 2 := by
      rw [← (Equiv.prodComm W9 X).tsum_eq (fun p : X × W9 => μ.prob p.2 * (f (α p.2 p.1) - f p.1) ^ 2)]
      have hcomm : (fun p : W9 × X => μ.prob ((Equiv.prodComm W9 X p).2) *
          (f (α (Equiv.prodComm W9 X p).2 (Equiv.prodComm W9 X p).1) - f (Equiv.prodComm W9 X p).1) ^ 2) =
          fun p : W9 × X => μ.prob p.1 * (f (α p.1 p.2) - f p.2) ^ 2 := rfl
      rw [hcomm]
      exact (summable_tsum_prod_nonneg (f := fun g x => μ.prob g * (f (α g x) - f x) ^ 2)
        (fun g x => mul_nonneg (μ.pos g).le (sq_nonneg _)) hprod_gw).2.2
    rw [hswap]
    calc ∑' g : W9, ∑' x : X, μ.prob g * (f (α g x) - f x) ^ 2
        ≤ ∑' g : W9, μ.prob g * (g.wordLength : ℝ) ^ 2 * E1 :=
          houter.tsum_le_tsum (fun g => (hinner g).2) ((secondMoment_summable μ).mul_right E1)
      _ = (∑' g : W9, μ.prob g * (g.wordLength : ℝ) ^ 2) * E1 :=
          tsum_mul_right (f := fun g : W9 => μ.prob g * (g.wordLength : ℝ) ^ 2) (a := E1)
      _ = μ.secondMoment * E1 := rfl
  -- Step 4: combine all bounds
  have hQ_le : (1 - z) * (∑ x ∈ f.support, (f x) ^ 2) +
      (z / 2) * (∑' p : X × W9, μ.prob p.2 * (f (α p.2 p.1) - f p.1) ^ 2) ≤
      (1 / (n : ℝ)) * ((∑ x ∈ f.support, (f x) ^ 2) + ((n : ℝ) / 2) * μ.secondMoment * E1) := by
    rw [h1mz]
    have h1 : (z / 2) * (∑' p : X × W9, μ.prob p.2 * (f (α p.2 p.1) - f p.1) ^ 2) ≤
        (1 / 2) * (μ.secondMoment * E1) := by
      calc (z / 2) * (∑' p : X × W9, μ.prob p.2 * (f (α p.2 p.1) - f p.1) ^ 2)
          ≤ (z / 2) * (μ.secondMoment * E1) := mul_le_mul_of_nonneg_left hdir_bound (by linarith)
        _ ≤ (1 / 2) * (μ.secondMoment * E1) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (secondMoment_nonneg μ) hE1_nn)
    have h2 : (1 / (n : ℝ)) * (((n : ℝ) / 2) * μ.secondMoment * E1) =
        (1 / 2) * (μ.secondMoment * E1) := by field_simp [hn_pos.ne']
    linarith [mul_add (1 / (n : ℝ)) (∑ x ∈ f.support, (f x) ^ 2) (((n : ℝ) / 2) * μ.secondMoment * E1)]
  have hvar2 : (f y₀) ^ 2 ≤ greenFn α μ z y₀ y₀ *
      ((1 / (n : ℝ)) * ((∑ x ∈ f.support, (f x) ^ 2) + ((n : ℝ) / 2) * μ.secondMoment * E1)) :=
    hvar.trans (mul_le_mul_of_nonneg_left hQ_le hG_pos.le)
  have hf2_pos : 0 < (f y₀) ^ 2 := sq_pos_of_ne_zero hf0
  have hsum_le : Real.exp (-2) * (∑ m ∈ Finset.range n, nonReturnProb α μ y₀ m) * (f y₀) ^ 2 ≤
      (∑ x ∈ f.support, (f x) ^ 2) + ((n : ℝ) / 2) * μ.secondMoment * E1 := by
    have hmul1 : Real.exp (-2) * (∑ m ∈ Finset.range n, nonReturnProb α μ y₀ m) * greenFn α μ z y₀ y₀ ≤
        (n : ℝ) := by
      calc Real.exp (-2) * (∑ m ∈ Finset.range n, nonReturnProb α μ y₀ m) * greenFn α μ z y₀ y₀
          ≤ (∑ m ∈ Finset.range n, z ^ m * nonReturnProb α μ y₀ m) * greenFn α μ z y₀ y₀ :=
            mul_le_mul_of_nonneg_right hlow hG_pos.le
        _ = greenFn α μ z y₀ y₀ * (∑ m ∈ Finset.range n, z ^ m * nonReturnProb α μ y₀ m) := mul_comm _ _
        _ ≤ (n : ℝ) := hprod_le
    have hmul2 := mul_le_mul_of_nonneg_left hvar2
      (show 0 ≤ Real.exp (-2) * ∑ m ∈ Finset.range n, nonReturnProb α μ y₀ m from
        mul_nonneg (Real.exp_pos (-2)).le (Finset.sum_nonneg fun m _ => nonReturnProb_nonneg α μ y₀ m))
    have hmul3 := mul_le_mul_of_nonneg_right hmul1
      (show 0 ≤ (1 / (n : ℝ)) * ((∑ x ∈ f.support, (f x) ^ 2) + ((n : ℝ) / 2) * μ.secondMoment * E1) from
        mul_nonneg (by positivity)
          (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (mul_nonneg (mul_nonneg (by positivity) (secondMoment_nonneg μ)) hE1_nn)))
    have hcancel : (n : ℝ) * ((1 / (n : ℝ)) * ((∑ x ∈ f.support, (f x) ^ 2) +
        ((n : ℝ) / 2) * μ.secondMoment * E1)) =
        (∑ x ∈ f.support, (f x) ^ 2) + ((n : ℝ) / 2) * μ.secondMoment * E1 := by
      field_simp [hn_pos.ne']
    linarith [hmul2, hmul3, hcancel]
  have hexp_pos : 0 < Real.exp 2 := Real.exp_pos 2
  have hmul_e := mul_le_mul_of_nonneg_left hsum_le hexp_pos.le
  have he_cancel : Real.exp 2 * (Real.exp (-2) * (∑ m ∈ Finset.range n, nonReturnProb α μ y₀ m) * (f y₀) ^ 2) =
      (∑ m ∈ Finset.range n, nonReturnProb α μ y₀ m) * (f y₀) ^ 2 := by
    have : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp 2 * (Real.exp (-2) * (∑ m ∈ Finset.range n, nonReturnProb α μ y₀ m) * (f y₀) ^ 2)
        = (Real.exp 2 * Real.exp (-2)) * ((∑ m ∈ Finset.range n, nonReturnProb α μ y₀ m) * (f y₀) ^ 2) := by ring
      _ = _ := by rw [this, one_mul]
  rw [he_cancel] at hmul_e
  exact (le_div_iff₀ hf2_pos).mpr hmul_e

private lemma abs_max_zero_sub (x y : ℝ) : |max (0 : ℝ) x - max 0 y| ≤ |x - y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy, abs_of_nonpos (by linarith)]
    linarith
  · simp [max_eq_left hx, max_eq_left hy]

private lemma combGenSiteFun_spine_step (C : Comb ℕ) (i : Fin 9) (z : ℤ) :
    (∃ z' : ℤ, combGenSiteFun C i (.spine z) = .spine z') ∨
    (∃ (j : ℕ) (hk1 : 1 ≤ 1) (hkl : 1 ≤ C.len j),
      combGenSiteFun C i (.spine z) = .tooth j 1 hk1 hkl) := by
  dsimp only [combGenSiteFun]
  split_ifs with h4 hex
  · exact Or.inr ⟨hex.choose, le_rfl, Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) (C.len_ge_three hex.choose), rfl⟩
  · exact Or.inl ⟨z, rfl⟩
  · exact Or.inl ⟨swapEvenOdd z, rfl⟩
  · exact Or.inl ⟨swapOddEven z, rfl⟩
  · exact Or.inl ⟨z, rfl⟩

private lemma combGenSiteFun_tooth_step (C : Comb ℕ) (i : Fin 9) (j k : ℕ)
    (hk1 : 1 ≤ k) (hkl : k ≤ C.len j) :
    (k = 1 ∧ combGenSiteFun C i (.tooth j k hk1 hkl) = .spine (C.attach j)) ∨
    (∃ (k' : ℕ) (hk1' : 1 ≤ k') (hkl' : k' ≤ C.len j),
      combGenSiteFun C i (.tooth j k hk1 hkl) = .tooth j k' hk1' hkl' ∧
      ((k' : ℤ) - (k : ℤ)).natAbs ≤ 1) := by
  dsimp only [combGenSiteFun]
  split_ifs with h0 hc0 h1 hc1 h2 hc2 h3 hc3 h4 hk1eq
  · exact Or.inr ⟨toothSwapOdd (C.len j) k, toothSwapOdd_ge_one hk1, toothSwapOdd_le hkl, rfl,
      by unfold toothSwapOdd; split_ifs <;> omega⟩
  · exact Or.inr ⟨k, hk1, hkl, rfl, by omega⟩
  · exact Or.inr ⟨toothSwapEven (C.len j) k, toothSwapEven_ge_one hk1, toothSwapEven_le hk1 hkl, rfl,
      by unfold toothSwapEven; split_ifs <;> omega⟩
  · exact Or.inr ⟨k, hk1, hkl, rfl, by omega⟩
  · exact Or.inr ⟨toothSwapOdd (C.len j) k, toothSwapOdd_ge_one hk1, toothSwapOdd_le hkl, rfl,
      by unfold toothSwapOdd; split_ifs <;> omega⟩
  · exact Or.inr ⟨k, hk1, hkl, rfl, by omega⟩
  · exact Or.inr ⟨toothSwapEven (C.len j) k, toothSwapEven_ge_one hk1, toothSwapEven_le hk1 hkl, rfl,
      by unfold toothSwapEven; split_ifs <;> omega⟩
  · exact Or.inr ⟨k, hk1, hkl, rfl, by omega⟩
  · exact Or.inl ⟨hk1eq, rfl⟩
  · exact Or.inr ⟨k, hk1, hkl, rfl, by omega⟩
  · exact Or.inr ⟨k, hk1, hkl, rfl, by omega⟩

private lemma combGenSiteFun_lt4_spine (C : Comb ℕ) (i : Fin 9) (hi : i.val < 4) (z : ℤ) :
    combGenSiteFun C i (.spine z) = .spine z := by
  dsimp only [combGenSiteFun]
  have h4 : i.val ≠ 4 := by omega
  have h5 : i.val ≠ 5 := by omega
  have h6 : i.val ≠ 6 := by omega
  simp [h4, h5, h6]

private lemma combGenSiteFun_lt4_tooth (C : Comb ℕ) (i : Fin 9) (hi : i.val < 4)
    (j k : ℕ) (hk1 : 1 ≤ k) (hkl : k ≤ C.len j) :
    ∃ (k' : ℕ) (hk1' : 1 ≤ k') (hkl' : k' ≤ C.len j),
      combGenSiteFun C i (.tooth j k hk1 hkl) = .tooth j k' hk1' hkl' ∧
      ((k' : ℤ) - (k : ℤ)).natAbs ≤ 1 := by
  rcases combGenSiteFun_tooth_step C i j k hk1 hkl with ⟨hk1eq, hsp⟩ | h
  · exfalso
    dsimp only [combGenSiteFun] at hsp
    have h4 : i.val ≠ 4 := by omega
    split_ifs at hsp <;> first | exact CombSite.noConfusion hsp | omega
  · exact h

private lemma combSite_countable (C : Comb ℕ) : Countable (CombSite C) := by
  let f : CombSite C → ℤ ⊕ (ℕ × ℕ) := fun y => match y with
    | .spine z => Sum.inl z
    | .tooth j k _ _ => Sum.inr (j, k)
  refine Function.Injective.countable (f := f) fun y₁ y₂ h => ?_
  cases y₁ <;> cases y₂ <;> simp [f] at h
  · subst h; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl

/-- Linear-growth specialization of `walks_range_variational`: if `X` has a `1`-Lipschitz
distance function `d : X → ℕ` from `y₀` whose `R`-balls have size at most `A * (R + 1)`,
then the expected range of `{α (walkPos ω t) y₀ : t < n}` is `O(n^{1/2})`. -/
theorem walks_range_linear_growth {X : Type} [Countable X] [DecidableEq X]
    (α : W9 →* Equiv.Perm X) (μ : ExpTailSymmetricLaw) (y₀ : X)
    (d : X → ℕ) (hd0 : d y₀ = 0)
    (hlip : ∀ (i : Fin 9) (x : X), ((d (α (FreeInvolutions.gen i) x) : ℤ) - (d x : ℤ)).natAbs ≤ 1)
    (A : ℕ) (hball : ∀ R : ℕ, ∃ S : Finset X, (∀ x, d x ≤ R → x ∈ S) ∧ S.card ≤ A * (R + 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
      ∫ ω, ((Finset.image (fun t : Fin n => α (walkPos ω t.val) y₀) Finset.univ).card : ℝ)
        ∂(pathMeasure μ) ≤ K * Real.sqrt (n : ℝ) := by
  let K : ℝ := max 1 (Real.exp 2 * (3 * (A : ℝ) + 27 * μ.secondMoment * (A : ℝ)))
  refine ⟨K, by positivity, fun n hn => ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    have h1 : ∀ ω : ℕ → W9,
        ((Finset.image (fun t : Fin 1 => α (walkPos ω t.val) y₀) Finset.univ).card : ℝ) ≤ 1 := by
      intro ω
      exact_mod_cast (Finset.card_image_le.trans (by simp))
    have hint : ∫ ω, ((Finset.image (fun t : Fin 1 => α (walkPos ω t.val) y₀) Finset.univ).card : ℝ)
        ∂(pathMeasure μ) ≤ 1 := by
      rw [expected_range_eq_sum_nonReturn]
      simp only [Finset.range_one, Finset.sum_singleton, nonReturnProb, Finset.univ_eq_empty,
        Finset.prod_empty, probN]
      have hts : (∑' _w : Fin 0 → W9, if ∀ r : Fin 0, α (finWalkPos _w (r.val + 1))⁻¹ y₀ ≠ y₀ then (1 : ℝ) else 0) = 1 := by
        rw [tsum_fintype, Fintype.sum_unique]; simp
      linarith
    simp only [Nat.cast_one, Real.sqrt_one, mul_one]
    exact hint.trans (le_max_left _ _)
  have hn2 : 2 ≤ n := by omega
  let R : ℕ := Nat.sqrt n + 1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (R : ℝ) := by
    have h1 : n < R * R := by
      dsimp only [R]
      exact Nat.lt_succ_sqrt n
    have h2 : (n : ℝ) ≤ (R : ℝ) ^ 2 := by
      have : (n : ℝ) < ((R * R : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this
      nlinarith
    exact Real.sqrt_le_iff.mpr ⟨hR_pos.le, h2⟩
  have hR_le : (R : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have hle : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      have hle' : ((Nat.sqrt n * Nat.sqrt n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      push_cast at hle'
      nlinarith
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have : (R : ℝ) = (Nat.sqrt n : ℝ) + 1 := by dsimp only [R]; push_cast; ring
    linarith
  obtain ⟨S, hS_mem, hS_card⟩ := hball R
  let f : X →₀ ℝ := Finsupp.onFinset S
    (fun x => max 0 (1 - (d x : ℝ) / (R : ℝ)))
    (fun x hx => by
      apply hS_mem x
      by_contra hgt
      have hge : (R : ℝ) ≤ (d x : ℝ) := by exact_mod_cast (Nat.le_of_not_ge hgt)
      have hdiv : 1 ≤ (d x : ℝ) / (R : ℝ) := (one_le_div hR_pos).mpr hge
      exact hx (max_eq_left (by linarith)))
  have hf_apply : ∀ x, f x = max 0 (1 - (d x : ℝ) / (R : ℝ)) := fun _ => rfl
  have hf_y0 : f y₀ = 1 := by simp [hf_apply, hd0]
  have hf_01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => by
    rw [hf_apply]
    refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    have : 0 ≤ (d x : ℝ) / (R : ℝ) := by positivity
    linarith
  have hsupp_sub : f.support ⊆ S := Finsupp.support_onFinset_subset
  have hl2 : ∑ x ∈ f.support, (f x) ^ 2 ≤ (A : ℝ) * ((R : ℝ) + 1) := by
    calc ∑ x ∈ f.support, (f x) ^ 2
        ≤ ∑ _x ∈ f.support, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          have := hf_01 x; nlinarith
      _ = (f.support.card : ℝ) := by simp
      _ ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hsupp_sub
      _ ≤ (A : ℝ) * ((R : ℝ) + 1) := by exact_mod_cast hS_card
  have hE1 : (∑ i : Fin 9, ∑' x : X, (f (α (FreeInvolutions.gen i) x) - f x) ^ 2) ≤
      18 * (A : ℝ) * ((R : ℝ) + 1) / (R : ℝ) ^ 2 := by
    have hgen : ∀ i : Fin 9,
        (∑' x : X, (f (α (FreeInvolutions.gen i) x) - f x) ^ 2) ≤
          2 * (A : ℝ) * ((R : ℝ) + 1) / (R : ℝ) ^ 2 := by
      intro i
      let U : Finset X := S ∪ S.image (α (FreeInvolutions.gen i))
      have hzero : ∀ x ∉ U, (f (α (FreeInvolutions.gen i) x) - f x) ^ 2 = 0 := by
        intro x hx
        have hx1 : x ∉ f.support := fun h => hx (Finset.mem_union_left _ (hsupp_sub h))
        have hx2 : α (FreeInvolutions.gen i) x ∉ f.support := fun h => by
          apply hx
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨α (FreeInvolutions.gen i) x, hsupp_sub h, ?_⟩)
          rw [← Equiv.Perm.mul_apply, ← map_mul, freeInv_gen_mul_self, map_one]; rfl
        rw [Finsupp.notMem_support_iff.mp hx1, Finsupp.notMem_support_iff.mp hx2, sub_self, zero_pow two_ne_zero]
      rw [tsum_eq_sum hzero]
      have hstep : ∀ x : X, (f (α (FreeInvolutions.gen i) x) - f x) ^ 2 ≤ 1 / (R : ℝ) ^ 2 := by
        intro x
        have habs : |f (α (FreeInvolutions.gen i) x) - f x| ≤ 1 / (R : ℝ) := by
          rw [hf_apply, hf_apply]
          have hmax : |max (0 : ℝ) (1 - (d (α (FreeInvolutions.gen i) x) : ℝ) / (R : ℝ)) -
              max 0 (1 - (d x : ℝ) / (R : ℝ))| ≤
              |(1 - (d (α (FreeInvolutions.gen i) x) : ℝ) / (R : ℝ)) - (1 - (d x : ℝ) / (R : ℝ))| :=
            abs_max_zero_sub _ _
          have hdiff : |(1 - (d (α (FreeInvolutions.gen i) x) : ℝ) / (R : ℝ)) - (1 - (d x : ℝ) / (R : ℝ))| =
              |((d (α (FreeInvolutions.gen i) x) : ℝ) - (d x : ℝ))| / (R : ℝ) := by
            rw [show (1 - (d (α (FreeInvolutions.gen i) x) : ℝ) / (R : ℝ)) - (1 - (d x : ℝ) / (R : ℝ)) =
                -(((d (α (FreeInvolutions.gen i) x) : ℝ) - (d x : ℝ)) / (R : ℝ)) by ring,
              abs_neg, abs_div, abs_of_pos hR_pos]
          have h1 : |((d (α (FreeInvolutions.gen i) x) : ℝ) - (d x : ℝ))| ≤ 1 := by
            have hlip' := hlip i x
            have hcast : (((d (α (FreeInvolutions.gen i) x) : ℤ) - (d x : ℤ)).natAbs : ℝ) =
                |((d (α (FreeInvolutions.gen i) x) : ℝ) - (d x : ℝ))| := by
              rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
            rw [← hcast]
            exact_mod_cast hlip'
          exact hmax.trans (by rw [hdiff]; exact div_le_div_of_nonneg_right h1 hR_pos.le)
        calc (f (α (FreeInvolutions.gen i) x) - f x) ^ 2
            = |f (α (FreeInvolutions.gen i) x) - f x| ^ 2 := (sq_abs _).symm
          _ ≤ (1 / (R : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = 1 / (R : ℝ) ^ 2 := by ring
      have hU_card : (U.card : ℝ) ≤ 2 * (A : ℝ) * ((R : ℝ) + 1) := by
        have h1 : U.card ≤ S.card + (S.image (α (FreeInvolutions.gen i))).card := Finset.card_union_le _ _
        have h2 : (S.image (α (FreeInvolutions.gen i))).card ≤ S.card := Finset.card_image_le
        have h3 : U.card ≤ 2 * (A * (R + 1)) := by omega
        have h4 : (U.card : ℝ) ≤ ((2 * (A * (R + 1)) : ℕ) : ℝ) := by exact_mod_cast h3
        push_cast at h4; linarith
      calc ∑ x ∈ U, (f (α (FreeInvolutions.gen i) x) - f x) ^ 2
          ≤ ∑ _x ∈ U, (1 / (R : ℝ) ^ 2) := Finset.sum_le_sum fun x _ => hstep x
        _ = (U.card : ℝ) * (1 / (R : ℝ) ^ 2) := by simp
        _ ≤ (2 * (A : ℝ) * ((R : ℝ) + 1)) * (1 / (R : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hU_card (by positivity)
        _ = 2 * (A : ℝ) * ((R : ℝ) + 1) / (R : ℝ) ^ 2 := by ring
    calc ∑ i : Fin 9, ∑' x : X, (f (α (FreeInvolutions.gen i) x) - f x) ^ 2
        ≤ ∑ _i : Fin 9, (2 * (A : ℝ) * ((R : ℝ) + 1) / (R : ℝ) ^ 2) :=
          Finset.sum_le_sum fun i _ => hgen i
      _ = 18 * (A : ℝ) * ((R : ℝ) + 1) / (R : ℝ) ^ 2 := by simp; ring
  have hmain := walks_range_variational α μ y₀ n hn2 f (by rw [hf_y0]; norm_num)
  rw [hf_y0, one_pow, div_one] at hmain
  have hR1 : (R : ℝ) + 1 ≤ 3 * Real.sqrt (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    linarith
  have hn_div_R2 : (n : ℝ) / (R : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hR_pos)]
    have h1 : n < R * R := Nat.lt_succ_sqrt n
    have h2 : (n : ℝ) < ((R * R : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2; nlinarith
  have hsecond : ((n : ℝ) / 2) * μ.secondMoment *
      (18 * (A : ℝ) * ((R : ℝ) + 1) / (R : ℝ) ^ 2) ≤
      27 * μ.secondMoment * (A : ℝ) * Real.sqrt (n : ℝ) := by
    have hrew : ((n : ℝ) / 2) * μ.secondMoment * (18 * (A : ℝ) * ((R : ℝ) + 1) / (R : ℝ) ^ 2) =
        9 * μ.secondMoment * (A : ℝ) * (((n : ℝ) / (R : ℝ) ^ 2) * ((R : ℝ) + 1)) := by ring
    rw [hrew]
    have h1 : ((n : ℝ) / (R : ℝ) ^ 2) * ((R : ℝ) + 1) ≤ 1 * (3 * Real.sqrt (n : ℝ)) :=
      mul_le_mul hn_div_R2 hR1 (by positivity) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (secondMoment_nonneg μ)) (Nat.cast_nonneg A))
    linarith
  have hcomb : (∑ x ∈ f.support, (f x) ^ 2) +
      ((n : ℝ) / 2) * μ.secondMoment *
        (∑ i : Fin 9, ∑' x : X, (f (α (FreeInvolutions.gen i) x) - f x) ^ 2) ≤
      (3 * (A : ℝ) + 27 * μ.secondMoment * (A : ℝ)) * Real.sqrt (n : ℝ) := by
    have hl2' : ∑ x ∈ f.support, (f x) ^ 2 ≤ 3 * (A : ℝ) * Real.sqrt (n : ℝ) := by
      calc ∑ x ∈ f.support, (f x) ^ 2
          ≤ (A : ℝ) * ((R : ℝ) + 1) := hl2
        _ ≤ (A : ℝ) * (3 * Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_left hR1 (Nat.cast_nonneg A)
        _ = 3 * (A : ℝ) * Real.sqrt (n : ℝ) := by ring
    have hE1' := mul_le_mul_of_nonneg_left hE1 (mul_nonneg (by positivity : 0 ≤ (n : ℝ) / 2) (secondMoment_nonneg μ))
    have hsum : (3 * (A : ℝ) + 27 * μ.secondMoment * (A : ℝ)) * Real.sqrt (n : ℝ) =
        3 * (A : ℝ) * Real.sqrt (n : ℝ) + 27 * μ.secondMoment * (A : ℝ) * Real.sqrt (n : ℝ) := by ring
    linarith [hsecond, hl2', hE1', hsum]
  calc ∫ ω, ((Finset.image (fun t : Fin n => α (walkPos ω t.val) y₀) Finset.univ).card : ℝ) ∂(pathMeasure μ)
      ≤ Real.exp 2 * ((3 * (A : ℝ) + 27 * μ.secondMoment * (A : ℝ)) * Real.sqrt (n : ℝ)) :=
        hmain.trans (mul_le_mul_of_nonneg_left hcomb (Real.exp_pos 2).le)
    _ = (Real.exp 2 * (3 * (A : ℝ) + 27 * μ.secondMoment * (A : ℝ))) * Real.sqrt (n : ℝ) := by ring
    _ ≤ K * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

set_option maxHeartbeats 600000 in
open Classical in
/-- Comb specialization of `walks_range_variational` (`[DA]` Lemma 3.3): on ANY comb `C : Comb ℕ`
and ANY starting site `y₀ : CombSite C`, the expected number of distinct sites in
`{combSitePerm C (walkPos ω t) y₀ : t < n}` is `O(n^{3/4})`. -/
theorem walks_range_comb (C : Comb ℕ) (μ : ExpTailSymmetricLaw) (y₀ : CombSite C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
      ∫ ω, ((Finset.image (fun t : Fin n => combSitePerm C (walkPos ω t.val) y₀) Finset.univ).card : ℝ)
        ∂(pathMeasure μ) ≤ K * (n : ℝ) ^ (3 / 4 : ℝ) := by
  classical
  haveI : Countable (CombSite C) := combSite_countable C
  -- Use `R₁ = Nat.sqrt (Nat.sqrt n) + 1` (spine scale ~ n^{1/4}) and `R₂ = Nat.sqrt n + 1` (tooth scale ~ n^{1/2}).
  let K : ℝ := max 1 (4 * Real.exp 2 * (25 + 540 * μ.secondMoment))
  refine ⟨K, by positivity, fun n hn => ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    have hint : ∫ ω, ((Finset.image (fun t : Fin 1 => combSitePerm C (walkPos ω t.val) y₀) Finset.univ).card : ℝ)
        ∂(pathMeasure μ) ≤ 1 := by
      rw [expected_range_eq_sum_nonReturn]
      simp only [Finset.range_one, Finset.sum_singleton, nonReturnProb, Finset.univ_eq_empty,
        Finset.prod_empty, probN]
      have hts : (∑' _w : Fin 0 → W9, if ∀ r : Fin 0, combSitePerm C (finWalkPos _w (r.val + 1))⁻¹ y₀ ≠ y₀ then (1 : ℝ) else 0) = 1 := by
        rw [tsum_fintype, Fintype.sum_unique]; simp
      linarith
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    exact hint.trans (le_max_left _ _)
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let R2 : ℕ := Nat.sqrt n + 1
  let R1 : ℕ := Nat.sqrt (Nat.sqrt n) + 1
  have hR1_pos : (0 : ℝ) < (R1 : ℝ) := by positivity
  have hR2_pos : (0 : ℝ) < (R2 : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  -- Bounds on R1 and R2 in terms of n^{1/4} and n^{1/2}:
  have hsqrt_le_R2 : Real.sqrt (n : ℝ) ≤ (R2 : ℝ) := by
    have h1 : n < R2 * R2 := Nat.lt_succ_sqrt n
    have h2 : (n : ℝ) < ((R2 * R2 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact Real.sqrt_le_iff.mpr ⟨hR2_pos.le, by nlinarith⟩
  have hR2_le : (R2 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have hle : ((Nat.sqrt n * Nat.sqrt n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le n
      push_cast at hle; nlinarith
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; nlinarith
    have : (R2 : ℝ) = (Nat.sqrt n : ℝ) + 1 := by dsimp only [R2]; push_cast; ring
    linarith
  have hR1_le : (R1 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hq4 : ((Nat.sqrt (Nat.sqrt n) : ℝ)) ^ 4 ≤ (n : ℝ) := by
      have h1 : Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n) ≤ Nat.sqrt n := Nat.sqrt_le _
      have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      have h1' : (Nat.sqrt (Nat.sqrt n) : ℝ) ^ 2 ≤ (Nat.sqrt n : ℝ) := by
        have : ((Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n) : ℕ) : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast h1
        push_cast at this; nlinarith
      have h2' : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by
        have : ((Nat.sqrt n * Nat.sqrt n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
        push_cast at this; nlinarith
      calc ((Nat.sqrt (Nat.sqrt n) : ℝ)) ^ 4
          = (((Nat.sqrt (Nat.sqrt n) : ℝ)) ^ 2) ^ 2 := by ring
        _ ≤ (Nat.sqrt n : ℝ) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1' 2
        _ ≤ (n : ℝ) := h2'
    have hsq1 : (Nat.sqrt (Nat.sqrt n) : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hpow : (((Nat.sqrt (Nat.sqrt n) : ℝ)) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ ((n : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq4) (by norm_num)
      rw [← Real.rpow_mul (Nat.cast_nonneg _), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
      exact hpow
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
    have : (R1 : ℝ) = (Nat.sqrt (Nat.sqrt n) : ℝ) + 1 := by dsimp only [R1]; push_cast; ring
    linarith
  have hR1_ge : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (R1 : ℝ) * Real.sqrt 2 := by
    -- Actually `(R1 : ℝ) ^ 4 ≥ n` directly? Wait: `Nat.sqrt n < R1^2`, so `n < (Nat.sqrt n + 1)^2 ≤ (R1^2)^2 = R1^4`!
    have h1 : Nat.sqrt n < R1 * R1 := Nat.lt_succ_sqrt (Nat.sqrt n)
    have h2 : Nat.sqrt n + 1 ≤ R1 * R1 := h1
    have h3 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have h4 : n ≤ (R1 * R1) * (R1 * R1) := le_trans h3.le (Nat.mul_le_mul h2 h2)
    have h4' : (n : ℝ) ≤ (R1 : ℝ) ^ 4 := by
      have : (n : ℝ) ≤ (((R1 * R1) * (R1 * R1) : ℕ) : ℝ) := by exact_mod_cast h4
      push_cast at this; linarith
    have hpow : (n : ℝ) ^ (1 / 4 : ℝ) ≤ ((R1 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hn_pos.le (by exact_mod_cast h4') (by norm_num)
    rw [← Real.rpow_mul hR1_pos.le, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
    have : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith
  have hR1_ge_exact : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (R1 : ℝ) := by
    have h1 : Nat.sqrt n + 1 ≤ R1 * R1 := Nat.lt_succ_sqrt (Nat.sqrt n)
    have h3 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have h4 : (n : ℝ) ≤ (R1 : ℝ) ^ 4 := by
      have : (n : ℝ) ≤ (((R1 * R1) * (R1 * R1) : ℕ) : ℝ) := by
        exact_mod_cast le_trans h3.le (Nat.mul_le_mul h1 h1)
      push_cast at this; linarith
    have hpow : (n : ℝ) ^ (1 / 4 : ℝ) ≤ ((R1 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hn_pos.le (by exact_mod_cast h4) (by norm_num)
    rw [← Real.rpow_mul hR1_pos.le, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
    exact hpow
  have hR2_ge_exact : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (R2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact hsqrt_le_R2
  -- Two cases: (A) `y₀` is deep on a tooth (`k₀ > R2`), use 1D tooth bump; (B) otherwise use 2-scale bump!
  have hdeep : ∀ (j₀ : ℕ) (k₀ : ℕ) (hk1 : 1 ≤ k₀) (hkl : k₀ ≤ C.len j₀), R2 < k₀ →
      y₀ = CombSite.tooth j₀ k₀ hk1 hkl →
      ∫ ω, ((Finset.image (fun t : Fin n => combSitePerm C (walkPos ω t.val) y₀) Finset.univ).card : ℝ)
        ∂(pathMeasure μ) ≤ K * (n : ℝ) ^ (3 / 4 : ℝ) := by
    intro j₀ k₀ hk1 hkl hkgt hy0
    subst hy0
    let S : Finset (CombSite C) := (Finset.Icc 1 (C.len j₀)).attach.filter (fun k =>
      ((k.val : ℤ) - (k₀ : ℤ)).natAbs ≤ R2) |>.image (fun k =>
        CombSite.tooth j₀ k.val (Finset.mem_Icc.mp k.property).1 (Finset.mem_Icc.mp k.property).2)
    let val : CombSite C → ℝ := fun y => match y with
      | .spine _ => 0
      | .tooth j k _ _ => if j = j₀ then max 0 (1 - (((k : ℤ) - (k₀ : ℤ)).natAbs : ℝ) / (R2 : ℝ)) else 0
    let f : CombSite C →₀ ℝ := Finsupp.onFinset S val (fun y hy => by
      cases y with
      | spine z => exact absurd rfl hy
      | tooth j k hk1' hkl' =>
        dsimp only [val] at hy
        split_ifs at hy with hj
        · subst hj
          have hdist : ((k : ℤ) - (k₀ : ℤ)).natAbs ≤ R2 := by
            by_contra hgt
            have hge : (R2 : ℝ) ≤ (((k : ℤ) - (k₀ : ℤ)).natAbs : ℝ) := by exact_mod_cast (Nat.le_of_not_ge hgt)
            have hdiv : 1 ≤ (((k : ℤ) - (k₀ : ℤ)).natAbs : ℝ) / (R2 : ℝ) := (one_le_div hR2_pos).mpr hge
            exact hy (max_eq_left (by linarith))
          refine Finset.mem_image.mpr ⟨⟨k, Finset.mem_Icc.mpr ⟨hk1', hkl'⟩⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hdist⟩
        · exact absurd rfl hy)
    have hf_y0 : f (CombSite.tooth j₀ k₀ hk1 hkl) = 1 := by
      change val (CombSite.tooth j₀ k₀ hk1 hkl) = 1
      simp [val]
    have hS_card : S.card ≤ 2 * R2 + 1 := by
      have h1 : S.card ≤ ((Finset.Icc ((k₀ : ℤ) - (R2 : ℤ)) ((k₀ : ℤ) + (R2 : ℤ)))).card := by
        refine Finset.card_le_card_of_injOn (fun y => match y with | .tooth _ k _ _ => (k : ℤ) | .spine _ => 0) ?_ ?_
        · intro y hy
          obtain ⟨⟨k, hk⟩, hkf, rfl⟩ := Finset.mem_image.mp hy
          have hd : ((k : ℤ) - (k₀ : ℤ)).natAbs ≤ R2 := (Finset.mem_filter.mp hkf).2
          exact Finset.mem_Icc.mpr (by dsimp only; omega)
        · intro y₁ hy₁ y₂ hy₂ heq
          obtain ⟨⟨k₁, hk₁⟩, _, rfl⟩ := Finset.mem_image.mp hy₁
          obtain ⟨⟨k₂, hk₂⟩, _, rfl⟩ := Finset.mem_image.mp hy₂
          dsimp only at heq
          have hk12 : k₁ = k₂ := Int.ofNat.inj heq
          subst hk12; rfl
      have h2 : (Finset.Icc ((k₀ : ℤ) - (R2 : ℤ)) ((k₀ : ℤ) + (R2 : ℤ))).card = 2 * R2 + 1 := by
        rw [Int.card_Icc]; omega
      omega
    have hsupp_sub : f.support ⊆ S := Finsupp.support_onFinset_subset
    have hl2 : ∑ x ∈ f.support, (f x) ^ 2 ≤ 2 * (R2 : ℝ) + 1 := by
      calc ∑ x ∈ f.support, (f x) ^ 2
          ≤ ∑ _x ∈ f.support, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
            have h01 : 0 ≤ f x ∧ f x ≤ 1 := by
              change 0 ≤ val x ∧ val x ≤ 1
              cases x with
              | spine _ => simp [val]
              | tooth j k _ _ =>
                dsimp only [val]; split_ifs
                · refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
                  have : 0 ≤ (((k : ℤ) - (k₀ : ℤ)).natAbs : ℝ) / (R2 : ℝ) := by positivity
                  linarith
                · norm_num
            nlinarith
        _ = (f.support.card : ℝ) := by simp
        _ ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hsupp_sub
        _ ≤ 2 * (R2 : ℝ) + 1 := by
          have : (S.card : ℝ) ≤ ((2 * R2 + 1 : ℕ) : ℝ) := by exact_mod_cast hS_card
          push_cast at this; linarith
    have hstep : ∀ (i : Fin 9) (y : CombSite C),
        |f (combSitePerm C (FreeInvolutions.gen i) y) - f y| ≤ 1 / (R2 : ℝ) := by
      intro i y
      change |val (combGenSiteFun C i y) - val y| ≤ 1 / (R2 : ℝ)
      have hgen_diff : ∀ (k₁ k₂ : ℕ), ((k₁ : ℤ) - (k₂ : ℤ)).natAbs ≤ 1 →
          |max (0 : ℝ) (1 - (((k₁ : ℤ) - (k₀ : ℤ)).natAbs : ℝ) / (R2 : ℝ)) -
           max 0 (1 - (((k₂ : ℤ) - (k₀ : ℤ)).natAbs : ℝ) / (R2 : ℝ))| ≤ 1 / (R2 : ℝ) := by
        intro k₁ k₂ h12
        refine (abs_max_zero_sub _ _).trans ?_
        have hrew : (1 - (((k₁ : ℤ) - (k₀ : ℤ)).natAbs : ℝ) / (R2 : ℝ)) -
            (1 - (((k₂ : ℤ) - (k₀ : ℤ)).natAbs : ℝ) / (R2 : ℝ)) =
            ((((k₂ : ℤ) - (k₀ : ℤ)).natAbs : ℝ) - (((k₁ : ℤ) - (k₀ : ℤ)).natAbs : ℝ)) / (R2 : ℝ) := by ring
        rw [hrew, abs_div, abs_of_pos hR2_pos]
        refine div_le_div_of_nonneg_right ?_ hR2_pos.le
        have htri : |(((k₂ : ℤ) - (k₀ : ℤ)).natAbs : ℤ) - (((k₁ : ℤ) - (k₀ : ℤ)).natAbs : ℤ)| ≤ 1 :=
          abs_le.mpr ⟨by omega, by omega⟩
        exact_mod_cast htri
      have hval_k1 : ∀ (hk1' : 1 ≤ 1) (hkl' : 1 ≤ C.len j₀),
          val (CombSite.tooth j₀ 1 hk1' hkl') = 0 := by
        intro hk1' hkl'
        simp only [val, ↓reduceIte]
        have hdist : R2 ≤ ((1 : ℤ) - (k₀ : ℤ)).natAbs := by omega
        have hge : (R2 : ℝ) ≤ (((1 : ℤ) - (k₀ : ℤ)).natAbs : ℝ) := by exact_mod_cast hdist
        have hdiv : 1 ≤ (((1 : ℤ) - (k₀ : ℤ)).natAbs : ℝ) / (R2 : ℝ) := (one_le_div hR2_pos).mpr hge
        exact max_eq_left (by linarith)
      cases y with
      | spine z =>
        rcases combGenSiteFun_spine_step C i z with ⟨z', hz'⟩ | ⟨j', hk1', hkl', hj'⟩
        · rw [hz']; simp only [val, sub_self, abs_zero]; positivity
        · rw [hj']
          by_cases hj : j' = j₀
          · subst hj; rw [hval_k1 hk1' hkl']; simp only [val, sub_self, abs_zero]; positivity
          · simp only [val, if_neg hj, sub_self, abs_zero]; positivity
      | tooth j k hk1' hkl' =>
        rcases combGenSiteFun_tooth_step C i j k hk1' hkl' with ⟨hk1eq, hsp⟩ | ⟨k', hk1'', hkl'', hto, h12⟩
        · rw [hsp]
          subst hk1eq
          by_cases hj : j = j₀
          · subst hj; rw [hval_k1 hk1' hkl']; simp only [val, sub_self, abs_zero]; positivity
          · simp only [val, if_neg hj, sub_self, abs_zero]; positivity
        · rw [hto]
          by_cases hj : j = j₀
          · subst hj; simp only [val, ↓reduceIte]; exact hgen_diff k' k h12
          · simp only [val, if_neg hj, sub_self, abs_zero]; positivity
    have hE1 : (∑ i : Fin 9, ∑' x : CombSite C, (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2) ≤
        18 * (2 * (R2 : ℝ) + 1) / (R2 : ℝ) ^ 2 := by
      calc ∑ i : Fin 9, ∑' x : CombSite C, (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2
          ≤ ∑ _i : Fin 9, (2 * (2 * (R2 : ℝ) + 1) / (R2 : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            let U := S ∪ S.image (combSitePerm C (FreeInvolutions.gen i))
            have hzero : ∀ x ∉ U, (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2 = 0 := by
              intro x hx
              have hx1 : x ∉ f.support := fun h => hx (Finset.mem_union_left _ (hsupp_sub h))
              have hx2 : combSitePerm C (FreeInvolutions.gen i) x ∉ f.support := fun h => by
                apply hx
                refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨combSitePerm C (FreeInvolutions.gen i) x, hsupp_sub h, ?_⟩)
                rw [← Equiv.Perm.mul_apply, ← map_mul, freeInv_gen_mul_self, map_one]; rfl
              rw [Finsupp.notMem_support_iff.mp hx1, Finsupp.notMem_support_iff.mp hx2, sub_self, zero_pow two_ne_zero]
            rw [tsum_eq_sum hzero]
            have hU : (U.card : ℝ) ≤ 2 * (2 * (R2 : ℝ) + 1) := by
              have h1 : U.card ≤ S.card + S.card := (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
              have h2 : U.card ≤ 2 * (2 * R2 + 1) := by omega
              have h3 : (U.card : ℝ) ≤ ((2 * (2 * R2 + 1) : ℕ) : ℝ) := by exact_mod_cast h2
              push_cast at h3; linarith
            calc ∑ x ∈ U, (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2
                ≤ ∑ _x ∈ U, (1 / (R2 : ℝ) ^ 2) := Finset.sum_le_sum fun x _ => by
                  calc (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2
                      = |f (combSitePerm C (FreeInvolutions.gen i) x) - f x| ^ 2 := (sq_abs _).symm
                    _ ≤ (1 / (R2 : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hstep i x) 2
                    _ = 1 / (R2 : ℝ) ^ 2 := by ring
              _ = (U.card : ℝ) * (1 / (R2 : ℝ) ^ 2) := by simp
              _ ≤ (2 * (2 * (R2 : ℝ) + 1)) * (1 / (R2 : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hU (by positivity)
              _ = 2 * (2 * (R2 : ℝ) + 1) / (R2 : ℝ) ^ 2 := by ring
        _ = 18 * (2 * (R2 : ℝ) + 1) / (R2 : ℝ) ^ 2 := by simp; ring
    have hmain := walks_range_variational (combSitePerm C) μ (CombSite.tooth j₀ k₀ hk1 hkl) n hn2 f (by rw [hf_y0]; norm_num)
    rw [hf_y0, one_pow, div_one] at hmain
    have h12_le_34 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have h1_le_34 : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
    have h2R2_1 : 2 * (R2 : ℝ) + 1 ≤ 5 * (n : ℝ) ^ (3 / 4 : ℝ) := by linarith
    have hn_div_R2 : (n : ℝ) / (R2 : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hR2_pos)]
      have h1 : n < R2 * R2 := Nat.lt_succ_sqrt n
      have h2 : (n : ℝ) < ((R2 * R2 : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2; nlinarith
    have hterm2 : ((n : ℝ) / 2) * μ.secondMoment * (18 * (2 * (R2 : ℝ) + 1) / (R2 : ℝ) ^ 2) ≤
        45 * μ.secondMoment * (n : ℝ) ^ (3 / 4 : ℝ) := by
      have hrew : ((n : ℝ) / 2) * μ.secondMoment * (18 * (2 * (R2 : ℝ) + 1) / (R2 : ℝ) ^ 2) =
          9 * μ.secondMoment * (((n : ℝ) / (R2 : ℝ) ^ 2) * (2 * (R2 : ℝ) + 1)) := by ring
      rw [hrew]
      have h1 : ((n : ℝ) / (R2 : ℝ) ^ 2) * (2 * (R2 : ℝ) + 1) ≤ 1 * (5 * (n : ℝ) ^ (3 / 4 : ℝ)) :=
        mul_le_mul hn_div_R2 h2R2_1 (by positivity) (by norm_num)
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (secondMoment_nonneg μ))
      linarith
    have hE1' := mul_le_mul_of_nonneg_left hE1 (mul_nonneg (by positivity : 0 ≤ (n : ℝ) / 2) (secondMoment_nonneg μ))
    have hcomb : (∑ x ∈ f.support, (f x) ^ 2) +
        ((n : ℝ) / 2) * μ.secondMoment * (∑ i : Fin 9, ∑' x : CombSite C, (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2) ≤
        (5 + 45 * μ.secondMoment) * (n : ℝ) ^ (3 / 4 : ℝ) := by linarith
    calc ∫ ω, ((Finset.image (fun t : Fin n => combSitePerm C (walkPos ω t.val) (CombSite.tooth j₀ k₀ hk1 hkl)) Finset.univ).card : ℝ)
          ∂(pathMeasure μ)
        ≤ Real.exp 2 * ((5 + 45 * μ.secondMoment) * (n : ℝ) ^ (3 / 4 : ℝ)) :=
          hmain.trans (mul_le_mul_of_nonneg_left hcomb (Real.exp_pos 2).le)
      _ = (Real.exp 2 * (5 + 45 * μ.secondMoment)) * (n : ℝ) ^ (3 / 4 : ℝ) := by ring
      _ ≤ K * (n : ℝ) ^ (3 / 4 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          have h1 : Real.exp 2 * (5 + 45 * μ.secondMoment) ≤ 4 * Real.exp 2 * (25 + 540 * μ.secondMoment) := by
            have := Real.exp_pos 2
            have := secondMoment_nonneg μ
            nlinarith
          exact h1.trans (le_max_right _ _)
  -- Now handle shallow / spine `y₀`:
  by_cases hcase : ∃ j₀ k₀ hk1 hkl, R2 < k₀ ∧ y₀ = CombSite.tooth j₀ k₀ hk1 hkl
  · obtain ⟨j₀, k₀, hk1, hkl, hkgt, hy0⟩ := hcase
    exact hdeep j₀ k₀ hk1 hkl hkgt hy0
  -- Case B: `y₀ = spine z₀`, OR `y₀ = tooth j₀ k₀` with `k₀ ≤ R2`.
  -- Set `z₀` = spine coordinate (`z` or `C.attach j₀`), and use 2-scale bump with spine radius `R1`, tooth radius `2 * R2`!
  let z₀ : ℤ := match y₀ with
    | .spine z => z
    | .tooth j _ _ _ => C.attach j
  let gSpine : ℤ → ℝ := fun z => max 0 (1 - ((z - z₀).natAbs : ℝ) / (R1 : ℝ))
  let gTooth : ℕ → ℝ := fun k => max 0 (1 - (k : ℝ) / (2 * (R2 : ℝ)))
  let val : CombSite C → ℝ := fun y => match y with
    | .spine z => gSpine z
    | .tooth j k _ _ => gSpine (C.attach j) * gTooth k
  have hgSpine_01 : ∀ z, 0 ≤ gSpine z ∧ gSpine z ≤ 1 := fun z => by
    dsimp only [gSpine]
    refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    have : 0 ≤ ((z - z₀).natAbs : ℝ) / (R1 : ℝ) := by positivity
    linarith
  have hgTooth_01 : ∀ k, 0 ≤ gTooth k ∧ gTooth k ≤ 1 := fun k => by
    dsimp only [gTooth]
    refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    have : 0 ≤ (k : ℝ) / (2 * (R2 : ℝ)) := by positivity
    linarith
  have hgSpine_zero : ∀ z, R1 ≤ (z - z₀).natAbs → gSpine z = 0 := fun z hz => by
    dsimp only [gSpine]
    have hge : (R1 : ℝ) ≤ ((z - z₀).natAbs : ℝ) := by exact_mod_cast hz
    exact max_eq_left (by have := (one_le_div hR1_pos).mpr hge; linarith)
  have hgTooth_zero : ∀ k, 2 * R2 ≤ k → gTooth k = 0 := fun k hk => by
    dsimp only [gTooth]
    have hge : 2 * (R2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpos2 : (0 : ℝ) < 2 * (R2 : ℝ) := by positivity
    exact max_eq_left (by have := (one_le_div hpos2).mpr hge; linarith)
  -- Build finite support set `S`
  let spineZ : Finset ℤ := Finset.Icc (z₀ - (R1 : ℤ)) (z₀ + (R1 : ℤ))
  let spineSet : Finset (CombSite C) := spineZ.image CombSite.spine
  let toothSet : Finset (CombSite C) := spineZ.biUnion fun z =>
    if h : ∃ j, C.attach j = z then
      ((Finset.Icc 1 (min (C.len h.choose) (2 * R2))).attach).image fun k =>
        CombSite.tooth h.choose k.val (Finset.mem_Icc.mp k.property).1
          (le_trans (Finset.mem_Icc.mp k.property).2 (min_le_left _ _))
    else ∅
  let S : Finset (CombSite C) := spineSet ∪ toothSet
  have hS_supp : ∀ y : CombSite C, val y ≠ 0 → y ∈ S := by
    intro y hy
    cases y with
    | spine z =>
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, ?_, rfl⟩)
      have hlt : (z - z₀).natAbs < R1 := by
        by_contra hge
        exact hy (hgSpine_zero z (Nat.le_of_not_lt hge))
      rw [Finset.mem_Icc]; omega
    | tooth j k hk1' hkl' =>
      dsimp only [val] at hy
      have h1 : gSpine (C.attach j) ≠ 0 := left_ne_zero_of_mul hy
      have h2 : gTooth k ≠ 0 := right_ne_zero_of_mul hy
      have hlt1 : (C.attach j - z₀).natAbs < R1 := by
        by_contra hge; exact h1 (hgSpine_zero _ (Nat.le_of_not_lt hge))
      have hlt2 : k < 2 * R2 := by
        by_contra hge; exact h2 (hgTooth_zero _ (Nat.le_of_not_lt hge))
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C.attach j, ?_, ?_⟩)
      · rw [Finset.mem_Icc]; omega
      · have hex : ∃ j', C.attach j' = C.attach j := ⟨j, rfl⟩
        rw [dif_pos hex]
        have huniq : hex.choose = j := C.attach_inj hex.choose_spec
        refine Finset.mem_image.mpr ⟨⟨k, Finset.mem_Icc.mpr ⟨hk1', le_min (by rw [huniq]; exact hkl') hlt2.le⟩⟩,
          Finset.mem_attach _ _, ?_⟩
        dsimp only
        have : ∀ (j₁ j₂ : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ C.len j₁) (h3 : k ≤ C.len j₂),
            j₁ = j₂ → CombSite.tooth j₁ k h1 h2 = CombSite.tooth j₂ k h1 h3 := by
          rintro _ _ _ _ _ rfl; rfl
        exact this _ _ _ _ _ huniq
  let f : CombSite C →₀ ℝ := Finsupp.onFinset S val hS_supp
  have hsupp_sub : f.support ⊆ S := Finsupp.support_onFinset_subset
  have hf_y0 : (1 / 2 : ℝ) ≤ f y₀ := by
    change (1 / 2 : ℝ) ≤ val y₀
    have hz_eq : (∀ z, y₀ = .spine z → z₀ = z) ∧ (∀ j k hk1 hkl, y₀ = .tooth j k hk1 hkl → z₀ = C.attach j) := by
      refine ⟨fun z hz => by dsimp only [z₀]; cases y₀ <;> cases hz; rfl,
              fun j k hk1 hkl ht => by dsimp only [z₀]; cases y₀ <;> cases ht; rfl⟩
    cases hy0 : y₀ with
    | spine z =>
      have hz : z₀ = z := hz_eq.1 z hy0
      change (1 / 2 : ℝ) ≤ gSpine z
      dsimp only [gSpine]
      rw [hz]; simp; norm_num
    | tooth j k hk1' hkl' =>
      have hk_le : k ≤ R2 := by
        by_contra hgt
        exact hcase ⟨j, k, hk1', hkl', Nat.lt_of_not_ge hgt, hy0⟩
      have hz : z₀ = C.attach j := hz_eq.2 j k hk1' hkl' hy0
      change (1 / 2 : ℝ) ≤ gSpine (C.attach j) * gTooth k
      dsimp only [gSpine]
      rw [hz]
      simp only [sub_self, Int.natAbs_zero, Nat.cast_zero, zero_div, sub_zero,
        max_eq_right (by norm_num : (0 : ℝ) ≤ 1), one_mul, gTooth]
      have hdiv : (k : ℝ) / (2 * (R2 : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (k : ℝ) ≤ (R2 : ℝ) := by exact_mod_cast hk_le
        linarith
      exact le_trans (by linarith) (le_max_right _ _)
  have hspineZ_card : spineZ.card = 2 * R1 + 1 := by
    rw [Int.card_Icc]; omega
  have hS_card : S.card ≤ (2 * R1 + 1) * (2 * R2 + 1) := by
    have hsp : spineSet.card ≤ 2 * R1 + 1 := Finset.card_image_le.trans hspineZ_card.le
    have hto : toothSet.card ≤ (2 * R1 + 1) * (2 * R2) := by
      calc toothSet.card
          ≤ ∑ z ∈ spineZ, (if h : ∃ j, C.attach j = z then
              (((Finset.Icc 1 (min (C.len h.choose) (2 * R2))).attach).image fun k =>
                CombSite.tooth h.choose k.val (Finset.mem_Icc.mp k.property).1
                  (le_trans (Finset.mem_Icc.mp k.property).2 (min_le_left _ _))).card
            else 0) := by
            refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun z _ => ?_)
            split_ifs <;> simp
        _ ≤ ∑ _z ∈ spineZ, (2 * R2) := Finset.sum_le_sum fun z _ => by
            split_ifs with h
            · refine Finset.card_image_le.trans ?_
              rw [Finset.card_attach, Nat.card_Icc]
              have := min_le_right (C.len h.choose) (2 * R2)
              omega
            · omega
        _ = spineZ.card * (2 * R2) := by simp
        _ = (2 * R1 + 1) * (2 * R2) := by rw [hspineZ_card]
    calc S.card ≤ spineSet.card + toothSet.card := Finset.card_union_le _ _
      _ ≤ (2 * R1 + 1) + (2 * R1 + 1) * (2 * R2) := Nat.add_le_add hsp hto
      _ = (2 * R1 + 1) * (2 * R2 + 1) := by ring
  have hl2 : ∑ x ∈ f.support, (f x) ^ 2 ≤ (2 * (R1 : ℝ) + 1) * (2 * (R2 : ℝ) + 1) := by
    calc ∑ x ∈ f.support, (f x) ^ 2
        ≤ ∑ _x ∈ f.support, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          have h01 : 0 ≤ f x ∧ f x ≤ 1 := by
            change 0 ≤ val x ∧ val x ≤ 1
            cases x with
            | spine z => exact hgSpine_01 z
            | tooth j k _ _ =>
              have h1 := hgSpine_01 (C.attach j)
              have h2 := hgTooth_01 k
              exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩
          nlinarith
      _ = (f.support.card : ℝ) := by simp
      _ ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hsupp_sub
      _ ≤ (2 * (R1 : ℝ) + 1) * (2 * (R2 : ℝ) + 1) := by exact_mod_cast hS_card
  -- Bound generator energy `E₁(f)` generator by generator!
  -- Generators 0,1,2,3: tooth edges (support `⊆ toothSet ∪ toothSet.image`, jump `≤ 1 / (2 * R2)`)
  -- Generator 4: attachment edges (support `⊆ spineSet ∪ spineSet.image`, jump `≤ 1 / (2 * R2)`)
  -- Generators 5,6: spine edges (support `⊆ spineSet ∪ spineSet.image`, jump `≤ 1 / R1`)
  -- Generators 7,8: identity on sites (energy = 0!)
  have hgSpine_lip : ∀ z₁ z₂ : ℤ, (z₁ - z₂).natAbs ≤ 1 → |gSpine z₁ - gSpine z₂| ≤ 1 / (R1 : ℝ) := by
    intro z₁ z₂ h12
    refine (abs_max_zero_sub _ _).trans ?_
    have hrew : (1 - ((z₁ - z₀).natAbs : ℝ) / (R1 : ℝ)) - (1 - ((z₂ - z₀).natAbs : ℝ) / (R1 : ℝ)) =
        (((z₂ - z₀).natAbs : ℝ) - ((z₁ - z₀).natAbs : ℝ)) / (R1 : ℝ) := by ring
    rw [hrew, abs_div, abs_of_pos hR1_pos]
    refine div_le_div_of_nonneg_right ?_ hR1_pos.le
    have htri : |((z₂ - z₀).natAbs : ℤ) - ((z₁ - z₀).natAbs : ℤ)| ≤ 1 :=
      abs_le.mpr ⟨by omega, by omega⟩
    exact_mod_cast htri
  have hgTooth_lip : ∀ k₁ k₂ : ℕ, ((k₁ : ℤ) - (k₂ : ℤ)).natAbs ≤ 1 →
      |gTooth k₁ - gTooth k₂| ≤ 1 / (2 * (R2 : ℝ)) := by
    intro k₁ k₂ h12
    have hpos2 : (0 : ℝ) < 2 * (R2 : ℝ) := by positivity
    refine (abs_max_zero_sub _ _).trans ?_
    have hrew : (1 - (k₁ : ℝ) / (2 * (R2 : ℝ))) - (1 - (k₂ : ℝ) / (2 * (R2 : ℝ))) =
        ((k₂ : ℝ) - (k₁ : ℝ)) / (2 * (R2 : ℝ)) := by ring
    rw [hrew, abs_div, abs_of_pos hpos2]
    refine div_le_div_of_nonneg_right ?_ hpos2.le
    have htri : |(k₂ : ℤ) - (k₁ : ℤ)| ≤ 1 := abs_le.mpr ⟨by omega, by omega⟩
    exact_mod_cast htri
  have hE_tooth : ∀ i : Fin 9, i.val < 4 →
      (∑' x : CombSite C, (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2) ≤
        2 * (2 * (R1 : ℝ) + 1) * (2 * (R2 : ℝ)) / (2 * (R2 : ℝ)) ^ 2 := by
    intro i hi
    let U := toothSet ∪ toothSet.image (combSitePerm C (FreeInvolutions.gen i))
    have hzero : ∀ x ∉ U, (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2 = 0 := by
      intro x hx
      cases x with
      | spine z =>
        change (val (combGenSiteFun C i (.spine z)) - val (.spine z)) ^ 2 = 0
        rw [combGenSiteFun_lt4_spine C i hi z, sub_self, zero_pow two_ne_zero]
      | tooth j k hk1' hkl' =>
        have hnot1 : val (.tooth j k hk1' hkl') = 0 := by
          by_contra hne
          have hmem := hS_supp (.tooth j k hk1' hkl') (show val (.tooth j k hk1' hkl') ≠ 0 from hne)
          rcases Finset.mem_union.mp hmem with hsp | hto
          · obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hsp; cases hz
          · exact hx (Finset.mem_union_left _ hto)
        have hnot2 : val (combGenSiteFun C i (.tooth j k hk1' hkl')) = 0 := by
          by_contra hne
          have hmem := hS_supp (combGenSiteFun C i (.tooth j k hk1' hkl'))
            (show val (combGenSiteFun C i (.tooth j k hk1' hkl')) ≠ 0 from hne)
          rcases Finset.mem_union.mp hmem with hsp | hto
          · obtain ⟨k', h1, h2, heq, _⟩ := combGenSiteFun_lt4_tooth C i hi j k hk1' hkl'
            obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hsp
            rw [heq] at hz; cases hz
          · apply hx
            refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨combSitePerm C (FreeInvolutions.gen i) (.tooth j k hk1' hkl'), hto, ?_⟩)
            rw [← Equiv.Perm.mul_apply, ← map_mul, freeInv_gen_mul_self, map_one]; rfl
        change (val (combGenSiteFun C i (.tooth j k hk1' hkl')) - val (.tooth j k hk1' hkl')) ^ 2 = 0
        rw [hnot1, hnot2, sub_self, zero_pow two_ne_zero]
    rw [tsum_eq_sum hzero]
    have hstep : ∀ x : CombSite C,
        (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2 ≤ 1 / (2 * (R2 : ℝ)) ^ 2 := by
      intro x
      change (val (combGenSiteFun C i x) - val x) ^ 2 ≤ 1 / (2 * (R2 : ℝ)) ^ 2
      have habs : |val (combGenSiteFun C i x) - val x| ≤ 1 / (2 * (R2 : ℝ)) := by
        cases x with
        | spine z =>
          rw [combGenSiteFun_lt4_spine C i hi z, sub_self, abs_zero]; positivity
        | tooth j k hk1' hkl' =>
          have h1 := hgSpine_01 (C.attach j)
          have hbound : ∀ k' : ℕ, ((k' : ℤ) - (k : ℤ)).natAbs ≤ 1 →
              |gSpine (C.attach j) * gTooth k' - gSpine (C.attach j) * gTooth k| ≤ 1 / (2 * (R2 : ℝ)) := by
            intro k' hk'
            rw [← mul_sub, abs_mul, abs_of_nonneg h1.1]
            calc gSpine (C.attach j) * |gTooth k' - gTooth k|
                ≤ 1 * (1 / (2 * (R2 : ℝ))) := mul_le_mul h1.2 (hgTooth_lip k' k hk') (abs_nonneg _) (by norm_num)
              _ = 1 / (2 * (R2 : ℝ)) := one_mul _
          obtain ⟨k', _, _, hto, h12⟩ := combGenSiteFun_lt4_tooth C i hi j k hk1' hkl'
          rw [hto]; exact hbound k' h12
      calc (val (combGenSiteFun C i x) - val x) ^ 2
          = |val (combGenSiteFun C i x) - val x| ^ 2 := (sq_abs _).symm
        _ ≤ (1 / (2 * (R2 : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = 1 / (2 * (R2 : ℝ)) ^ 2 := by ring
    have hto_card : toothSet.card ≤ (2 * R1 + 1) * (2 * R2) := by
      calc toothSet.card
          ≤ ∑ z ∈ spineZ, (if h : ∃ j, C.attach j = z then
              (((Finset.Icc 1 (min (C.len h.choose) (2 * R2))).attach).image fun k =>
                CombSite.tooth h.choose k.val (Finset.mem_Icc.mp k.property).1
                  (le_trans (Finset.mem_Icc.mp k.property).2 (min_le_left _ _))).card
            else 0) := by
            refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun z _ => ?_)
            split_ifs <;> simp
        _ ≤ ∑ _z ∈ spineZ, (2 * R2) := Finset.sum_le_sum fun z _ => by
            split_ifs with h
            · refine Finset.card_image_le.trans ?_
              rw [Finset.card_attach, Nat.card_Icc]
              have := min_le_right (C.len h.choose) (2 * R2)
              omega
            · omega
        _ = spineZ.card * (2 * R2) := by simp
        _ = (2 * R1 + 1) * (2 * R2) := by rw [hspineZ_card]
    have hU : (U.card : ℝ) ≤ 2 * (2 * (R1 : ℝ) + 1) * (2 * (R2 : ℝ)) := by
      have h1 : U.card ≤ toothSet.card + toothSet.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
      have h2 : U.card ≤ 2 * ((2 * R1 + 1) * (2 * R2)) := by omega
      have h3 : (U.card : ℝ) ≤ (2 * ((2 * R1 + 1) * (2 * R2)) : ℕ) := by exact_mod_cast h2
      push_cast at h3; linarith
    calc ∑ x ∈ U, (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2
        ≤ ∑ _x ∈ U, (1 / (2 * (R2 : ℝ)) ^ 2) := Finset.sum_le_sum fun x _ => hstep x
      _ = (U.card : ℝ) * (1 / (2 * (R2 : ℝ)) ^ 2) := by simp
      _ ≤ (2 * (2 * (R1 : ℝ) + 1) * (2 * (R2 : ℝ))) * (1 / (2 * (R2 : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hU (by positivity)
      _ = 2 * (2 * (R1 : ℝ) + 1) * (2 * (R2 : ℝ)) / (2 * (R2 : ℝ)) ^ 2 := by ring
  have hE_att :
      (∑' x : CombSite C, (f (combSitePerm C (FreeInvolutions.gen 4) x) - f x) ^ 2) ≤
        2 * (2 * (R1 : ℝ) + 1) / (2 * (R2 : ℝ)) ^ 2 := by
    let U := spineSet ∪ spineSet.image (combSitePerm C (FreeInvolutions.gen 4))
    have hzero : ∀ x ∉ U, (f (combSitePerm C (FreeInvolutions.gen 4) x) - f x) ^ 2 = 0 := by
      intro x hx
      change (val (combGenSiteFun C 4 x) - val x) ^ 2 = 0
      cases x with
      | spine z =>
        have hnot : z ∉ spineZ := fun hz => hx (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
        have hge : R1 ≤ (z - z₀).natAbs := by
          by_contra hlt; apply hnot; rw [Finset.mem_Icc]; omega
        have hz0 : gSpine z = 0 := hgSpine_zero z hge
        simp only [combGenSiteFun, show (4 : Fin 9).val = 4 from rfl, ↓reduceIte]
        split_ifs with h
        · dsimp only [val]; rw [h.choose_spec, hz0]; ring
        · simp [val, hz0]
      | tooth j k hk1' hkl' =>
        have hgen4 : combGenSiteFun C 4 (.tooth j k hk1' hkl') =
            if k = 1 then .spine (C.attach j) else .tooth j k hk1' hkl' := rfl
        rw [hgen4]
        split_ifs with hk1eq
        · subst hk1eq
          have hnot : C.attach j ∉ spineZ := fun hz => by
            apply hx
            refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨.spine (C.attach j),
              Finset.mem_image_of_mem _ hz, ?_⟩)
            change combGenSiteFun C 4 (.spine (C.attach j)) = _
            simp only [combGenSiteFun, show (4 : Fin 9).val = 4 from rfl, ↓reduceIte]
            have hex : ∃ j', C.attach j' = C.attach j := ⟨j, rfl⟩
            rw [dif_pos hex]
            have huniq : hex.choose = j := C.attach_inj hex.choose_spec
            have : ∀ (j₁ j₂ : ℕ) (h1 : 1 ≤ 1) (h2 : 1 ≤ C.len j₁) (h3 : 1 ≤ C.len j₂),
                j₁ = j₂ → CombSite.tooth j₁ 1 h1 h2 = CombSite.tooth j₂ 1 h1 h3 := by
              rintro _ _ _ _ _ rfl; rfl
            exact this _ _ _ _ _ huniq
          have hge : R1 ≤ (C.attach j - z₀).natAbs := by
            by_contra hlt; apply hnot; rw [Finset.mem_Icc]; omega
          have hz0 : gSpine (C.attach j) = 0 := hgSpine_zero _ hge
          dsimp only [val]; rw [hz0]; ring
        · simp
    rw [tsum_eq_sum hzero]
    have hstep : ∀ x : CombSite C,
        (f (combSitePerm C (FreeInvolutions.gen 4) x) - f x) ^ 2 ≤ 1 / (2 * (R2 : ℝ)) ^ 2 := by
      intro x
      change (val (combGenSiteFun C 4 x) - val x) ^ 2 ≤ 1 / (2 * (R2 : ℝ)) ^ 2
      have hgt1 : |1 - gTooth 1| ≤ 1 / (2 * (R2 : ℝ)) := by
        have h0 : gTooth 0 = 1 := by simp [gTooth]
        calc |1 - gTooth 1| = |gTooth 0 - gTooth 1| := by rw [h0]
          _ ≤ 1 / (2 * (R2 : ℝ)) := hgTooth_lip 0 1 (by omega)
      have habs : |val (combGenSiteFun C 4 x) - val x| ≤ 1 / (2 * (R2 : ℝ)) := by
        cases x with
        | spine z =>
          simp only [combGenSiteFun, show (4 : Fin 9).val = 4 from rfl, ↓reduceIte]
          split_ifs with h
          · dsimp only [val]; rw [h.choose_spec]
            have h1 := hgSpine_01 z
            rw [show gSpine z * gTooth 1 - gSpine z = -(gSpine z * (1 - gTooth 1)) by ring,
              abs_neg, abs_mul, abs_of_nonneg h1.1]
            calc gSpine z * |1 - gTooth 1| ≤ 1 * (1 / (2 * (R2 : ℝ))) :=
                  mul_le_mul h1.2 hgt1 (abs_nonneg _) (by norm_num)
              _ = 1 / (2 * (R2 : ℝ)) := one_mul _
          · simp
        | tooth j k hk1' hkl' =>
          have hgen4 : combGenSiteFun C 4 (.tooth j k hk1' hkl') =
              if k = 1 then .spine (C.attach j) else .tooth j k hk1' hkl' := rfl
          rw [hgen4]
          split_ifs with hk1eq
          · subst hk1eq
            dsimp only [val]
            have h1 := hgSpine_01 (C.attach j)
            rw [show gSpine (C.attach j) - gSpine (C.attach j) * gTooth 1 = gSpine (C.attach j) * (1 - gTooth 1) by ring,
              abs_mul, abs_of_nonneg h1.1]
            calc gSpine (C.attach j) * |1 - gTooth 1| ≤ 1 * (1 / (2 * (R2 : ℝ))) :=
                  mul_le_mul h1.2 hgt1 (abs_nonneg _) (by norm_num)
              _ = 1 / (2 * (R2 : ℝ)) := one_mul _
          · simp
      calc (val (combGenSiteFun C 4 x) - val x) ^ 2
          = |val (combGenSiteFun C 4 x) - val x| ^ 2 := (sq_abs _).symm
        _ ≤ (1 / (2 * (R2 : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = 1 / (2 * (R2 : ℝ)) ^ 2 := by ring
    have hU : (U.card : ℝ) ≤ 2 * (2 * (R1 : ℝ) + 1) := by
      have hsp : spineSet.card ≤ 2 * R1 + 1 := Finset.card_image_le.trans hspineZ_card.le
      have h1 : U.card ≤ spineSet.card + spineSet.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
      have h2 : U.card ≤ 2 * (2 * R1 + 1) := by omega
      have h3 : (U.card : ℝ) ≤ ((2 * (2 * R1 + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h3; linarith
    calc ∑ x ∈ U, (f (combSitePerm C (FreeInvolutions.gen 4) x) - f x) ^ 2
        ≤ ∑ _x ∈ U, (1 / (2 * (R2 : ℝ)) ^ 2) := Finset.sum_le_sum fun x _ => hstep x
      _ = (U.card : ℝ) * (1 / (2 * (R2 : ℝ)) ^ 2) := by simp
      _ ≤ (2 * (2 * (R1 : ℝ) + 1)) * (1 / (2 * (R2 : ℝ)) ^ 2) := mul_le_mul_of_nonneg_right hU (by positivity)
      _ = 2 * (2 * (R1 : ℝ) + 1) / (2 * (R2 : ℝ)) ^ 2 := by ring
  have hE_spine : ∀ i : Fin 9, i.val = 5 ∨ i.val = 6 →
      (∑' x : CombSite C, (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2) ≤
        2 * (2 * (R1 : ℝ) + 1) / (R1 : ℝ) ^ 2 := by
    intro i hi
    let U := spineSet ∪ spineSet.image (combSitePerm C (FreeInvolutions.gen i))
    have hzero : ∀ x ∉ U, (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2 = 0 := by
      intro x hx
      cases x with
      | tooth j k hk1' hkl' =>
        have hfix : combGenSiteFun C i (.tooth j k hk1' hkl') = .tooth j k hk1' hkl' := by
          rcases hi with h5 | h6
          · have : i = 5 := Fin.ext h5; subst this; rfl
          · have : i = 6 := Fin.ext h6; subst this; rfl
        change (val (combGenSiteFun C i (.tooth j k hk1' hkl')) - val (.tooth j k hk1' hkl')) ^ 2 = 0
        rw [hfix, sub_self, zero_pow two_ne_zero]
      | spine z =>
        have hnot1 : val (.spine z) = 0 := by
          by_contra hne
          have hlt : (z - z₀).natAbs < R1 := by
            by_contra hge; exact hne (hgSpine_zero z (Nat.le_of_not_lt hge))
          exact hx (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr (by omega))))
        have hnot2 : val (combGenSiteFun C i (.spine z)) = 0 := by
          by_contra hne
          have hsp_img : ∃ z', combGenSiteFun C i (.spine z) = .spine z' := by
            rcases hi with h5 | h6
            · have : i = 5 := Fin.ext h5; subst this; exact ⟨swapEvenOdd z, rfl⟩
            · have : i = 6 := Fin.ext h6; subst this; exact ⟨swapOddEven z, rfl⟩
          obtain ⟨z', hz'⟩ := hsp_img
          rw [hz'] at hne
          have hlt : (z' - z₀).natAbs < R1 := by
            by_contra hge; exact hne (hgSpine_zero z' (Nat.le_of_not_lt hge))
          apply hx
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨.spine z',
            Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr (by omega)), ?_⟩)
          rw [← hz']
          change (combSitePerm C (FreeInvolutions.gen i) * combSitePerm C (FreeInvolutions.gen i)) (.spine z) = _
          rw [← map_mul, freeInv_gen_mul_self, map_one]; rfl
        change (val (combGenSiteFun C i (.spine z)) - val (.spine z)) ^ 2 = 0
        rw [hnot1, hnot2, sub_self, zero_pow two_ne_zero]
    rw [tsum_eq_sum hzero]
    have hstep : ∀ x : CombSite C,
        (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2 ≤ 1 / (R1 : ℝ) ^ 2 := by
      intro x
      change (val (combGenSiteFun C i x) - val x) ^ 2 ≤ 1 / (R1 : ℝ) ^ 2
      have habs : |val (combGenSiteFun C i x) - val x| ≤ 1 / (R1 : ℝ) := by
        cases x with
        | tooth j k hk1' hkl' =>
          have hfix : combGenSiteFun C i (.tooth j k hk1' hkl') = .tooth j k hk1' hkl' := by
            rcases hi with h5 | h6
            · have : i = 5 := Fin.ext h5; subst this; rfl
            · have : i = 6 := Fin.ext h6; subst this; rfl
          rw [hfix, sub_self, abs_zero]; positivity
        | spine z =>
          rcases hi with h5 | h6
          · have hi5 : i = 5 := Fin.ext h5
            subst hi5
            change |gSpine (swapEvenOdd z) - gSpine z| ≤ 1 / (R1 : ℝ)
            refine hgSpine_lip _ _ ?_
            unfold swapEvenOdd; split_ifs <;> omega
          · have hi6 : i = 6 := Fin.ext h6
            subst hi6
            change |gSpine (swapOddEven z) - gSpine z| ≤ 1 / (R1 : ℝ)
            refine hgSpine_lip _ _ ?_
            unfold swapOddEven; split_ifs <;> omega
      calc (val (combGenSiteFun C i x) - val x) ^ 2
          = |val (combGenSiteFun C i x) - val x| ^ 2 := (sq_abs _).symm
        _ ≤ (1 / (R1 : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = 1 / (R1 : ℝ) ^ 2 := by ring
    have hU : (U.card : ℝ) ≤ 2 * (2 * (R1 : ℝ) + 1) := by
      have hsp : spineSet.card ≤ 2 * R1 + 1 := Finset.card_image_le.trans hspineZ_card.le
      have h1 : U.card ≤ spineSet.card + spineSet.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
      have h2 : U.card ≤ 2 * (2 * R1 + 1) := by omega
      have h3 : (U.card : ℝ) ≤ ((2 * (2 * R1 + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h3; linarith
    calc ∑ x ∈ U, (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2
        ≤ ∑ _x ∈ U, (1 / (R1 : ℝ) ^ 2) := Finset.sum_le_sum fun x _ => hstep x
      _ = (U.card : ℝ) * (1 / (R1 : ℝ) ^ 2) := by simp
      _ ≤ (2 * (2 * (R1 : ℝ) + 1)) * (1 / (R1 : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hU (by positivity)
      _ = 2 * (2 * (R1 : ℝ) + 1) / (R1 : ℝ) ^ 2 := by ring
  have hE_78 : ∀ i : Fin 9, i.val = 7 ∨ i.val = 8 →
      (∑' x : CombSite C, (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2) = 0 := by
    intro i hi
    have hzero : (fun x : CombSite C => (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2) = fun _ => 0 := by
      funext x
      have hfix : combSitePerm C (FreeInvolutions.gen i) x = x := by
        change combGenSiteFun C i x = x
        rcases hi with h7 | h8
        · have : i = 7 := Fin.ext h7; subst this; cases x <;> rfl
        · have : i = 8 := Fin.ext h8; subst this; cases x <;> rfl
      rw [hfix, sub_self, zero_pow two_ne_zero]
    rw [hzero, tsum_zero]
  have hE1_total : (∑ i : Fin 9, ∑' x : CombSite C, (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2) ≤
      4 * (2 * (2 * (R1 : ℝ) + 1) * (2 * (R2 : ℝ)) / (2 * (R2 : ℝ)) ^ 2) +
      2 * (2 * (R1 : ℝ) + 1) / (2 * (R2 : ℝ)) ^ 2 +
      2 * (2 * (2 * (R1 : ℝ) + 1) / (R1 : ℝ) ^ 2) := by
    -- Expand sum over `Fin 9` explicitly
    have hsum9 : ∀ g : Fin 9 → ℝ,
        ∑ i : Fin 9, g i = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
      intro g
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + g 8))))))) = _
      ring
    rw [hsum9]
    have h0 := hE_tooth 0 (by decide)
    have h1 := hE_tooth 1 (by decide)
    have h2 := hE_tooth 2 (by decide)
    have h3 := hE_tooth 3 (by decide)
    have h4 := hE_att
    have h5 := hE_spine 5 (Or.inl rfl)
    have h6 := hE_spine 6 (Or.inr rfl)
    have h7 := hE_78 7 (Or.inl rfl)
    have h8 := hE_78 8 (Or.inr rfl)
    linarith
  -- Now plug into `walks_range_variational` and simplify with `R1 ~ n^{1/4}, R2 ~ n^{1/2}`!
  have hf_y0_ne : f y₀ ≠ 0 := by linarith
  have hmain := walks_range_variational (combSitePerm C) μ y₀ n hn2 f hf_y0_ne
  have h14_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
  have h12_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
  have hprod_34 : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hR1_up : 2 * (R1 : ℝ) + 1 ≤ 5 * (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
  have hR2_up : 2 * (R2 : ℝ) + 1 ≤ 5 * (n : ℝ) ^ (1 / 2 : ℝ) := by linarith
  have hl2_bound : ∑ x ∈ f.support, (f x) ^ 2 ≤ 25 * (n : ℝ) ^ (3 / 4 : ℝ) := by
    calc ∑ x ∈ f.support, (f x) ^ 2
        ≤ (2 * (R1 : ℝ) + 1) * (2 * (R2 : ℝ) + 1) := hl2
      _ ≤ (5 * (n : ℝ) ^ (1 / 4 : ℝ)) * (5 * (n : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul hR1_up hR2_up (by positivity) (by positivity)
      _ = 25 * (n : ℝ) ^ (3 / 4 : ℝ) := by rw [← hprod_34]; ring
  have hE1_n : (n : ℝ) * (∑ i : Fin 9, ∑' x : CombSite C, (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2) ≤
      100 * (n : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : (n : ℝ) / (R1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [div_le_iff₀ hR1_pos]
      calc (n : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
        _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (R1 : ℝ) :=
            mul_le_mul_of_nonneg_left hR1_ge_exact (Real.rpow_nonneg hn_pos.le _)
    have h2 : (n : ℝ) / (R2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ hR2_pos]
      calc (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
        _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (R2 : ℝ) :=
            mul_le_mul_of_nonneg_left hR2_ge_exact (Real.rpow_nonneg hn_pos.le _)
    have h3 : 2 * (R1 : ℝ) + 1 ≤ 3 * (R1 : ℝ) := by
      have : (1 : ℝ) ≤ (R1 : ℝ) := by exact_mod_cast (show 1 ≤ R1 by omega)
      linarith
    have ht1 : (n : ℝ) * (4 * (2 * (2 * (R1 : ℝ) + 1) * (2 * (R2 : ℝ)) / (2 * (R2 : ℝ)) ^ 2)) ≤
        20 * (n : ℝ) ^ (3 / 4 : ℝ) := by
      have hrew : (n : ℝ) * (4 * (2 * (2 * (R1 : ℝ) + 1) * (2 * (R2 : ℝ)) / (2 * (R2 : ℝ)) ^ 2)) =
          4 * ((2 * (R1 : ℝ) + 1) * ((n : ℝ) / (R2 : ℝ))) := by
        field_simp [hR2_pos.ne']
      rw [hrew]
      have hm := mul_le_mul hR1_up h2 (by positivity) (by positivity)
      rw [show 5 * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = 5 * (n : ℝ) ^ (3 / 4 : ℝ) by
        rw [← hprod_34]; ring] at hm
      linarith
    have ht2 : (n : ℝ) * (2 * (2 * (R1 : ℝ) + 1) / (2 * (R2 : ℝ)) ^ 2) ≤
        5 * (n : ℝ) ^ (3 / 4 : ℝ) := by
      have hR2_ge1 : (1 : ℝ) ≤ (R2 : ℝ) := by exact_mod_cast (show 1 ≤ R2 by omega)
      have hrew : (n : ℝ) * (2 * (2 * (R1 : ℝ) + 1) / (2 * (R2 : ℝ)) ^ 2) ≤
          (2 * (R1 : ℝ) + 1) * ((n : ℝ) / (R2 : ℝ)) := by
        have hsq : (R2 : ℝ) ≤ 2 * (R2 : ℝ) ^ 2 := by nlinarith
        have hdiv : 2 / (2 * (R2 : ℝ)) ^ 2 ≤ 1 / (R2 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hR2_pos]; nlinarith
        calc (n : ℝ) * (2 * (2 * (R1 : ℝ) + 1) / (2 * (R2 : ℝ)) ^ 2)
            = (n : ℝ) * (2 * (R1 : ℝ) + 1) * (2 / (2 * (R2 : ℝ)) ^ 2) := by ring
          _ ≤ (n : ℝ) * (2 * (R1 : ℝ) + 1) * (1 / (R2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = (2 * (R1 : ℝ) + 1) * ((n : ℝ) / (R2 : ℝ)) := by ring
      have hm := mul_le_mul hR1_up h2 (by positivity) (by positivity)
      rw [show 5 * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = 5 * (n : ℝ) ^ (3 / 4 : ℝ) by
        rw [← hprod_34]; ring] at hm
      linarith
    have ht3 : (n : ℝ) * (2 * (2 * (2 * (R1 : ℝ) + 1) / (R1 : ℝ) ^ 2)) ≤
        12 * (n : ℝ) ^ (3 / 4 : ℝ) := by
      have hrew : (n : ℝ) * (2 * (2 * (2 * (R1 : ℝ) + 1) / (R1 : ℝ) ^ 2)) =
          4 * (((2 * (R1 : ℝ) + 1) / (R1 : ℝ)) * ((n : ℝ) / (R1 : ℝ))) := by
        field_simp [hR1_pos.ne']; ring
      rw [hrew]
      have hratio : (2 * (R1 : ℝ) + 1) / (R1 : ℝ) ≤ 3 := (div_le_iff₀ hR1_pos).mpr h3
      have hm := mul_le_mul hratio h1 (by positivity) (by norm_num)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hE1_total hn_pos.le
    have h34_nn : 0 ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hn_pos.le _
    linarith
  have hcomb : (∑ x ∈ f.support, (f x) ^ 2) +
      ((n : ℝ) / 2) * μ.secondMoment *
        (∑ i : Fin 9, ∑' x : CombSite C, (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2) ≤
      (25 + 50 * μ.secondMoment) * (n : ℝ) ^ (3 / 4 : ℝ) := by
    have h2 : ((n : ℝ) / 2) * μ.secondMoment *
        (∑ i : Fin 9, ∑' x : CombSite C, (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2) =
        (1 / 2) * μ.secondMoment * ((n : ℝ) * (∑ i : Fin 9, ∑' x : CombSite C, (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2)) := by
      ring
    rw [h2]
    have hm := mul_le_mul_of_nonneg_left hE1_n (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (secondMoment_nonneg μ))
    linarith
  have hden : (1 / 4 : ℝ) ≤ (f y₀) ^ 2 := by nlinarith
  have hdiv_le : Real.exp 2 *
      ((∑ x ∈ f.support, (f x) ^ 2) +
        ((n : ℝ) / 2) * μ.secondMoment *
          ∑ i : Fin 9, ∑' x : CombSite C, (f (combSitePerm C (FreeInvolutions.gen i) x) - f x) ^ 2) /
      (f y₀) ^ 2 ≤
      4 * Real.exp 2 * ((25 + 50 * μ.secondMoment) * (n : ℝ) ^ (3 / 4 : ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos 2).le
    have h2 : Real.exp 2 * ((25 + 50 * μ.secondMoment) * (n : ℝ) ^ (3 / 4 : ℝ)) ≤
        4 * Real.exp 2 * ((25 + 50 * μ.secondMoment) * (n : ℝ) ^ (3 / 4 : ℝ)) * (f y₀) ^ 2 := by
      have hnn : 0 ≤ Real.exp 2 * ((25 + 50 * μ.secondMoment) * (n : ℝ) ^ (3 / 4 : ℝ)) :=
        mul_nonneg (Real.exp_pos 2).le (mul_nonneg (by linarith [secondMoment_nonneg μ]) (Real.rpow_nonneg hn_pos.le _))
      nlinarith
    linarith
  calc ∫ ω, ((Finset.image (fun t : Fin n => combSitePerm C (walkPos ω t.val) y₀) Finset.univ).card : ℝ)
        ∂(pathMeasure μ)
      ≤ 4 * Real.exp 2 * ((25 + 50 * μ.secondMoment) * (n : ℝ) ^ (3 / 4 : ℝ)) := hmain.trans hdiv_le
    _ = (4 * Real.exp 2 * (25 + 50 * μ.secondMoment)) * (n : ℝ) ^ (3 / 4 : ℝ) := by ring
    _ ≤ K * (n : ℝ) ^ (3 / 4 : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
        have hK : 4 * Real.exp 2 * (25 + 50 * μ.secondMoment) ≤ 4 * Real.exp 2 * (25 + 540 * μ.secondMoment) := by
          have := Real.exp_pos 2
          have := secondMoment_nonneg μ
          nlinarith
        exact hK.trans (le_max_right _ _)

end LiouvilleRegularCovers
