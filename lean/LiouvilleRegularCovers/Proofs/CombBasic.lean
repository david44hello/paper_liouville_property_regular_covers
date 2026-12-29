-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiouvilleRegularCovers.Defs
public import LiouvilleRegularCovers.Proofs.LineConductance

@[expose] public noncomputable section

open scoped BigOperators Classical
open MeasureTheory Filter Topology

namespace LiouvilleRegularCovers

/-!
# Section 3.2: Comb Site Chain, Dirichlet Forms, and Lemma 3.1 (`lem:basic`)

Proves Lemma 3.1 from Lean's three axioms:
- Dirichlet form comparison `η · E₁(f) ≤ E(f) ≤ M₂ · E₁(f)` (eq. (3.1))
- (a) Recurrence of the site chain and `E_0[#{0 ≤ t < τ : S_t = y}] = 1`
- (b) Exponential tail `≤ C e^{-cr}` on tip label applications starting at distance `≥ r`
- (c) Green function `G_0(y, y')` bounds and hitting probability lower bound.
-/

/-- Transition probability `P(y, y') = μ{γ : γ y = y'}` of the site chain on a comb `C`. -/
def combP {ι : Type} (C : Comb ι) (μ : ExpTailSymmetricLaw) (y y' : CombSite C) : ℝ :=
  ∑' γ : W9, if combSiteAction C γ y = y' then μ.prob γ else 0

/-- Dirichlet form `E(f) = (1/2) ∑_{y, y'} P(y, y') (f(y) - f(y'))²` for finitely supported `f`. -/
def combDirichlet {ι : Type} (C : Comb ι) (μ : ExpTailSymmetricLaw) (f : CombSite C →₀ ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' p : CombSite C × CombSite C, combP C μ p.1 p.2 * (f p.1 - f p.2) ^ 2

/-- Unit-edge Dirichlet form `E₁(f) = (1/2) ∑_{dist(y, y') = 1} (f(y) - f(y'))²` on the comb tree. -/
def combUnitDirichlet {ι : Type} [DecidableEq ι] (C : Comb ι) (f : CombSite C →₀ ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' p : CombSite C × CombSite C,
    if combDist p.1 p.2 = 1 then (f p.1 - f p.2) ^ 2 else 0

private theorem basic_eta_pos (μ : ExpTailSymmetricLaw) : 0 < μ.eta := by
  unfold ExpTailSymmetricLaw.eta
  apply lt_min (μ.pos _)
  rw [Finset.lt_inf'_iff]
  exact fun i _ => μ.pos _

private theorem basic_eta_le (μ : ExpTailSymmetricLaw) (i : Fin 9) :
    μ.eta ≤ μ.prob (FreeInvolutions.gen i) := by
  unfold ExpTailSymmetricLaw.eta
  exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))

private theorem basic_moment_summable (μ : ExpTailSymmetricLaw) :
    Summable (fun γ : W9 => μ.prob γ * (γ.wordLength : ℝ) ^ 2) := by
  obtain ⟨a, ha, hs⟩ := μ.exp_moment
  let b := a / 2
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hsum :
      Summable (fun γ : W9 => b ^ 2 * (μ.prob γ * (γ.wordLength : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hs
    · intro γ
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (μ.pos γ).le (sq_nonneg _))
    · intro γ
      have hn : 0 ≤ (γ.wordLength : ℝ) := Nat.cast_nonneg _
      have he : b * (γ.wordLength : ℝ) ≤ Real.exp (b * (γ.wordLength : ℝ)) := by
        linarith [Real.add_one_le_exp (b * (γ.wordLength : ℝ))]
      have he2 := pow_le_pow_left₀ (mul_nonneg hb.le hn) he 2
      rw [pow_two (Real.exp _), ← Real.exp_add] at he2
      have heq : b * (γ.wordLength : ℝ) + b * (γ.wordLength : ℝ) =
          a * (γ.wordLength : ℝ) := by
        dsimp [b]
        ring
      rw [heq] at he2
      calc
        b ^ 2 * (μ.prob γ * (γ.wordLength : ℝ) ^ 2) =
            (b * (γ.wordLength : ℝ)) ^ 2 * μ.prob γ := by ring
        _ ≤ Real.exp (a * (γ.wordLength : ℝ)) * μ.prob γ :=
          mul_le_mul_of_nonneg_right he2 (μ.pos γ).le
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero _ hb.ne'
  have he : (fun γ : W9 => (b ^ 2)⁻¹ *
      (b ^ 2 * (μ.prob γ * (γ.wordLength : ℝ) ^ 2))) =
      (fun γ : W9 => μ.prob γ * (γ.wordLength : ℝ) ^ 2) := by
    funext γ
    rw [← mul_assoc, inv_mul_cancel₀ hb2, one_mul]
  rw [← he]
  exact hsum.mul_left _

private theorem basic_moment_pos (μ : ExpTailSymmetricLaw) :
    0 < μ.secondMoment := by
  let g : W9 := FreeInvolutions.gen 0
  have hlen : g.wordLength = 1 := rfl
  have h := (basic_moment_summable μ).le_tsum g
    (fun γ _ => mul_nonneg (μ.pos γ).le (sq_nonneg _))
  unfold ExpTailSymmetricLaw.secondMoment
  apply lt_of_lt_of_le _ h
  rw [hlen]
  simpa using μ.pos g

private theorem basic_bounded_sum {α : Type} (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (B : ℝ)
    (hB : ∀ s : Finset α, ∑ x ∈ s, f x ≤ B) :
    Summable f ∧ (∑' x, f x) ≤ B := by
  have hm : Monotone (fun s : Finset α => ∑ x ∈ s, f x) := by
    intro s t hst
    exact Finset.sum_le_sum_of_subset_of_nonneg hst (fun x _ _ => hf x)
  have hb : BddAbove (Set.range (fun s : Finset α => ∑ x ∈ s, f x)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact hB s
  have hs : HasSum f (⨆ s : Finset α, ∑ x ∈ s, f x) :=
    tendsto_atTop_ciSup hm hb
  exact ⟨hs.summable, hs.tsum_eq.le.trans (ciSup_le hB)⟩

private theorem basic_tooth_odd_step (l k : ℕ) :
    ((k : ℤ) - (toothSwapOdd l k : ℤ)).natAbs ≤ 1 := by
  unfold toothSwapOdd
  split_ifs <;> omega

private theorem basic_tooth_even_step (l k : ℕ) :
    ((k : ℤ) - (toothSwapEven l k : ℤ)).natAbs ≤ 1 := by
  unfold toothSwapEven
  split_ifs <;> omega

private theorem basic_gen_step {ι : Type} [DecidableEq ι] (C : Comb ι)
    (i : Fin 9) (x : CombSite C) :
    combDist x (combGenSiteFun C i x) ≤ 1 := by
  rcases i with ⟨i, hi⟩
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  cases x with
  | spine z =>
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [combGenSiteFun, combDist]
    · simp [combGenSiteFun, combDist]
    · simp [combGenSiteFun, combDist]
    · simp [combGenSiteFun, combDist]
    · simp only [combGenSiteFun]; norm_num
      split
      next h => simp [combDist, h.choose_spec]
      next => simp [combDist]
    · simp only [combGenSiteFun]; norm_num
      simp only [combDist, swapEvenOdd]
      split <;> omega
    · simp only [combGenSiteFun]; norm_num
      simp only [combDist, swapOddEven]
      split <;> omega
    · simp [combGenSiteFun, combDist]
    · simp [combGenSiteFun, combDist]
  | tooth j k hk hl =>
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [combGenSiteFun]; norm_num
      split
      · simpa [combDist] using basic_tooth_odd_step (C.len j) k
      · simp [combDist]
    · simp only [combGenSiteFun]; norm_num
      split
      · simpa [combDist] using basic_tooth_even_step (C.len j) k
      · simp [combDist]
    · simp only [combGenSiteFun]; norm_num
      split
      · simpa [combDist] using basic_tooth_odd_step (C.len j) k
      · simp [combDist]
    · simp only [combGenSiteFun]; norm_num
      split
      · simpa [combDist] using basic_tooth_even_step (C.len j) k
      · simp [combDist]
    · simp only [combGenSiteFun]; norm_num
      split
      next h => simp [combDist, h]
      next => simp [combDist]
    · simp [combGenSiteFun, combDist]
    · simp [combGenSiteFun, combDist]
    · simp [combGenSiteFun, combDist]
    · simp [combGenSiteFun, combDist]

private theorem basic_dist_zero {ι : Type} [DecidableEq ι] (C : Comb ι)
    (x y : CombSite C) (h : combDist x y = 0) : x = y := by
  cases x with
  | spine z =>
    cases y with
    | spine w =>
      simp only [combDist] at h
      have : z = w := by omega
      subst w
      rfl
    | tooth j k hk hl =>
      simp only [combDist] at h
      omega
  | tooth j k hk hl =>
    cases y with
    | spine z =>
      simp only [combDist] at h
      omega
    | tooth j' k' hk' hl' =>
      simp only [combDist] at h
      split at h
      next hj =>
        subst j'
        have : k = k' := by omega
        subst k'
        rfl
      next => omega

private theorem basic_edge_gen {ι : Type} [DecidableEq ι] (C : Comb ι)
    (x y : CombSite C) (h : combDist x y = 1) :
    ∃ i : Fin 9, combGenSiteFun C i x = y := by
  cases x with
  | spine z =>
    cases y with
    | spine w =>
      simp only [combDist] at h
      have hs : swapEvenOdd z = w ∨ swapOddEven z = w := by
        unfold swapEvenOdd swapOddEven
        split_ifs <;> omega
      rcases hs with hs | hs
      · exact ⟨5, by simp [combGenSiteFun, hs]⟩
      · exact ⟨6, by simp [combGenSiteFun, hs]⟩
    | tooth j k hk hl =>
      simp only [combDist] at h
      have hz : z = C.attach j := by omega
      have hk' : k = 1 := by omega
      subst z
      subst k
      refine ⟨4, ?_⟩
      have he : combGenSiteFun C 4 (.tooth j 1 hk hl) =
          .spine (C.attach j) := by simp [combGenSiteFun]
      rw [← he, combGenSiteFun_invol]
  | tooth j k hk hl =>
    cases y with
    | spine z =>
      simp only [combDist] at h
      have hz : z = C.attach j := by omega
      have hk' : k = 1 := by omega
      subst z
      subst k
      exact ⟨4, by simp [combGenSiteFun]⟩
    | tooth j' k' hk' hl' =>
      simp only [combDist] at h
      split at h
      next hj =>
        subst j'
        have hs : toothSwapOdd (C.len j) k = k' ∨
            toothSwapEven (C.len j) k = k' := by
          unfold toothSwapOdd toothSwapEven
          split_ifs <;> omega
        rcases hs with hs | hs
        · cases hc : C.colour j with
          | red => exact ⟨0, by simp [combGenSiteFun, hc, hs]⟩
          | blue => exact ⟨2, by simp [combGenSiteFun, hc, hs]⟩
        · cases hc : C.colour j with
          | red => exact ⟨1, by simp [combGenSiteFun, hc, hs]⟩
          | blue => exact ⟨3, by simp [combGenSiteFun, hc, hs]⟩
      next => omega

private theorem basic_dist_triangle {ι : Type} [DecidableEq ι] (C : Comb ι)
    (x y z : CombSite C) :
    combDist x z ≤ combDist x y + combDist y z := by
  cases x <;> cases y <;> cases z <;> simp only [combDist]
  all_goals
    try split_ifs
  all_goals
    subst_vars
    first | contradiction | omega

private theorem basic_gen_action {ι : Type} (C : Comb ι)
    (i : Fin 9) (x : CombSite C) :
    combSiteAction C (FreeInvolutions.gen i) x = combGenSiteFun C i x := by
  change (([i].map (combGenPerm C)).prod) x = _
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rfl

private theorem basic_prob_summable {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (x y : CombSite C) :
    Summable (fun γ : W9 => if combSiteAction C γ x = y then μ.prob γ else 0) := by
  refine Summable.of_nonneg_of_le ?_ ?_ μ.summable_prob
  · intro γ
    split
    · exact (μ.pos γ).le
    · exact le_rfl
  · intro γ
    split
    · exact le_rfl
    · exact (μ.pos γ).le

private theorem basic_prob_nonneg {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (x y : CombSite C) :
    0 ≤ combP C μ x y := by
  unfold combP
  apply tsum_nonneg
  intro γ
  split
  · exact (μ.pos γ).le
  · exact le_rfl

private theorem basic_edge_prob {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (x y : CombSite C) (h : combDist x y = 1) :
    μ.eta ≤ combP C μ x y := by
  obtain ⟨i, hi⟩ := basic_edge_gen C x y h
  have hg : combSiteAction C (FreeInvolutions.gen i) x = y :=
    (basic_gen_action C i x).trans hi
  have hs := (basic_prob_summable C μ x y).le_tsum (FreeInvolutions.gen i)
    (by
      intro γ _
      split
      · exact (μ.pos γ).le
      · exact le_rfl)
  rw [if_pos hg] at hs
  exact (basic_eta_le μ i).trans hs

private def basicEdgeCost {ι : Type} [DecidableEq ι] (C : Comb ι)
    (f : CombSite C →₀ ℝ) (p : CombSite C × CombSite C) : ℝ :=
  if combDist p.1 p.2 = 1 then (f p.1 - f p.2) ^ 2 else 0

private theorem basic_edge_nonneg {ι : Type} [DecidableEq ι] (C : Comb ι)
    (f : CombSite C →₀ ℝ) (p : CombSite C × CombSite C) :
    0 ≤ basicEdgeCost C f p := by
  unfold basicEdgeCost
  split
  · exact sq_nonneg _
  · exact le_rfl

private theorem basic_edge_summable {ι : Type} [DecidableEq ι] (C : Comb ι)
    (f : CombSite C →₀ ℝ) :
    Summable (basicEdgeCost C f) := by
  let S : Finset (CombSite C × CombSite C) :=
    f.support.biUnion fun x =>
      (Finset.univ : Finset (Fin 9)).biUnion fun i =>
        {(x, combGenSiteFun C i x), (combGenSiteFun C i x, x)}
  refine (hasSum_sum_of_ne_finset_zero (s := S) ?_).summable
  rintro ⟨x, y⟩ hxy
  change (if combDist x y = 1 then (f x - f y) ^ 2 else 0) = 0
  split
  next hd =>
    obtain ⟨i, hi⟩ := basic_edge_gen C x y hd
    have hi' : combGenSiteFun C i y = x := by
      rw [← hi, combGenSiteFun_invol]
    have hx : f x = 0 := by
      by_contra hx
      apply hxy
      refine Finset.mem_biUnion.mpr ⟨x, Finsupp.mem_support_iff.mpr hx, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
      simp [hi]
    have hy : f y = 0 := by
      by_contra hy
      apply hxy
      refine Finset.mem_biUnion.mpr ⟨y, Finsupp.mem_support_iff.mpr hy, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
      simp [hi']
    simp [hx, hy]
  next => rfl

private theorem basic_generator_energy {ι : Type} [DecidableEq ι] (C : Comb ι)
    (f : CombSite C →₀ ℝ) (i : Fin 9) (s : Finset (CombSite C)) :
    (∑ x ∈ s, (f x - f (combGenSiteFun C i x)) ^ 2) ≤
      ∑' p, basicEdgeCost C f p := by
  let g : CombSite C → CombSite C × CombSite C :=
    fun x => (x, combGenSiteFun C i x)
  have hg : Function.Injective g := by
    intro x y h
    exact congrArg Prod.fst h
  calc
    (∑ x ∈ s, (f x - f (combGenSiteFun C i x)) ^ 2) =
        ∑ x ∈ s, basicEdgeCost C f (g x) := by
      apply Finset.sum_congr rfl
      intro x _
      change _ = if combDist x (combGenSiteFun C i x) = 1 then _ else _
      split
      next => rfl
      next h =>
        have hstep := basic_gen_step C i x
        have hz : combDist x (combGenSiteFun C i x) = 0 := by omega
        have he := basic_dist_zero C x _ hz
        rw [← he]
        simp
    _ = ∑ p ∈ s.image g, basicEdgeCost C f p := (Finset.sum_image hg.injOn).symm
    _ ≤ ∑' p, basicEdgeCost C f p :=
      (basic_edge_summable C f).sum_le_tsum _ (fun p _ => basic_edge_nonneg C f p)

private theorem basic_word_energy {ι : Type} [DecidableEq ι] (C : Comb ι)
    (f : CombSite C →₀ ℝ) (w : List (Fin 9)) (s : Finset (CombSite C)) :
    (∑ x ∈ s, (f x - f ((w.map (combGenPerm C)).prod x)) ^ 2) ≤
      (w.length : ℝ) ^ 2 * ∑' p, basicEdgeCost C f p := by
  induction w generalizing s with
  | nil => simp
  | cons i w ih =>
    by_cases hw : w = []
    · subst w
      simpa [combGenPerm] using basic_generator_energy C f i s
    let n := (w.length : ℝ)
    let E := ∑' p, basicEdgeCost C f p
    let T := (w.map (combGenPerm C)).prod
    let u : CombSite C → ℝ := fun x => f (T x) - f (combGenSiteFun C i (T x))
    let v : CombSite C → ℝ := fun x => f x - f (T x)
    have hn : 0 < n := by
      have hn' : 0 < w.length := List.length_pos_of_ne_nil hw
      dsimp [n]
      exact_mod_cast hn'
    have hu : (∑ x ∈ s, u x ^ 2) ≤ E := by
      have h := basic_generator_energy C f i (s.image T)
      rw [Finset.sum_image T.injective.injOn] at h
      exact h
    have hv : (∑ x ∈ s, v x ^ 2) ≤ n ^ 2 * E := ih s
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ]
    change (∑ x ∈ s, (f x - f (combGenSiteFun C i (T x))) ^ 2) ≤ (n + 1) ^ 2 * E
    apply le_of_mul_le_mul_left _ hn
    calc
      n * (∑ x ∈ s, (f x - f (combGenSiteFun C i (T x))) ^ 2) =
          ∑ x ∈ s, n * (f x - f (combGenSiteFun C i (T x))) ^ 2 := by
            rw [Finset.mul_sum]
      _ ≤ ∑ x ∈ s, (n + 1) * (n * u x ^ 2 + v x ^ 2) := by
        apply Finset.sum_le_sum
        intro x _
        have he : f x - f (combGenSiteFun C i (T x)) = u x + v x := by
          dsimp [u, v]
          ring
        rw [he]
        nlinarith only [sq_nonneg (n * u x - v x)]
      _ = (n + 1) * (n * (∑ x ∈ s, u x ^ 2) + ∑ x ∈ s, v x ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (n + 1) * (n * E + n ^ 2 * E) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hu hn.le) hv) (by positivity)
      _ = n * ((n + 1) ^ 2 * E) := by ring

private def basicJumpCost {ι : Type} (C : Comb ι) (f : CombSite C →₀ ℝ)
    (γ : W9) (p : CombSite C × CombSite C) : ℝ :=
  if combSiteAction C γ p.1 = p.2 then (f p.1 - f p.2) ^ 2 else 0

private theorem basic_jump_energy {ι : Type} [DecidableEq ι] (C : Comb ι)
    (f : CombSite C →₀ ℝ) (γ : W9) (s : Finset (CombSite C × CombSite C)) :
    (∑ p ∈ s, basicJumpCost C f γ p) ≤
      (γ.wordLength : ℝ) ^ 2 * ∑' p, basicEdgeCost C f p := by
  let t := s.filter fun p => combSiteAction C γ p.1 = p.2
  have hinj : Set.InjOn Prod.fst (↑t : Set (CombSite C × CombSite C)) := by
    rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq he
    change x = x' at he
    subst x'
    have hp' : combSiteAction C γ x = y := (Finset.mem_filter.mp hp).2
    have hq' : combSiteAction C γ x = y' := (Finset.mem_filter.mp hq).2
    exact Prod.ext rfl (hp'.symm.trans hq')
  calc
    (∑ p ∈ s, basicJumpCost C f γ p) =
        ∑ p ∈ t, (f p.1 - f p.2) ^ 2 := by
      simp only [basicJumpCost, t, Finset.sum_filter]
    _ = ∑ x ∈ t.image Prod.fst, (f x - f (combSiteAction C γ x)) ^ 2 := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro p hp
      have he : combSiteAction C γ p.1 = p.2 := (Finset.mem_filter.mp hp).2
      rw [he]
    _ ≤ (γ.wordLength : ℝ) ^ 2 * ∑' p, basicEdgeCost C f p :=
      basic_word_energy C f γ.word (t.image Prod.fst)

private theorem basic_jump_hasSum {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (f : CombSite C →₀ ℝ)
    (p : CombSite C × CombSite C) :
    HasSum (fun γ : W9 => μ.prob γ * basicJumpCost C f γ p)
      (combP C μ p.1 p.2 * (f p.1 - f p.2) ^ 2) := by
  have hs := (basic_prob_summable C μ p.1 p.2).hasSum.mul_right
    ((f p.1 - f p.2) ^ 2)
  simpa only [basicJumpCost, combP, ite_mul, mul_ite, zero_mul, mul_zero] using hs

private theorem basic_pairs_hasSum {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (f : CombSite C →₀ ℝ)
    (s : Finset (CombSite C × CombSite C)) :
    HasSum (fun γ : W9 => μ.prob γ * ∑ p ∈ s, basicJumpCost C f γ p)
      (∑ p ∈ s, combP C μ p.1 p.2 * (f p.1 - f p.2) ^ 2) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (hasSum_zero : HasSum (fun _ : W9 => (0 : ℝ)) 0)
  | @insert p s hp ih =>
    simp only [Finset.sum_insert hp, mul_add]
    exact (basic_jump_hasSum C μ f p).add ih

private theorem basic_kernel_energy {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (f : CombSite C →₀ ℝ) :
    Summable (fun p : CombSite C × CombSite C =>
      combP C μ p.1 p.2 * (f p.1 - f p.2) ^ 2) ∧
    (∑' p : CombSite C × CombSite C,
      combP C μ p.1 p.2 * (f p.1 - f p.2) ^ 2) ≤
        μ.secondMoment * ∑' p, basicEdgeCost C f p := by
  refine basic_bounded_sum _ ?_ _ ?_
  · intro p
    exact mul_nonneg (basic_prob_nonneg C μ _ _) (sq_nonneg _)
  · intro s
    refine hasSum_le ?_ (basic_pairs_hasSum C μ f s)
      ((basic_moment_summable μ).hasSum.mul_right (∑' p, basicEdgeCost C f p))
    intro γ
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (basic_jump_energy C f γ s) (μ.pos γ).le

/-- Eq. (3.1): Dirichlet form comparison `η · E₁(f) ≤ E(f) ≤ M₂ · E₁(f)`. -/
theorem comb_dirichlet_comparison {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (f : CombSite C →₀ ℝ) :
    μ.eta * combUnitDirichlet C f ≤ combDirichlet C μ f ∧
    combDirichlet C μ f ≤ μ.secondMoment * combUnitDirichlet C f := by
  obtain ⟨hs, hu⟩ := basic_kernel_energy C μ f
  have hl : μ.eta * (∑' p, basicEdgeCost C f p) ≤
      ∑' p : CombSite C × CombSite C,
        combP C μ p.1 p.2 * (f p.1 - f p.2) ^ 2 := by
    refine hasSum_le ?_ ((basic_edge_summable C f).hasSum.mul_left μ.eta) hs.hasSum
    intro p
    unfold basicEdgeCost
    split
    next h =>
      exact mul_le_mul_of_nonneg_right (basic_edge_prob C μ _ _ h) (sq_nonneg _)
    next =>
      rw [mul_zero]
      exact mul_nonneg (basic_prob_nonneg C μ _ _) (sq_nonneg _)
  change μ.eta * ((1 / 2 : ℝ) * ∑' p, basicEdgeCost C f p) ≤
      (1 / 2 : ℝ) * (∑' p : CombSite C × CombSite C,
        combP C μ p.1 p.2 * (f p.1 - f p.2) ^ 2) ∧
    (1 / 2 : ℝ) * (∑' p : CombSite C × CombSite C,
      combP C μ p.1 p.2 * (f p.1 - f p.2) ^ 2) ≤
        μ.secondMoment * ((1 / 2 : ℝ) * ∑' p, basicEdgeCost C f p)
  constructor
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hl (by norm_num)
  · rw [mul_left_comm μ.secondMoment]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)

private def basicBase {ι : Type} (C : Comb ι) : CombSite C → ℤ
  | .spine z => z
  | .tooth j _ _ _ => C.attach j

private theorem basic_column_finite {ι : Type} (C : Comb ι) (z : ℤ) :
    {x : CombSite C | basicBase C x = z}.Finite := by
  by_cases h : ∃ j, C.attach j = z
  · obtain ⟨j, rfl⟩ := h
    let g : ℕ → CombSite C := fun k =>
      if hk : 1 ≤ k ∧ k ≤ C.len j then .tooth j k hk.1 hk.2
      else .spine (C.attach j)
    refine (((Finset.range (C.len j + 1)).finite_toSet.image g).insert
      (CombSite.spine (C.attach j))).subset ?_
    intro x hx
    cases x with
    | spine w =>
      change w = C.attach j at hx
      subst w
      exact Set.mem_insert _ _
    | tooth j' k hk hl =>
      change C.attach j' = C.attach j at hx
      have hj := C.attach_inj hx
      subst j'
      apply Set.mem_insert_of_mem
      refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
      simp [g, hk, hl]
  · refine (Set.finite_singleton (CombSite.spine z : CombSite C)).subset ?_
    intro x hx
    cases x with
    | spine w =>
      change w = z at hx
      subst w
      rfl
    | tooth j k hk hl =>
      exact (h ⟨j, hx⟩).elim

private theorem basic_base_edge {ι : Type} [DecidableEq ι] (C : Comb ι)
    (x y : CombSite C) (h : combDist x y = 1) :
    basicBase C x = basicBase C y ∨
      (x = .spine (basicBase C x) ∧ y = .spine (basicBase C y) ∧
        (basicBase C x - basicBase C y).natAbs = 1) := by
  cases x with
  | spine z =>
    cases y with
    | spine w =>
      exact Or.inr ⟨rfl, rfl, h⟩
    | tooth j k hk hl =>
      left
      simp only [combDist] at h
      change z = C.attach j
      omega
  | tooth j k hk hl =>
    cases y with
    | spine z =>
      left
      simp only [combDist] at h
      change C.attach j = z
      omega
    | tooth j' k' hk' hl' =>
      left
      simp only [combDist] at h
      split at h
      next hj =>
        subst j'
        rfl
      next => omega

private theorem basic_cutoff {ι : Type} [DecidableEq ι] (C : Comb ι) (n : ℕ) :
    ∃ f : CombSite C →₀ ℝ, f CombSite.root = (n : ℝ) ∧
      combUnitDirichlet C f ≤ 2 * ((n : ℝ) + 1) := by
  let Z : Finset ℤ :=
    (Finset.range (n + 1)).image (fun k : ℕ => (k : ℤ)) ∪
    (Finset.range (n + 1)).image (fun k : ℕ => -(k : ℤ))
  have hZ : ∀ z : ℤ, z.natAbs ≤ n → z ∈ Z := by
    intro z hz
    have hk : z.natAbs ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (by omega)
    apply Finset.mem_union.mpr
    by_cases h : 0 ≤ z
    · left
      exact Finset.mem_image.mpr ⟨z.natAbs, hk, by omega⟩
    · right
      exact Finset.mem_image.mpr ⟨z.natAbs, hk, by omega⟩
  have hZcard : Z.card ≤ 2 * (n + 1) := by
    dsimp [Z]
    apply (Finset.card_union_le _ _).trans
    have h₁ := Finset.card_image_le
      (s := Finset.range (n + 1)) (f := fun k : ℕ => (k : ℤ))
    have h₂ := Finset.card_image_le
      (s := Finset.range (n + 1)) (f := fun k : ℕ => -(k : ℤ))
    rw [Finset.card_range] at h₁ h₂
    omega
  let D : ℤ → ℝ := fun z => ((n - z.natAbs : ℕ) : ℝ)
  let F : CombSite C → ℝ := fun x => D (basicBase C x)
  have hF : (Function.support F).Finite := by
    refine (Z.finite_toSet.biUnion (fun z _ => basic_column_finite C z)).subset ?_
    intro x hx
    have hxn : (basicBase C x).natAbs ≤ n := by
      by_contra hxn
      have he : n - (basicBase C x).natAbs = 0 := by omega
      apply hx
      simp [F, D, he]
    exact Set.mem_iUnion.mpr ⟨basicBase C x,
      Set.mem_iUnion.mpr ⟨hZ _ hxn, rfl⟩⟩
  let f := Finsupp.ofSupportFinite F hF
  have hf : ∀ x, f x = D (basicBase C x) := fun _ => rfl
  let g₁ : ℤ → CombSite C × CombSite C :=
    fun z => (.spine z, .spine (z + 1))
  let g₂ : ℤ → CombSite C × CombSite C :=
    fun z => (.spine z, .spine (z - 1))
  let S := Z.image g₁ ∪ Z.image g₂
  have hScard : S.card ≤ 4 * (n + 1) := by
    have h₁ : (Z.image g₁).card ≤ Z.card := Finset.card_image_le
    have h₂ : (Z.image g₂).card ≤ Z.card := Finset.card_image_le
    have h₃ : S.card ≤ (Z.image g₁).card + (Z.image g₂).card :=
      Finset.card_union_le _ _
    omega
  have hcost : ∀ p : CombSite C × CombSite C,
      basicEdgeCost C f p ≤ 1 ∧ (p ∉ S → basicEdgeCost C f p = 0) := by
    rintro ⟨x, y⟩
    simp only [basicEdgeCost, hf]
    by_cases hd : combDist x y = 1
    · rw [if_pos hd]
      rcases basic_base_edge C x y hd with he | ⟨hx, hy, hxy⟩
      · simp [he]
      · let z := basicBase C x
        let w := basicBase C y
        change (z - w).natAbs = 1 at hxy
        have h₁ : n - z.natAbs ≤ n - w.natAbs + 1 := by omega
        have h₂ : n - w.natAbs ≤ n - z.natAbs + 1 := by omega
        have h₁' : D z ≤ D w + 1 := by
          unfold D
          exact_mod_cast h₁
        have h₂' : D w ≤ D z + 1 := by
          unfold D
          exact_mod_cast h₂
        change (D z - D w) ^ 2 ≤ 1 ∧ ((x, y) ∉ S → (D z - D w) ^ 2 = 0)
        constructor
        · nlinarith [mul_nonneg (sub_nonneg.mpr h₁') (sub_nonneg.mpr h₂')]
        · intro hp
          have hz : n < z.natAbs := by
            by_contra hn
            have hz' := hZ z (by omega)
            apply hp
            have hx' : x = .spine z := hx
            have hy' : y = .spine w := hy
            rw [hx', hy']
            apply Finset.mem_union.mpr
            have hw : w = z + 1 ∨ w = z - 1 := by omega
            rcases hw with hw | hw
            · left
              exact Finset.mem_image.mpr ⟨z, hz', by simp [g₁, hw]⟩
            · right
              exact Finset.mem_image.mpr ⟨z, hz', by simp [g₂, hw]⟩
          have hz' : n - z.natAbs = 0 := by omega
          have hw' : n - w.natAbs = 0 := by omega
          simp [D, hz', hw']
    · simp [hd]
  refine ⟨f, ?_, ?_⟩
  · rw [hf]
    simp [D, basicBase, CombSite.root]
  · change (1 / 2 : ℝ) * (∑' p, basicEdgeCost C f p) ≤ _
    rw [tsum_eq_sum (s := S) (fun p hp => (hcost p).2 hp)]
    have hsum : (∑ p ∈ S, basicEdgeCost C f p) ≤ ∑ _p ∈ S, (1 : ℝ) :=
      Finset.sum_le_sum (fun p _ => (hcost p).1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    have hcard : (S.card : ℝ) ≤ 4 * ((n : ℝ) + 1) := by
      exact_mod_cast hScard
    linarith

private theorem basic_capacity_zero {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) :
    ∀ ε : ℝ, 0 < ε → ∃ f : CombSite C →₀ ℝ,
      f CombSite.root ≠ 0 ∧ combDirichlet C μ f < ε * (f CombSite.root) ^ 2 := by
  intro ε hε
  have hm := basic_moment_pos μ
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * μ.secondMoment / ε)
  have hn' : 4 * μ.secondMoment < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
  have hnpos : 0 < (n : ℝ) :=
    lt_trans (div_pos (by positivity) hε) hn
  have hnNat : 0 < n := by exact_mod_cast hnpos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnNat
  obtain ⟨f, hf, hu⟩ := basic_cutoff C n
  refine ⟨f, by rw [hf]; exact hnpos.ne', ?_⟩
  rw [hf]
  calc
    combDirichlet C μ f ≤ μ.secondMoment * combUnitDirichlet C f :=
      (comb_dirichlet_comparison C μ f).2
    _ ≤ μ.secondMoment * (2 * ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hu hm.le
    _ ≤ μ.secondMoment * (4 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hm.le
    _ = 4 * μ.secondMoment * (n : ℝ) := by ring
    _ < (n : ℝ) * ε * (n : ℝ) := mul_lt_mul_of_pos_right hn' hnpos
    _ = ε * (n : ℝ) ^ 2 := by ring

private theorem basic_tip_cons {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (a : Fin 9) (w : List (Fin 9)) (h : IsReduced (a :: w))
    (x : CombSite C) :
    stepTipApps C j 0 x ⟨a :: w, h⟩ =
      (if a.val = 7 ∧ x = CombSite.tip j then 1 else 0) +
        stepTipApps C j 0 (combGenSiteFun C a x) ⟨w, isReduced_tail h⟩ := by
  simp only [stepTipApps, Nat.zero_le, if_true]
  rfl

private theorem basic_tip_nil {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (h : IsReduced ([] : List (Fin 9))) (x : CombSite C) :
    stepTipApps C j 0 x ⟨[], h⟩ = 0 := by
  simp only [stepTipApps, Nat.zero_le, if_true]
  rfl

private theorem basic_tip_near {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (γ : W9) (x : CombSite C)
    (hne : stepTipApps C j 0 x γ ≠ 0) :
    combDist x (CombSite.tip j) < γ.wordLength := by
  rcases γ with ⟨w, hw⟩
  induction w generalizing x with
  | nil =>
    exact (hne (basic_tip_nil C j hw x)).elim
  | cons a w ih =>
    rw [basic_tip_cons C j a w hw x] at hne
    by_cases hx : x = CombSite.tip j
    · subst x
      simp [CombSite.tip, combDist, FreeInvolutions.wordLength]
    · have htail : stepTipApps C j 0 (combGenSiteFun C a x)
          ⟨w, isReduced_tail hw⟩ ≠ 0 := by
        simpa [hx] using hne
      have ht := ih (combGenSiteFun C a x) (isReduced_tail hw) htail
      have hstep := basic_gen_step C a x
      have htri := basic_dist_triangle C x (combGenSiteFun C a x) (CombSite.tip j)
      simp only [FreeInvolutions.wordLength, List.length_cons] at ht ⊢
      omega

private theorem basic_tip_sum_zero {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (γ : W9) (s : Finset (CombSite C)) :
    (∑ x ∈ s, (stepTipApps C j 0 x γ : ℝ)) ≤ (γ.wordLength : ℝ) := by
  rcases γ with ⟨w, hw⟩
  induction w generalizing s with
  | nil =>
    simp [basic_tip_nil, FreeInvolutions.wordLength]
  | cons a w ih =>
    have hhead :
        (∑ x ∈ s, ((if a.val = 7 ∧ x = CombSite.tip j then 1 else 0 : ℕ) : ℝ)) ≤ 1 := by
      calc
        _ ≤ ∑ x ∈ s, if x = CombSite.tip j then (1 : ℝ) else 0 := by
          apply Finset.sum_le_sum
          intro x _
          by_cases hx : x = CombSite.tip j
          · subst x
            by_cases ha : a.val = 7 <;> simp [ha]
          · simp [hx]
        _ ≤ 1 := by
          by_cases ht : CombSite.tip j ∈ s <;> simp [ht]
    have htail := ih (s.image (combGenPerm C a)) (isReduced_tail hw)
    rw [Finset.sum_image (combGenPerm C a).injective.injOn] at htail
    simp only [basic_tip_cons, Nat.cast_add, Finset.sum_add_distrib,
      FreeInvolutions.wordLength, List.length_cons, Nat.cast_succ]
    change (∑ x ∈ s, ((if a.val = 7 ∧ x = CombSite.tip j then 1 else 0 : ℕ) : ℝ)) +
      (∑ x ∈ s, (stepTipApps C j 0 (combGenPerm C a x)
        ⟨w, isReduced_tail hw⟩ : ℝ)) ≤ (w.length : ℝ) + 1
    change (∑ x ∈ s, (stepTipApps C j 0 (combGenPerm C a x)
      ⟨w, isReduced_tail hw⟩ : ℝ)) ≤ (w.length : ℝ) at htail
    linarith

private def basicTailWeight (r : ℕ) (γ : W9) : ℝ :=
  if r < γ.wordLength then (γ.wordLength : ℝ) else 0

private theorem basic_tail_nonneg (r : ℕ) (γ : W9) :
    0 ≤ basicTailWeight r γ := by
  unfold basicTailWeight
  split <;> positivity

private theorem basic_tip_sum {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (r : ℕ) (γ : W9) (s : Finset (CombSite C)) :
    (∑ x ∈ s, (stepTipApps C j r x γ : ℝ)) ≤ basicTailWeight r γ := by
  unfold basicTailWeight
  split
  next hr =>
    apply le_trans _ (basic_tip_sum_zero C j γ s)
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : r ≤ combDist x (CombSite.tip j)
    · have he : stepTipApps C j r x γ = stepTipApps C j 0 x γ := by
        simp [stepTipApps, hx]
      rw [he]
    · simp [stepTipApps, hx]
  next hr =>
    have hz : ∀ x : CombSite C, stepTipApps C j r x γ = 0 := by
      intro x
      by_cases hx : r ≤ combDist x (CombSite.tip j)
      · have he : stepTipApps C j r x γ = stepTipApps C j 0 x γ := by
          simp [stepTipApps, hx]
        rw [he]
        by_contra hne
        exact hr (lt_of_le_of_lt hx (basic_tip_near C j γ x hne))
      · simp [stepTipApps, hx]
    simp [hz]

private theorem basic_exponential_tail (μ : ExpTailSymmetricLaw) :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧ ∀ r : ℕ,
      Summable (fun γ : W9 => μ.prob γ * basicTailWeight r γ) ∧
      (∑' γ : W9, μ.prob γ * basicTailWeight r γ) ≤
        K * Real.exp (-b * (r : ℝ)) := by
  obtain ⟨a, ha, hs⟩ := μ.exp_moment
  let b := a / 2
  have hb : 0 < b := by
    dsimp [b]
    positivity
  let M : W9 → ℝ := fun γ => Real.exp (a * (γ.wordLength : ℝ)) * μ.prob γ
  have hM : Summable M := hs
  have hMp : ∀ γ, 0 < M γ :=
    fun γ => mul_pos (Real.exp_pos _) (μ.pos γ)
  have hsum : 0 < ∑' γ, M γ :=
    lt_of_lt_of_le (hMp 1) (hM.le_tsum 1 (fun γ _ => (hMp γ).le))
  refine ⟨(∑' γ, M γ) * b⁻¹, b, mul_pos hsum (inv_pos.mpr hb), hb, ?_⟩
  intro r
  let D := Real.exp (-b * (r : ℝ))
  have hD : 0 < D := Real.exp_pos _
  have hbound : ∀ γ : W9, μ.prob γ * basicTailWeight r γ ≤ M γ * (b⁻¹ * D) := by
    intro γ
    unfold basicTailWeight
    split
    next hr =>
      let n := (γ.wordLength : ℝ)
      have hr' : (r : ℝ) < n := by
        dsimp [n]
        exact_mod_cast hr
      have he : b * n ≤ Real.exp (a * n) * D := by
        calc
          b * n ≤ Real.exp (b * n) := by
            linarith [Real.add_one_le_exp (b * n)]
          _ ≤ Real.exp (a * n + -b * (r : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hbr := mul_le_mul_of_nonneg_left hr'.le hb.le
            dsimp [b] at hbr ⊢
            linarith
          _ = Real.exp (a * n) * D := by rw [Real.exp_add]
      apply le_of_mul_le_mul_left _ hb
      calc
        b * (μ.prob γ * (γ.wordLength : ℝ)) = (b * n) * μ.prob γ := by
          dsimp [n]
          ring
        _ ≤ (Real.exp (a * n) * D) * μ.prob γ :=
          mul_le_mul_of_nonneg_right he (μ.pos γ).le
        _ = (b * b⁻¹) * (Real.exp (a * n) * D * μ.prob γ) := by
          rw [mul_inv_cancel₀ hb.ne', one_mul]
        _ = b * (M γ * (b⁻¹ * D)) := by
          dsimp [M, n]
          ring
    next =>
      rw [mul_zero]
      exact mul_nonneg (hMp γ).le (mul_nonneg (inv_nonneg.mpr hb.le) hD.le)
  have ht : Summable (fun γ : W9 => μ.prob γ * basicTailWeight r γ) :=
    Summable.of_nonneg_of_le
      (fun γ => mul_nonneg (μ.pos γ).le (basic_tail_nonneg r γ))
      hbound (hM.mul_right (b⁻¹ * D))
  refine ⟨ht, ?_⟩
  calc
    (∑' γ : W9, μ.prob γ * basicTailWeight r γ) ≤
        (∑' γ, M γ) * (b⁻¹ * D) :=
      hasSum_le hbound ht.hasSum (hM.hasSum.mul_right _)
    _ = (∑' γ, M γ) * b⁻¹ * Real.exp (-b * (r : ℝ)) := by
      dsimp [D]
      ring

private theorem basic_site_countable {ι : Type} [Countable ι] (C : Comb ι) :
    Countable (CombSite C) := by
  let encode : CombSite C → ℤ ⊕ (ι × ℕ)
    | .spine z => .inl z
    | .tooth j k _ _ => .inr (j, k)
  apply Function.Injective.countable (f := encode)
  intro x y h
  cases x <;> cases y <;> simp [encode] at h
  · subst_vars
    rfl
  · obtain ⟨rfl, rfl⟩ := h
    rfl

private theorem basic_walk_prefix (ω ω' : ℕ → W9) (t : ℕ)
    (h : ∀ k < t, ω k = ω' k) :
    walkPos ω t = walkPos ω' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [walkPos, walkPos, ih (fun k hk => h k (by omega)), h t (by omega)]

private def basicActive {ι : Type} (C : Comb ι) (t : ℕ) (y : CombSite C) :
    Set (ℕ → W9) :=
  {ω | siteChain C ω t = y ∧
    ∀ s : ℕ, 0 < s → s ≤ t → siteChain C ω s ≠ CombSite.root}

private theorem basic_active_prefix {ι : Type} (C : Comb ι) (t : ℕ)
    (y : CombSite C) (ω ω' : ℕ → W9) (h : ∀ k < t, ω k = ω' k) :
    ω ∈ basicActive C t y ↔ ω' ∈ basicActive C t y := by
  have he : ∀ s ≤ t, siteChain C ω s = siteChain C ω' s := by
    intro s hs
    unfold siteChain siteChainFrom
    rw [basic_walk_prefix ω ω' s (fun k hk => h k (by omega))]
  constructor
  · rintro ⟨hy, ha⟩
    refine ⟨(he t le_rfl).symm.trans hy, ?_⟩
    intro s hs hst
    rw [← he s hst]
    exact ha s hs hst
  · rintro ⟨hy, ha⟩
    refine ⟨(he t le_rfl).trans hy, ?_⟩
    intro s hs hst
    rw [he s hst]
    exact ha s hs hst

private theorem basic_active_iff {ι : Type} (C : Comb ι) (t : ℕ)
    (y : CombSite C) (ω : ℕ → W9)
    (hr : ∃ u : ℕ, 0 < u ∧ siteChain C ω u = CombSite.root) :
    ω ∈ basicActive C t y ↔ t < returnTime C ω 1 ∧ siteChain C ω t = y := by
  have he : returnTime C ω 1 = Nat.find hr := by
    simp only [returnTime]
    exact dif_pos hr
  rw [he]
  constructor
  · rintro ⟨hy, ha⟩
    refine ⟨?_, hy⟩
    by_contra h
    have hn : Nat.find hr ≤ t := by omega
    exact ha _ (Nat.find_spec hr).1 hn (Nat.find_spec hr).2
  · rintro ⟨ht, hy⟩
    refine ⟨hy, ?_⟩
    intro s hs hst heq
    exact Nat.find_min hr (lt_of_le_of_lt hst ht) ⟨hs, heq⟩

private theorem basic_law_probability (μ : ExpTailSymmetricLaw) :
    IsProbabilityMeasure μ.toMeasure := by
  constructor
  unfold ExpTailSymmetricLaw.toMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun γ => (μ.pos γ).le) μ.summable_prob,
    μ.tsum_prob, ENNReal.ofReal_one]

private theorem basic_law_singleton (μ : ExpTailSymmetricLaw) (γ : W9) :
    μ.toMeasure {γ} = ENNReal.ofReal (μ.prob γ) := by
  unfold ExpTailSymmetricLaw.toMeasure
  rw [Measure.sum_apply _ (measurableSet_singleton γ), tsum_eq_single γ]
  · simp [Measure.smul_apply, Measure.dirac_apply]
  · intro δ hδ
    simp [Measure.smul_apply, Measure.dirac_apply, hδ]

private def basicCylinder (s : Finset ℕ) (v : ℕ → W9) : Set (ℕ → W9) :=
  {ω | ∀ k ∈ s, ω k = v k}

private theorem basic_cylinder_measure (μ : ExpTailSymmetricLaw)
    (s : Finset ℕ) (v : ℕ → W9) :
    MeasurableSet (basicCylinder s v) ∧
      pathMeasure μ (basicCylinder s v) =
        ∏ k ∈ s, ENNReal.ofReal (μ.prob (v k)) := by
  letI : IsProbabilityMeasure μ.toMeasure := basic_law_probability μ
  let R : (ℕ → W9) → (↥s → W9) := fun ω i => ω i.val
  let a : ↥s → W9 := fun i => v i.val
  have hm : Measurable R :=
    measurable_pi_lambda (fun i : ↥s => measurable_pi_apply i.val)
  have he : basicCylinder s v = R ⁻¹' {a} := by
    ext ω
    change (∀ k ∈ s, ω k = v k) ↔ R ω = a
    constructor
    · intro h
      funext i
      exact h i.val i.property
    · intro h k hk
      exact congrFun h ⟨k, hk⟩
  rw [he]
  refine ⟨hm (measurableSet_singleton a), ?_⟩
  rw [← Measure.map_apply hm (measurableSet_singleton a)]
  have hmap : (pathMeasure μ).map R =
      Measure.pi (fun _ : ↥s => μ.toMeasure) := by
    exact Measure.infinitePi_map_restrict
      (μ := fun _ : ℕ => μ.toMeasure) (I := s)
  rw [hmap]
  have ha : ({a} : Set (↥s → W9)) =
      Set.univ.pi (fun i : ↥s => ({a i} : Set W9)) := by
    ext b
    simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies]
    exact funext_iff
  rw [ha, Measure.pi_pi]
  simp only [basic_law_singleton]
  change (∏ i ∈ s.attach, ENNReal.ofReal (μ.prob (v i.val))) = _
  exact Finset.prod_attach s (fun k => ENNReal.ofReal (μ.prob (v k)))

private theorem basic_prefix_measure (μ : ExpTailSymmetricLaw) (t : ℕ)
    (A : Set (ℕ → W9))
    (hA : ∀ ω ω' : ℕ → W9, (∀ k < t, ω k = ω' k) → (ω ∈ A ↔ ω' ∈ A)) :
    MeasurableSet A ∧ ∀ γ : W9,
      pathMeasure μ (A ∩ {ω | ω t = γ}) =
        pathMeasure μ A * ENNReal.ofReal (μ.prob γ) := by
  let s := Finset.range t
  let R : (ℕ → W9) → (↥s → W9) := fun ω i => ω i.val
  let T := R '' A
  let v : ↥T → ℕ → W9 := fun a k =>
    if hk : k ∈ s then a.val ⟨k, hk⟩ else 1
  let E : ↥T → Set (ℕ → W9) := fun a => basicCylinder s (v a)
  have hE : ∀ a : ↥T, ∀ ω, ω ∈ E a ↔ R ω = a.val := by
    intro a ω
    change (∀ k ∈ s, ω k = v a k) ↔ R ω = a.val
    constructor
    · intro h
      funext i
      simpa [R, v, i.property] using h i.val i.property
    · intro h k hk
      simpa [R, v, hk] using congrFun h ⟨k, hk⟩
  have he : A = ⋃ a : ↥T, E a := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨⟨R ω, ω, h, rfl⟩, (hE _ _).mpr rfl⟩
    · rintro ⟨a, ha⟩
      obtain ⟨ω', hω', he'⟩ := a.property
      have hr : R ω' = R ω := he'.trans ((hE a ω).mp ha).symm
      apply (hA ω' ω ?_).mp hω'
      intro k hk
      exact congrFun hr ⟨k, Finset.mem_range.mpr hk⟩
  have hm : ∀ a, MeasurableSet (E a) :=
    fun a => (basic_cylinder_measure μ s (v a)).1
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro ω ha hb
    exact hab (Subtype.ext (((hE a ω).mp ha).symm.trans ((hE b ω).mp hb)))
  rw [he]
  refine ⟨MeasurableSet.iUnion hm, ?_⟩
  intro γ
  let B : Set (ℕ → W9) := {ω | ω t = γ}
  have hB : MeasurableSet B := by
    change MeasurableSet ((fun ω : ℕ → W9 => ω t) ⁻¹' {γ})
    exact (measurable_pi_apply t) (measurableSet_singleton γ)
  have hd' : Pairwise (Function.onFun Disjoint (fun a => E a ∩ B)) := by
    intro a b hab
    exact (hd hab).mono Set.inter_subset_left Set.inter_subset_left
  change pathMeasure μ ((⋃ a, E a) ∩ B) = _
  rw [Set.iUnion_inter, measure_iUnion hd' (fun a => (hm a).inter hB),
    measure_iUnion hd hm, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro a
  let w : ℕ → W9 := fun k => if k = t then γ else v a k
  have ht : t ∉ s := by simp [s]
  have hw : ∀ k ∈ s, w k = v a k := by
    intro k hk
    have hkt : k ≠ t := by
      intro h
      subst k
      exact ht hk
    simp [w, hkt]
  have hc : E a ∩ B = basicCylinder (insert t s) w := by
    ext ω
    change ((∀ k ∈ s, ω k = v a k) ∧ ω t = γ) ↔
      ∀ k ∈ insert t s, ω k = w k
    constructor
    · rintro ⟨h, hγ⟩ k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simpa [w] using hγ
      · exact (h k hk).trans (hw k hk).symm
    · intro h
      refine ⟨fun k hk => ?_, ?_⟩
      · exact (h k (Finset.mem_insert_of_mem hk)).trans (hw k hk)
      · simpa [w] using h t (Finset.mem_insert_self _ _)
  rw [hc, (basic_cylinder_measure μ _ _).2]
  change _ = pathMeasure μ (basicCylinder s (v a)) * _
  rw [(basic_cylinder_measure μ _ _).2, Finset.prod_insert ht, mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro k hk
    rw [hw k hk]
  · simp [w]

private theorem basic_prefix_measurable {α : Type} [MeasurableSpace α]
    (μ : ExpTailSymmetricLaw) (t : ℕ) (f : (ℕ → W9) → α)
    (hf : ∀ ω ω', (∀ k < t, ω k = ω' k) → f ω = f ω') :
    Measurable f := by
  intro U _
  apply (basic_prefix_measure μ t (f ⁻¹' U) ?_).1
  intro ω ω' h
  simp only [Set.mem_preimage, hf ω ω' h]

private theorem basic_action_inverse {ι : Type} (C : Comb ι)
    (γ : W9) (x y : CombSite C) :
    combSiteAction C γ⁻¹ x = y ↔ combSiteAction C γ y = x := by
  unfold combSiteAction
  rw [map_inv]
  change (combSitePerm C γ).symm x = y ↔ combSitePerm C γ y = x
  constructor
  · intro h
    rw [← h, Equiv.apply_symm_apply]
  · intro h
    rw [← h, Equiv.symm_apply_apply]

private theorem basic_prob_symm {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (x y : CombSite C) :
    combP C μ x y = combP C μ y x := by
  let e : W9 ≃ W9 := ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩
  unfold combP
  rw [← e.tsum_eq (fun γ : W9 =>
    if combSiteAction C γ x = y then μ.prob γ else 0)]
  apply tsum_congr
  intro γ
  change (if combSiteAction C γ⁻¹ x = y then μ.prob γ⁻¹ else 0) = _
  simp only [basic_action_inverse, μ.symm]

open scoped ENNReal in
private def basicK {ι : Type} (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (x y : CombSite C) : ℝ≥0∞ :=
  ENNReal.ofReal (combP C μ x y)

open scoped ENNReal in
private theorem basic_K_expansion {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (x y : CombSite C) :
    basicK C μ x y = ∑' γ : W9,
      if combSiteAction C γ x = y then ENNReal.ofReal (μ.prob γ) else 0 := by
  unfold basicK combP
  rw [ENNReal.ofReal_tsum_of_nonneg _ (basic_prob_summable C μ x y)]
  · apply tsum_congr
    intro γ
    split <;> simp
  · intro γ
    split
    · exact (μ.pos γ).le
    · exact le_rfl

open scoped ENNReal in
private theorem basic_K_row {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (x : CombSite C) :
    (∑' y, basicK C μ x y) = 1 := by
  simp only [basic_K_expansion]
  rw [ENNReal.tsum_comm]
  calc
    _ = ∑' γ : W9, ENNReal.ofReal (μ.prob γ) := by
      apply tsum_congr
      intro γ
      rw [tsum_eq_single (combSiteAction C γ x)]
      · simp
      · intro y hy
        simp [Ne.symm hy]
    _ = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun γ => (μ.pos γ).le)
        μ.summable_prob, μ.tsum_prob, ENNReal.ofReal_one]

open scoped ENNReal in
private theorem basic_real_series {α : Type} (v : α → ℝ≥0∞)
    (h : (∑' i, v i) ≠ ∞) :
    HasSum (fun i => (v i).toReal) (∑' i, v i).toReal := by
  have hs : Summable (fun i => (v i).toReal) :=
    ENNReal.summable_toReal h
  have hf : ∀ i, v i ≠ ∞ := by
    intro i
    exact ne_top_of_le_ne_top h
      (ENNReal.summable.le_tsum i (fun _ _ => bot_le))
  have he : ENNReal.ofReal (∑' i, (v i).toReal) = ∑' i, v i := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i => ENNReal.toReal_nonneg) hs]
    exact tsum_congr (fun i => ENNReal.ofReal_toReal (hf i))
  have he' := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (tsum_nonneg (fun i => ENNReal.toReal_nonneg))] at he'
  exact he' ▸ hs.hasSum

private theorem basic_prob_row {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (x : CombSite C) :
    HasSum (fun y => combP C μ x y) 1 := by
  have h := basic_real_series (basicK C μ x) (by rw [basic_K_row]; simp)
  rw [basic_K_row, ENNReal.toReal_one] at h
  simpa only [basicK, ENNReal.toReal_ofReal (basic_prob_nonneg C μ _ _)] using h

private theorem basic_site_step {ι : Type} (C : Comb ι) (ω : ℕ → W9)
    (t : ℕ) :
    siteChain C ω (t + 1) =
      combSiteAction C (ω t)⁻¹ (siteChain C ω t) := by
  unfold siteChain siteChainFrom combSiteAction
  rw [walkPos, mul_inv_rev, map_mul]
  rfl

private def basicArrival {ι : Type} (C : Comb ι) (t : ℕ)
    (y : CombSite C) : Set (ℕ → W9) :=
  {ω | siteChain C ω (t + 1) = y ∧
    ∀ s : ℕ, 0 < s → s ≤ t → siteChain C ω s ≠ CombSite.root}

private theorem basic_arrival_measurable {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (t : ℕ) (y : CombSite C) :
    MeasurableSet (basicArrival C t y) := by
  apply (basic_prefix_measure μ (t + 1) _ ?_).1
  intro ω ω' h
  have he : ∀ s ≤ t + 1, siteChain C ω s = siteChain C ω' s := by
    intro s hs
    unfold siteChain siteChainFrom
    rw [basic_walk_prefix ω ω' s (fun k hk => h k (by omega))]
  constructor
  · rintro ⟨hy, ha⟩
    refine ⟨(he _ le_rfl).symm.trans hy, ?_⟩
    intro s hs hst
    rw [← he s (by omega)]
    exact ha s hs hst
  · rintro ⟨hy, ha⟩
    refine ⟨(he _ le_rfl).trans hy, ?_⟩
    intro s hs hst
    rw [he s (by omega)]
    exact ha s hs hst

open scoped ENNReal in
private theorem basic_arrival_mass {ι : Type} [Countable ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (t : ℕ) (y : CombSite C) :
    pathMeasure μ (basicArrival C t y) =
      ∑' x, basicK C μ y x * pathMeasure μ (basicActive C t x) := by
  letI : Countable (CombSite C) := basic_site_countable C
  let ν := pathMeasure μ
  let A : CombSite C → W9 → Set (ℕ → W9) := fun x γ =>
    if combSiteAction C γ y = x then
      basicActive C t x ∩ {ω | ω t = γ}
    else ∅
  have hm : ∀ x γ, MeasurableSet (A x γ) := by
    intro x γ
    unfold A
    split
    · have hk : MeasurableSet {ω : ℕ → W9 | ω t = γ} := by
        change MeasurableSet ((fun ω : ℕ → W9 => ω t) ⁻¹' {γ})
        exact (measurable_pi_apply t) (measurableSet_singleton γ)
      exact (basic_prefix_measure μ t _ (basic_active_prefix C t x)).1.inter hk
    · exact MeasurableSet.empty
  have ha : ∀ x γ ω, ω ∈ A x γ ↔
      combSiteAction C γ y = x ∧ ω ∈ basicActive C t x ∧ ω t = γ := by
    intro x γ ω
    by_cases h : combSiteAction C γ y = x <;> simp [A, h]
  have he : basicArrival C t y = ⋃ x, ⋃ γ, A x γ := by
    ext ω
    simp only [Set.mem_iUnion, ha]
    constructor
    · rintro ⟨hy, hp⟩
      rw [basic_site_step, basic_action_inverse] at hy
      exact ⟨siteChain C ω t, ω t, hy, ⟨rfl, hp⟩, rfl⟩
    · rintro ⟨x, γ, hx, ⟨hs, hp⟩, hγ⟩
      refine ⟨?_, hp⟩
      rw [basic_site_step, hs, hγ, basic_action_inverse]
      exact hx
  have hd : Pairwise (Function.onFun Disjoint (fun x => ⋃ γ, A x γ)) := by
    intro x x' hxx
    apply Set.disjoint_left.mpr
    intro ω hx hx'
    obtain ⟨γ, hγ⟩ := Set.mem_iUnion.mp hx
    obtain ⟨δ, hδ⟩ := Set.mem_iUnion.mp hx'
    exact hxx (((ha x γ ω).mp hγ).2.1.1.symm.trans
      ((ha x' δ ω).mp hδ).2.1.1)
  have hd' : ∀ x, Pairwise (Function.onFun Disjoint (A x)) := by
    intro x γ δ hγδ
    apply Set.disjoint_left.mpr
    intro ω hγ hδ
    exact hγδ (((ha x γ ω).mp hγ).2.2.symm.trans ((ha x δ ω).mp hδ).2.2)
  rw [he, measure_iUnion hd (fun x => MeasurableSet.iUnion (hm x))]
  apply tsum_congr
  intro x
  rw [measure_iUnion (hd' x) (hm x), basic_K_expansion, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro γ
  by_cases h : combSiteAction C γ y = x
  · simp only [A, if_pos h]
    rw [(basic_prefix_measure μ t _ (basic_active_prefix C t x)).2 γ, mul_comm]
  · simp [A, h]

private theorem basic_active_zero {ι : Type} (C : Comb ι)
    (y : CombSite C) :
    basicActive C 0 y = if y = CombSite.root then Set.univ else ∅ := by
  ext ω
  by_cases hy : y = CombSite.root
  · simp [basicActive, hy, siteChain, siteChainFrom, walkPos, combSiteAction]
  · simp [basicActive, hy, Ne.symm hy, siteChain, siteChainFrom, walkPos,
      combSiteAction]

private theorem basic_active_succ {ι : Type} (C : Comb ι)
    (t : ℕ) (y : CombSite C) :
    basicActive C (t + 1) y =
      if y = CombSite.root then ∅ else basicArrival C t y := by
  ext ω
  by_cases hy : y = CombSite.root
  · rw [if_pos hy]
    constructor
    · rintro ⟨hs, ha⟩
      exact (ha _ (by omega) le_rfl (hs.trans hy)).elim
    · simp
  · rw [if_neg hy]
    constructor
    · rintro ⟨hs, ha⟩
      exact ⟨hs, fun s h hst => ha s h (by omega)⟩
    · rintro ⟨hs, ha⟩
      refine ⟨hs, ?_⟩
      intro s h hst
      by_cases he : s = t + 1
      · rw [he, hs]
        exact hy
      · exact ha s h (by omega)

open scoped ENNReal in
private def basicOccupation {ι : Type} (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (y : CombSite C) : ℝ≥0∞ :=
  ∑' t, pathMeasure μ (basicActive C t y)

open scoped ENNReal in
private theorem basic_occupation_le {ι : Type} [Countable ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (y : CombSite C) :
    basicOccupation C μ y ≤ 1 := by
  letI : IsProbabilityMeasure μ.toMeasure := basic_law_probability μ
  letI : IsProbabilityMeasure (pathMeasure μ) := by
    unfold pathMeasure
    infer_instance
  let a : ℕ → CombSite C → ℝ≥0∞ :=
    fun t x => pathMeasure μ (basicActive C t x)
  have hstep : ∀ n (z : CombSite C),
      (∑ t ∈ Finset.range n, pathMeasure μ (basicArrival C t z)) =
        ∑' x, basicK C μ z x * ∑ t ∈ Finset.range n, a t x := by
    intro n z
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ, mul_add]
      rw [ih, basic_arrival_mass, ENNReal.tsum_add]
  have hfin : ∀ n (z : CombSite C), (∑ t ∈ Finset.range n, a t z) ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro z
      rw [Finset.sum_range_succ']
      by_cases hz : z = CombSite.root
      · simp [a, basic_active_zero, basic_active_succ, hz]
      · simp only [a, basic_active_zero, basic_active_succ, if_neg hz,
          measure_empty, add_zero]
        rw [hstep]
        calc
          _ ≤ ∑' x, basicK C μ z x * 1 :=
            ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih x) _
          _ = 1 := by simp [basic_K_row]
  unfold basicOccupation
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let n := s.sup id + 1
  have hsub : s ⊆ Finset.range n := by
    intro t ht
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) ht)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => bot_le)).trans (hfin n y)

open scoped ENNReal in
private theorem basic_total_arrival {ι : Type} [Countable ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (y : CombSite C) :
    (∑' t, pathMeasure μ (basicArrival C t y)) =
      ∑' x, basicK C μ y x * basicOccupation C μ x := by
  simp only [basic_arrival_mass]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro x
  rw [ENNReal.tsum_mul_left]
  rfl

open scoped ENNReal in
private theorem basic_tsum_zero_add (f : ℕ → ℝ≥0∞) :
    (∑' n, f n) = f 0 + ∑' n, f (n + 1) := by
  have h₁ : Tendsto (fun n => ∑ i ∈ Finset.range n, f i) atTop
      (𝓝 (∑' n, f n)) :=
    (ENNReal.hasSum_iff_tendsto_nat _).mp ENNReal.summable.hasSum
  have h₂ : Tendsto (fun n => ∑ i ∈ Finset.range n, f (i + 1)) atTop
      (𝓝 (∑' n, f (n + 1))) :=
    (ENNReal.hasSum_iff_tendsto_nat _).mp ENNReal.summable.hasSum
  have h₃ : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), f i)
      atTop (𝓝 (∑' n, f n)) :=
    h₁.comp (tendsto_add_atTop_nat 1)
  have h₄ : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), f i)
      atTop (𝓝 (f 0 + ∑' n, f (n + 1))) := by
    have he : (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), f i) =
        (fun n : ℕ => f 0 + ∑ i ∈ Finset.range n, f (i + 1)) := by
      funext n
      rw [Finset.sum_range_succ', add_comm]
    rw [he]
    exact tendsto_const_nhds.add h₂
  exact tendsto_nhds_unique h₃ h₄

open scoped ENNReal in
private theorem basic_occupation_eq {ι : Type} [Countable ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (y : CombSite C) :
    basicOccupation C μ y =
      if y = CombSite.root then 1
      else ∑' x, basicK C μ y x * basicOccupation C μ x := by
  letI : IsProbabilityMeasure μ.toMeasure := basic_law_probability μ
  letI : IsProbabilityMeasure (pathMeasure μ) := by
    unfold pathMeasure
    infer_instance
  unfold basicOccupation
  rw [basic_tsum_zero_add]
  by_cases hy : y = CombSite.root
  · simp [basic_active_zero, basic_active_succ, hy]
  · simp only [basic_active_zero, basic_active_succ, if_neg hy, measure_empty,
      zero_add]
    exact basic_total_arrival C μ y

private theorem basic_weighted_pairs {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (d b v : CombSite C → ℝ)
    (hd : ∀ x, 0 ≤ d x) (hb : ∀ x, 0 ≤ b x)
    (S : Finset (CombSite C)) (hS : ∀ x, x ∉ S → d x = 0)
    (hv : ∀ x, HasSum (fun y => combP C μ x y * b y) (v x)) :
    HasSum (fun p : CombSite C × CombSite C =>
      combP C μ p.1 p.2 * (d p.1 * b p.2)) (∑ x ∈ S, d x * v x) := by
  let F : CombSite C × CombSite C → ℝ :=
    fun p => combP C μ p.1 p.2 * (d p.1 * b p.2)
  have hrow : ∀ x, HasSum (fun y => F (x, y)) (d x * v x) := by
    intro x
    have h := (hv x).mul_left (d x)
    have he : (fun y => F (x, y)) =
        (fun y => d x * (combP C μ x y * b y)) := by
      funext y
      dsimp [F]
      ring
    rw [he]
    exact h
  have hout : HasSum (fun x => d x * v x) (∑ x ∈ S, d x * v x) :=
    hasSum_sum_of_ne_finset_zero (s := S) (fun x hx => by rw [hS x hx, zero_mul])
  have he : (fun x => ∑' y, F (x, y)) = (fun x => d x * v x) :=
    funext fun x => (hrow x).tsum_eq
  have hn : 0 ≤ F := by
    intro p
    exact mul_nonneg (basic_prob_nonneg C μ _ _) (mul_nonneg (hd _) (hb _))
  have hs : Summable F := by
    apply (summable_prod_of_nonneg hn).2
    refine ⟨fun x => (hrow x).summable, ?_⟩
    rw [he]
    exact hout.summable
  have he' : (∑' p, F p) = ∑ x ∈ S, d x * v x := by
    rw [hs.tsum_prod, he, hout.tsum_eq]
  rw [← he']
  exact hs.hasSum

private theorem basic_pair_swap {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (d b : CombSite C → ℝ) (v : ℝ)
    (h : HasSum (fun p : CombSite C × CombSite C =>
      combP C μ p.1 p.2 * (d p.1 * b p.2)) v) :
    HasSum (fun p : CombSite C × CombSite C =>
      combP C μ p.1 p.2 * (d p.2 * b p.1)) v := by
  let e := Equiv.prodComm (CombSite C) (CombSite C)
  have he : (fun p : CombSite C × CombSite C =>
      combP C μ p.1 p.2 * (d p.2 * b p.1)) =
      (fun p => combP C μ (e p).1 (e p).2 * (d (e p).1 * b (e p).2)) := by
    funext p
    change _ = combP C μ p.2 p.1 * (d p.2 * b p.1)
    rw [basic_prob_symm C μ p.1 p.2]
  rw [he]
  exact e.hasSum_iff.mpr h

private theorem basic_pic_one (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    a ^ 2 * 1 + b ^ 2 * 1 ≤
      (a - b) ^ 2 + (a ^ 2 / u * v + b ^ 2 / v * u) := by
  field_simp
  nlinarith only [sq_nonneg (a * v - b * u)]

private theorem basic_superharmonic_energy {ι : Type} [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (b v : CombSite C → ℝ) (hb : ∀ x, 0 < b x)
    (hv : ∀ x, HasSum (fun y => combP C μ x y * b y) (v x))
    (hle : ∀ x, v x ≤ b x) (f : CombSite C →₀ ℝ) :
    (f CombSite.root) ^ 2 * (1 - v CombSite.root / b CombSite.root) ≤
      combDirichlet C μ f := by
  let S := insert CombSite.root f.support
  let d : CombSite C → ℝ := fun x => (f x) ^ 2
  let q : CombSite C → ℝ := fun x => (f x) ^ 2 / b x
  let o : CombSite C → ℝ := fun _ => 1
  have hzero : ∀ x, x ∉ S → f x = 0 := by
    intro x hx
    by_contra h
    exact hx (Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr h))
  have hd : ∀ x, x ∉ S → d x = 0 := by
    intro x hx
    simp [d, hzero x hx]
  have hq : ∀ x, x ∉ S → q x = 0 := by
    intro x hx
    simp [q, hzero x hx]
  have ho : ∀ x, HasSum (fun y => combP C μ x y * o y) (o x) := by
    intro x
    simpa [o] using basic_prob_row C μ x
  have h₁ := basic_weighted_pairs C μ d o o
    (fun _ => sq_nonneg _) (fun _ => zero_le_one) S hd ho
  have h₂ := basic_weighted_pairs C μ q b v
    (fun x => div_nonneg (sq_nonneg _) (hb x).le) (fun x => (hb x).le) S hq hv
  have h₁' := h₁.add (basic_pair_swap C μ d o _ h₁)
  have h₂' := h₂.add (basic_pair_swap C μ q b _ h₂)
  have hE := (basic_kernel_energy C μ f).1.hasSum
  have hsum := hasSum_le (f := fun p : CombSite C × CombSite C =>
      combP C μ p.1 p.2 * (d p.1 * o p.2) +
        combP C μ p.1 p.2 * (d p.2 * o p.1))
    (by
      intro p
      simp only [d, q, o]
      rw [← mul_add, ← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (basic_pic_one _ _ _ _ (hb p.1) (hb p.2))
        (basic_prob_nonneg C μ _ _))
    h₁' (hE.add h₂')
  have hnon : ∀ x, 0 ≤ d x * o x - q x * v x := by
    intro x
    have h := mul_le_mul_of_nonneg_left (hle x)
      (div_nonneg (sq_nonneg (f x)) (hb x).le)
    rw [div_mul_cancel₀ _ (hb x).ne'] at h
    simpa [d, q, o] using sub_nonneg.mpr h
  have hr := Finset.single_le_sum (f := fun x => d x * o x - q x * v x)
    (fun x _ => hnon x) (Finset.mem_insert_self CombSite.root f.support)
  rw [Finset.sum_sub_distrib] at hr
  have he : (f CombSite.root) ^ 2 * (1 - v CombSite.root / b CombSite.root) =
      d CombSite.root * o CombSite.root - q CombSite.root * v CombSite.root := by
    dsimp [d, q, o]
    ring
  rw [he]
  apply hr.trans
  unfold combDirichlet
  change (∑ x ∈ S, d x * o x) - (∑ x ∈ S, q x * v x) ≤ _
  linarith only [hsum]

private theorem basic_no_defect {ι : Type} [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (hcap : ∀ ε : ℝ, 0 < ε → ∃ f : CombSite C →₀ ℝ,
      f CombSite.root ≠ 0 ∧ combDirichlet C μ f < ε * (f CombSite.root) ^ 2)
    (b v : CombSite C → ℝ) (hb : ∀ x, 0 < b x)
    (hv : ∀ x, HasSum (fun y => combP C μ x y * b y) (v x))
    (hle : ∀ x, v x ≤ b x) :
    v CombSite.root = b CombSite.root := by
  apply le_antisymm (hle _)
  by_contra h
  have hlt : v CombSite.root < b CombSite.root := lt_of_not_ge h
  have he : 0 < 1 - v CombSite.root / b CombSite.root :=
    sub_pos.mpr ((div_lt_one (hb _)).mpr hlt)
  obtain ⟨f, _, hf⟩ := hcap _ he
  have hu := basic_superharmonic_energy C μ b v hb hv hle f
  rw [mul_comm] at hu
  exact (not_lt_of_ge hu) hf

private theorem basic_connected {ι : Type} [DecidableEq ι]
    (C : Comb ι) (P : CombSite C → Prop)
    (h₀ : P CombSite.root)
    (hstep : ∀ x y, combDist x y = 1 → P x → P y) :
    ∀ x, P x := by
  have hpos : ∀ n : ℕ, P (.spine (n : ℤ)) := by
    intro n
    induction n with
    | zero => simpa [CombSite.root] using h₀
    | succ n ih =>
      apply hstep _ _ _ ih
      simp only [combDist, Nat.cast_succ]
      omega
  have hneg : ∀ n : ℕ, P (.spine (-(n : ℤ))) := by
    intro n
    induction n with
    | zero => simpa [CombSite.root] using h₀
    | succ n ih =>
      apply hstep _ _ _ ih
      simp only [combDist, Nat.cast_succ]
      omega
  have hsp : ∀ z : ℤ, P (.spine z) := by
    intro z
    by_cases hz : 0 ≤ z
    · have he : (z.natAbs : ℤ) = z := by omega
      simpa only [he] using hpos z.natAbs
    · have he : -(z.natAbs : ℤ) = z := by omega
      simpa only [he] using hneg z.natAbs
  intro x
  cases x with
  | spine z => exact hsp z
  | tooth j k hk hl =>
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k = 0
      · subst k
        apply hstep _ _ _ (hsp (C.attach j))
        simp [combDist]
      · have hk' : 1 ≤ k := by omega
        have hl' : k ≤ C.len j := by omega
        apply hstep _ _ _ (ih hk' hl')
        simp [combDist] <;> omega

private theorem basic_maximum {ι : Type} [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (a : CombSite C → ℝ) (ha : ∀ x, a x ≤ 1)
    (h₀ : a CombSite.root = 1)
    (hh : ∀ x, HasSum (fun y => combP C μ x y * a y) (a x)) :
    ∀ x, a x = 1 := by
  apply basic_connected C (fun x => a x = 1) h₀
  intro x y hxy hx
  have hs := (basic_prob_row C μ x).sub (hh x)
  have hn : ∀ z, 0 ≤ combP C μ x z - combP C μ x z * a z := by
    intro z
    exact sub_nonneg.mpr (mul_le_of_le_one_right (basic_prob_nonneg C μ _ _) (ha z))
  have h := hs.summable.le_tsum y (fun z _ => hn z)
  rw [hs.tsum_eq, hx, sub_self] at h
  have hp : 0 < combP C μ x y :=
    lt_of_lt_of_le (basic_eta_pos μ) (basic_edge_prob C μ x y hxy)
  apply le_antisymm (ha y)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one]
  exact sub_nonpos.mp h

open scoped ENNReal in
private theorem basic_occupation_full {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (hcap : ∀ ε : ℝ, 0 < ε → ∃ f : CombSite C →₀ ℝ,
      f CombSite.root ≠ 0 ∧ combDirichlet C μ f < ε * (f CombSite.root) ^ 2) :
    (∀ x, basicOccupation C μ x = 1) ∧
      (∑' t, pathMeasure μ (basicArrival C t CombSite.root)) = 1 := by
  let m := basicOccupation C μ
  let a : CombSite C → ℝ := fun x => (m x).toReal
  let T : CombSite C → ℝ≥0∞ :=
    fun x => ∑' y, basicK C μ x y * m y
  let v : CombSite C → ℝ := fun x => (T x).toReal
  have hm : ∀ x, m x ≤ 1 := basic_occupation_le C μ
  have ht : ∀ x, T x ≤ 1 := by
    intro x
    calc
      T x ≤ ∑' y, basicK C μ x y * 1 :=
        ENNReal.tsum_le_tsum fun y => mul_le_mul_right (hm y) _
      _ = 1 := by simp [basic_K_row]
  have hmf : ∀ x, m x ≠ ∞ :=
    fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (hm x)
  have htf : ∀ x, T x ≠ ∞ :=
    fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (ht x)
  have ha : ∀ x, a x ≤ 1 := by
    intro x
    simpa [a] using ENNReal.toReal_mono ENNReal.one_ne_top (hm x)
  have hva : ∀ x, HasSum (fun y => combP C μ x y * a y) (v x) := by
    intro x
    have h := basic_real_series (fun y => basicK C μ x y * m y) (htf x)
    change HasSum _ (T x).toReal at h
    simpa only [a, v, ENNReal.toReal_mul, basicK,
      ENNReal.toReal_ofReal (basic_prob_nonneg C μ _ _)] using h
  have h₀ : m CombSite.root = 1 := by
    simpa [m] using basic_occupation_eq C μ (CombSite.root : CombSite C)
  have ha₀ : a CombSite.root = 1 := by simp [a, h₀]
  have haway : ∀ x, x ≠ CombSite.root → v x = a x := by
    intro x hx
    have he : m x = T x := by
      simpa only [m, T, if_neg hx] using basic_occupation_eq C μ x
    simp only [a, v, he]
  have hle : ∀ x, v x ≤ a x := by
    intro x
    by_cases hx : x = CombSite.root
    · subst x
      rw [ha₀]
      simpa [v] using ENNReal.toReal_mono ENNReal.one_ne_top (ht CombSite.root)
    · exact (haway x hx).le
  have hroot : v CombSite.root = a CombSite.root := by
    have h := basic_no_defect C μ hcap (fun x => 1 + a x) (fun x => 1 + v x)
      (fun x => add_pos_of_pos_of_nonneg zero_lt_one ENNReal.toReal_nonneg)
      (by
        intro x
        simpa only [mul_add, mul_one] using (basic_prob_row C μ x).add (hva x))
      (fun x => add_le_add le_rfl (hle x))
    exact add_left_cancel h
  have he : ∀ x, v x = a x := by
    intro x
    by_cases hx : x = CombSite.root
    · subst x
      exact hroot
    · exact haway x hx
  have hall := basic_maximum C μ a ha ha₀ (by
    intro x
    rw [← he x]
    exact hva x)
  constructor
  · intro x
    change m x = 1
    rw [← ENNReal.ofReal_toReal (hmf x)]
    change ENNReal.ofReal (a x) = 1
    rw [hall, ENNReal.ofReal_one]
  · rw [basic_total_arrival]
    change T CombSite.root = 1
    rw [← ENNReal.ofReal_toReal (htf CombSite.root)]
    change ENNReal.ofReal (v CombSite.root) = 1
    rw [hroot, ha₀, ENNReal.ofReal_one]

private theorem basic_first_return {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (hcap : ∀ ε : ℝ, 0 < ε → ∃ f : CombSite C →₀ ℝ,
      f CombSite.root ≠ 0 ∧ combDirichlet C μ f < ε * (f CombSite.root) ^ 2) :
    ∀ᵐ ω ∂(pathMeasure μ), ∃ t : ℕ, 0 < t ∧ siteChain C ω t = CombSite.root := by
  letI : IsProbabilityMeasure μ.toMeasure := basic_law_probability μ
  letI : IsProbabilityMeasure (pathMeasure μ) := by
    unfold pathMeasure
    infer_instance
  let A : ℕ → Set (ℕ → W9) := fun t => basicArrival C t CombSite.root
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro t s hts
    apply Set.disjoint_left.mpr
    intro ω ht hs
    rcases lt_or_gt_of_ne hts with h | h
    · exact hs.2 (t + 1) (by omega) (by omega) ht.1
    · exact ht.2 (s + 1) (by omega) (by omega) hs.1
  have hm : ∀ t, MeasurableSet (A t) :=
    fun t => basic_arrival_measurable C μ t _
  have hu : pathMeasure μ (⋃ t, A t) = 1 := by
    rw [measure_iUnion hd hm]
    exact (basic_occupation_full C μ hcap).2
  have ha : ∀ᵐ ω ∂(pathMeasure μ), ω ∈ ⋃ t, A t := by
    rw [ae_iff]
    change pathMeasure μ (⋃ t, A t)ᶜ = 0
    rw [measure_compl (MeasurableSet.iUnion hm) (measure_ne_top _ _),
      measure_univ, hu, tsub_self]
  filter_upwards [ha] with ω hω
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hω
  exact ⟨t + 1, by omega, ht.1⟩

private def basicShift (n : ℕ) (ω : ℕ → W9) : ℕ → W9 :=
  fun i => ω (n + i)

private theorem basic_shift_preserving (μ : ExpTailSymmetricLaw) (n : ℕ) :
    MeasurePreserving (basicShift n) (pathMeasure μ) (pathMeasure μ) := by
  letI : IsProbabilityMeasure μ.toMeasure := basic_law_probability μ
  have hm : Measurable (basicShift n) :=
    measurable_pi_lambda (fun i : ℕ => measurable_pi_apply (n + i))
  refine ⟨hm, ?_⟩
  unfold pathMeasure
  apply Measure.eq_infinitePi
  intro s t ht
  have hpi : MeasurableSet (Set.pi (↑s : Set ℕ) t) := by
    have he : Set.pi (↑s : Set ℕ) t =
        ⋂ i : ↥s, {ω : ℕ → W9 | ω i.val ∈ t i.val} := by
      ext ω
      simp only [Set.mem_pi, Set.mem_iInter, Set.mem_setOf_eq]
      exact ⟨fun h i => h i.val i.property, fun h i hi => h ⟨i, hi⟩⟩
    rw [he]
    apply MeasurableSet.iInter
    intro i
    change MeasurableSet ((fun ω : ℕ → W9 => ω i.val) ⁻¹' t i.val)
    exact (measurable_pi_apply i.val) (ht i.val i.property)
  rw [Measure.map_apply hm hpi]
  let g : ℕ → ℕ := fun i => n + i
  let u : ℕ → Set W9 := fun i => t (i - n)
  have hug : ∀ i, u (g i) = t i := by
    intro i
    exact congrArg (fun k : ℕ => (t k : Set W9))
      (show n + i - n = i by omega)
  have hinj : Function.Injective g := by
    intro i j h
    dsimp [g] at h
    omega
  have he : basicShift n ⁻¹' Set.pi (↑s : Set ℕ) t =
      Set.pi (↑(s.image g) : Set ℕ) u := by
    ext ω
    change (∀ i ∈ s, ω (n + i) ∈ t i) ↔ ∀ i ∈ s.image g, ω i ∈ u i
    constructor
    · intro h i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      rw [hug j]
      exact h j hj
    · intro h i hi
      have h' := h (g i) (Finset.mem_image_of_mem g hi)
      rw [hug i] at h'
      exact h'
  have hu : ∀ i ∈ s.image g, MeasurableSet (u i) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    rw [hug j]
    exact ht j hj
  rw [he, Measure.infinitePi_pi (fun _ : ℕ => μ.toMeasure) hu,
    Finset.prod_image hinj.injOn]
  apply Finset.prod_congr rfl
  intro i _
  rw [hug i]

private theorem basic_walk_add (ω : ℕ → W9) (n t : ℕ) :
    walkPos ω (n + t) = walkPos ω n * walkPos (basicShift n ω) t := by
  induction t with
  | zero => simp [walkPos]
  | succ t ih =>
    rw [Nat.add_succ, walkPos, ih, walkPos, mul_assoc]
    rfl

private theorem basic_all_returns {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw)
    (hr : ∀ᵐ ω ∂(pathMeasure μ), ∃ t : ℕ, 0 < t ∧
      siteChain C ω t = CombSite.root) :
    ∀ᵐ ω ∂(pathMeasure μ), ∀ s : ℕ, ∃ t > returnTime C ω s,
      siteChain C ω t = CombSite.root := by
  have ha : ∀ᵐ ω ∂(pathMeasure μ), ∀ n : ℕ, ∃ t : ℕ, 0 < t ∧
      siteChain C (basicShift n ω) t = CombSite.root := by
    rw [ae_all_iff]
    intro n
    exact (basic_shift_preserving μ n).quasiMeasurePreserving.ae hr
  filter_upwards [ha] with ω hω
  have hnext : ∀ n, siteChain C ω n = CombSite.root →
      ∃ t > n, siteChain C ω t = CombSite.root := by
    intro n hn
    obtain ⟨t, ht, he⟩ := hω n
    refine ⟨n + t, by omega, ?_⟩
    have hs : siteChain C ω (n + t) =
        combSiteAction C (walkPos (basicShift n ω) t)⁻¹ (siteChain C ω n) := by
      unfold siteChain siteChainFrom combSiteAction
      rw [basic_walk_add, mul_inv_rev, map_mul]
      rfl
    rw [hs, hn]
    exact he
  have hunbounded : ∀ n : ℕ, ∃ t ≥ n, siteChain C ω t = CombSite.root := by
    intro n
    induction n with
    | zero =>
      exact ⟨0, le_rfl, by simp [siteChain, siteChainFrom, walkPos, combSiteAction]⟩
    | succ n ih =>
      obtain ⟨t, ht, he⟩ := ih
      obtain ⟨u, hu, he'⟩ := hnext t he
      exact ⟨u, by omega, he'⟩
  intro s
  obtain ⟨t, ht, he⟩ := hunbounded (returnTime C ω s + 1)
  exact ⟨t, ht, he⟩

open scoped ENNReal in
private theorem basic_measurable_tsum {α : Type} [MeasurableSpace α]
    (f : ℕ → α → ℝ≥0∞) (hf : ∀ n, Measurable (f n)) :
    Measurable (fun x => ∑' n, f n x) := by
  simp only [ENNReal.tsum_eq_iSup_sum]
  refine Measurable.iSup
    (f := fun s : Finset ℕ => fun x : α => ∑ n ∈ s, f n x) ?_
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

open scoped ENNReal in
private theorem basic_excursion_integral {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (y : CombSite C)
    (hr : ∀ᵐ ω ∂(pathMeasure μ), ∃ t : ℕ, 0 < t ∧
      siteChain C ω t = CombSite.root)
    (hmass : basicOccupation C μ y = 1) :
    excursionVisits C μ y = 1 := by
  let ν := pathMeasure μ
  let N : (ℕ → W9) → ℝ := fun ω =>
    (((Finset.range (returnTime C ω 1)).filter
      (fun t => siteChain C ω t = y)).card : ℝ)
  let I : ℕ → (ℕ → W9) → ℝ≥0∞ :=
    fun t => (basicActive C t y).indicator (fun _ => 1)
  let F : (ℕ → W9) → ℝ≥0∞ := fun ω => ∑' t, I t ω
  have hm : ∀ t : ℕ, MeasurableSet (basicActive C t y) :=
    fun t => (basic_prefix_measure μ t _ (basic_active_prefix C t y)).1
  have hI : ∀ t, Measurable (I t) :=
    fun t => measurable_const.indicator (hm t)
  have hF : Measurable F := basic_measurable_tsum I hI
  have hpoint : F =ᵐ[ν] (fun ω => ENNReal.ofReal (N ω)) := by
    filter_upwards [hr] with ω hω
    have hi : ∀ t, I t ω =
        if t < returnTime C ω 1 ∧ siteChain C ω t = y then 1 else 0 := by
      intro t
      simp only [I, Set.indicator, basic_active_iff C t y ω hω]
    calc
      F ω = ∑ t ∈ Finset.range (returnTime C ω 1), I t ω := by
        apply tsum_eq_sum
        intro t ht
        have ht' : ¬t < returnTime C ω 1 := by simpa using ht
        simp [hi, ht']
      _ = ∑ t ∈ Finset.range (returnTime C ω 1),
          if siteChain C ω t = y then (1 : ℝ≥0∞) else 0 := by
        apply Finset.sum_congr rfl
        intro t ht
        simp [hi, Finset.mem_range.mp ht]
      _ = ENNReal.ofReal (N ω) := by
        rw [← Finset.sum_filter]
        simp [N]
  have hlin : (∫⁻ ω, F ω ∂ν) = 1 := by
    unfold F
    rw [lintegral_tsum (fun t => (hI t).aemeasurable)]
    apply Eq.trans _ hmass
    unfold basicOccupation
    apply tsum_congr
    intro t
    change (∫⁻ ω, (basicActive C t y).indicator
      (fun _ => (1 : ℝ≥0∞)) ω ∂ν) = ν (basicActive C t y)
    rw [lintegral_indicator (hm t)]
    simp
  have hint : Integrable (fun ω => (F ω).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hF.aemeasurable (by rw [hlin]; simp)
  have he : N =ᵐ[ν] fun ω => (F ω).toReal := by
    filter_upwards [hpoint] with ω hω
    rw [hω, ENNReal.toReal_ofReal (show 0 ≤ N ω from Nat.cast_nonneg _)]
  have hN : Integrable N ν := hint.congr he.symm
  have hnon : 0 ≤ᵐ[ν] N :=
    Filter.Eventually.of_forall fun ω => Nat.cast_nonneg _
  have hval : ENNReal.ofReal (∫ ω, N ω ∂ν) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hN hnon]
    exact (lintegral_congr_ae hpoint.symm).trans hlin
  have hval' := congrArg ENNReal.toReal hval
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnon), ENNReal.toReal_one] at hval'
  exact hval'

private theorem basic_recurrence_of_capacity_zero {ι : Type} [Countable ι]
    [DecidableEq ι] (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (hcap : ∀ ε : ℝ, 0 < ε → ∃ f : CombSite C →₀ ℝ,
      f CombSite.root ≠ 0 ∧ combDirichlet C μ f < ε * (f CombSite.root) ^ 2) :
    (∀ᵐ ω ∂(pathMeasure μ), ∀ s : ℕ, ∃ t > returnTime C ω s,
      siteChain C ω t = CombSite.root) ∧
    ∀ y : CombSite C, excursionVisits C μ y = 1 := by
  have hr := basic_first_return C μ hcap
  exact ⟨basic_all_returns C μ hr,
    fun y => basic_excursion_integral C μ y hr ((basic_occupation_full C μ hcap).1 y)⟩

/-- Lemma 3.1(a): The site chain is recurrent (`τ_1 < ∞` a.s., in fact every `τ_s` returns)
and in an excursion each site `y` is visited exactly once on average. -/
theorem lem_basic_a {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) :
    (∀ᵐ ω ∂(pathMeasure μ), ∀ s : ℕ, ∃ t > returnTime C ω s, siteChain C ω t = CombSite.root) ∧
    ∀ y : CombSite C, excursionVisits C μ y = 1 := by
  exact basic_recurrence_of_capacity_zero C μ (basic_capacity_zero C μ)

open scoped ENNReal in
private theorem basic_active_mass {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (y : CombSite C) :
    (∑' t : ℕ, pathMeasure μ (basicActive C t y)) = 1 := by
  let ν := pathMeasure μ
  let N : (ℕ → W9) → ℝ := fun ω =>
    (((Finset.range (returnTime C ω 1)).filter
      (fun t => siteChain C ω t = y)).card : ℝ)
  obtain ⟨hr, hv⟩ := lem_basic_a C μ
  have hN : (∫ ω, N ω ∂ν) = 1 := hv y
  have hint : Integrable N ν := by
    by_contra h
    rw [integral_undef h] at hN
    exact zero_ne_one hN
  have hnon : 0 ≤ᵐ[ν] N := by
    exact Filter.Eventually.of_forall (fun ω => Nat.cast_nonneg _)
  have hm : ∀ t : ℕ, MeasurableSet (basicActive C t y) :=
    fun t => (basic_prefix_measure μ t _ (basic_active_prefix C t y)).1
  let I : ℕ → (ℕ → W9) → ℝ≥0∞ :=
    fun t => (basicActive C t y).indicator (fun _ => 1)
  have hI : ∀ t, Measurable (I t) :=
    fun t => measurable_const.indicator (hm t)
  have hpoint : ∀ᵐ ω ∂ν, (∑' t, I t ω) = ENNReal.ofReal (N ω) := by
    filter_upwards [hr] with ω hω
    have hr₀ : ∃ u : ℕ, 0 < u ∧ siteChain C ω u = CombSite.root := by
      simpa only [returnTime] using hω 0
    have hi : ∀ t, I t ω =
        if t < returnTime C ω 1 ∧ siteChain C ω t = y then 1 else 0 := by
      intro t
      simp only [I, Set.indicator, basic_active_iff C t y ω hr₀]
    calc
      (∑' t, I t ω) = ∑ t ∈ Finset.range (returnTime C ω 1), I t ω := by
        apply tsum_eq_sum
        intro t ht
        have ht' : ¬t < returnTime C ω 1 := by simpa using ht
        simp [hi, ht']
      _ = ∑ t ∈ Finset.range (returnTime C ω 1),
          if siteChain C ω t = y then (1 : ℝ≥0∞) else 0 := by
        apply Finset.sum_congr rfl
        intro t ht
        simp [hi, Finset.mem_range.mp ht]
      _ = ENNReal.ofReal (N ω) := by
        rw [← Finset.sum_filter]
        simp [N]
  calc
    (∑' t : ℕ, pathMeasure μ (basicActive C t y)) =
        ∫⁻ ω, ∑' t, I t ω ∂ν := by
      rw [lintegral_tsum (fun t => (hI t).aemeasurable)]
      apply tsum_congr
      intro t
      change ν (basicActive C t y) =
        ∫⁻ ω, (basicActive C t y).indicator
          (fun _ => (1 : ℝ≥0∞)) ω ∂ν
      rw [lintegral_indicator (hm t)]
      simp
    _ = ∫⁻ ω, ENNReal.ofReal (N ω) ∂ν := lintegral_congr_ae hpoint
    _ = ENNReal.ofReal (∫ ω, N ω ∂ν) :=
      (ofReal_integral_eq_lintegral_ofReal hint hnon).symm
    _ = 1 := by rw [hN]; simp

open scoped ENNReal in
private theorem basic_excursion_reward {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (R : CombSite C → W9 → ℝ)
    (hR : ∀ x γ, 0 ≤ R x γ)
    (B : W9 → ℝ) (hB : ∀ γ, 0 ≤ B γ)
    (hs : Summable (fun γ : W9 => μ.prob γ * B γ))
    (hbound : ∀ γ (s : Finset (CombSite C)), (∑ x ∈ s, R x γ) ≤ B γ) :
    (∫ ω, (∑ t ∈ Finset.range (returnTime C ω 1),
      R (siteChain C ω t) (ω t)) ∂(pathMeasure μ)) ≤
        ∑' γ : W9, μ.prob γ * B γ := by
  letI : Countable (CombSite C) := basic_site_countable C
  let ν := pathMeasure μ
  let V : (ℕ → W9) → ℝ := fun ω =>
    ∑ t ∈ Finset.range (returnTime C ω 1), R (siteChain C ω t) (ω t)
  let A : ℕ → W9 → CombSite C → Set (ℕ → W9) :=
    fun t γ x => basicActive C t x ∩ {ω | ω t = γ}
  let F : ℕ → W9 → CombSite C → (ℕ → W9) → ℝ≥0∞ :=
    fun t γ x => (A t γ x).indicator (fun _ => ENNReal.ofReal (R x γ))
  have hnon : 0 ≤ ∑' γ : W9, μ.prob γ * B γ :=
    tsum_nonneg (fun γ => mul_nonneg (μ.pos γ).le (hB γ))
  change (∫ ω, V ω ∂ν) ≤ _
  by_cases hint : Integrable V ν
  · have hv : 0 ≤ᵐ[ν] V :=
      Filter.Eventually.of_forall fun ω =>
        Finset.sum_nonneg fun t _ => hR _ _
    have hm : ∀ t γ x, MeasurableSet (A t γ x) := by
      intro t γ x
      have hp := basic_prefix_measure μ t _ (basic_active_prefix C t x)
      have hg : MeasurableSet {ω : ℕ → W9 | ω t = γ} := by
        change MeasurableSet ((fun ω : ℕ → W9 => ω t) ⁻¹' {γ})
        exact (measurable_pi_apply t) (measurableSet_singleton γ)
      exact hp.1.inter hg
    have hF : ∀ t γ x, Measurable (F t γ x) :=
      fun t γ x => measurable_const.indicator (hm t γ x)
    have hFp : ∀ t γ x ω ω', (∀ k < t + 1, ω k = ω' k) →
        F t γ x ω = F t γ x ω' := by
      intro t γ x ω ω' h
      have ha := basic_active_prefix C t x ω ω' (fun k hk => h k (by omega))
      have ht := h t (by omega)
      simp only [F, A, Set.indicator, Set.mem_inter_iff, Set.mem_setOf_eq, ha, ht]
    have hF₁ : ∀ t γ, Measurable (fun ω => ∑' x, F t γ x ω) := by
      intro t γ
      apply basic_prefix_measurable μ (t + 1)
      intro ω ω' h
      exact tsum_congr (fun x => hFp t γ x ω ω' h)
    have hF₂ : ∀ t, Measurable (fun ω => ∑' γ, ∑' x, F t γ x ω) := by
      intro t
      apply basic_prefix_measurable μ (t + 1)
      intro ω ω' h
      exact tsum_congr (fun γ => tsum_congr (fun x => hFp t γ x ω ω' h))
    have hpoint : ∀ᵐ ω ∂ν,
        ENNReal.ofReal (V ω) = ∑' t, ∑' γ, ∑' x, F t γ x ω := by
      filter_upwards [(lem_basic_a C μ).1] with ω hω
      have hr₀ : ∃ u : ℕ, 0 < u ∧ siteChain C ω u = CombSite.root := by
        simpa only [returnTime] using hω 0
      have he : ∀ t, (∑' γ, ∑' x, F t γ x ω) =
          if t < returnTime C ω 1 then
            ENNReal.ofReal (R (siteChain C ω t) (ω t)) else 0 := by
        intro t
        rw [tsum_eq_single (ω t)]
        · rw [tsum_eq_single (siteChain C ω t)]
          · simp [F, A, Set.indicator, basic_active_iff C t _ ω hr₀]
          · intro x hx
            have hx' : siteChain C ω t ≠ x := Ne.symm hx
            simp [F, A, Set.indicator, basic_active_iff C t _ ω hr₀, hx']
        · intro γ hγ
          have hγ' : ω t ≠ γ := Ne.symm hγ
          simp [F, A, Set.indicator, hγ']
      simp only [he]
      rw [tsum_eq_sum (s := Finset.range (returnTime C ω 1)) (by
        intro t ht
        have ht' : ¬t < returnTime C ω 1 := by simpa using ht
        simp [ht'])]
      unfold V
      rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => hR _ _)]
      apply Finset.sum_congr rfl
      intro t ht
      rw [if_pos (Finset.mem_range.mp ht)]
    have hmass : ∀ t γ x, (∫⁻ ω, F t γ x ω ∂ν) =
        ENNReal.ofReal (R x γ) *
          (ν (basicActive C t x) * ENNReal.ofReal (μ.prob γ)) := by
      intro t γ x
      change (∫⁻ ω, (A t γ x).indicator
        (fun _ => ENNReal.ofReal (R x γ)) ω ∂ν) = _
      rw [lintegral_indicator (hm t γ x), lintegral_const, Measure.restrict_apply_univ]
      have hp := (basic_prefix_measure μ t _ (basic_active_prefix C t x)).2 γ
      exact congrArg (fun a => ENNReal.ofReal (R x γ) * a) hp
    have hseries : ∀ γ, Summable (fun x => R x γ) ∧ (∑' x, R x γ) ≤ B γ :=
      fun γ => basic_bounded_sum _ (fun x => hR x γ) _ (hbound γ)
    apply (ENNReal.ofReal_le_ofReal_iff hnon).mp
    rw [ofReal_integral_eq_lintegral_ofReal hint hv]
    calc
      (∫⁻ ω, ENNReal.ofReal (V ω) ∂ν) =
          ∫⁻ ω, ∑' t, ∑' γ, ∑' x, F t γ x ω ∂ν :=
        lintegral_congr_ae hpoint
      _ = ∑' t, ∑' γ, ∑' x,
          ENNReal.ofReal (R x γ) *
            (ν (basicActive C t x) * ENNReal.ofReal (μ.prob γ)) := by
        rw [lintegral_tsum (fun t => (hF₂ t).aemeasurable)]
        apply tsum_congr
        intro t
        rw [lintegral_tsum (fun γ => (hF₁ t γ).aemeasurable)]
        apply tsum_congr
        intro γ
        rw [lintegral_tsum (fun x => (hF t γ x).aemeasurable)]
        exact tsum_congr (hmass t γ)
      _ ≤ ENNReal.ofReal (∑' γ, μ.prob γ * B γ) := by
        rw [ENNReal.ofReal_tsum_of_nonneg
          (fun γ => mul_nonneg (μ.pos γ).le (hB γ)) hs]
        rw [ENNReal.tsum_comm]
        apply ENNReal.tsum_le_tsum
        intro γ
        rw [ENNReal.tsum_comm]
        calc
          (∑' x, ∑' t, ENNReal.ofReal (R x γ) *
              (ν (basicActive C t x) * ENNReal.ofReal (μ.prob γ))) =
              ENNReal.ofReal (μ.prob γ) * ∑' x, ENNReal.ofReal (R x γ) := by
            rw [← ENNReal.tsum_mul_left]
            apply tsum_congr
            intro x
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
            have ha : (∑' t, ν (basicActive C t x)) = 1 :=
              basic_active_mass C μ x
            rw [ha, one_mul, mul_comm]
          _ = ENNReal.ofReal (μ.prob γ) * ENNReal.ofReal (∑' x, R x γ) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun x => hR x γ) (hseries γ).1]
          _ ≤ ENNReal.ofReal (μ.prob γ * B γ) := by
            rw [ENNReal.ofReal_mul (μ.pos γ).le]
            exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hseries γ).2) _
  · rw [integral_undef hint]
    exact hnon

/-- Lemma 3.1(b): Expected number of label applications at tip `z_j` in an excursion by steps
starting at distance at least `r` from `z_j` is at most `C e^{-cr}` (with `C, c > 0` depending
only on `μ`). -/
theorem lem_basic_b (μ : ExpTailSymmetricLaw) :
    ∃ C_const c_const : ℝ, 0 < C_const ∧ 0 < c_const ∧
      ∀ {ι : Type} [Countable ι] [DecidableEq ι] (C : Comb ι) (j : ι) (r : ℕ),
        (∫ ω, (∑ t ∈ Finset.range (returnTime C ω 1),
          (stepTipApps C j r (siteChain C ω t) (ω t) : ℝ)) ∂(pathMeasure μ)) ≤
          C_const * Real.exp (-c_const * (r : ℝ)) := by
  obtain ⟨K, b, hK, hb, ht⟩ := basic_exponential_tail μ
  refine ⟨K, b, hK, hb, ?_⟩
  intro ι _ _ C j r
  obtain ⟨hs, he⟩ := ht r
  exact le_trans
    (basic_excursion_reward C μ
      (fun x γ => (stepTipApps C j r x γ : ℝ))
      (fun _ _ => Nat.cast_nonneg _)
      (basicTailWeight r) (basic_tail_nonneg r) hs (basic_tip_sum C j r))
    he

private def basicRayleigh {α : Type} (E : (α →₀ ℝ) → ℝ) (x y : α) : Set ℝ :=
  {B | ∀ f : α →₀ ℝ, (f x - f y) ^ 2 ≤ B * E f}

private theorem basic_dist_symm {ι : Type} [DecidableEq ι] (C : Comb ι)
    (x y : CombSite C) : combDist x y = combDist y x := by
  cases x <;> cases y <;> simp only [combDist]
  all_goals try split_ifs
  all_goals
    subst_vars
    first | contradiction | omega

private theorem basic_dist_self {ι : Type} [DecidableEq ι] (C : Comb ι)
    (x : CombSite C) : combDist x x = 0 := by
  cases x <;> simp [combDist]

private theorem basic_closer {ι : Type} [DecidableEq ι] (C : Comb ι)
    (x y : CombSite C) (h : 0 < combDist x y) :
    ∃ z : CombSite C, combDist x z = 1 ∧ combDist z y + 1 = combDist x y := by
  cases x with
  | spine a =>
    cases y with
    | spine b =>
      simp only [combDist] at h
      by_cases hab : a < b
      · exact ⟨.spine (a + 1), by simp only [combDist]; omega,
          by simp only [combDist]; omega⟩
      · exact ⟨.spine (a - 1), by simp only [combDist]; omega,
          by simp only [combDist]; omega⟩
    | tooth j k hk hl =>
      rcases lt_trichotomy a (C.attach j) with ha | ha | ha
      · exact ⟨.spine (a + 1), by simp only [combDist]; omega,
          by simp only [combDist]; omega⟩
      · subst a
        refine ⟨.tooth j 1 le_rfl (by omega), ?_, ?_⟩
        · simp [combDist]
        · simp [combDist]
          <;> omega
      · exact ⟨.spine (a - 1), by simp only [combDist]; omega,
          by simp only [combDist]; omega⟩
  | tooth j k hk hl =>
    cases y with
    | spine a =>
      by_cases he : k = 1
      · subst k
        exact ⟨.spine (C.attach j), by simp [combDist],
          by simp only [combDist]; omega⟩
      · refine ⟨.tooth j (k - 1) (by omega) (by omega), ?_, ?_⟩
        · simp [combDist] <;> omega
        · simp only [combDist]
          omega
    | tooth j' k' hk' hl' =>
      by_cases hj : j = j'
      · subst j'
        simp [combDist] at h
        by_cases hlt : k < k'
        · refine ⟨.tooth j (k + 1) (by omega) (by omega), ?_, ?_⟩
          · simp [combDist] <;> omega
          · simp [combDist] <;> omega
        · refine ⟨.tooth j (k - 1) (by omega) (by omega), ?_, ?_⟩
          · simp [combDist] <;> omega
          · simp [combDist] <;> omega
      · by_cases he : k = 1
        · subst k
          refine ⟨.spine (C.attach j), by simp [combDist], ?_⟩
          simp only [combDist, if_neg hj]
          omega
        · refine ⟨.tooth j (k - 1) (by omega) (by omega), ?_, ?_⟩
          · simp [combDist] <;> omega
          · simp only [combDist, if_neg hj]
            omega

private def basicHeight {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) : CombSite C → ℤ
  | .spine _ => 0
  | .tooth i k _ _ => if i = j then k else 0

private def basicAtHeight {ι : Type} (C : Comb ι) (j : ι) (n : ℤ) :
    CombSite C :=
  if h : 1 ≤ n.toNat ∧ n.toNat ≤ C.len j then
    .tooth j n.toNat h.1 h.2
  else .spine (C.attach j)

private def basicCoordinate {ι : Type} [DecidableEq ι] (C : Comb ι)
    (q : CombSite C → ℤ) (e : ℤ → CombSite C) : Prop :=
  ∀ u v, combDist u v = 1 → q u < q v →
    u = e (q u) ∧ v = e (q v) ∧ q v = q u + 1

private theorem basic_base_coordinate {ι : Type} [DecidableEq ι] (C : Comb ι) :
    basicCoordinate C (basicBase C) CombSite.spine := by
  intro u v hd h
  rcases basic_base_edge C u v hd with he | ⟨hu, hv, huv⟩
  · omega
  · exact ⟨hu, hv, by omega⟩

private theorem basic_height_coordinate {ι : Type} [DecidableEq ι]
    (C : Comb ι) (j : ι) :
    basicCoordinate C (basicHeight C j) (basicAtHeight C j) := by
  intro u v hd h
  cases u with
  | spine a =>
    cases v with
    | spine b =>
      simp [basicHeight] at h
    | tooth i k hk hl =>
      by_cases hi : i = j
      · subst i
        simp only [combDist] at hd
        have ha : a = C.attach j := by omega
        have he : k = 1 := by omega
        subst a
        subst k
        simp [basicHeight, basicAtHeight, hl]
      · simp [basicHeight, hi] at h
  | tooth i k hk hl =>
    cases v with
    | spine b =>
      by_cases hi : i = j <;> simp [basicHeight, hi] at h <;> omega
    | tooth i' k' hk' hl' =>
      have hii : i = i' := by
        by_contra hi
        simp only [combDist, if_neg hi] at hd
        omega
      subst i'
      by_cases hi : i = j
      · subst i
        simp [basicHeight] at h
        simp [combDist] at hd
        have he : (k' : ℤ) = (k : ℤ) + 1 := by omega
        simp [basicHeight, basicAtHeight, hk, hl, hk', hl']
        <;> omega
      · simp [basicHeight, hi] at h

private theorem basic_edge_coordinate {ι : Type} [DecidableEq ι] (C : Comb ι)
    (x z : CombSite C) (hd : combDist x z = 1) :
    ∃ (q : CombSite C → ℤ) (e : ℤ → CombSite C),
      basicCoordinate C q e ∧ q x ≠ q z := by
  by_cases hb : basicBase C x = basicBase C z
  · cases x with
    | spine a =>
      cases z with
      | spine b =>
        change a = b at hb
        subst b
        simp [combDist] at hd
      | tooth j k hk hl =>
        refine ⟨_, _, basic_height_coordinate C j, ?_⟩
        simp [basicHeight]
        <;> omega
    | tooth j k hk hl =>
      cases z with
      | spine b =>
        refine ⟨_, _, basic_height_coordinate C j, ?_⟩
        simp [basicHeight]
        <;> omega
      | tooth i l hi hl' =>
        change C.attach j = C.attach i at hb
        have he := C.attach_inj hb
        subst i
        simp [combDist] at hd
        refine ⟨_, _, basic_height_coordinate C j, ?_⟩
        simp [basicHeight]
        <;> omega
  · exact ⟨_, _, basic_base_coordinate C, hb⟩

private def basicSeparates {ι : Type} [DecidableEq ι] (C : Comb ι)
    (x z : CombSite C) (H : CombSite C → ℝ) : Prop :=
  H x - H z = 1 ∧ ∀ u v, combDist u v = 1 → H u ≠ H v →
    (u = x ∧ v = z) ∨ (u = z ∧ v = x)

private theorem basic_coordinate_cut {ι : Type} [DecidableEq ι] (C : Comb ι)
    (q : CombSite C → ℤ) (e : ℤ → CombSite C) (hc : basicCoordinate C q e)
    (x z : CombSite C) (hd : combDist x z = 1) (hlt : q x < q z) :
    ∃ H, basicSeparates C x z H := by
  let H : CombSite C → ℝ := fun u => if q u ≤ q x then 1 else 0
  obtain ⟨hx, hz, hstep⟩ := hc x z hd hlt
  have hcross : ∀ u v, combDist u v = 1 → q u ≤ q x → q x < q v →
      u = x ∧ v = z := by
    intro u v huv hu hv
    obtain ⟨hu', hv', hstep'⟩ := hc u v huv (by omega)
    have huq : q u = q x := by omega
    have hvq : q v = q z := by omega
    exact ⟨hu'.trans ((congrArg e huq).trans hx.symm),
      hv'.trans ((congrArg e hvq).trans hz.symm)⟩
  refine ⟨H, ?_, ?_⟩
  · simp [H, not_le.mpr hlt]
  · intro u v huv hne
    by_cases hu : q u ≤ q x
    · by_cases hv : q v ≤ q x
      · simp [H, hu, hv] at hne
      · exact Or.inl (hcross u v huv hu (lt_of_not_ge hv))
    · by_cases hv : q v ≤ q x
      · have h := hcross v u ((basic_dist_symm C v u).trans huv) hv
          (lt_of_not_ge hu)
        exact Or.inr ⟨h.2, h.1⟩
      · simp [H, hu, hv] at hne

private theorem basic_edge_cut {ι : Type} [DecidableEq ι] (C : Comb ι)
    (x z : CombSite C) (hd : combDist x z = 1) :
    ∃ H, basicSeparates C x z H := by
  obtain ⟨q, e, hc, hne⟩ := basic_edge_coordinate C x z hd
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact basic_coordinate_cut C q e hc x z hd hlt
  · obtain ⟨H, hH, hsep⟩ :=
      basic_coordinate_cut C q e hc z x ((basic_dist_symm C z x).trans hd) hlt
    refine ⟨fun u => -H u, by dsimp; linarith, ?_⟩
    intro u v huv hne
    have hne' : H u ≠ H v := fun h => hne (congrArg Neg.neg h)
    exact (hsep u v huv hne').symm

private def basicSq {ι : Type} [DecidableEq ι] (C : Comb ι)
    (g : CombSite C → ℝ) (p : CombSite C × CombSite C) : ℝ :=
  if combDist p.1 p.2 = 1 then (g p.1 - g p.2) ^ 2 else 0

private theorem basic_sq_nonneg {ι : Type} [DecidableEq ι] (C : Comb ι)
    (g : CombSite C → ℝ) (p : CombSite C × CombSite C) :
    0 ≤ basicSq C g p := by
  unfold basicSq
  split
  · exact sq_nonneg _
  · exact le_rfl

private theorem basic_path {ι : Type} [DecidableEq ι] (C : Comb ι)
    (n : ℕ) (x y : CombSite C) (hn : combDist x y = n) :
    ∃ T : Finset (CombSite C × CombSite C),
      T.card = 2 * n ∧
      (∀ p ∈ T, combDist p.1 y ≤ n ∧ combDist p.2 y ≤ n) ∧
      (∀ g : CombSite C → ℝ, 2 * (g x - g y) ^ 2 ≤
        (n : ℝ) * ∑ p ∈ T, basicSq C g p) ∧
      ∃ g : CombSite C → ℝ, g x - g y = (n : ℝ) ∧
        ∀ p, basicSq C g p ≤ if p ∈ T then 1 else 0 := by
  induction n generalizing x with
  | zero =>
    have he := basic_dist_zero C x y hn
    subst x
    refine ⟨∅, by simp, by simp, ?_, fun _ => 0, by simp, ?_⟩
    · intro g
      simp
    · intro p
      simp [basicSq]
  | succ n ih =>
    obtain ⟨z, hxz, hzy⟩ := basic_closer C x y (by omega)
    have hz : combDist z y = n := by omega
    obtain ⟨T, hcard, hT, hbound, g, hg, hgc⟩ := ih z hz
    have hzx : combDist z x = 1 := (basic_dist_symm C z x).trans hxz
    have hne : x ≠ z := by
      intro h
      subst z
      rw [basic_dist_self] at hxz
      omega
    have hp : (x, z) ∉ T := by
      intro h
      have h' : combDist x y ≤ n := (hT _ h).1
      omega
    have hq : (z, x) ∉ T := by
      intro h
      have h' : combDist x y ≤ n := (hT _ h).2
      omega
    have hp' : (x, z) ∉ insert (z, x) T := by
      simp [hp, hne]
    let U := insert (x, z) (insert (z, x) T)
    have hsum : ∀ f : CombSite C → ℝ,
        (∑ p ∈ U, basicSq C f p) =
          2 * (f x - f z) ^ 2 + ∑ p ∈ T, basicSq C f p := by
      intro f
      unfold U
      rw [Finset.sum_insert hp', Finset.sum_insert hq]
      have h₁ : basicSq C f (x, z) = (f x - f z) ^ 2 := by
        simp [basicSq, hxz]
      have h₂ : basicSq C f (z, x) = (f z - f x) ^ 2 := by
        simp [basicSq, hzx]
      rw [h₁, h₂]
      ring
    refine ⟨U, ?_, ?_, ?_, ?_⟩
    · unfold U
      rw [Finset.card_insert_of_notMem hp', Finset.card_insert_of_notMem hq, hcard]
      omega
    · intro p h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact ⟨hn.le, by change combDist z y ≤ n + 1; omega⟩
      rcases Finset.mem_insert.mp h with rfl | h
      · exact ⟨by change combDist z y ≤ n + 1; omega, hn.le⟩
      · exact ⟨(hT p h).1.trans (Nat.le_succ _), (hT p h).2.trans (Nat.le_succ _)⟩
    · intro f
      rw [hsum, Nat.cast_succ]
      have hv := hbound f
      by_cases hn0 : n = 0
      · have he := basic_dist_zero C z y (hz.trans hn0)
        have hs := Finset.sum_nonneg
          (s := T) (fun p _ => basic_sq_nonneg C f p)
        rw [he, hn0, Nat.cast_zero, zero_add, one_mul]
        linarith only [hs]
      · have hnpos : 0 < (n : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hn0
        apply le_of_mul_le_mul_left _ hnpos
        have hmul := mul_le_mul_of_nonneg_left hv
          (show 0 ≤ (n : ℝ) + 1 by positivity)
        nlinarith only [hmul, sq_nonneg ((n : ℝ) * (f x - f z) - (f z - f y))]
    · obtain ⟨H, hH, hsep⟩ := basic_edge_cut C x z hxz
      have hzero : ∀ p ∈ T, basicSq C H p = 0 := by
        rintro ⟨u, v⟩ huv
        change (if combDist u v = 1 then (H u - H v) ^ 2 else 0) = 0
        split
        next h =>
          have he : H u = H v := by
            by_contra hne'
            rcases hsep u v h hne' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hp huv
            · exact hq huv
          simp [he]
        next => rfl
      have hHy : H z = H y := by
        have h := hbound H
        rw [Finset.sum_eq_zero hzero, mul_zero] at h
        nlinarith [sq_nonneg (H z - H y)]
      have hgxz : g x = g z := by
        have h := hgc (x, z)
        simp only [basicSq, hxz, if_true, if_neg hp] at h
        nlinarith [sq_nonneg (g x - g z)]
      let G : CombSite C → ℝ := fun u => g u + H u
      have hG : G x - G z = 1 := by
        dsimp [G]
        linarith
      refine ⟨G, ?_, ?_⟩
      · dsimp [G]
        rw [Nat.cast_succ]
        linarith
      · rintro ⟨u, v⟩
        by_cases he : (u, v) = (x, z)
        · rw [he]
          simp [basicSq, hxz, U, hG]
        by_cases he' : (u, v) = (z, x)
        · rw [he']
          have hG' : G z - G x = -1 := by linarith
          simp [basicSq, hzx, U, hG']
        have hmem : (u, v) ∈ U ↔ (u, v) ∈ T := by
          unfold U
          simp only [Finset.mem_insert, he, he', false_or]
        rw [if_congr hmem rfl rfl]
        apply le_trans _ (hgc (u, v))
        unfold basicSq
        simp only
        split
        next hd =>
          have hHv : H u = H v := by
            by_contra hne'
            rcases hsep u v hd hne' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he rfl
            · exact he' rfl
          dsimp [G]
          rw [hHv]
          exact le_of_eq (by ring)
        next => exact le_rfl

private theorem basic_unit_upper {ι : Type} [DecidableEq ι] (C : Comb ι)
    (x y : CombSite C) (f : CombSite C →₀ ℝ) :
    (f x - f y) ^ 2 ≤ (combDist x y : ℝ) * combUnitDirichlet C f := by
  obtain ⟨T, _, _, h, _⟩ := basic_path C (combDist x y) x y rfl
  have hs := (basic_edge_summable C f).sum_le_tsum T
    (fun p _ => basic_edge_nonneg C f p)
  have ht : 2 * (f x - f y) ^ 2 ≤
      (combDist x y : ℝ) * ∑ p ∈ T, basicEdgeCost C f p := h f
  have hu := ht.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
  change _ ≤ (combDist x y : ℝ) * ((1 / 2 : ℝ) * ∑' p, basicEdgeCost C f p)
  linarith

private theorem basic_truncate_sq (a b c d : ℝ) :
    (max 0 (min a c) - max 0 (min b d)) ^ 2 ≤
      (a - b) ^ 2 + (c - d) ^ 2 := by
  let M := max |a - b| |c - d|
  have hab : -M ≤ a - b ∧ a - b ≤ M :=
    abs_le.mp (le_max_left _ _)
  have hcd : -M ≤ c - d ∧ c - d ≤ M :=
    abs_le.mp (le_max_right _ _)
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have hmin : -M ≤ min a c - min b d ∧ min a c - min b d ≤ M := by
    simp only [min_def]
    split_ifs <;> constructor <;> linarith
  have hmax : |max 0 (min a c) - max 0 (min b d)| ≤ M := by
    apply abs_le.mpr
    simp only [max_def]
    split_ifs <;> constructor <;> linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) hmax 2
  rw [sq_abs] at hs
  apply hs.trans
  unfold M
  rw [max_def]
  split <;> rw [sq_abs] <;> nlinarith [sq_nonneg (a - b), sq_nonneg (c - d)]

private theorem basic_truncated_energy {ι : Type} [DecidableEq ι] (C : Comb ι)
    (g : CombSite C → ℝ) (T : Finset (CombSite C × CombSite C))
    (hg : ∀ p, basicSq C g p ≤ if p ∈ T then 1 else 0)
    (f : CombSite C →₀ ℝ) (a b : ℝ) :
    ∃ F : CombSite C →₀ ℝ,
      (∀ u, F u = max 0 (min (a * (g u - b)) (f u))) ∧
      combUnitDirichlet C F ≤
        (1 / 2 : ℝ) * a ^ 2 * (T.card : ℝ) + combUnitDirichlet C f := by
  let V : CombSite C → ℝ := fun u => max 0 (min (a * (g u - b)) (f u))
  have hfin : (Function.support V).Finite := by
    apply f.support.finite_toSet.subset
    intro u hu
    apply Finsupp.mem_support_iff.mpr
    intro he
    apply hu
    unfold V
    rw [he, max_eq_left (min_le_right _ _)]
  let F := Finsupp.ofSupportFinite V hfin
  have hF : ∀ u, F u = max 0 (min (a * (g u - b)) (f u)) := fun _ => rfl
  let I : CombSite C × CombSite C → ℝ := fun p => if p ∈ T then 1 else 0
  have hI : HasSum I (T.card : ℝ) := by
    have h : HasSum I (∑ p ∈ T, I p) :=
      hasSum_sum_of_ne_finset_zero (s := T) (fun p hp => by simp [I, hp])
    have he : (∑ p ∈ T, I p) = (T.card : ℝ) := by
      calc
        _ = ∑ _p ∈ T, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro p hp
          simp [I, hp]
        _ = _ := by simp
    rw [he] at h
    exact h
  have hcost : ∀ p, basicEdgeCost C F p ≤ a ^ 2 * I p + basicEdgeCost C f p := by
    rintro ⟨u, v⟩
    by_cases hd : combDist u v = 1
    · have h := hg (u, v)
      change basicSq C g (u, v) ≤ I (u, v) at h
      simp only [basicSq, hd, if_true] at h
      simp only [basicEdgeCost, hd, if_true, hF]
      apply (basic_truncate_sq _ _ _ _).trans
      have he : (a * (g u - b) - a * (g v - b)) ^ 2 =
          a ^ 2 * (g u - g v) ^ 2 := by ring
      rw [he]
      exact add_le_add (mul_le_mul_of_nonneg_left h (sq_nonneg a)) le_rfl
    · have hi : 0 ≤ I (u, v) := by
        unfold I
        split <;> norm_num
      simp only [basicEdgeCost, if_neg hd, add_zero]
      exact mul_nonneg (sq_nonneg _) hi
  have hs := hasSum_le hcost (basic_edge_summable C F).hasSum
    ((hI.mul_left (a ^ 2)).add (basic_edge_summable C f).hasSum)
  refine ⟨F, hF, ?_⟩
  change (1 / 2 : ℝ) * (∑' p, basicEdgeCost C F p) ≤
    (1 / 2 : ℝ) * a ^ 2 * (T.card : ℝ) +
      (1 / 2 : ℝ) * (∑' p, basicEdgeCost C f p)
  linarith

private theorem basic_unit_nonnegative_bound {ι : Type} [DecidableEq ι]
    (C : Comb ι) (x y : CombSite C) (B : ℝ)
    (hB : B ∈ basicRayleigh (combUnitDirichlet C) x y) : 0 ≤ B := by
  by_contra h
  have hb : B < 0 := lt_of_not_ge h
  let f : CombSite C →₀ ℝ := Finsupp.single CombSite.root 1
  let p : CombSite C × CombSite C := (CombSite.root, .spine 1)
  have hp : basicEdgeCost C f p = 1 := by
    simp [basicEdgeCost, f, p, CombSite.root, combDist]
  have hs := (basic_edge_summable C f).le_tsum p (fun q _ => basic_edge_nonneg C f q)
  rw [hp] at hs
  have hE : 0 < combUnitDirichlet C f := by
    change 0 < (1 / 2 : ℝ) * ∑' q, basicEdgeCost C f q
    exact mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one hs)
  exact (not_lt_of_ge ((sq_nonneg _).trans (hB f))) (mul_neg_of_neg_of_pos hb hE)

private theorem basic_unit_resistance {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (x y : CombSite C) :
    IsLeast (basicRayleigh (combUnitDirichlet C) x y) (combDist x y : ℝ) := by
  refine ⟨basic_unit_upper C x y, ?_⟩
  intro B hB
  have hb := basic_unit_nonnegative_bound C x y B hB
  by_contra h
  let d := (combDist x y : ℝ)
  let D := (combDist CombSite.root x : ℝ)
  have hlt : B < d := lt_of_not_ge h
  have hd : 0 < d := lt_of_le_of_lt hb hlt
  have hD : 0 ≤ D := Nat.cast_nonneg _
  obtain ⟨n, hn⟩ := exists_nat_gt
    (max (16 * (D + 1)) (16 * B * d / (d - B)))
  have hn₁ : 16 * (D + 1) < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hn₂ : 16 * B * d < (n : ℝ) * (d - B) :=
    (div_lt_iff₀ (sub_pos.mpr hlt)).mp ((le_max_right _ _).trans_lt hn)
  have hnpos : 0 < (n : ℝ) := by linarith
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  obtain ⟨f, hf, hE⟩ := basic_cutoff C n
  have hfx : (n : ℝ) / 2 ≤ f x := by
    have hu := basic_unit_upper C CombSite.root x f
    rw [hf] at hu
    change ((n : ℝ) - f x) ^ 2 ≤ D * combUnitDirichlet C f at hu
    have hs : D * combUnitDirichlet C f ≤
        ((n : ℝ) / 16) * (4 * (n : ℝ)) := by
      apply (mul_le_mul_of_nonneg_left hE hD).trans
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    by_contra h'
    have hl : f x < (n : ℝ) / 2 := lt_of_not_ge h'
    have hp := mul_pos (show 0 < (n : ℝ) / 2 - f x by linarith)
      (show 0 < (n : ℝ) + (n : ℝ) / 2 - f x by linarith)
    nlinarith only [hu.trans hs, hp]
  obtain ⟨T, hcard, _, _, g, hg, hgc⟩ := basic_path C (combDist x y) x y rfl
  let a := (n : ℝ) / (2 * d)
  have ha : a * d = (n : ℝ) / 2 := by
    unfold a
    have hd' : d ≠ 0 := hd.ne'
    field_simp
  obtain ⟨F, hF, hFE⟩ := basic_truncated_energy C g T hgc f a (g y)
  have hFx : F x = (n : ℝ) / 2 := by
    rw [hF, hg]
    change max 0 (min (a * d) (f x)) = _
    rw [ha, min_eq_left hfx, max_eq_right (by positivity)]
  have hFy : F y = 0 := by
    rw [hF, sub_self, mul_zero, max_eq_left (min_le_left _ _)]
  have hT : (T.card : ℝ) = 2 * d := by
    dsimp [d]
    exact_mod_cast hcard
  rw [hT] at hFE
  have hFE' : combUnitDirichlet C F ≤ a ^ 2 * d + 4 * (n : ℝ) := by
    linarith
  have htest := (hB F).trans (mul_le_mul_of_nonneg_left hFE' hb)
  rw [hFx, hFy, sub_zero] at htest
  have htest' := mul_le_mul_of_nonneg_left htest hd.le
  have he : d * (B * (a ^ 2 * d + 4 * (n : ℝ))) =
      B * ((n : ℝ) / 2) ^ 2 + 4 * B * d * (n : ℝ) := by
    rw [← ha]
    ring
  rw [he] at htest'
  have hstrict := mul_lt_mul_of_pos_right hn₂ hnpos
  nlinarith only [htest', hstrict]

private def basicLive {ι : Type} (C : Comb ι) (D : Set (CombSite C))
    (x : CombSite C) (t : ℕ) (y : CombSite C) : Set (ℕ → W9) :=
  {ω | siteChainFrom C x ω t = y ∧ ∀ k ≤ t, siteChainFrom C x ω k ∈ D}

private def basicLand {ι : Type} (C : Comb ι) (D : Set (CombSite C))
    (x : CombSite C) (t : ℕ) (y : CombSite C) : Set (ℕ → W9) :=
  {ω | siteChainFrom C x ω (t + 1) = y ∧ ∀ k ≤ t, siteChainFrom C x ω k ∈ D}

private def basicHit {ι : Type} (C : Comb ι) (D : Set (CombSite C))
    (x z : CombSite C) : Set (ℕ → W9) :=
  {ω | ∃ t, siteChainFrom C x ω t = z ∧ ∀ k ≤ t, siteChainFrom C x ω k ∈ D}

private theorem basic_from_step {ι : Type} (C : Comb ι) (x : CombSite C)
    (ω : ℕ → W9) (t : ℕ) :
    siteChainFrom C x ω (t + 1) =
      combSiteAction C (ω t)⁻¹ (siteChainFrom C x ω t) := by
  unfold siteChainFrom combSiteAction
  rw [walkPos, mul_inv_rev, map_mul]
  rfl

private theorem basic_from_prefix {ι : Type} (C : Comb ι) (x : CombSite C)
    (ω ω' : ℕ → W9) (t : ℕ) (h : ∀ k < t, ω k = ω' k) :
    ∀ k ≤ t, siteChainFrom C x ω k = siteChainFrom C x ω' k := by
  intro k hk
  unfold siteChainFrom
  rw [basic_walk_prefix ω ω' k (fun i hi => h i (by omega))]

private theorem basic_live_prefix {ι : Type} (C : Comb ι)
    (D : Set (CombSite C)) (x : CombSite C) (t : ℕ) (y : CombSite C)
    (ω ω' : ℕ → W9) (h : ∀ k < t, ω k = ω' k) :
    ω ∈ basicLive C D x t y ↔ ω' ∈ basicLive C D x t y := by
  have he := basic_from_prefix C x ω ω' t h
  constructor
  · rintro ⟨hy, hd⟩
    refine ⟨(he t le_rfl).symm.trans hy, ?_⟩
    intro k hk
    rw [← he k hk]
    exact hd k hk
  · rintro ⟨hy, hd⟩
    refine ⟨(he t le_rfl).trans hy, ?_⟩
    intro k hk
    rw [he k hk]
    exact hd k hk

private theorem basic_land_measurable {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (D : Set (CombSite C))
    (x : CombSite C) (t : ℕ) (y : CombSite C) :
    MeasurableSet (basicLand C D x t y) := by
  apply (basic_prefix_measure μ (t + 1) _ ?_).1
  intro ω ω' h
  have he := basic_from_prefix C x ω ω' (t + 1) h
  constructor
  · rintro ⟨hy, hd⟩
    refine ⟨(he _ le_rfl).symm.trans hy, ?_⟩
    intro k hk
    rw [← he k (by omega)]
    exact hd k hk
  · rintro ⟨hy, hd⟩
    refine ⟨(he _ le_rfl).trans hy, ?_⟩
    intro k hk
    rw [he k (by omega)]
    exact hd k hk

open scoped ENNReal in
private theorem basic_land_mass {ι : Type} [Countable ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (D : Set (CombSite C))
    (x : CombSite C) (t : ℕ) (y : CombSite C) :
    pathMeasure μ (basicLand C D x t y) =
      ∑' w, basicK C μ y w * pathMeasure μ (basicLive C D x t w) := by
  letI : Countable (CombSite C) := basic_site_countable C
  let A : W9 → Set (ℕ → W9) := fun γ =>
    basicLive C D x t (combSiteAction C γ y) ∩ {ω | ω t = γ}
  have hm : ∀ γ, MeasurableSet (A γ) := by
    intro γ
    have hγ : MeasurableSet {ω : ℕ → W9 | ω t = γ} := by
      change MeasurableSet ((fun ω : ℕ → W9 => ω t) ⁻¹' {γ})
      exact (measurable_pi_apply t) (measurableSet_singleton γ)
    exact (basic_prefix_measure μ t _
      (basic_live_prefix C D x t (combSiteAction C γ y))).1.inter hγ
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro γ δ h
    apply Set.disjoint_left.mpr
    intro ω hγ hδ
    have h₁ : ω t = γ := hγ.2
    have h₂ : ω t = δ := hδ.2
    exact h (h₁.symm.trans h₂)
  have he : basicLand C D x t y = ⋃ γ, A γ := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨hy, hp⟩
      rw [basic_from_step, basic_action_inverse] at hy
      exact ⟨ω t, ⟨hy.symm, hp⟩, rfl⟩
    · rintro ⟨γ, ⟨hy, hp⟩, hγ⟩
      change ω t = γ at hγ
      refine ⟨?_, hp⟩
      rw [basic_from_step, hγ, basic_action_inverse]
      exact hy.symm
  rw [he, measure_iUnion hd hm]
  simp only [basic_K_expansion, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm (f := fun w γ =>
    (if combSiteAction C γ y = w then ENNReal.ofReal (μ.prob γ) else 0) *
      pathMeasure μ (basicLive C D x t w))]
  apply tsum_congr
  intro γ
  rw [tsum_eq_single (combSiteAction C γ y)]
  · unfold A
    rw [(basic_prefix_measure μ t _
      (basic_live_prefix C D x t (combSiteAction C γ y))).2 γ]
    simp [mul_comm]
  · intro w hw
    simp [Ne.symm hw]

open scoped ENNReal in
private def basicMass {ι : Type} (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (D : Set (CombSite C)) (x y : CombSite C) : ℝ≥0∞ :=
  ∑' t, pathMeasure μ (basicLive C D x t y)

open scoped ENNReal in
private def basicIncoming {ι : Type} (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (D : Set (CombSite C)) (x y : CombSite C) : ℝ≥0∞ :=
  ∑' t, pathMeasure μ (basicLand C D x t y)

open scoped ENNReal in
private theorem basic_incoming_eq {ι : Type} [Countable ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (D : Set (CombSite C)) (x y : CombSite C) :
    basicIncoming C μ D x y =
      ∑' w, basicK C μ y w * basicMass C μ D x w := by
  unfold basicIncoming basicMass
  simp only [basic_land_mass]
  rw [ENNReal.tsum_comm]
  exact tsum_congr (fun w => ENNReal.tsum_mul_left)

private theorem basic_live_zero {ι : Type} (C : Comb ι)
    (D : Set (CombSite C)) (x y : CombSite C) :
    basicLive C D x 0 y =
      if y ∈ D then (if y = x then Set.univ else ∅) else ∅ := by
  ext ω
  have h₀ : siteChainFrom C x ω 0 = x := by
    simp [siteChainFrom, combSiteAction, walkPos]
  by_cases he : y = x
  · subst y
    by_cases hx : x ∈ D <;> simp [basicLive, h₀, hx]
  · by_cases hy : y ∈ D <;> simp [basicLive, h₀, hy, he, Ne.symm he]

private theorem basic_live_succ {ι : Type} (C : Comb ι)
    (D : Set (CombSite C)) (x : CombSite C) (t : ℕ) (y : CombSite C) :
    basicLive C D x (t + 1) y = if y ∈ D then basicLand C D x t y else ∅ := by
  ext ω
  by_cases hy : y ∈ D
  · rw [if_pos hy]
    constructor
    · rintro ⟨he, hp⟩
      exact ⟨he, fun k hk => hp k (by omega)⟩
    · rintro ⟨he, hp⟩
      refine ⟨he, ?_⟩
      intro k hk
      by_cases h : k = t + 1
      · rw [h, he]
        exact hy
      · exact hp k (by omega)
  · rw [if_neg hy]
    constructor
    · rintro ⟨he, hp⟩
      have h := hp (t + 1) le_rfl
      rw [he] at h
      exact (hy h).elim
    · simp

open scoped ENNReal in
private theorem basic_mass_eq {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (D : Set (CombSite C)) (x y : CombSite C) :
    basicMass C μ D x y =
      if y ∈ D then (if y = x then 1 else 0) + basicIncoming C μ D x y
      else 0 := by
  letI : IsProbabilityMeasure μ.toMeasure := basic_law_probability μ
  letI : IsProbabilityMeasure (pathMeasure μ) := by
    unfold pathMeasure
    infer_instance
  unfold basicMass
  rw [basic_tsum_zero_add]
  by_cases hy : y ∈ D
  · by_cases he : y = x
    · subst y
      simp [basic_live_zero, basic_live_succ, hy, basicIncoming]
    · simp [basic_live_zero, basic_live_succ, hy, he, basicIncoming]
  · simp [basic_live_zero, basic_live_succ, hy]

private theorem basic_land_disjoint {ι : Type} (C : Comb ι)
    (D : Set (CombSite C)) (x y : CombSite C) (hy : y ∉ D) :
    Pairwise (Function.onFun Disjoint (fun t => basicLand C D x t y)) := by
  intro t s hts
  apply Set.disjoint_left.mpr
  intro ω ht hs
  rcases lt_or_gt_of_ne hts with h | h
  · have hm := hs.2 (t + 1) (by omega)
    rw [ht.1] at hm
    exact hy hm
  · have hm := ht.2 (s + 1) (by omega)
    rw [hs.1] at hm
    exact hy hm

open scoped ENNReal in
private theorem basic_incoming_exit {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (D : Set (CombSite C)) (x y : CombSite C)
    (hy : y ∉ D) :
    basicIncoming C μ D x y ≤ 1 := by
  letI : IsProbabilityMeasure μ.toMeasure := basic_law_probability μ
  letI : IsProbabilityMeasure (pathMeasure μ) := by
    unfold pathMeasure
    infer_instance
  unfold basicIncoming
  rw [← measure_iUnion (basic_land_disjoint C D x y hy)
    (fun t => basic_land_measurable C μ D x t y)]
  exact prob_le_one

open scoped ENNReal in
private theorem basic_mass_finite {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (D : Set (CombSite C))
    (hD : CombSite.root ∉ D) (x : CombSite C) :
    ∀ y, basicMass C μ D x y ≠ ∞ ∧ basicIncoming C μ D x y ≠ ∞ := by
  have hexit : ∀ y, y ∉ D → basicIncoming C μ D x y ≠ ∞ := by
    intro y hy
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (basic_incoming_exit C μ D x y hy)
  apply basic_connected C (fun y =>
    basicMass C μ D x y ≠ ∞ ∧ basicIncoming C μ D x y ≠ ∞)
  · exact ⟨by rw [basic_mass_eq, if_neg hD]; simp, hexit _ hD⟩
  · intro y z hyz hy
    have hp : 0 < combP C μ y z :=
      lt_of_lt_of_le (basic_eta_pos μ) (basic_edge_prob C μ y z hyz)
    have hk : basicK C μ y z ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
    have hle : basicK C μ y z * basicMass C μ D x z ≤
        basicIncoming C μ D x y := by
      rw [basic_incoming_eq]
      exact (ENNReal.summable : Summable
        (fun w => basicK C μ y w * basicMass C μ D x w)).le_tsum z
          (fun _ _ => bot_le)
    have hm : basicMass C μ D x z ≠ ∞ := by
      intro he
      rw [he, ENNReal.mul_top hk] at hle
      exact hy.2 (top_unique hle)
    refine ⟨hm, ?_⟩
    by_cases hz : z ∈ D
    · apply ne_top_of_le_ne_top hm
      rw [basic_mass_eq, if_pos hz]
      exact le_add_self
    · exact hexit z hz

private def basicG {ι : Type} (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (D : Set (CombSite C)) (x y : CombSite C) : ℝ :=
  (basicMass C μ D x y).toReal

private def basicIn {ι : Type} (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (D : Set (CombSite C)) (x y : CombSite C) : ℝ :=
  (basicIncoming C μ D x y).toReal

private theorem basic_G_zero {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (D : Set (CombSite C)) (x y : CombSite C)
    (hy : y ∉ D) : basicG C μ D x y = 0 := by
  simp [basicG, basic_mass_eq, hy]

open scoped ENNReal in
private theorem basic_G_eq {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (D : Set (CombSite C))
    (hD : CombSite.root ∉ D) (x y : CombSite C) (hy : y ∈ D) :
    basicG C μ D x y - basicIn C μ D x y = if y = x then 1 else 0 := by
  have hf := (basic_mass_finite C μ D hD x y).2
  unfold basicG basicIn
  rw [basic_mass_eq, if_pos hy]
  by_cases he : y = x
  · rw [if_pos he, if_pos he, ENNReal.toReal_add ENNReal.one_ne_top hf,
      ENNReal.toReal_one, add_sub_cancel_right]
  · simp [he]

open scoped ENNReal in
private theorem basic_G_row {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (D : Set (CombSite C))
    (hD : CombSite.root ∉ D) (x y : CombSite C) :
    HasSum (fun w => combP C μ y w * basicG C μ D x w)
      (basicIn C μ D x y) := by
  have hf := (basic_mass_finite C μ D hD x y).2
  rw [basic_incoming_eq] at hf
  have hs := basic_real_series
    (fun w => basicK C μ y w * basicMass C μ D x w) hf
  unfold basicIn
  rw [basic_incoming_eq]
  simpa only [basicG, basicK, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (basic_prob_nonneg C μ _ _)] using hs

private theorem basic_G_diagonal {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (D : Set (CombSite C))
    (hD : CombSite.root ∉ D) (x : CombSite C) (hx : x ∈ D) :
    1 ≤ basicG C μ D x x := by
  have he := basic_G_eq C μ D hD x x hx
  rw [if_pos rfl] at he
  have hn : 0 ≤ basicIn C μ D x x := ENNReal.toReal_nonneg
  linarith

private theorem basic_hit_exit {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (D : Set (CombSite C))
    (x z : CombSite C) (hxz : x ≠ z) (hz : z ∈ D) :
    (pathMeasure μ).real (basicHit C D x z) =
      basicIn C μ (D \ {z}) x z := by
  let T := D \ {z}
  have hzt : z ∉ T := by simp [T]
  have he : basicHit C D x z = ⋃ t, basicLand C T x t z := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht, hd⟩
      have hex : ∃ n, siteChainFrom C x ω n = z := ⟨t, ht⟩
      let n := Nat.find hex
      have hn : siteChainFrom C x ω n = z := Nat.find_spec hex
      have hnt : n ≤ t := Nat.find_min' hex ht
      have hn0 : n ≠ 0 := by
        intro h
        rw [h] at hn
        have h₀ : siteChainFrom C x ω 0 = x := by
          simp [siteChainFrom, combSiteAction, walkPos]
        exact hxz (h₀.symm.trans hn)
      refine ⟨n - 1, ?_, ?_⟩
      · rw [show n - 1 + 1 = n by omega]
        exact hn
      · intro k hk
        refine ⟨hd k (by omega), ?_⟩
        change siteChainFrom C x ω k ≠ z
        exact Nat.find_min hex (show k < n by omega)
    · rintro ⟨t, ht, hd⟩
      refine ⟨t + 1, ht, ?_⟩
      intro k hk
      by_cases he : k = t + 1
      · rw [he, ht]
        exact hz
      · exact (hd k (by omega)).1
  unfold Measure.real basicIn basicIncoming
  rw [he, measure_iUnion (basic_land_disjoint C T x z hzt)
    (fun t => basic_land_measurable C μ T x t z)]

private def basicL {ι : Type} (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (s : Finset (CombSite C)) (u : CombSite C → ℝ) (x : CombSite C) : ℝ :=
  u x - ∑ y ∈ s, combP C μ x y * u y

private def basicForm {ι : Type} (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (s : Finset (CombSite C)) (u v : CombSite C → ℝ) : ℝ :=
  ∑ x ∈ s, u x * basicL C μ s v x

private theorem basic_form_symm {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (s : Finset (CombSite C))
    (u v : CombSite C → ℝ) :
    basicForm C μ s u v = basicForm C μ s v u := by
  unfold basicForm basicL
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [basic_prob_symm C μ y x]
    ring

private theorem basic_form_linear {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (s : Finset (CombSite C))
    (u v w : CombSite C → ℝ) (a b : ℝ) :
    basicForm C μ s (fun x => a * u x + b * v x) w =
      a * basicForm C μ s u w + b * basicForm C μ s v w := by
  unfold basicForm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem basic_form_quad {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (s : Finset (CombSite C))
    (u v : CombSite C → ℝ) (a b : ℝ) :
    basicForm C μ s (fun x => a * u x + b * v x)
      (fun x => a * u x + b * v x) =
      a ^ 2 * basicForm C μ s u u + 2 * a * b * basicForm C μ s u v +
        b ^ 2 * basicForm C μ s v v := by
  rw [basic_form_linear, basic_form_symm C μ s u (fun x => a * u x + b * v x),
    basic_form_symm C μ s v (fun x => a * u x + b * v x),
    basic_form_linear, basic_form_linear, basic_form_symm C μ s v u]
  ring

private theorem basic_form_energy {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (s : Finset (CombSite C))
    (f : CombSite C →₀ ℝ) (hf : ∀ x, x ∉ s → f x = 0) :
    basicForm C μ s f f = combDirichlet C μ f := by
  let d : CombSite C → ℝ := fun x => (f x) ^ 2
  let o : CombSite C → ℝ := fun _ => 1
  let A : CombSite C × CombSite C → ℝ := fun p =>
    combP C μ p.1 p.2 * (f p.1 * f p.2)
  have hd : ∀ x, x ∉ s → d x = 0 := by
    intro x hx
    simp [d, hf x hx]
  have ho : ∀ x, HasSum (fun y => combP C μ x y * o y) (o x) := by
    intro x
    simpa [o] using basic_prob_row C μ x
  have h₁ := basic_weighted_pairs C μ d o o
    (fun _ => sq_nonneg _) (fun _ => zero_le_one) s hd ho
  have h₂ := basic_pair_swap C μ d o _ h₁
  have hA : HasSum A (∑ p ∈ s ×ˢ s, A p) := by
    apply hasSum_sum_of_ne_finset_zero
    rintro ⟨x, y⟩ h
    by_cases hx : x ∈ s
    · have hy : y ∉ s := fun hy => h (Finset.mem_product.mpr ⟨hx, hy⟩)
      simp [A, hf y hy]
    · simp [A, hf x hx]
  have h := (h₁.add h₂).sub (hA.mul_left 2)
  have he : (fun p : CombSite C × CombSite C =>
      combP C μ p.1 p.2 * (d p.1 * o p.2) +
      combP C μ p.1 p.2 * (d p.2 * o p.1) - 2 * A p) =
      (fun p : CombSite C × CombSite C =>
        combP C μ p.1 p.2 * (f p.1 - f p.2) ^ 2) := by
    funext p
    dsimp [d, o, A]
    ring
  change HasSum (fun p : CombSite C × CombSite C =>
      combP C μ p.1 p.2 * (d p.1 * o p.2) +
      combP C μ p.1 p.2 * (d p.2 * o p.1) - 2 * A p) _ at h
  rw [he] at h
  unfold combDirichlet
  rw [h.tsum_eq, Finset.sum_product]
  have he' : basicForm C μ s f f =
      (∑ x ∈ s, d x * o x) - ∑ x ∈ s, ∑ y ∈ s, A (x, y) := by
    unfold basicForm basicL
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_sub, Finset.mul_sum]
    have hdiag : f x * f x = d x * o x := by
      dsimp [d, o]
      ring
    rw [hdiag]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    dsimp [A]
    ring
  rw [he']
  ring

private theorem basic_energy_nonneg {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (f : CombSite C →₀ ℝ) :
    0 ≤ combDirichlet C μ f := by
  unfold combDirichlet
  exact mul_nonneg (by norm_num)
    (tsum_nonneg fun p => mul_nonneg (basic_prob_nonneg C μ _ _) (sq_nonneg _))

private theorem basic_form_cs {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (s : Finset (CombSite C))
    (f g : CombSite C →₀ ℝ)
    (hf : ∀ x, x ∉ s → f x = 0) (hg : ∀ x, x ∉ s → g x = 0) :
    (basicForm C μ s f g) ^ 2 ≤ combDirichlet C μ f * combDirichlet C μ g := by
  let A := combDirichlet C μ f
  let B := basicForm C μ s f g
  let D := combDirichlet C μ g
  have ha : 0 ≤ A := basic_energy_nonneg C μ f
  have hd : 0 ≤ D := basic_energy_nonneg C μ g
  have hq : ∀ a b : ℝ, 0 ≤ a ^ 2 * A + 2 * a * b * B + b ^ 2 * D := by
    intro a b
    let F : CombSite C →₀ ℝ := a • f + b • g
    have he : (⇑F) = (fun x => a * f x + b * g x) := by
      funext x
      simp [F]
    have hF : ∀ x, x ∉ s → F x = 0 := by
      intro x hx
      simp [F, hf x hx, hg x hx]
    have hn := basic_energy_nonneg C μ F
    rw [← basic_form_energy C μ s F hF, he, basic_form_quad,
      basic_form_energy C μ s f hf, basic_form_energy C μ s g hg] at hn
    exact hn
  change B ^ 2 ≤ A * D
  by_cases h : A = 0
  · by_cases hb : B = 0
    · simp [hb, h]
    · have h' := hq (-(D + 1) / (2 * B)) 1
      rw [h] at h'
      have he : 2 * (-(D + 1) / (2 * B)) * 1 * B = -(D + 1) := by
        field_simp
      rw [he] at h'
      linarith
  · have hp : 0 < A := lt_of_le_of_ne ha (Ne.symm h)
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hq (-B) A]

private theorem basic_L_G {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (s : Finset (CombSite C))
    (hs : CombSite.root ∉ s) (x y : CombSite C) (hy : y ∈ s) :
    basicL C μ s (basicG C μ (↑s) x) y = if y = x then 1 else 0 := by
  have h := basic_G_row C μ (↑s) hs x y
  have he : (∑ w ∈ s, combP C μ y w * basicG C μ (↑s) x w) =
      basicIn C μ (↑s) x y := by
    rw [← h.tsum_eq]
    symm
    apply tsum_eq_sum
    intro w hw
    rw [basic_G_zero C μ (↑s) x w hw, mul_zero]
  unfold basicL
  rw [he]
  exact basic_G_eq C μ (↑s) hs x y hy

private theorem basic_form_G {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (s : Finset (CombSite C))
    (hs : CombSite.root ∉ s) (u : CombSite C → ℝ)
    (hu : ∀ w, w ∉ s → u w = 0) (x : CombSite C) :
    basicForm C μ s u (basicG C μ (↑s) x) = u x := by
  unfold basicForm
  rw [Finset.sum_eq_single x]
  · by_cases hx : x ∈ s
    · rw [basic_L_G C μ s hs x x hx, if_pos rfl, mul_one]
    · rw [hu x hx, zero_mul]
  · intro y hy hne
    rw [basic_L_G C μ s hs x y hy, if_neg hne, mul_zero]
  · intro hx
    rw [hu x hx, zero_mul]

private theorem basic_finite_symm {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (s : Finset (CombSite C))
    (hs : CombSite.root ∉ s) (x y : CombSite C) :
    basicG C μ (↑s) x y = basicG C μ (↑s) y x := by
  have hx : ∀ w, w ∉ s → basicG C μ (↑s) x w = 0 :=
    fun w hw => basic_G_zero C μ (↑s) x w hw
  have hy : ∀ w, w ∉ s → basicG C μ (↑s) y w = 0 :=
    fun w hw => basic_G_zero C μ (↑s) y w hw
  exact (basic_form_G C μ s hs _ hx y).symm.trans
    ((basic_form_symm C μ s _ _).trans (basic_form_G C μ s hs _ hy x))

private theorem basic_finite_hit {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (s : Finset (CombSite C))
    (hs : CombSite.root ∉ s) (x z : CombSite C) (hx : x ∈ s) (hz : z ∈ s) :
    basicG C μ (↑s) x z =
      (pathMeasure μ).real (basicHit C (↑s) x z) * basicG C μ (↑s) z z := by
  letI : IsProbabilityMeasure μ.toMeasure := basic_law_probability μ
  letI : IsProbabilityMeasure (pathMeasure μ) := by
    unfold pathMeasure
    infer_instance
  by_cases hxz : x = z
  · subst x
    have he : basicHit C (↑s) z z = Set.univ := by
      ext ω
      constructor
      · intro _
        exact Set.mem_univ _
      · intro _
        refine ⟨0, by simp [siteChainFrom, walkPos, combSiteAction], ?_⟩
        intro k hk
        have hk' : k = 0 := by omega
        subst k
        simpa [siteChainFrom, walkPos, combSiteAction] using hz
    simp [he, Measure.real]
  let t := s.erase z
  have ht : CombSite.root ∉ t := fun h => hs (Finset.mem_erase.mp h).2
  have hzt : z ∉ t := Finset.notMem_erase _ _
  have hxt : x ∈ t := Finset.mem_erase.mpr ⟨hxz, hx⟩
  let u := basicG C μ (↑s) z
  let v := basicG C μ (↑t) x
  have hvz : v z = 0 := basic_G_zero C μ (↑t) x z hzt
  have hv : ∀ w, w ∉ s → v w = 0 := by
    intro w hw
    exact basic_G_zero C μ (↑t) x w
      (fun h => hw (Finset.mem_erase.mp h).2)
  have hform : basicForm C μ s u v = 0 := by
    rw [basic_form_symm]
    exact (basic_form_G C μ s hs v hv z).trans hvz
  have hL : ∀ w, basicL C μ s v w = basicL C μ t v w := by
    intro w
    unfold basicL
    rw [← Finset.add_sum_erase s (fun a => combP C μ w a * v a) hz,
      hvz, mul_zero, zero_add]
  have hLz : basicL C μ s v z = -basicIn C μ (↑t) x z := by
    have h := basic_G_row C μ (↑t) ht x z
    have he : (∑ w ∈ t, combP C μ z w * v w) = basicIn C μ (↑t) x z := by
      rw [← h.tsum_eq]
      symm
      apply tsum_eq_sum
      intro w hw
      rw [basic_G_zero C μ (↑t) x w hw, mul_zero]
    rw [hL]
    unfold basicL
    rw [hvz, he, zero_sub]
  have hrest : (∑ w ∈ t, u w * basicL C μ s v w) = u x := by
    rw [Finset.sum_eq_single_of_mem x hxt]
    · rw [hL, basic_L_G C μ t ht x x hxt, if_pos rfl, mul_one]
    · intro w hw hne
      rw [hL, basic_L_G C μ t ht x w hw, if_neg hne, mul_zero]
  unfold basicForm at hform
  rw [← Finset.add_sum_erase s (fun w => u w * basicL C μ s v w) hz,
    hLz] at hform
  change u z * -basicIn C μ (↑t) x z +
    (∑ w ∈ t, u w * basicL C μ s v w) = 0 at hform
  rw [hrest] at hform
  have hset : (↑s : Set (CombSite C)) \ {z} = ↑t := by
    ext w
    simp [t, and_comm]
  rw [basic_hit_exit C μ (↑s) x z hxz hz, hset, basic_finite_symm C μ s hs x z]
  change u x = basicIn C μ (↑t) x z * u z
  linarith

private theorem basic_finite_rayleigh {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (s : Finset (CombSite C))
    (hs : CombSite.root ∉ s) (x y : CombSite C) :
    let R := basicG C μ (↑s) x x + basicG C μ (↑s) y y -
      2 * basicG C μ (↑s) x y
    (∀ f : CombSite C →₀ ℝ, (∀ w, w ∉ s → f w = 0) →
      (f x - f y) ^ 2 ≤ R * combDirichlet C μ f) ∧
    ∀ B ∈ basicRayleigh (combDirichlet C μ) x y, R ≤ B := by
  let R := basicG C μ (↑s) x x + basicG C μ (↑s) y y -
    2 * basicG C μ (↑s) x y
  let v : CombSite C → ℝ := fun w =>
    basicG C μ (↑s) x w - basicG C μ (↑s) y w
  have hv : ∀ w, w ∉ s → v w = 0 := by
    intro w hw
    simp [v, basic_G_zero C μ (↑s) x w hw, basic_G_zero C μ (↑s) y w hw]
  have hfin : (Function.support v).Finite := by
    apply s.finite_toSet.subset
    intro w hw
    by_contra h
    exact hw (hv w h)
  let g := Finsupp.ofSupportFinite v hfin
  have hg : ∀ w, w ∉ s → g w = 0 := hv
  have he : ∀ f : CombSite C →₀ ℝ, (∀ w, w ∉ s → f w = 0) →
      basicForm C μ s f g = f x - f y := by
    intro f hf
    have he' : (⇑g) = (fun w => (1 : ℝ) * basicG C μ (↑s) x w +
        (-1 : ℝ) * basicG C μ (↑s) y w) := by
      funext w
      change v w = _
      simp [v, sub_eq_add_neg]
    rw [he', basic_form_symm, basic_form_linear,
      basic_form_symm C μ s (basicG C μ (↑s) x) f,
      basic_form_symm C μ s (basicG C μ (↑s) y) f,
      basic_form_G C μ s hs f hf x, basic_form_G C μ s hs f hf y]
    ring
  have hdiff : g x - g y = R := by
    change v x - v y = R
    dsimp [v, R]
    rw [basic_finite_symm C μ s hs y x]
    ring
  have hE : combDirichlet C μ g = R := by
    rw [← basic_form_energy C μ s g hg, he g hg, hdiff]
  have hR : 0 ≤ R := hE ▸ basic_energy_nonneg C μ g
  constructor
  · intro f hf
    have h := basic_form_cs C μ s f g hf hg
    rw [he f hf, hE, mul_comm] at h
    exact h
  · intro B hB
    have hb : 0 ≤ B := by
      by_contra h
      have hneg : B < 0 := lt_of_not_ge h
      have hbu : B * μ.eta ∈ basicRayleigh (combUnitDirichlet C) x y := by
        intro f
        apply (hB f).trans
        rw [mul_assoc]
        exact mul_le_mul_of_nonpos_left (comb_dirichlet_comparison C μ f).1 hneg.le
      exact (not_lt_of_ge (basic_unit_nonnegative_bound C x y _ hbu))
        (mul_neg_of_neg_of_pos hneg (basic_eta_pos μ))
    rcases hR.eq_or_lt with h | h
    · exact h.symm.le.trans hb
    · have htest := hB g
      rw [hdiff, hE, sq] at htest
      exact le_of_mul_le_mul_right htest h

private def basicDomain {ι : Type} (C : Comb ι) : Set (CombSite C) :=
  {x | x ≠ CombSite.root}

private def basicBox {ι : Type} (C : Comb ι) (s : Finset (CombSite C)) :
    Finset (CombSite C) :=
  s.erase CombSite.root

private theorem basic_box_root {ι : Type} (C : Comb ι)
    (s : Finset (CombSite C)) : CombSite.root ∉ basicBox C s :=
  Finset.notMem_erase _ _

private theorem basic_box_mono {ι : Type} (C : Comb ι)
    {s t : Finset (CombSite C)} (hst : s ⊆ t) :
    basicBox C s ⊆ basicBox C t := by
  intro x hx
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hx
  exact Finset.mem_erase.mpr ⟨hne, hst hm⟩

private theorem basic_live_union {ι : Type} (C : Comb ι)
    (x : CombSite C) (t : ℕ) (y : CombSite C) :
    (⋃ s : Finset (CombSite C), basicLive C (↑(basicBox C s)) x t y) =
      basicLive C (basicDomain C) x t y := by
  ext ω
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨s, hy, hd⟩
    exact ⟨hy, fun k hk => (Finset.mem_erase.mp (hd k hk)).1⟩
  · rintro ⟨hy, hd⟩
    let s := (Finset.range (t + 1)).image (siteChainFrom C x ω)
    refine ⟨s, hy, ?_⟩
    intro k hk
    exact Finset.mem_erase.mpr ⟨hd k hk,
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩

private theorem basic_hit_union {ι : Type} (C : Comb ι)
    (x z : CombSite C) :
    (⋃ s : Finset (CombSite C), basicHit C (↑(basicBox C s)) x z) =
      basicHit C (basicDomain C) x z := by
  ext ω
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨s, t, hy, hd⟩
    exact ⟨t, hy, fun k hk => (Finset.mem_erase.mp (hd k hk)).1⟩
  · rintro ⟨t, hy, hd⟩
    let s := (Finset.range (t + 1)).image (siteChainFrom C x ω)
    refine ⟨s, t, hy, ?_⟩
    intro k hk
    exact Finset.mem_erase.mpr ⟨hd k hk,
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩

open scoped ENNReal in
private theorem basic_mass_limit {ι : Type} [Countable ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (x y : CombSite C) :
    Tendsto (fun s : Finset (CombSite C) =>
      basicMass C μ (↑(basicBox C s)) x y) atTop
      (𝓝 (basicMass C μ (basicDomain C) x y)) := by
  letI : Countable (CombSite C) := basic_site_countable C
  let a : Finset (CombSite C) → ℕ → ℝ≥0∞ :=
    fun s t => pathMeasure μ (basicLive C (↑(basicBox C s)) x t y)
  let b : ℕ → ℝ≥0∞ :=
    fun t => pathMeasure μ (basicLive C (basicDomain C) x t y)
  have hm : ∀ t, Monotone (fun s : Finset (CombSite C) =>
      basicLive C (↑(basicBox C s)) x t y) := by
    intro t s s' h ω hω
    exact ⟨hω.1, fun k hk => basic_box_mono C h (hω.2 k hk)⟩
  have ht : ∀ t, Tendsto (fun s => a s t) atTop (𝓝 (b t)) := by
    intro t
    unfold a b
    rw [← basic_live_union C x t y]
    exact tendsto_measure_iUnion_atTop (hm t)
  have hfin : ∀ T : Finset ℕ,
      Tendsto (fun s => ∑ t ∈ T, a s t) atTop (𝓝 (∑ t ∈ T, b t)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert t T h ih =>
      simp only [Finset.sum_insert h]
      exact (ht t).add ih
  have hmono : Monotone (fun s => ∑' t, a s t) := by
    intro s s' h
    exact ENNReal.tsum_le_tsum fun t => measure_mono (hm t h)
  have he : (⨆ s, ∑' t, a s t) = ∑' t, b t := by
    apply le_antisymm
    · apply iSup_le
      intro s
      apply ENNReal.tsum_le_tsum
      intro t
      apply measure_mono
      intro ω hω
      exact ⟨hω.1, fun k hk => (Finset.mem_erase.mp (hω.2 k hk)).1⟩
    · rw [ENNReal.tsum_eq_iSup_sum]
      apply iSup_le
      intro T
      apply le_of_tendsto (hfin T)
      exact Filter.Eventually.of_forall fun s =>
        ((ENNReal.summable : Summable (a s)).sum_le_tsum T
          (fun _ _ => bot_le)).trans (le_iSup (fun s => ∑' t, a s t) s)
  change Tendsto (fun s => ∑' t, a s t) atTop (𝓝 (∑' t, b t))
  rw [← he]
  exact tendsto_atTop_iSup hmono

open scoped ENNReal in
private theorem basic_G_limit {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (x y : CombSite C) :
    Tendsto (fun s : Finset (CombSite C) =>
      basicG C μ (↑(basicBox C s)) x y) atTop
      (𝓝 (basicG C μ (basicDomain C) x y)) := by
  have hD : CombSite.root ∉ basicDomain C := by simp [basicDomain]
  have hf := (basic_mass_finite C μ (basicDomain C) hD x y).1
  exact (ENNReal.tendsto_toReal hf).comp (basic_mass_limit C μ x y)

open scoped ENNReal in
private theorem basic_hit_limit {ι : Type} [Countable ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (x z : CombSite C) :
    Tendsto (fun s : Finset (CombSite C) =>
      (pathMeasure μ).real (basicHit C (↑(basicBox C s)) x z)) atTop
      (𝓝 ((pathMeasure μ).real (basicHit C (basicDomain C) x z))) := by
  letI : Countable (CombSite C) := basic_site_countable C
  letI : IsProbabilityMeasure μ.toMeasure := basic_law_probability μ
  letI : IsProbabilityMeasure (pathMeasure μ) := by
    unfold pathMeasure
    infer_instance
  have hm : Monotone (fun s : Finset (CombSite C) =>
      basicHit C (↑(basicBox C s)) x z) := by
    intro s t h ω hω
    obtain ⟨n, hn, hd⟩ := hω
    exact ⟨n, hn, fun k hk => basic_box_mono C h (hd k hk)⟩
  have ht : Tendsto (fun s : Finset (CombSite C) =>
      pathMeasure μ (basicHit C (↑(basicBox C s)) x z)) atTop
      (𝓝 (pathMeasure μ (basicHit C (basicDomain C) x z))) := by
    rw [← basic_hit_union C x z]
    exact tendsto_measure_iUnion_atTop hm
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

open scoped ENNReal in
private theorem basic_G_integral {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (x y : CombSite C) :
    combGreen C μ x y = basicG C μ (basicDomain C) x y := by
  let D := basicDomain C
  let ν := pathMeasure μ
  let I : ℕ → (ℕ → W9) → ℝ≥0∞ :=
    fun t => (basicLive C D x t y).indicator (fun _ => 1)
  let F : (ℕ → W9) → ℝ≥0∞ := fun ω => ∑' t, I t ω
  have hm : ∀ t, MeasurableSet (basicLive C D x t y) :=
    fun t => (basic_prefix_measure μ t _ (basic_live_prefix C D x t y)).1
  have hI : ∀ t, Measurable (I t) :=
    fun t => measurable_const.indicator (hm t)
  have hF : Measurable F := basic_measurable_tsum I hI
  have hlin : (∫⁻ ω, F ω ∂ν) = basicMass C μ D x y := by
    unfold F basicMass
    rw [lintegral_tsum (fun t => (hI t).aemeasurable)]
    apply tsum_congr
    intro t
    change (∫⁻ ω, (basicLive C D x t y).indicator
      (fun _ => (1 : ℝ≥0∞)) ω ∂ν) = ν (basicLive C D x t y)
    rw [lintegral_indicator (hm t)]
    simp
  have hD : CombSite.root ∉ D := by simp [D, basicDomain]
  have hf : (∫⁻ ω, F ω ∂ν) ≠ ∞ := by
    rw [hlin]
    exact (basic_mass_finite C μ D hD x y).1
  have hfinite : ∀ᵐ ω ∂ν, F ω < ∞ := ae_lt_top hF hf
  have he : (fun ω => ∑' t : ℕ, if
      (∀ k ≤ t, siteChainFrom C x ω k ≠ CombSite.root) ∧
        siteChainFrom C x ω t = y then (1 : ℝ) else 0) =ᵐ[ν]
      (fun ω => (F ω).toReal) := by
    filter_upwards [hfinite] with ω hω
    have hs := basic_real_series (fun t => I t ω) hω.ne
    apply Eq.trans _ hs.tsum_eq
    apply tsum_congr
    intro t
    simp only [I, Set.indicator, basicLive, D, basicDomain, Set.mem_setOf_eq]
    by_cases h : siteChainFrom C x ω t = y ∧
        ∀ k ≤ t, siteChainFrom C x ω k ≠ CombSite.root
    · rw [if_pos (And.intro h.2 h.1), if_pos h, ENNReal.toReal_one]
    · have hn : ¬((∀ k ≤ t, siteChainFrom C x ω k ≠ CombSite.root) ∧
          siteChainFrom C x ω t = y) := fun h' => h ⟨h'.2, h'.1⟩
      rw [if_neg hn, if_neg h, ENNReal.toReal_zero]
  unfold combGreen
  rw [integral_congr_ae he, integral_toReal hF.aemeasurable hfinite, hlin]
  rfl

private theorem basic_G_symm {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (x y : CombSite C) :
    basicG C μ (basicDomain C) x y = basicG C μ (basicDomain C) y x := by
  apply tendsto_nhds_unique (basic_G_limit C μ x y)
  apply (basic_G_limit C μ y x).congr'
  exact Filter.Eventually.of_forall fun s =>
    basic_finite_symm C μ (basicBox C s) (basic_box_root C s) y x

private theorem basic_G_hit {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (x z : CombSite C)
    (hx : x ≠ CombSite.root) (hz : z ≠ CombSite.root) :
    basicG C μ (basicDomain C) x z =
      (pathMeasure μ).real (basicHit C (basicDomain C) x z) *
        basicG C μ (basicDomain C) z z := by
  apply tendsto_nhds_unique (basic_G_limit C μ x z)
  apply ((basic_hit_limit C μ x z).mul (basic_G_limit C μ z z)).congr'
  filter_upwards [eventually_ge_atTop ({x, z} : Finset (CombSite C))] with s hs
  have hxs : x ∈ basicBox C s :=
    Finset.mem_erase.mpr ⟨hx, hs (by simp)⟩
  have hzs : z ∈ basicBox C s :=
    Finset.mem_erase.mpr ⟨hz, hs (by simp)⟩
  exact (basic_finite_hit C μ (basicBox C s) (basic_box_root C s) x z hxs hzs).symm

private theorem basic_G_max {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (x y : CombSite C) :
    basicG C μ (basicDomain C) x y ≤ basicG C μ (basicDomain C) y y := by
  letI : IsProbabilityMeasure μ.toMeasure := basic_law_probability μ
  letI : IsProbabilityMeasure (pathMeasure μ) := by
    unfold pathMeasure
    infer_instance
  have hr : CombSite.root ∉ basicDomain C := by simp [basicDomain]
  have hn : 0 ≤ basicG C μ (basicDomain C) y y := ENNReal.toReal_nonneg
  by_cases hy : y = CombSite.root
  · subst y
    rw [basic_G_zero C μ _ x _ hr, basic_G_zero C μ _ CombSite.root _ hr]
  by_cases hx : x = CombSite.root
  · subst x
    rw [basic_G_symm, basic_G_zero C μ _ y _ hr]
    exact hn
  rw [basic_G_hit C μ x y hx hy]
  have hp : (pathMeasure μ).real (basicHit C (basicDomain C) x y) ≤ 1 := by
    unfold Measure.real
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      (show pathMeasure μ (basicHit C (basicDomain C) x y) ≤ 1 from prob_le_one)
  exact mul_le_of_le_one_left hn hp

private theorem basic_G_rayleigh_zero {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (x y : CombSite C) :
    let R := basicG C μ (basicDomain C) x x + basicG C μ (basicDomain C) y y -
      2 * basicG C μ (basicDomain C) x y
    (∀ f : CombSite C →₀ ℝ, f CombSite.root = 0 →
      (f x - f y) ^ 2 ≤ R * combDirichlet C μ f) ∧
    ∀ B ∈ basicRayleigh (combDirichlet C μ) x y, R ≤ B := by
  let r := fun s : Finset (CombSite C) =>
    basicG C μ (↑(basicBox C s)) x x + basicG C μ (↑(basicBox C s)) y y -
      2 * basicG C μ (↑(basicBox C s)) x y
  let R := basicG C μ (basicDomain C) x x + basicG C μ (basicDomain C) y y -
    2 * basicG C μ (basicDomain C) x y
  have ht : Tendsto r atTop (𝓝 R) :=
    ((basic_G_limit C μ x x).add (basic_G_limit C μ y y)).sub
      (tendsto_const_nhds.mul (basic_G_limit C μ x y))
  constructor
  · intro f hf
    apply ge_of_tendsto (ht.mul_const (combDirichlet C μ f))
    filter_upwards [eventually_ge_atTop f.support] with s hs
    apply (basic_finite_rayleigh C μ (basicBox C s) (basic_box_root C s) x y).1 f
    intro w hw
    by_cases he : w = CombSite.root
    · subst w
      exact hf
    · by_contra h
      exact hw (Finset.mem_erase.mpr ⟨he, hs (Finsupp.mem_support_iff.mpr h)⟩)
  · intro B hB
    apply le_of_tendsto ht
    exact Filter.Eventually.of_forall fun s =>
      (basic_finite_rayleigh C μ (basicBox C s) (basic_box_root C s) x y).2 B hB

private theorem basic_energy_scale {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (f : CombSite C →₀ ℝ) (a : ℝ) :
    combDirichlet C μ (a • f) = a ^ 2 * combDirichlet C μ f := by
  have he : (fun p : CombSite C × CombSite C =>
      combP C μ p.1 p.2 * ((a • f) p.1 - (a • f) p.2) ^ 2) =
      (fun p : CombSite C × CombSite C =>
        a ^ 2 * (combP C μ p.1 p.2 * (f p.1 - f p.2) ^ 2)) := by
    funext p
    simp only [Finsupp.smul_apply, smul_eq_mul]
    ring
  unfold combDirichlet
  rw [he, ((basic_kernel_energy C μ f).1.hasSum.mul_left (a ^ 2)).tsum_eq]
  ring

private theorem basic_small_cutoff {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (x y : CombSite C) (M ε : ℝ)
    (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ g : CombSite C →₀ ℝ, M ≤ g x ∧ M ≤ g y ∧
      0 ≤ g CombSite.root ∧ combDirichlet C μ g < ε := by
  let A := M + 1
  let B := ((combDist CombSite.root x : ℝ) +
    (combDist CombSite.root y : ℝ) + 1) / μ.eta
  have ha : 0 < A := by dsimp [A]; linarith
  have heta := basic_eta_pos μ
  have hb : 0 < B := by dsimp [B]; positivity
  let δ := min ε B⁻¹
  have hd : 0 < δ := lt_min hε (inv_pos.mpr hb)
  obtain ⟨f, hf, hE⟩ := basic_capacity_zero C μ (δ / A ^ 2) (by positivity)
  let a := A / f CombSite.root
  let g : CombSite C →₀ ℝ := a • f
  have hg : g CombSite.root = A := by
    change a * f CombSite.root = A
    exact div_mul_cancel₀ _ hf
  have ha' : 0 < a ^ 2 := sq_pos_of_ne_zero (div_ne_zero ha.ne' hf)
  have hEg : combDirichlet C μ g < δ := by
    unfold g
    rw [basic_energy_scale]
    apply (mul_lt_mul_of_pos_left hE ha').trans_eq
    unfold a
    field_simp
  have hB : B * combDirichlet C μ g < 1 := by
    have h := mul_lt_mul_of_pos_left
      (hEg.trans_le (min_le_right ε B⁻¹)) hb
    rwa [mul_inv_cancel₀ hb.ne'] at h
  have hlow : ∀ w : CombSite C, (combDist CombSite.root w : ℝ) / μ.eta ≤ B →
      M ≤ g w := by
    intro w hw
    have h₁ := basic_unit_upper C CombSite.root w g
    have h₂ : (g CombSite.root - g w) ^ 2 ≤ B * combDirichlet C μ g := by
      apply h₁.trans
      calc
        _ = ((combDist CombSite.root w : ℝ) / μ.eta) *
            (μ.eta * combUnitDirichlet C g) := by
          rw [← mul_assoc, div_mul_cancel₀ _ heta.ne']
        _ ≤ ((combDist CombSite.root w : ℝ) / μ.eta) * combDirichlet C μ g :=
          mul_le_mul_of_nonneg_left (comb_dirichlet_comparison C μ g).1
            (div_nonneg (Nat.cast_nonneg _) heta.le)
        _ ≤ B * combDirichlet C μ g :=
          mul_le_mul_of_nonneg_right hw (basic_energy_nonneg C μ g)
    rw [hg] at h₂
    by_contra h
    have hlt : 1 < A - g w := by dsimp [A]; linarith
    have hsq := mul_lt_mul_of_pos_right hlt (show 0 < A - g w by linarith)
    nlinarith
  refine ⟨g, hlow x ?_, hlow y ?_, by rw [hg]; exact ha.le,
    hEg.trans_le (min_le_left _ _)⟩
  · unfold B
    apply div_le_div_of_nonneg_right _ heta.le
    linarith [Nat.cast_nonneg (α := ℝ) (combDist CombSite.root y)]
  · unfold B
    apply div_le_div_of_nonneg_right _ heta.le
    linarith [Nat.cast_nonneg (α := ℝ) (combDist CombSite.root x)]

private theorem basic_max_sq (a b c d : ℝ) :
    (max a c - max b d) ^ 2 ≤ (a - b) ^ 2 + (c - d) ^ 2 := by
  let M := max |a - b| |c - d|
  have hab : -M ≤ a - b ∧ a - b ≤ M := abs_le.mp (le_max_left _ _)
  have hcd : -M ≤ c - d ∧ c - d ≤ M := abs_le.mp (le_max_right _ _)
  have hm : |max a c - max b d| ≤ M := by
    apply abs_le.mpr
    simp only [max_def]
    split_ifs <;> constructor <;> linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at hs
  apply hs.trans
  unfold M
  rw [max_def]
  split <;> rw [sq_abs] <;> nlinarith [sq_nonneg (a - b), sq_nonneg (c - d)]

private theorem basic_clip_sq (a b c d : ℝ) :
    (max (-c) (min a c) - max (-d) (min b d)) ^ 2 ≤
      (a - b) ^ 2 + 2 * (c - d) ^ 2 := by
  have h := basic_max_sq (-c) (-d) (min a c) (min b d)
  have h' := basic_max_sq (-a) (-b) (-c) (-d)
  have he : ∀ x y : ℝ, max (-x) (-y) = -(min x y) := by
    intro x y
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_left (neg_le_neg hxy)]
    · rw [min_eq_right hyx, max_eq_right (neg_le_neg hyx)]
  rw [he a c, he b d] at h'
  nlinarith only [h, h']

private theorem basic_clip_energy {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (f g : CombSite C →₀ ℝ) :
    ∃ F : CombSite C →₀ ℝ,
      (∀ w, F w = max (-g w) (min (f w - f CombSite.root) (g w))) ∧
      combDirichlet C μ F ≤ combDirichlet C μ f + 2 * combDirichlet C μ g := by
  let V : CombSite C → ℝ := fun w =>
    max (-g w) (min (f w - f CombSite.root) (g w))
  have hs : (Function.support V).Finite := by
    apply g.support.finite_toSet.subset
    intro w hw
    apply Finsupp.mem_support_iff.mpr
    intro he
    apply hw
    unfold V
    rw [he, neg_zero, max_eq_left (min_le_right _ _)]
  let F := Finsupp.ofSupportFinite V hs
  have hF : ∀ w, F w = max (-g w) (min (f w - f CombSite.root) (g w)) :=
    fun _ => rfl
  have hle : ∀ p : CombSite C × CombSite C,
      combP C μ p.1 p.2 * (F p.1 - F p.2) ^ 2 ≤
      combP C μ p.1 p.2 * (f p.1 - f p.2) ^ 2 +
        2 * (combP C μ p.1 p.2 * (g p.1 - g p.2) ^ 2) := by
    intro p
    rw [hF, hF, mul_left_comm 2, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (basic_prob_nonneg C μ _ _)
    have h := basic_clip_sq (f p.1 - f CombSite.root)
      (f p.2 - f CombSite.root) (g p.1) (g p.2)
    rw [sub_sub_sub_cancel_right] at h
    exact h
  have h := hasSum_le hle (basic_kernel_energy C μ F).1.hasSum
    ((basic_kernel_energy C μ f).1.hasSum.add
      ((basic_kernel_energy C μ g).1.hasSum.mul_left 2))
  refine ⟨F, hF, ?_⟩
  unfold combDirichlet
  linarith only [h]

private theorem basic_extend_rayleigh {ι : Type} [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (x y : CombSite C) (R : ℝ)
    (h : ∀ f : CombSite C →₀ ℝ, f CombSite.root = 0 →
      (f x - f y) ^ 2 ≤ R * combDirichlet C μ f) :
    R ∈ basicRayleigh (combDirichlet C μ) x y := by
  have hR : 0 ≤ R := by
    let f : CombSite C →₀ ℝ := Finsupp.single (CombSite.spine 1) 1
    have hf : f CombSite.root = 0 := by simp [f, CombSite.root]
    have h₁ := basic_unit_upper C CombSite.root (CombSite.spine 1) f
    have hE : 0 < combUnitDirichlet C f := by
      simp [f, CombSite.root, combDist] at h₁
      linarith
    have hE' := lt_of_lt_of_le (mul_pos (basic_eta_pos μ) hE)
      (comb_dirichlet_comparison C μ f).1
    by_contra hn
    exact (not_lt_of_ge ((sq_nonneg _).trans (h f hf)))
      (mul_neg_of_neg_of_pos (lt_of_not_ge hn) hE')
  intro f
  let M := max |f x - f CombSite.root| |f y - f CombSite.root|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  by_contra hn
  let δ := (f x - f y) ^ 2 - R * combDirichlet C μ f
  have hd : 0 < δ := sub_pos.mpr (lt_of_not_ge hn)
  have hr : 0 < 2 * (R + 1) := by linarith
  obtain ⟨g, hx, hy, hg, hE⟩ :=
    basic_small_cutoff C μ x y M (δ / (2 * (R + 1))) hM (div_pos hd hr)
  obtain ⟨F, hF, hFE⟩ := basic_clip_energy C μ f g
  have h₀ : F CombSite.root = 0 := by
    rw [hF, sub_self, min_eq_left hg, max_eq_right (neg_nonpos.mpr hg)]
  have hFx : F x = f x - f CombSite.root := by
    have ha := abs_le.mp ((le_max_left _ _).trans hx :
      |f x - f CombSite.root| ≤ g x)
    rw [hF, min_eq_left ha.2, max_eq_right ha.1]
  have hFy : F y = f y - f CombSite.root := by
    have ha := abs_le.mp ((le_max_right _ _).trans hy :
      |f y - f CombSite.root| ≤ g y)
    rw [hF, min_eq_left ha.2, max_eq_right ha.1]
  have htest := (h F h₀).trans (mul_le_mul_of_nonneg_left hFE hR)
  rw [hFx, hFy, sub_sub_sub_cancel_right] at htest
  have hsmall := (lt_div_iff₀ hr).mp hE
  unfold δ at hsmall
  nlinarith only [htest, hsmall, basic_energy_nonneg C μ g]

private theorem basic_green_principle {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (hr : ∀ᵐ ω ∂(pathMeasure μ), ∀ s : ℕ, ∃ t > returnTime C ω s,
      siteChain C ω t = CombSite.root) :
    (∀ x y : CombSite C, combGreen C μ x y = combGreen C μ y x) ∧
    (∀ x y : CombSite C, combGreen C μ x y ≤ combGreen C μ y y) ∧
    (∀ x z : CombSite C, x ≠ CombSite.root → z ≠ CombSite.root →
      (pathMeasure μ).real {ω | ∃ t, siteChainFrom C x ω t = z ∧
        ∀ s ≤ t, siteChainFrom C x ω s ≠ CombSite.root} =
        combGreen C μ x z / combGreen C μ z z) ∧
    ∀ x y : CombSite C,
      IsLeast (basicRayleigh (combDirichlet C μ) x y)
        (combGreen C μ x x + combGreen C μ y y - 2 * combGreen C μ x y) := by
  have hD : CombSite.root ∉ basicDomain C := by simp [basicDomain]
  simp only [basic_G_integral C μ]
  refine ⟨basic_G_symm C μ, basic_G_max C μ, ?_, ?_⟩
  · intro x z hx hz
    have hg : 0 < basicG C μ (basicDomain C) z z :=
      lt_of_lt_of_le zero_lt_one (basic_G_diagonal C μ _ hD z hz)
    apply (eq_div_iff hg.ne').mpr
    exact (basic_G_hit C μ x z hx hz).symm
  · intro x y
    obtain ⟨h₁, h₂⟩ := basic_G_rayleigh_zero C μ x y
    exact ⟨basic_extend_rayleigh C μ x y _ h₁, h₂⟩

private theorem basic_green_root {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (x : CombSite C) :
    combGreen C μ CombSite.root x = 0 := by
  have h₀ : ∀ ω : ℕ → W9,
      siteChainFrom C CombSite.root ω 0 = CombSite.root := by
    intro ω
    simp [siteChainFrom, combSiteAction, walkPos]
  have h : ∀ (ω : ℕ → W9) (t : ℕ),
      ¬(∀ s ≤ t, siteChainFrom C CombSite.root ω s ≠ CombSite.root) := by
    intro ω t ht
    exact ht 0 (Nat.zero_le _) (h₀ ω)
  simp [combGreen, h]

private theorem basic_resistance_comparison {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (x y : CombSite C) (R : ℝ)
    (hR : IsLeast (basicRayleigh (combDirichlet C μ) x y) R) :
    (combDist x y : ℝ) / μ.secondMoment ≤ R ∧ R ≤ (combDist x y : ℝ) / μ.eta := by
  have hu := basic_unit_resistance C x y
  have hm := basic_moment_pos μ
  have he := basic_eta_pos μ
  have hd : 0 ≤ (combDist x y : ℝ) := Nat.cast_nonneg _
  have hupper : R ≤ (combDist x y : ℝ) / μ.eta := by
    apply hR.2
    intro f
    calc
      (f x - f y) ^ 2 ≤ (combDist x y : ℝ) * combUnitDirichlet C f := hu.1 f
      _ = ((combDist x y : ℝ) / μ.eta) * (μ.eta * combUnitDirichlet C f) := by
        rw [← mul_assoc, div_mul_cancel₀ _ he.ne']
      _ ≤ ((combDist x y : ℝ) / μ.eta) * combDirichlet C μ f :=
        mul_le_mul_of_nonneg_left (comb_dirichlet_comparison C μ f).1
          (div_nonneg hd he.le)
  have hnon : 0 ≤ R := by
    by_contra h
    have hneg : R < 0 := lt_of_not_ge h
    let f : CombSite C →₀ ℝ := Finsupp.single CombSite.root 1
    have hE : 0 < combUnitDirichlet C f := by
      let p : CombSite C × CombSite C := (CombSite.root, .spine 1)
      have hp : basicEdgeCost C f p = 1 := by
        simp [basicEdgeCost, f, p, CombSite.root, combDist]
      have hs := (basic_edge_summable C f).le_tsum p
        (fun q _ => basic_edge_nonneg C f q)
      rw [hp] at hs
      change 0 < (1 / 2 : ℝ) * ∑' q, basicEdgeCost C f q
      exact mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one hs)
    have hE' : 0 < combDirichlet C μ f :=
      lt_of_lt_of_le (mul_pos he hE) (comb_dirichlet_comparison C μ f).1
    exact (not_lt_of_ge ((sq_nonneg (f x - f y)).trans (hR.1 f)))
      (mul_neg_of_neg_of_pos hneg hE')
  refine ⟨(div_le_iff₀ hm).mpr ?_, hupper⟩
  apply hu.2
  intro f
  calc
    (f x - f y) ^ 2 ≤ R * combDirichlet C μ f := hR.1 f
    _ ≤ R * (μ.secondMoment * combUnitDirichlet C f) :=
      mul_le_mul_of_nonneg_left (comb_dirichlet_comparison C μ f).2 hnon
    _ = R * μ.secondMoment * combUnitDirichlet C f := by ring

private theorem basic_root_dist_pos {ι : Type} [DecidableEq ι] (C : Comb ι)
    (x : CombSite C) (hx : x ≠ CombSite.root) :
    0 < (combDist CombSite.root x : ℝ) := by
  have h : 0 < combDist CombSite.root x := by
    apply Nat.pos_of_ne_zero
    intro he
    exact hx (basic_dist_zero C _ _ he).symm
  exact_mod_cast h

/-- Lemma 3.1(c): Green function bounds `dist(0,y)/M₂ ≤ G_0(y,y) ≤ dist(0,y)/η`,
`G_0(y,y') ≤ G_0(y',y')`, and hitting probability `P_y(visit z before 0) = G_0(y,z)/G_0(z,z)
≥ 1 - M₂ dist(y,z) / (η dist(0,z))`. -/
theorem lem_basic_c {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (y y' z : CombSite C)
    (hy : y ≠ CombSite.root) (hz : z ≠ CombSite.root) :
    (combDist CombSite.root y : ℝ) / μ.secondMoment ≤ combGreen C μ y y ∧
    combGreen C μ y y ≤ (combDist CombSite.root y : ℝ) / μ.eta ∧
    combGreen C μ y y' ≤ combGreen C μ y' y' ∧
    (pathMeasure μ).real {ω | ∃ t, siteChainFrom C y ω t = z ∧
        ∀ s ≤ t, siteChainFrom C y ω s ≠ CombSite.root} =
      combGreen C μ y z / combGreen C μ z z ∧
    1 - μ.secondMoment * (combDist y z : ℝ) / (μ.eta * (combDist CombSite.root z : ℝ)) ≤
      combGreen C μ y z / combGreen C μ z z := by
  obtain ⟨hsym, hmax, hhit, hres⟩ :=
    basic_green_principle C μ (lem_basic_a C μ).1
  have hcomp := fun x w =>
    basic_resistance_comparison C μ x w _ (hres x w)
  have hdiag : ∀ x : CombSite C,
      (combDist CombSite.root x : ℝ) / μ.secondMoment ≤ combGreen C μ x x ∧
      combGreen C μ x x ≤ (combDist CombSite.root x : ℝ) / μ.eta := by
    intro x
    have h := hcomp CombSite.root x
    simpa only [basic_green_root, zero_add, mul_zero, sub_zero] using h
  refine ⟨(hdiag y).1, (hdiag y).2, hmax y y', hhit y z hy hz, ?_⟩
  have hm := basic_moment_pos μ
  have he := basic_eta_pos μ
  have hd := basic_root_dist_pos C z hz
  have hl : 0 < (combDist CombSite.root z : ℝ) / μ.secondMoment := div_pos hd hm
  have hg : 0 < combGreen C μ z z := lt_of_lt_of_le hl (hdiag z).1
  have hzy : combGreen C μ y z ≤ combGreen C μ y y := by
    rw [hsym y z]
    exact hmax z y
  have hdiff : combGreen C μ z z - combGreen C μ y z ≤
      (combDist y z : ℝ) / μ.eta := by
    have hu := (hcomp y z).2
    linarith
  have hr : (combGreen C μ z z - combGreen C μ y z) / combGreen C μ z z ≤
      ((combDist y z : ℝ) / μ.eta) /
        ((combDist CombSite.root z : ℝ) / μ.secondMoment) :=
    div_le_div₀ (div_nonneg (Nat.cast_nonneg _) he.le) hdiff hl (hdiag z).1
  have heq : ((combDist y z : ℝ) / μ.eta) /
        ((combDist CombSite.root z : ℝ) / μ.secondMoment) =
      μ.secondMoment * (combDist y z : ℝ) /
        (μ.eta * (combDist CombSite.root z : ℝ)) := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rw [heq, sub_div, div_self hg.ne'] at hr
  linarith

end LiouvilleRegularCovers
