-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiouvilleRegularCovers.Defs
public import LiouvilleRegularCovers.Proofs.LineConductance
public import LiouvilleRegularCovers.Proofs.CombBasic

@[expose] public noncomputable section

open scoped BigOperators Classical
open MeasureTheory Filter Topology

namespace LiouvilleRegularCovers

private theorem hit_eta_pos (μ : ExpTailSymmetricLaw) : 0 < μ.eta := by
  unfold ExpTailSymmetricLaw.eta
  apply lt_min (μ.pos 1)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 9)).Nonempty)
    (fun i => μ.prob (FreeInvolutions.gen i))
  first
  | rw [hi]; exact μ.pos _
  | rw [← hi]; exact μ.pos _

private theorem hit_eta_le (μ : ExpTailSymmetricLaw) (i : Fin 9) :
    μ.eta ≤ μ.prob (FreeInvolutions.gen i) := by
  unfold ExpTailSymmetricLaw.eta
  exact le_trans (min_le_right _ _)
    (Finset.inf'_le _ (Finset.mem_univ i))

private theorem hit_secondMoment_nonneg (μ : ExpTailSymmetricLaw) :
    0 ≤ μ.secondMoment := by
  unfold ExpTailSymmetricLaw.secondMoment
  exact tsum_nonneg fun γ => mul_nonneg (μ.pos γ).le (sq_nonneg _)

private theorem hit_lineH_error (c : Colour) (μ : ExpTailSymmetricLaw) (k : ℤ) :
    |lineH c μ k - (k : ℝ)| = |lineB c μ| := by
  unfold lineH
  rw [add_sub_cancel_left, abs_mul, abs_zpow]
  simp

private theorem hit_lineH_diff_bound (c : Colour) (μ : ExpTailSymmetricLaw)
    (k k' : ℤ) :
    |lineH c μ k' - lineH c μ k| ≤
      |(k' : ℝ) - (k : ℝ)| + 2 * |lineB c μ| := by
  calc
    |lineH c μ k' - lineH c μ k| =
        |((lineH c μ k' - (k' : ℝ)) + ((k' : ℝ) - (k : ℝ))) -
          (lineH c μ k - (k : ℝ))| := by ring_nf
    _ ≤ |(lineH c μ k' - (k' : ℝ)) + ((k' : ℝ) - (k : ℝ))| +
          |lineH c μ k - (k : ℝ)| := abs_sub _ _
    _ ≤ (|lineH c μ k' - (k' : ℝ)| + |(k' : ℝ) - (k : ℝ)|) +
          |lineH c μ k - (k : ℝ)| :=
      add_le_add_left (abs_add_le _ _) _
    _ = _ := by
      rw [hit_lineH_error, hit_lineH_error]
      ring

private theorem hit_lineH_word_bound (c : Colour) (μ : ExpTailSymmetricLaw)
    (γ : W9) (k : ℤ) :
    |lineH c μ (lineAction c γ k) - lineH c μ k| ≤
      (γ.wordLength : ℝ) + 2 * |lineB c μ| := by
  apply (hit_lineH_diff_bound c μ k (lineAction c γ k)).trans
  apply add_le_add_left
  have h := lineAction_dist_le c γ k
  exact_mod_cast h

private theorem hit_lineH_endpoint (c : Colour) (μ : ExpTailSymmetricLaw)
    (d : ℕ) :
    |(lineH c μ (d : ℤ) - lineH c μ 0) - (d : ℝ)| ≤
      2 * |lineB c μ| := by
  have h₁ := hit_lineH_error c μ (d : ℤ)
  have h₂ := hit_lineH_error c μ 0
  simp only [Int.cast_natCast, Int.cast_zero, sub_zero] at h₁ h₂
  calc
    _ = |(lineH c μ (d : ℤ) - (d : ℝ)) - lineH c μ 0| := by
      ring_nf
    _ ≤ |lineH c μ (d : ℤ) - (d : ℝ)| + |lineH c μ 0| := abs_sub _ _
    _ = _ := by rw [h₁, h₂, two_mul]

private def hitDepth {ι : Type} [DecidableEq ι] {C : Comb ι} (j : ι) :
    CombSite C → ℕ
  | .spine _ => 0
  | .tooth i k _ _ => if i = j then k else 0

private theorem hitDepth_tooth {ι : Type} [DecidableEq ι] {C : Comb ι}
    (j : ι) (k : ℕ) (hk : 1 ≤ k) (hl : k ≤ C.len j) :
    hitDepth j (CombSite.tooth (C := C) j k hk hl) = k := by
  simp [hitDepth]

private theorem hitDepth_le {ι : Type} [DecidableEq ι] {C : Comb ι}
    (j : ι) (y : CombSite C) : hitDepth j y ≤ C.len j := by
  cases y with
  | spine z => simp [hitDepth]
  | tooth i k hk hl =>
    by_cases h : i = j
    · subst i
      simpa [hitDepth] using hl
    · simp [hitDepth, h]

private theorem hitDepth_pos {ι : Type} [DecidableEq ι] {C : Comb ι}
    (j : ι) (y : CombSite C) (h : 0 < hitDepth j y) :
    ∃ k hk hl, y = CombSite.tooth j k hk hl := by
  cases y with
  | spine z => simp [hitDepth] at h
  | tooth i k hk hl =>
    by_cases hij : i = j
    · subst i
      exact ⟨k, hk, hl, rfl⟩
    · simp [hitDepth, hij] at h

private theorem hit_mem_iff {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (r : ℕ) (hr : r < C.len j) (y : CombSite C) :
    y ∈ tipBall C j r ↔ C.len j - r ≤ hitDepth j y := by
  constructor
  · rintro ⟨k, hk, hl, rfl, h⟩
    rw [hitDepth_tooth]
    omega
  · intro h
    obtain ⟨k, hk, hl, rfl⟩ :=
      hitDepth_pos j y (by omega)
    rw [hitDepth_tooth] at h
    exact ⟨k, hk, hl, rfl, by omega⟩

private theorem hit_root_not_mem {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (r : ℕ) :
    CombSite.root ∉ tipBall C j r := by
  rintro ⟨k, hk, hl, h, _⟩
  cases h

private theorem hit_tip_mem {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (r : ℕ) :
    CombSite.tip j ∈ tipBall C j r := by
  refine ⟨C.len j, ?_, le_rfl, rfl, by omega⟩
  have := C.len_ge_three j
  omega

private def hitPhi {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (j : ι) (y : CombSite C) : ℝ :=
  if 0 < hitDepth j y then
    lineH (C.colour j) μ (hitDepth j y : ℤ)
  else 0

private theorem hitPhi_root {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (j : ι) :
    hitPhi C μ j CombSite.root = 0 := by
  simp [hitPhi, hitDepth, CombSite.root]

private theorem hitPhi_tooth {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (j : ι) (k : ℕ)
    (hk : 1 ≤ k) (hl : k ≤ C.len j) :
    hitPhi C μ j (.tooth j k hk hl) =
      lineH (C.colour j) μ (k : ℤ) := by
  simp [hitPhi, hitDepth, show 0 < k by omega]

private theorem hitPhi_bound {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (j : ι) (y : CombSite C) :
    |hitPhi C μ j y| ≤ (C.len j : ℝ) + |lineB (C.colour j) μ| := by
  unfold hitPhi
  split
  · have h := hit_lineH_error (C.colour j) μ (hitDepth j y : ℤ)
    rw [Int.cast_natCast] at h
    have hd : (hitDepth j y : ℝ) ≤ (C.len j : ℝ) := by
      exact_mod_cast hitDepth_le j y
    calc
      _ = |(lineH (C.colour j) μ (hitDepth j y : ℤ) -
          (hitDepth j y : ℝ)) + (hitDepth j y : ℝ)| := by
        rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by
        rw [h, abs_of_nonneg (show (0 : ℝ) ≤ (hitDepth j y : ℝ) from
          Nat.cast_nonneg _)]
        linarith
  · rw [abs_zero]
    positivity

private theorem hitPhi_ball {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (j : ι) (r : ℕ) (y : CombSite C)
    (hy : y ∈ tipBall C j r) :
    |hitPhi C μ j y - (C.len j : ℝ)| ≤
      (r : ℝ) + |lineB (C.colour j) μ| := by
  obtain ⟨k, hk, hl, rfl, hkr⟩ := hy
  rw [hitPhi_tooth]
  have h := hit_lineH_error (C.colour j) μ (k : ℤ)
  rw [Int.cast_natCast] at h
  have hkl : (k : ℝ) ≤ (C.len j : ℝ) := by exact_mod_cast hl
  have hlr : (C.len j : ℝ) ≤ (k : ℝ) + (r : ℝ) := by
    exact_mod_cast (show C.len j ≤ k + r by omega)
  calc
    _ = |(lineH (C.colour j) μ (k : ℤ) - (k : ℝ)) +
          ((k : ℝ) - (C.len j : ℝ))| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      rw [h, abs_of_nonpos (sub_nonpos.mpr hkl)]
      linarith

private theorem hit_swapOdd_dist (l k : ℕ) :
    toothSwapOdd l k ≤ k + 1 ∧ k ≤ toothSwapOdd l k + 1 := by
  unfold toothSwapOdd
  split_ifs <;> omega

private theorem hit_swapEven_dist (l k : ℕ) :
    toothSwapEven l k ≤ k + 1 ∧ k ≤ toothSwapEven l k + 1 := by
  unfold toothSwapEven
  split_ifs <;> omega

private theorem hit_swapOdd_line (l k : ℕ) (hk : 1 < k) (hl : k < l) :
    (toothSwapOdd l k : ℤ) = swapOddEven (k : ℤ) := by
  unfold toothSwapOdd swapOddEven
  simp only [Int.even_iff]
  split_ifs <;> omega

private theorem hit_swapEven_line (l k : ℕ) (hk : 1 < k) (hl : k < l) :
    (toothSwapEven l k : ℤ) = swapEvenOdd (k : ℤ) := by
  unfold toothSwapEven swapEvenOdd
  simp only [Int.even_iff]
  split_ifs <;> omega

set_option maxHeartbeats 800000 in
private theorem hitDepth_gen {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (i : Fin 9) (y : CombSite C) :
    hitDepth j (combGenSiteFun C i y) ≤ hitDepth j y + 1 ∧
    hitDepth j y ≤ hitDepth j (combGenSiteFun C i y) + 1 := by
  cases y with
  | spine z =>
    fin_cases i <;> simp [combGenSiteFun, hitDepth] <;>
      split_ifs <;> (try simp [hitDepth]) <;> split_ifs <;> omega
  | tooth a k hk hl =>
    have ho := hit_swapOdd_dist (C.len a) k
    have he := hit_swapEven_dist (C.len a) k
    fin_cases i <;>
      simp [combGenSiteFun, hitDepth] <;>
      split_ifs <;> simp_all [hitDepth] <;> omega

set_option maxHeartbeats 800000 in
private theorem hit_gen_interior {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (i : Fin 9) (k : ℕ) (hk : 1 ≤ k) (hl : k ≤ C.len j)
    (hk' : 1 < k) (hl' : k < C.len j) :
    ∃ k' hk₁ hk₂,
      combGenSiteFun C i (.tooth j k hk hl) = .tooth j k' hk₁ hk₂ ∧
      (k' : ℤ) = lineGenFun (C.colour j) i (k : ℤ) := by
  have ho := hit_swapOdd_line (C.len j) k hk' hl'
  have he := hit_swapEven_line (C.len j) k hk' hl'
  have hn : k ≠ 1 := by omega
  cases hc : C.colour j <;> fin_cases i <;>
    simp only [combGenSiteFun, lineGenFun, hc, hn, if_true, if_false,
      reduceCtorEq] <;>
    first
    | exact ⟨toothSwapOdd (C.len j) k, toothSwapOdd_ge_one hk,
        toothSwapOdd_le hl, rfl, ho⟩
    | exact ⟨toothSwapEven (C.len j) k, toothSwapEven_ge_one hk,
        toothSwapEven_le hk hl, rfl, he⟩
    | exact ⟨k, hk, hl, rfl, rfl⟩

private theorem hitDepth_list {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (w : List (Fin 9)) (y : CombSite C) :
    hitDepth j ((w.map (combGenPerm C)).prod y) ≤ hitDepth j y + w.length ∧
    hitDepth j y ≤ hitDepth j ((w.map (combGenPerm C)).prod y) + w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have h := hitDepth_gen C j i ((w.map (combGenPerm C)).prod y)
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      List.length_cons]
    change hitDepth j (combGenSiteFun C i ((w.map (combGenPerm C)).prod y)) ≤
        hitDepth j y + (w.length + 1) ∧
      hitDepth j y ≤
        hitDepth j (combGenSiteFun C i ((w.map (combGenPerm C)).prod y)) +
          (w.length + 1)
    omega

private theorem hitDepth_action {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (γ : W9) (y : CombSite C) :
    hitDepth j (combSiteAction C γ y) ≤ hitDepth j y + γ.wordLength ∧
    hitDepth j y ≤ hitDepth j (combSiteAction C γ y) + γ.wordLength := by
  exact hitDepth_list C j γ.word y

private theorem hit_list_interior {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (w : List (Fin 9)) (k : ℕ) (hk : 1 ≤ k) (hl : k ≤ C.len j)
    (hw₁ : w.length < k) (hw₂ : w.length < C.len j - k) :
    ∃ k' hk₁ hk₂,
      (w.map (combGenPerm C)).prod (.tooth j k hk hl) =
        .tooth j k' hk₁ hk₂ ∧
      (k' : ℤ) = (w.map (lineGenPerm (C.colour j))).prod (k : ℤ) := by
  induction w with
  | nil =>
    exact ⟨k, hk, hl, by simp, by simp⟩
  | cons i w ih =>
    simp only [List.length_cons] at hw₁ hw₂
    obtain ⟨m, hm, hm', hcomb, hline⟩ :=
      ih (by omega) (by omega)
    have hd := hitDepth_list C j w (.tooth j k hk hl)
    rw [hcomb, hitDepth_tooth, hitDepth_tooth] at hd
    obtain ⟨k', hk₁, hk₂, h₁, h₂⟩ :=
      hit_gen_interior C j i m hm hm' (by omega) (by omega)
    refine ⟨k', hk₁, hk₂, ?_, ?_⟩
    · simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, hcomb]
      exact h₁
    · simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
      rw [← hline]
      exact h₂

private theorem hit_action_interior {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (γ : W9) (k : ℕ) (hk : 1 ≤ k) (hl : k ≤ C.len j)
    (hγ : γ.wordLength < min k (C.len j - k)) :
    ∃ k' hk₁ hk₂,
      combSiteAction C γ (.tooth j k hk hl) = .tooth j k' hk₁ hk₂ ∧
      (k' : ℤ) = lineAction (C.colour j) γ (k : ℤ) := by
  exact hit_list_interior C j γ.word k hk hl
    (lt_min_iff.mp hγ).1 (lt_min_iff.mp hγ).2

private theorem hitPhi_interior {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (j : ι) (γ : W9)
    (k : ℕ) (hk : 1 ≤ k) (hl : k ≤ C.len j)
    (hγ : γ.wordLength < min k (C.len j - k)) :
    hitPhi C μ j (combSiteAction C γ (.tooth j k hk hl)) =
      lineH (C.colour j) μ (lineAction (C.colour j) γ (k : ℤ)) := by
  obtain ⟨k', hk₁, hk₂, h₁, h₂⟩ :=
    hit_action_interior C j γ k hk hl hγ
  rw [h₁, hitPhi_tooth, h₂]

private theorem hitPhi_depth_error {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (j : ι) (y : CombSite C) :
    |hitPhi C μ j y - (hitDepth j y : ℝ)| ≤ |lineB (C.colour j) μ| := by
  by_cases h : 0 < hitDepth j y
  · unfold hitPhi
    rw [if_pos h]
    have he := hit_lineH_error (C.colour j) μ (hitDepth j y : ℤ)
    rw [Int.cast_natCast] at he
    exact he.le
  · have hz : hitDepth j y = 0 := by omega
    simp [hitPhi, hz, abs_nonneg]

private theorem hitPhi_action_bound {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (j : ι) (γ : W9) (y : CombSite C) :
    |hitPhi C μ j (combSiteAction C γ y) - hitPhi C μ j y| ≤
      (γ.wordLength : ℝ) + 2 * |lineB (C.colour j) μ| := by
  let z := combSiteAction C γ y
  have hd := hitDepth_action C j γ y
  have hd₁ : (hitDepth j z : ℝ) ≤
      (hitDepth j y : ℝ) + (γ.wordLength : ℝ) := by
    exact_mod_cast hd.1
  have hd₂ : (hitDepth j y : ℝ) ≤
      (hitDepth j z : ℝ) + (γ.wordLength : ℝ) := by
    exact_mod_cast hd.2
  have hy := abs_le.mp (hitPhi_depth_error C μ j y)
  have hz := abs_le.mp (hitPhi_depth_error C μ j z)
  change |hitPhi C μ j z - hitPhi C μ j y| ≤ _
  apply abs_le.mpr
  constructor <;> linarith

private theorem hitPhi_off_tooth {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (j : ι) (γ : W9) (y : CombSite C)
    (hy : hitDepth j y = 0) :
    |hitPhi C μ j (combSiteAction C γ y)| ≤
      (γ.wordLength : ℝ) + |lineB (C.colour j) μ| := by
  have hd := (hitDepth_action C j γ y).1
  rw [hy, zero_add] at hd
  have hd' : (hitDepth j (combSiteAction C γ y) : ℝ) ≤
      (γ.wordLength : ℝ) := by exact_mod_cast hd
  have he := abs_le.mp (hitPhi_depth_error C μ j (combSiteAction C γ y))
  have hn : 0 ≤ (hitDepth j (combSiteAction C γ y) : ℝ) :=
    Nat.cast_nonneg _
  apply abs_le.mpr
  constructor <;> linarith

private theorem hitPhi_summable {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (j : ι) (y : CombSite C) :
    Summable (fun γ : W9 =>
      μ.prob γ * hitPhi C μ j (combSiteAction C γ y)) := by
  apply Summable.of_norm_bounded
    (μ.summable_prob.mul_right ((C.len j : ℝ) + |lineB (C.colour j) μ|))
  intro γ
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (μ.pos γ)]
  exact mul_le_mul_of_nonneg_left (hitPhi_bound C μ j _) (μ.pos γ).le

private theorem hit_first_summable (μ : ExpTailSymmetricLaw) :
    Summable (fun γ : W9 => μ.prob γ * (γ.wordLength : ℝ)) := by
  obtain ⟨a, ha, hs⟩ := μ.exp_moment
  apply Summable.of_nonneg_of_le
    (fun γ => mul_nonneg (μ.pos γ).le (Nat.cast_nonneg _)) _
    (hs.mul_left a⁻¹)
  intro γ
  have h := Real.add_one_le_exp (a * (γ.wordLength : ℝ))
  have h' : (γ.wordLength : ℝ) ≤
      a⁻¹ * Real.exp (a * (γ.wordLength : ℝ)) := by
    rw [← div_eq_inv_mul, le_div_iff₀ ha]
    linarith
  calc
    _ ≤ μ.prob γ * (a⁻¹ * Real.exp (a * (γ.wordLength : ℝ))) :=
      mul_le_mul_of_nonneg_left h' (μ.pos γ).le
    _ = _ := by ring

private theorem hit_weight_summable (μ : ExpTailSymmetricLaw) (B : ℝ) :
    Summable (fun γ : W9 => μ.prob γ * ((γ.wordLength : ℝ) + B)) := by
  simpa only [mul_add] using
    (hit_first_summable μ).add (μ.summable_prob.mul_right B)

private theorem hit_lineH_action_summable (c : Colour) (μ : ExpTailSymmetricLaw)
    (k : ℤ) :
    Summable (fun γ : W9 => μ.prob γ * lineH c μ (lineAction c γ k)) := by
  apply Summable.of_norm_bounded
    (hit_weight_summable μ (2 * |lineB c μ| + |lineH c μ k|))
  intro γ
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (μ.pos γ)]
  apply mul_le_mul_of_nonneg_left _ (μ.pos γ).le
  calc
    _ = |(lineH c μ (lineAction c γ k) - lineH c μ k) +
        lineH c μ k| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      have h := hit_lineH_word_bound c μ γ k
      linarith

private theorem hit_exp_tail (μ : ExpTailSymmetricLaw) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧
      ∀ n : ℕ,
        (∑' γ : W9, if n ≤ γ.wordLength then
          μ.prob γ * ((γ.wordLength : ℝ) + B) else 0) ≤
          K * Real.exp (-b * (n : ℝ)) := by
  obtain ⟨a, ha, hs⟩ := μ.exp_moment
  let b := a / 2
  have hb : 0 < b := by unfold b; positivity
  have hab : a = b + b := by unfold b; ring
  let M := ∑' γ : W9, Real.exp (a * (γ.wordLength : ℝ)) * μ.prob γ
  have hM : 0 ≤ M := by
    exact tsum_nonneg fun γ =>
      mul_nonneg (Real.exp_pos _).le (μ.pos γ).le
  let A := b⁻¹ + B
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A * (M + 1), b, by positivity, hb, ?_⟩
  intro n
  have hmajor (γ : W9) :
      (if n ≤ γ.wordLength then μ.prob γ * ((γ.wordLength : ℝ) + B) else 0) ≤
        (A * Real.exp (-b * (n : ℝ))) *
          (Real.exp (a * (γ.wordLength : ℝ)) * μ.prob γ) := by
    split
    next hn =>
      have hn' : (n : ℝ) ≤ (γ.wordLength : ℝ) := by exact_mod_cast hn
      have he := Real.add_one_le_exp (b * (γ.wordLength : ℝ))
      have hx : (γ.wordLength : ℝ) ≤
          b⁻¹ * Real.exp (b * (γ.wordLength : ℝ)) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hb]
        linarith
      have he' : 1 ≤ Real.exp (b * (γ.wordLength : ℝ)) := by
        exact Real.one_le_exp_iff.mpr (mul_nonneg hb.le (Nat.cast_nonneg _))
      have hsmall : (γ.wordLength : ℝ) + B ≤
          A * Real.exp (b * (γ.wordLength : ℝ)) := by
        unfold A
        rw [add_mul]
        have := mul_le_mul_of_nonneg_left he' hB
        linarith
      have hexp : Real.exp (b * (γ.wordLength : ℝ)) ≤
          Real.exp (-b * (n : ℝ)) * Real.exp (a * (γ.wordLength : ℝ)) := by
        rw [← Real.exp_add, Real.exp_le_exp, hab]
        nlinarith
      calc
        _ ≤ μ.prob γ * (A * Real.exp (b * (γ.wordLength : ℝ))) :=
          mul_le_mul_of_nonneg_left hsmall (μ.pos γ).le
        _ ≤ μ.prob γ * (A *
            (Real.exp (-b * (n : ℝ)) * Real.exp (a * (γ.wordLength : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp hA.le) (μ.pos γ).le
        _ = _ := by ring
    next =>
      exact mul_nonneg (mul_nonneg hA.le (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (μ.pos γ).le)
  have hnonneg (γ : W9) :
      0 ≤ (if n ≤ γ.wordLength then
        μ.prob γ * ((γ.wordLength : ℝ) + B) else 0) := by
    split
    · exact mul_nonneg (μ.pos γ).le (add_nonneg (Nat.cast_nonneg _) hB)
    · exact le_rfl
  have hs' := hs.mul_left (A * Real.exp (-b * (n : ℝ)))
  have ht := Summable.of_nonneg_of_le hnonneg hmajor hs'
  calc
    _ ≤ ∑' γ : W9, (A * Real.exp (-b * (n : ℝ))) *
        (Real.exp (a * (γ.wordLength : ℝ)) * μ.prob γ) :=
      ht.tsum_le_tsum hmajor hs'
    _ = (A * Real.exp (-b * (n : ℝ))) * M := by
      rw [tsum_mul_left]
    _ ≤ A * (M + 1) * Real.exp (-b * (n : ℝ)) := by
      have hp := mul_pos hA (Real.exp_pos (-b * (n : ℝ)))
      linarith

private def hitError {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (j : ι) (y : CombSite C) : ℝ :=
  (∑' γ : W9, μ.prob γ * hitPhi C μ j (combSiteAction C γ y)) -
    hitPhi C μ j y

private theorem hit_line_push (c : Colour) (μ : ExpTailSymmetricLaw)
    (k : ℤ) (H : ℤ → ℝ)
    (hH : Summable (fun γ : W9 => μ.prob γ * H (lineAction c γ k))) :
    ∑' γ : W9, μ.prob γ * H (lineAction c γ k) =
      ∑' z : ℤ, lineP c μ k z * H z := by
  let f : W9 → ℤ → ℝ := fun γ z =>
    if lineAction c γ k = z then μ.prob γ * H z else 0
  have hf (γ : W9) :
      Summable (fun z : ℤ => ‖f γ z‖) := by
    apply summable_of_ne_finset_zero (s := {lineAction c γ k})
    intro z hz
    have h : lineAction c γ k ≠ z := by
      simpa [eq_comm] using hz
    simp [f, h]
  have hsum (γ : W9) :
      ∑' z : ℤ, ‖f γ z‖ = ‖μ.prob γ * H (lineAction c γ k)‖ := by
    rw [tsum_eq_single (lineAction c γ k)]
    · simp [f]
    · intro z hz
      simp [f, Ne.symm hz]
  have hs : Summable (fun p : W9 × ℤ => ‖f p.1 p.2‖) := by
    rw [summable_prod_of_nonneg (fun p => norm_nonneg _)]
    refine ⟨hf, ?_⟩
    simp_rw [hsum]
    exact hH.norm
  have hs' : Summable (fun p : W9 × ℤ => f p.1 p.2) :=
    hs.of_norm
  have hrow (γ : W9) :
      ∑' z : ℤ, f γ z = μ.prob γ * H (lineAction c γ k) := by
    rw [tsum_eq_single (lineAction c γ k)]
    · simp [f]
    · intro z hz
      simp [f, Ne.symm hz]
  have hcol (z : ℤ) :
      ∑' γ : W9, f γ z = lineP c μ k z * H z := by
    unfold lineP
    rw [← tsum_mul_right]
    apply tsum_congr
    intro γ
    simp [f, ite_mul]
  calc
    _ = ∑' γ : W9, ∑' z : ℤ, f γ z := by simp_rw [hrow]
    _ = ∑' z : ℤ, ∑' γ : W9, f γ z := by
      symm
      exact hs'.tsum_comm
    _ = ∑' z : ℤ, lineP c μ k z * H z := by simp_rw [hcol]

private theorem hit_lineH_action_harmonic (c : Colour) (μ : ExpTailSymmetricLaw)
    (k : ℤ) :
    ∑' γ : W9, μ.prob γ * lineH c μ (lineAction c γ k) =
      lineH c μ k := by
  rw [hit_line_push c μ k (lineH c μ) (hit_lineH_action_summable c μ k)]
  exact (lineH_harmonic c μ k).2

private theorem hitError_tooth_bound {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (j : ι) (k : ℕ)
    (hk : 1 ≤ k) (hl : k ≤ C.len j) :
    |hitError C μ j (.tooth j k hk hl)| ≤
      2 * ∑' γ : W9, if min k (C.len j - k) ≤ γ.wordLength then
        μ.prob γ * ((γ.wordLength : ℝ) + 2 * |lineB (C.colour j) μ|)
      else 0 := by
  let y : CombSite C := .tooth j k hk hl
  let n := min k (C.len j - k)
  let c := C.colour j
  let F : W9 → ℝ := fun γ =>
    μ.prob γ * hitPhi C μ j (combSiteAction C γ y) -
      μ.prob γ * lineH c μ (lineAction c γ (k : ℤ))
  let G : W9 → ℝ := fun γ =>
    if n ≤ γ.wordLength then
      μ.prob γ * ((γ.wordLength : ℝ) + 2 * |lineB c μ|) else 0
  have hF : Summable F :=
    (hitPhi_summable C μ j y).sub (hit_lineH_action_summable c μ k)
  have hG : Summable G := by
    have hw := hit_weight_summable μ (2 * |lineB c μ|)
    apply Summable.of_nonneg_of_le _ _ hw
    · intro γ
      unfold G
      split
      · exact mul_nonneg (μ.pos γ).le (by positivity)
      · exact le_rfl
    · intro γ
      unfold G
      split
      · exact le_rfl
      · exact mul_nonneg (μ.pos γ).le (by positivity)
  have he : hitError C μ j y = ∑' γ : W9, F γ := by
    unfold hitError F
    rw [(hitPhi_summable C μ j y).tsum_sub
      (hit_lineH_action_summable c μ k)]
    rw [hit_lineH_action_harmonic]
    simp [y, hitPhi_tooth, c]
  have hbound (γ : W9) : ‖F γ‖ ≤ 2 * G γ := by
    rw [Real.norm_eq_abs]
    unfold F G
    by_cases h : n ≤ γ.wordLength
    · rw [if_pos h, ← mul_sub, abs_mul, abs_of_pos (μ.pos γ)]
      have h₁ := hitPhi_action_bound C μ j γ y
      have h₂ := hit_lineH_word_bound c μ γ (k : ℤ)
      have hy : hitPhi C μ j y = lineH c μ (k : ℤ) :=
        hitPhi_tooth C μ j k hk hl
      rw [hy] at h₁
      have h₃ :
          |hitPhi C μ j (combSiteAction C γ y) -
            lineH c μ (lineAction c γ (k : ℤ))| ≤
            2 * ((γ.wordLength : ℝ) + 2 * |lineB c μ|) := by
        have h₄ := abs_sub_le
          (hitPhi C μ j (combSiteAction C γ y))
          (lineH c μ (k : ℤ))
          (lineH c μ (lineAction c γ (k : ℤ)))
        rw [abs_sub_comm (lineH c μ (k : ℤ))] at h₄
        change |hitPhi C μ j (combSiteAction C γ y) -
          lineH c μ (k : ℤ)| ≤
          (γ.wordLength : ℝ) + 2 * |lineB c μ| at h₁
        linarith
      calc
        _ ≤ μ.prob γ * (2 * ((γ.wordLength : ℝ) + 2 * |lineB c μ|)) :=
          mul_le_mul_of_nonneg_left h₃ (μ.pos γ).le
        _ = _ := by ring
    · rw [if_neg h]
      have hi := hitPhi_interior C μ j γ k hk hl (lt_of_not_ge h)
      change hitPhi C μ j (combSiteAction C γ y) =
        lineH c μ (lineAction c γ (k : ℤ)) at hi
      rw [hi]
      simp
  change |hitError C μ j y| ≤ 2 * ∑' γ : W9, G γ
  rw [he, ← Real.norm_eq_abs, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hF.norm).trans
    (hF.norm.tsum_le_tsum hbound (hG.mul_left 2))

private theorem hitError_tooth_exp (μ : ExpTailSymmetricLaw) (c : Colour) :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧
      ∀ {ι : Type} [DecidableEq ι] (C : Comb ι) (j : ι),
        C.colour j = c →
        ∀ (k : ℕ) (hk : 1 ≤ k) (hl : k ≤ C.len j),
          |hitError C μ j (.tooth j k hk hl)| ≤
            K * Real.exp (-b * (min k (C.len j - k) : ℕ)) := by
  obtain ⟨K, b, hK, hb, htail⟩ :=
    hit_exp_tail μ (2 * |lineB c μ|) (by positivity)
  refine ⟨2 * K, b, by positivity, hb, ?_⟩
  intro ι _ C j hc k hk hl
  have h := hitError_tooth_bound C μ j k hk hl
  rw [hc] at h
  exact h.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (htail _) (by norm_num))

private theorem hit_root_distance {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (y : CombSite C) :
    (combDist CombSite.root y : ℝ) ≤
      (C.attach j : ℝ) +
        (combDist (CombSite.spine (C.attach j)) y : ℝ) := by
  have ha := C.attach_pos j
  cases y with
  | spine z =>
    simp only [CombSite.root, combDist]
    have h : (((0 : ℤ) - z).natAbs : ℤ) ≤
        C.attach j + ((C.attach j - z).natAbs : ℤ) := by omega
    have h' := (Int.cast_le (R := ℝ)).mpr h
    simpa only [Int.cast_add, Int.cast_natCast] using h'
  | tooth i k hk hl =>
    simp only [CombSite.root, combDist, Nat.cast_add]
    have hi := C.attach_pos i
    have h : (((0 : ℤ) - C.attach i).natAbs : ℝ) ≤
        (C.attach j : ℝ) + ((C.attach j - C.attach i).natAbs : ℝ) := by
      have h' : (((0 : ℤ) - C.attach i).natAbs : ℤ) ≤
          C.attach j + ((C.attach j - C.attach i).natAbs : ℤ) := by omega
      have h'' := (Int.cast_le (R := ℝ)).mpr h'
      simpa only [Int.cast_add, Int.cast_natCast] using h''
    linarith

private theorem hit_green_bound {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (j : ι)
    (x y : CombSite C) (hx : x ≠ CombSite.root) (hy : y ≠ CombSite.root) :
    combGreen C μ x y ≤
      ((C.attach j : ℝ) +
        (combDist (CombSite.spine (C.attach j)) y : ℝ)) / μ.eta := by
  have h₁ := (lem_basic_c C μ x y y hx hy).2.2.1
  have h₂ := (lem_basic_c C μ y y y hy hy).2.1
  exact h₁.trans (h₂.trans
    (div_le_div_of_nonneg_right (hit_root_distance C j y) (hit_eta_pos μ).le))

private theorem hit_exp_log_sq (b : ℝ) (hb : 0 < b) :
    ∃ l₀ : ℕ, ∀ (l r : ℕ), l₀ ≤ l →
      (Real.log (l : ℝ)) ^ 2 ≤ (r : ℝ) →
      Real.exp (-b * (r : ℝ)) ≤ 1 / (l : ℝ) ^ 2 := by
  obtain ⟨l₀, hl₀⟩ := exists_nat_gt (Real.exp (2 / b))
  refine ⟨l₀, ?_⟩
  intro l r hl hr
  have hl' : (l₀ : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hexp : Real.exp (2 / b) < (l : ℝ) := hl₀.trans_le hl'
  have hpos : 0 < (l : ℝ) := (Real.exp_pos _).trans hexp
  have hlog : 2 / b < Real.log (l : ℝ) := by
    apply Real.exp_lt_exp.mp
    rw [Real.exp_log hpos]
    exact hexp
  have hlog' : 2 < Real.log (l : ℝ) * b := (div_lt_iff₀ hb).mp hlog
  have hlog₀ : 0 ≤ Real.log (l : ℝ) :=
    (show 0 < 2 / b by positivity).le.trans hlog.le
  have hmul := mul_le_mul_of_nonneg_right hlog'.le hlog₀
  have hr' := mul_le_mul_of_nonneg_left hr hb.le
  have harg : -b * (r : ℝ) ≤ -(2 * Real.log (l : ℝ)) := by
    nlinarith
  calc
    _ ≤ Real.exp (-(2 * Real.log (l : ℝ))) := Real.exp_le_exp.mpr harg
    _ = 1 / (l : ℝ) ^ 2 := by
      rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hpos, sq, one_div]

private theorem hit_large_radius {l r : ℕ} (hl : 3 ≤ l) (hr : 4 * r ≤ l) :
    r < l ∧ 0 < l - r ∧ (3 : ℝ) * (l : ℝ) ≤ 4 * ((l - r : ℕ) : ℝ) := by
  refine ⟨by omega, by omega, ?_⟩
  exact_mod_cast (show 3 * l ≤ 4 * (l - r) by omega)

private theorem hit_prob_nonneg {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (j : ι) (r : ℕ) :
    0 ≤ (pathMeasure μ).real (excursionVisitsSet C (tipBall C j r)) := by
  exact ENNReal.toReal_nonneg

private theorem hit_attach_real {ι : Type} (C : Comb ι) (j : ι) :
    (1 : ℝ) ≤ (C.attach j : ℝ) := by
  exact_mod_cast C.attach_pos j

private theorem hit_length_real {ι : Type} (C : Comb ι) (j : ι) :
    (3 : ℝ) ≤ (C.len j : ℝ) := by
  exact_mod_cast C.len_ge_three j

private theorem hit_scalar_estimate
    (p D l r a K U e : ℝ)
    (hp : 0 ≤ p) (hD : 0 < D) (hl : 1 ≤ l)
    (hr : 0 ≤ r) (ha : 1 ≤ a)
    (hK : 0 < K) (hU : 0 < U)
    (he : e ≤ 1 / l ^ 2)
    (hupper : p ≤ U / l)
    (hbalance : |p * l - D| ≤ K * (e + p * (r + a))) :
    |p - D / l| ≤
      (K * (1 + U) / D) * (D / l) * ((r + a) / l) := by
  have hl₀ : 0 < l := by linarith
  have hs : 1 ≤ r + a := by linarith
  have hs₀ : 0 ≤ r + a := by linarith
  have he' : e ≤ (r + a) / l := by
    apply he.trans
    rw [div_le_div_iff₀ (sq_pos_of_pos hl₀) hl₀]
    have h₁ : l ≤ l ^ 2 := by nlinarith
    have h₂ := mul_le_mul_of_nonneg_right hs (sq_nonneg l)
    linarith
  have hp' : p * (r + a) ≤ U / l * (r + a) :=
    mul_le_mul_of_nonneg_right hupper hs₀
  have hb : |p * l - D| ≤ K * ((1 + U) * ((r + a) / l)) := by
    apply hbalance.trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    calc
      _ ≤ (r + a) / l + U / l * (r + a) := add_le_add he' hp'
      _ = _ := by ring
  calc
    |p - D / l| = |(p * l - D) / l| := by
      congr 1
      field_simp
    _ = |p * l - D| / l := by rw [abs_div, abs_of_pos hl₀]
    _ ≤ K * ((1 + U) * ((r + a) / l)) / l :=
      div_le_div_of_nonneg_right hb hl₀.le
    _ = _ := by
      field_simp
      <;> ring

private theorem hit_scalar_absorb
    (p D l s K e : ℝ)
    (hp : 0 ≤ p) (hD : 0 < D) (hl : 1 ≤ l)
    (hs : 1 ≤ s) (hK : 0 < K)
    (he : e ≤ 1 / l ^ 2)
    (hsmall : K * s ≤ l / 2)
    (hbalance : |p * l - D| ≤ K * (e + p * s)) :
    p ≤ (2 * (D + K)) / l := by
  have hl₀ : 0 < l := by linarith
  have he₁ : e ≤ 1 := by
    apply he.trans
    rw [div_le_iff₀ (sq_pos_of_pos hl₀)]
    nlinarith
  have h₁ := (le_abs_self (p * l - D)).trans hbalance
  have h₂ := mul_le_mul_of_nonneg_left hsmall hp
  have h₃ := mul_le_mul_of_nonneg_left he₁ hK.le
  rw [le_div_iff₀ hl₀]
  nlinarith

private theorem hit_scalar_large
    (p D l s K U : ℝ)
    (hp : 0 ≤ p) (hD : 0 < D) (hl : 0 < l)
    (hK : 0 < K) (hU : 0 < U)
    (hlarge : l / 2 ≤ K * s)
    (hupper : p ≤ U / l) :
    |p - D / l| ≤
      (2 * K * (U + D) / D) * (D / l) * (s / l) := by
  have h₁ : 1 ≤ 2 * K * (s / l) := by
    rw [← mul_div_assoc, le_div_iff₀ hl]
    linarith
  have h₂ : 0 ≤ (U + D) / l := by positivity
  calc
    _ ≤ |p| + |D / l| := abs_sub _ _
    _ = p + D / l := by rw [abs_of_nonneg hp, abs_of_pos (by positivity)]
    _ ≤ U / l + D / l := add_le_add_left hupper _
    _ = (U + D) / l := by ring
    _ ≤ (U + D) / l * (2 * K * (s / l)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁ h₂
    _ = _ := by
      field_simp
      <;> ring

private def hitTooth {ι : Type} (C : Comb ι) (j : ι) : Finset (CombSite C) :=
  Finset.univ.image (fun k : Fin (C.len j) =>
    CombSite.tooth j (k.val + 1) (by omega) k.isLt)

private theorem hitTooth_mem {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (y : CombSite C) :
    y ∈ hitTooth C j ↔ 0 < hitDepth j y := by
  constructor
  · intro hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    rw [hitDepth_tooth]
    omega
  · intro hy
    obtain ⟨k, hk, hl, rfl⟩ := hitDepth_pos j y hy
    refine Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only [Nat.sub_add_cancel hk]

private theorem hitTooth_card {ι : Type} (C : Comb ι) (j : ι) :
    (hitTooth C j).card = C.len j := by
  unfold hitTooth
  rw [Finset.card_image_of_injOn]
  · simp
  · intro a _ b _ h
    have h' := congrArg (hitDepth j) h
    simp only [hitDepth_tooth] at h'
    exact Fin.ext (by omega)

private theorem hitTooth_depth_inj {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) :
    Set.InjOn (hitDepth j) (↑(hitTooth C j) : Set (CombSite C)) := by
  intro x hx y hy h
  obtain ⟨k, hk, hl, rfl⟩ :=
    hitDepth_pos j x ((hitTooth_mem C j x).mp hx)
  obtain ⟨m, hm, hm', rfl⟩ :=
    hitDepth_pos j y ((hitTooth_mem C j y).mp hy)
  rw [hitDepth_tooth, hitDepth_tooth] at h
  subst m
  rfl

private theorem hitTooth_bad_card {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (n : ℕ) :
    ((hitTooth C j).filter fun y =>
      min (hitDepth j y) (C.len j - hitDepth j y) ≤ n).card ≤
        2 * (n + 1) := by
  let T := hitTooth C j
  let A := T.filter fun y => hitDepth j y ≤ n
  let B := T.filter fun y => C.len j - hitDepth j y ≤ n
  have hA : A.card ≤ n + 1 := by
    have hinj : Set.InjOn (hitDepth j) (↑A : Set (CombSite C)) := by
      intro x hx y hy he
      exact hitTooth_depth_inj C j (Finset.mem_filter.mp hx).1
        (Finset.mem_filter.mp hy).1 he
    rw [← Finset.card_image_of_injOn hinj]
    apply le_trans (Finset.card_le_card
      (show A.image (hitDepth j) ⊆ Finset.range (n + 1) from ?_))
    · simp
    · intro k hk
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hy).2)
  have hB : B.card ≤ n + 1 := by
    let d := fun y : CombSite C => C.len j - hitDepth j y
    have hinj : Set.InjOn d (↑B : Set (CombSite C)) := by
      intro x hx y hy he
      apply hitTooth_depth_inj C j (Finset.mem_filter.mp hx).1
        (Finset.mem_filter.mp hy).1
      have hx' := hitDepth_le j x
      have hy' := hitDepth_le j y
      unfold d at he
      omega
    rw [← Finset.card_image_of_injOn hinj]
    apply le_trans (Finset.card_le_card
      (show B.image d ⊆ Finset.range (n + 1) from ?_))
    · simp
    · intro k hk
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hy).2)
  have hsub : (T.filter fun y =>
      min (hitDepth j y) (C.len j - hitDepth j y) ≤ n) ⊆ A ∪ B := by
    intro y hy
    obtain ⟨hy, h⟩ := Finset.mem_filter.mp hy
    apply Finset.mem_union.mpr
    rcases min_le_iff.mp h with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨hy, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hy, h⟩)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le A B).trans (by omega))

private theorem hitPhi_zero {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (j : ι) (y : CombSite C)
    (hy : y ∉ hitTooth C j) :
    hitPhi C μ j y = 0 := by
  rw [hitTooth_mem] at hy
  exact if_neg hy

private theorem hit_action_inverse {ι : Type} (C : Comb ι)
    (γ : W9) (y : CombSite C) :
    combSiteAction C γ⁻¹ (combSiteAction C γ y) = y := by
  unfold combSiteAction
  rw [map_inv]
  exact Equiv.symm_apply_apply _ _

private theorem hit_finite_exchange {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (j : ι) (γ : W9) (v : CombSite C → ℝ) :
    (∑ y ∈ hitTooth C j,
      if combSiteAction C γ y ∈ hitTooth C j then
        hitPhi C μ j y * v (combSiteAction C γ y) else 0) =
    ∑ y ∈ hitTooth C j, hitPhi C μ j (combSiteAction C γ⁻¹ y) * v y := by
  let T := hitTooth C j
  let F : CombSite C → ℝ := fun y =>
    if combSiteAction C γ y ∈ T then
      hitPhi C μ j y * v (combSiteAction C γ y) else 0
  have hout (y : CombSite C) (hy : y ∉ T) : F y = 0 := by
    simp [F, hitPhi_zero C μ j y hy]
  have hback (y : CombSite C) :
      F (combSiteAction C γ⁻¹ y) =
        if y ∈ T then hitPhi C μ j (combSiteAction C γ⁻¹ y) * v y else 0 := by
    have h := hit_action_inverse C γ⁻¹ y
    rw [inv_inv] at h
    simp only [F, h]
  calc
    _ = ∑' y : CombSite C, F y := (tsum_eq_sum hout).symm
    _ = ∑' y : CombSite C, F (combSiteAction C γ⁻¹ y) :=
      ((combSitePerm C γ⁻¹).tsum_eq F).symm
    _ = ∑ y ∈ T, F (combSiteAction C γ⁻¹ y) := by
      apply tsum_eq_sum
      intro y hy
      rw [hback, if_neg hy]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [hback, if_pos hy]

private theorem hit_bounded_summable (μ : ExpTailSymmetricLaw)
    (f : W9 → ℝ) (A : ℝ) (hf : ∀ γ, |f γ| ≤ A) :
    Summable (fun γ => μ.prob γ * f γ) := by
  apply Summable.of_norm_bounded (μ.summable_prob.mul_right A)
  intro γ
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (μ.pos γ)]
  exact mul_le_mul_of_nonneg_left (hf γ) (μ.pos γ).le

private theorem hit_inverse_average (μ : ExpTailSymmetricLaw) (f : W9 → ℝ) :
    (∑' γ : W9, μ.prob γ * f γ⁻¹) =
      ∑' γ : W9, μ.prob γ * f γ := by
  have h := (Equiv.inv W9).tsum_eq (fun γ => μ.prob γ * f γ)
  simpa only [Equiv.inv_apply, μ.symm] using h

private theorem hit_sum_average {α : Type} (μ : ExpTailSymmetricLaw)
    (s : Finset α) (F : α → W9 → ℝ)
    (hF : ∀ y ∈ s, Summable (fun γ => μ.prob γ * F y γ)) :
    HasSum (fun γ => μ.prob γ * ∑ y ∈ s, F y γ)
      (∑ y ∈ s, ∑' γ : W9, μ.prob γ * F y γ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    have h₁ := (hF y (Finset.mem_insert_self _ _)).hasSum
    have h₂ := ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))
    simpa only [Finset.sum_insert hy, mul_add] using h₁.add h₂

private def hitForm {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (j : ι) (f : CombSite C → ℝ) : ℝ :=
  ∑ y ∈ hitTooth C j, hitPhi C μ j y *
    (f y - ∑' γ : W9, μ.prob γ * f (combSiteAction C γ y))

private theorem hitForm_exchange {ι : Type} [DecidableEq ι] (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (j : ι) (f : CombSite C → ℝ)
    (A : ℝ) (hf : ∀ y, |f y| ≤ A) :
    hitForm C μ j f =
      -(∑ y ∈ hitTooth C j, f y * hitError C μ j y) -
        ∑ y ∈ hitTooth C j, ∑' γ : W9, μ.prob γ *
          (if combSiteAction C γ y ∈ hitTooth C j then 0
           else hitPhi C μ j y * f (combSiteAction C γ y)) := by
  let T := hitTooth C j
  let H := hitPhi C μ j
  let g := combSiteAction C
  let I : CombSite C → W9 → ℝ := fun y γ =>
    if g γ y ∈ T then H y * f (g γ y) else 0
  let O : CombSite C → W9 → ℝ := fun y γ =>
    if g γ y ∈ T then 0 else H y * f (g γ y)
  let J : CombSite C → W9 → ℝ := fun y γ => H (g γ y) * f y
  have hA : 0 ≤ A := (abs_nonneg _).trans (hf CombSite.root)
  have hI (y : CombSite C) : Summable (fun γ => μ.prob γ * I y γ) := by
    apply hit_bounded_summable μ _ (|H y| * A)
    intro γ
    unfold I
    split
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)
    · rw [abs_zero]
      positivity
  have hO (y : CombSite C) : Summable (fun γ => μ.prob γ * O y γ) := by
    apply hit_bounded_summable μ _ (|H y| * A)
    intro γ
    unfold O
    split
    · rw [abs_zero]
      positivity
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)
  have hJ (y : CombSite C) : Summable (fun γ => μ.prob γ * J y γ) := by
    simpa only [J, H, g, mul_assoc] using
      (hitPhi_summable C μ j y).mul_right (f y)
  have hswap :
      (∑ y ∈ T, ∑' γ : W9, μ.prob γ * I y γ) =
      ∑ y ∈ T, ∑' γ : W9, μ.prob γ * J y γ := by
    rw [← (hit_sum_average μ T I (fun y _ => hI y)).tsum_eq,
      ← (hit_sum_average μ T J (fun y _ => hJ y)).tsum_eq]
    apply Eq.trans _ (hit_inverse_average μ (fun γ => ∑ y ∈ T, J y γ))
    apply tsum_congr
    intro γ
    exact congrArg (μ.prob γ * ·) (hit_finite_exchange C μ j γ f)
  have hsplit (y : CombSite C) :
      H y * (∑' γ : W9, μ.prob γ * f (g γ y)) =
        (∑' γ : W9, μ.prob γ * I y γ) +
          ∑' γ : W9, μ.prob γ * O y γ := by
    rw [← (hI y).tsum_add (hO y), ← tsum_mul_left]
    apply tsum_congr
    intro γ
    unfold I O
    split <;> ring
  have hmean (y : CombSite C) :
      (∑' γ : W9, μ.prob γ * J y γ) =
        (hitError C μ j y + H y) * f y := by
    unfold J hitError H g
    rw [sub_add_cancel, ← tsum_mul_right]
    apply tsum_congr
    intro γ
    ring
  change (∑ y ∈ T, H y * (f y - ∑' γ : W9, μ.prob γ * f (g γ y))) =
    -(∑ y ∈ T, f y * hitError C μ j y) -
      ∑ y ∈ T, ∑' γ : W9, μ.prob γ * O y γ
  simp_rw [mul_sub, hsplit]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hswap]
  simp_rw [hmean, add_mul, Finset.sum_add_distrib]
  have he : (∑ y ∈ T, hitError C μ j y * f y) =
      ∑ y ∈ T, f y * hitError C μ j y := by
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [he]
  ring

private theorem hit_exp_sum_bound (b : ℝ) (hb : 0 < b) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (s : Finset ℕ),
        ∑ k ∈ s, Real.exp (-b * (k : ℝ)) ≤ M := by
  let q := Real.exp (-b)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs : Summable (fun k : ℕ => q ^ k) :=
    summable_geometric_of_lt_one hq hq'
  let M := ∑' k : ℕ, q ^ k
  have hM : 0 ≤ M := tsum_nonneg fun k => pow_nonneg hq k
  refine ⟨M + 1, by linarith, ?_⟩
  intro s
  have he (k : ℕ) : Real.exp (-b * (k : ℝ)) = q ^ k := by
    unfold q
    rw [mul_comm, Real.exp_nat_mul]
  simp_rw [he]
  exact (hs.sum_le_tsum s (fun k _ => pow_nonneg hq k)).trans
    (le_add_of_nonneg_right zero_le_one)

private theorem hit_exp_sum_inj {α : Type} (s : Finset α)
    (d : α → ℕ) (hd : Set.InjOn d (↑s : Set α))
    (b M : ℝ)
    (hM : ∀ t : Finset ℕ, ∑ k ∈ t, Real.exp (-b * (k : ℝ)) ≤ M) :
    (∑ y ∈ s, Real.exp (-b * (d y : ℝ))) ≤ M := by
  have h := hM (s.image d)
  rw [Finset.sum_image hd] at h
  exact h

private theorem hit_exp_sum_tooth {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (b M : ℝ)
    (hM : ∀ t : Finset ℕ, ∑ k ∈ t, Real.exp (-b * (k : ℝ)) ≤ M) :
    (∑ y ∈ hitTooth C j,
      Real.exp (-b * ((min (hitDepth j y)
        (C.len j - hitDepth j y) : ℕ) : ℝ))) ≤ 2 * M := by
  let T := hitTooth C j
  let d := fun y : CombSite C => C.len j - hitDepth j y
  have hd : Set.InjOn d (↑T : Set (CombSite C)) := by
    intro x hx y hy he
    apply hitTooth_depth_inj C j hx hy
    have hx' := hitDepth_le j x
    have hy' := hitDepth_le j y
    unfold d at he
    omega
  have h₁ := hit_exp_sum_inj T (hitDepth j) (hitTooth_depth_inj C j) b M hM
  have h₂ := hit_exp_sum_inj T d hd b M hM
  calc
    _ ≤ ∑ y ∈ T, (Real.exp (-b * (hitDepth j y : ℝ)) +
        Real.exp (-b * (d y : ℝ))) := by
      apply Finset.sum_le_sum
      intro y _
      change Real.exp (-b * ((min (hitDepth j y) (d y) : ℕ) : ℝ)) ≤ _
      rcases le_total (hitDepth j y) (d y) with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    _ ≤ 2 * M := by
      rw [Finset.sum_add_distrib]
      linarith

private theorem hitError_total (μ : ExpTailSymmetricLaw) (c : Colour) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {ι : Type} [DecidableEq ι] (C : Comb ι) (j : ι),
        C.colour j = c →
        (∑ y ∈ hitTooth C j, |hitError C μ j y|) ≤ M := by
  obtain ⟨K, b, hK, hb, he⟩ := hitError_tooth_exp μ c
  obtain ⟨M, hM, hs⟩ := hit_exp_sum_bound b hb
  refine ⟨K * (2 * M), by positivity, ?_⟩
  intro ι _ C j hc
  calc
    _ ≤ ∑ y ∈ hitTooth C j, K *
        Real.exp (-b * ((min (hitDepth j y)
          (C.len j - hitDepth j y) : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro y hy
      obtain ⟨k, hk, hl, rfl⟩ :=
        hitDepth_pos j y ((hitTooth_mem C j y).mp hy)
      rw [hitDepth_tooth]
      exact he C j hc k hk hl
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hit_exp_sum_tooth C j b M hs) hK.le

private theorem hitForm_off_bound {ι : Type} [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (j : ι)
    (f : CombSite C → ℝ) (hf : ∀ y, |f y| ≤ 1)
    (y : CombSite C) :
    |∑' γ : W9, μ.prob γ *
      (if combSiteAction C γ y ∈ hitTooth C j then 0
       else hitPhi C μ j y * f (combSiteAction C γ y))| ≤
    ∑' γ : W9, if hitDepth j y ≤ γ.wordLength then
      μ.prob γ * ((γ.wordLength : ℝ) + |lineB (C.colour j) μ|) else 0 := by
  let F : W9 → ℝ := fun γ =>
    if combSiteAction C γ y ∈ hitTooth C j then 0
    else hitPhi C μ j y * f (combSiteAction C γ y)
  let G : W9 → ℝ := fun γ =>
    if hitDepth j y ≤ γ.wordLength then
      μ.prob γ * ((γ.wordLength : ℝ) + |lineB (C.colour j) μ|) else 0
  have hG : Summable G := by
    apply Summable.of_nonneg_of_le _ _
      (hit_weight_summable μ |lineB (C.colour j) μ|)
    · intro γ
      unfold G
      split
      · exact mul_nonneg (μ.pos γ).le (by positivity)
      · exact le_rfl
    · intro γ
      unfold G
      split
      · exact le_rfl
      · exact mul_nonneg (μ.pos γ).le (by positivity)
  have hbound (γ : W9) : ‖μ.prob γ * F γ‖ ≤ G γ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (μ.pos γ)]
    unfold F G
    by_cases h : combSiteAction C γ y ∈ hitTooth C j
    · rw [if_pos h, abs_zero, mul_zero]
      split
      · exact mul_nonneg (μ.pos γ).le (by positivity)
      · exact le_rfl
    · have hz : hitDepth j (combSiteAction C γ y) = 0 := by
        rw [hitTooth_mem] at h
        omega
      have hd := (hitDepth_action C j γ y).2
      rw [hz, zero_add] at hd
      rw [if_neg h, if_pos hd, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (μ.pos γ).le
      have hd' : (hitDepth j y : ℝ) ≤ (γ.wordLength : ℝ) := by
        exact_mod_cast hd
      have he := abs_le.mp (hitPhi_depth_error C μ j y)
      have hn : 0 ≤ (hitDepth j y : ℝ) := Nat.cast_nonneg _
      have hphi : |hitPhi C μ j y| ≤
          (γ.wordLength : ℝ) + |lineB (C.colour j) μ| := by
        apply abs_le.mpr
        constructor <;> linarith
      exact (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans hphi
  have hs : Summable (fun γ => μ.prob γ * F γ) :=
    Summable.of_norm_bounded hG hbound
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs.norm).trans
    (hs.norm.tsum_le_tsum hbound hG)

private theorem hitForm_uniform_colour (μ : ExpTailSymmetricLaw) (c : Colour) :
    ∃ U : ℝ, 0 < U ∧
      ∀ {ι : Type} [DecidableEq ι] (C : Comb ι) (j : ι),
        C.colour j = c →
        ∀ f : CombSite C → ℝ, (∀ y, |f y| ≤ 1) →
          |hitForm C μ j f| ≤ U := by
  obtain ⟨A, hA, he⟩ := hitError_total μ c
  obtain ⟨K, b, hK, hb, ht⟩ := hit_exp_tail μ |lineB c μ| (abs_nonneg _)
  obtain ⟨M, hM, hs⟩ := hit_exp_sum_bound b hb
  refine ⟨A + K * M, by positivity, ?_⟩
  intro ι _ C j hc f hf
  rw [hitForm_exchange C μ j f 1 hf]
  apply (abs_sub _ _).trans
  rw [abs_neg]
  apply add_le_add
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (he C j hc)
    apply Finset.sum_le_sum
    intro y _
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf y)
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ y ∈ hitTooth C j,
          K * Real.exp (-b * (hitDepth j y : ℝ)) := by
        apply Finset.sum_le_sum
        intro y _
        apply (hitForm_off_bound C μ j f hf y).trans
        rw [hc]
        exact ht _
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (hit_exp_sum_inj _ _ (hitTooth_depth_inj C j) b M hs) hK.le

private theorem hitForm_uniform (μ : ExpTailSymmetricLaw) :
    ∃ U : ℝ, 0 < U ∧
      ∀ {ι : Type} [DecidableEq ι] (C : Comb ι) (j : ι)
        (f : CombSite C → ℝ), (∀ y, |f y| ≤ 1) →
          |hitForm C μ j f| ≤ U := by
  obtain ⟨R, hR, hr⟩ := hitForm_uniform_colour μ .red
  obtain ⟨B, hB, hb⟩ := hitForm_uniform_colour μ .blue
  refine ⟨max R B, hR.trans_le (le_max_left _ _), ?_⟩
  intro ι _ C j f hf
  cases hc : C.colour j with
  | red => exact (hr C j hc f hf).trans (le_max_left _ _)
  | blue => exact (hb C j hc f hf).trans (le_max_right _ _)

private def hitP {ι : Type} (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (f : CombSite C → ℝ) (y : CombSite C) : ℝ :=
  ∑' γ : W9, μ.prob γ * f (combSiteAction C γ y)

private theorem hitP_summable {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (f : CombSite C → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (y : CombSite C) :
    Summable (fun γ : W9 => μ.prob γ * f (combSiteAction C γ y)) := by
  apply hit_bounded_summable μ _ 1
  intro γ
  rw [abs_of_nonneg (hf _).1]
  exact (hf _).2

private theorem hitP_range {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (f : CombSite C → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (y : CombSite C) :
    0 ≤ hitP C μ f y ∧ hitP C μ f y ≤ 1 := by
  constructor
  · exact tsum_nonneg fun γ => mul_nonneg (μ.pos γ).le (hf _).1
  · unfold hitP
    apply le_trans _ μ.tsum_prob.le
    exact (hitP_summable C μ f hf y).tsum_le_tsum
      (fun γ => mul_le_of_le_one_right (μ.pos γ).le (hf _).2)
      μ.summable_prob

private theorem hitP_mono {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (f g : CombSite C → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (hfg : ∀ y, f y ≤ g y) (y : CombSite C) :
    hitP C μ f y ≤ hitP C μ g y := by
  exact (hitP_summable C μ f hf y).tsum_le_tsum
    (fun γ => mul_le_mul_of_nonneg_left (hfg _) (μ.pos γ).le)
    (hitP_summable C μ g hg y)

private theorem hitP_compl {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (f : CombSite C → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (y : CombSite C) :
    hitP C μ (fun x => 1 - f x) y = 1 - hitP C μ f y := by
  unfold hitP
  simp_rw [mul_sub, mul_one]
  rw [μ.summable_prob.tsum_sub (hitP_summable C μ f hf y), μ.tsum_prob]

private theorem hitP_drop {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (f : CombSite C → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (y : CombSite C)
    (hmax : ∀ x, f x ≤ f y) (γ : W9) :
    μ.prob γ * (f y - f (combSiteAction C γ y)) ≤
      f y - hitP C μ f y := by
  have hs := (μ.summable_prob.mul_right (f y)).sub
    (hitP_summable C μ f hf y)
  have h := hs.le_tsum γ (fun δ _ => by
    rw [← mul_sub]
    exact mul_nonneg (μ.pos δ).le (sub_nonneg.mpr (hmax _)))
  rw [(μ.summable_prob.mul_right (f y)).tsum_sub
    (hitP_summable C μ f hf y), tsum_mul_right, μ.tsum_prob,
    one_mul] at h
  rw [mul_sub]
  exact h

private theorem hitP_mass {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (w : CombSite C → ℝ)
    (hw : ∀ y, 0 ≤ w y) (hs : Summable w) :
    Summable (hitP C μ w) ∧
      ∑' y, hitP C μ w y = ∑' y, w y := by
  let F : W9 × CombSite C → ℝ := fun p =>
    μ.prob p.1 * w (combSiteAction C p.1 p.2)
  have hr (γ : W9) : Summable (fun y => F (γ, y)) := by
    change Summable (fun y => μ.prob γ * w (combSitePerm C γ y))
    exact (hs.comp_injective (combSitePerm C γ).injective).mul_left (μ.prob γ)
  have he (γ : W9) : ∑' y, F (γ, y) = μ.prob γ * ∑' y, w y := by
    change (∑' y, μ.prob γ * w (combSitePerm C γ y)) = _
    rw [tsum_mul_left]
    exact congrArg (μ.prob γ * ·) ((combSitePerm C γ).tsum_eq w)
  have hF : Summable F := by
    rw [summable_prod_of_nonneg
      (fun p => mul_nonneg (μ.pos p.1).le (hw _))]
    refine ⟨hr, ?_⟩
    change Summable (fun γ : W9 => ∑' y, F (γ, y))
    simp_rw [he]
    exact μ.summable_prob.mul_right _
  have hG : Summable (fun p : CombSite C × W9 => F (p.2, p.1)) :=
    hF.comp_injective (Equiv.prodComm _ _).injective
  constructor
  · exact hG.prod
  · change (∑' y, ∑' γ, F (γ, y)) = _
    rw [hF.tsum_comm]
    simp_rw [he]
    rw [tsum_mul_right, μ.tsum_prob, one_mul]

private theorem hitP_pair {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (w f : CombSite C → ℝ)
    (hw : ∀ y, 0 ≤ w y) (hs : Summable w)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    (∑' y, w y * hitP C μ f y) =
      ∑' y, hitP C μ w y * f y := by
  let F : W9 × CombSite C → ℝ := fun p =>
    μ.prob p.1 * (w p.2 * f (combSiteAction C p.1 p.2))
  let G : W9 × CombSite C → ℝ := fun p =>
    μ.prob p.1 * (w (combSiteAction C p.1 p.2) * f p.2)
  have hsA : Summable (fun p : W9 × CombSite C => μ.prob p.1 * w p.2) := by
    rw [summable_prod_of_nonneg
      (fun p => mul_nonneg (μ.pos p.1).le (hw _))]
    constructor
    · intro γ
      exact hs.mul_left (μ.prob γ)
    · change Summable (fun γ : W9 => ∑' y, μ.prob γ * w y)
      simp_rw [tsum_mul_left]
      exact μ.summable_prob.mul_right _
  have hsB : Summable (fun p : W9 × CombSite C =>
      μ.prob p.1 * w (combSiteAction C p.1 p.2)) := by
    rw [summable_prod_of_nonneg
      (fun p => mul_nonneg (μ.pos p.1).le (hw _))]
    constructor
    · intro γ
      change Summable (fun y => μ.prob γ * w (combSitePerm C γ y))
      exact (hs.comp_injective (combSitePerm C γ).injective).mul_left (μ.prob γ)
    · change Summable (fun γ : W9 => ∑' y, μ.prob γ * w (combSiteAction C γ y))
      have h (γ : W9) :
          (∑' y, μ.prob γ * w (combSiteAction C γ y)) =
            μ.prob γ * ∑' y, w y := by
        rw [tsum_mul_left]
        exact congrArg (μ.prob γ * ·) ((combSitePerm C γ).tsum_eq w)
      simp_rw [h]
      exact μ.summable_prob.mul_right _
  have hsF : Summable F := by
    refine Summable.of_nonneg_of_le ?_ ?_ hsA
    · intro p
      exact mul_nonneg (μ.pos p.1).le (mul_nonneg (hw _) (hf _).1)
    · intro p
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (hw _) (hf _).2) (μ.pos _).le
  have hsG : Summable G := by
    refine Summable.of_nonneg_of_le ?_ ?_ hsB
    · intro p
      exact mul_nonneg (μ.pos p.1).le (mul_nonneg (hw _) (hf _).1)
    · intro p
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (hw _) (hf _).2) (μ.pos _).le
  have hrow (γ : W9) : ∑' y, F (γ, y) = ∑' y, G (γ⁻¹, y) := by
    rw [← (combSitePerm C γ).tsum_eq (fun y => G (γ⁻¹, y))]
    apply tsum_congr
    intro y
    change μ.prob γ * (w y * f (combSiteAction C γ y)) =
      μ.prob γ⁻¹ * (w (combSiteAction C γ⁻¹ (combSiteAction C γ y)) *
        f (combSiteAction C γ y))
    rw [μ.symm, hit_action_inverse]
  calc
    _ = ∑' y, ∑' γ, F (γ, y) := by
      apply tsum_congr
      intro y
      unfold hitP F
      rw [← tsum_mul_left]
      apply tsum_congr
      intro γ
      ring
    _ = ∑' γ, ∑' y, F (γ, y) := hsF.tsum_comm
    _ = ∑' γ, ∑' y, G (γ⁻¹, y) := tsum_congr hrow
    _ = ∑' γ, ∑' y, G (γ, y) :=
      (Equiv.inv W9).tsum_eq (fun γ => ∑' y, G (γ, y))
    _ = ∑' y, ∑' γ, G (γ, y) := hsG.tsum_comm.symm
    _ = _ := by
      apply tsum_congr
      intro y
      unfold hitP G
      rw [← tsum_mul_right]
      apply tsum_congr
      intro γ
      ring

private theorem hit_mul_summable {α : Type} (w f : α → ℝ)
    (hw : ∀ y, 0 ≤ w y) (hs : Summable w)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    Summable (fun y => w y * f y) := by
  exact Summable.of_nonneg_of_le
    (fun y => mul_nonneg (hw y) (hf y).1)
    (fun y => mul_le_of_le_one_right (hw y) (hf y).2) hs

private theorem hit_finite_divergence {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (w f : CombSite C → ℝ)
    (hw : ∀ y, 0 ≤ w y ∧ w y ≤ 1) (hs : Summable w)
    (hw₀ : w CombSite.root = 1)
    (hw' : ∀ y, y ≠ CombSite.root → w y ≤ hitP C μ w y)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (s : Finset (CombSite C))
    (hout : ∀ y ∉ s, hitP C μ f y ≤ f y) :
    (∑ y ∈ s, w y * (f y - hitP C μ f y)) ≤
      1 - hitP C μ w CombSite.root := by
  have hn := fun y => (hw y).1
  have hp := hitP_range C μ w hw
  have hs' := (hitP_mass C μ w hn hs).1
  have h₁ := hit_mul_summable w f hn hs hf
  have h₂ := hit_mul_summable w (hitP C μ f) hn hs (hitP_range C μ f hf)
  have h₃ := hit_mul_summable (hitP C μ w) f (fun y => (hp y).1) hs' hf
  let D := fun y => w y * f y - w y * hitP C μ f y
  let E := fun y => w y * f y - hitP C μ w y * f y
  have hD : Summable D := h₁.sub h₂
  have hE : Summable E := h₁.sub h₃
  have heq : ∑' y, D y = ∑' y, E y := by
    unfold D E
    rw [h₁.tsum_sub h₂, h₁.tsum_sub h₃, hitP_pair C μ w f hn hs hf]
  have hneg (y : CombSite C) (hy : y ≠ CombSite.root) : E y ≤ 0 := by
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (hw' y hy) (hf y).1)
  have hroot : E CombSite.root ≤ 1 - hitP C μ w CombSite.root := by
    unfold E
    rw [hw₀, ← sub_mul]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (hp _).2) (hf _).2
  calc
    _ = ∑ y ∈ s, D y := by simp only [D, mul_sub]
    _ ≤ ∑' y, D y := by
      apply hD.sum_le_tsum
      intro y hy
      unfold D
      rw [← mul_sub]
      exact mul_nonneg (hn y) (sub_nonneg.mpr (hout y hy))
    _ = ∑' y, E y := heq
    _ ≤ E CombSite.root := by
      have h := hE.neg.le_tsum CombSite.root
        (fun y hy => neg_nonneg.mpr (hneg y hy))
      rw [tsum_neg] at h
      exact neg_le_neg_iff.mp h
    _ ≤ _ := hroot

private theorem hit_step_probability (μ : ExpTailSymmetricLaw) :
    IsProbabilityMeasure μ.toMeasure := by
  constructor
  unfold ExpTailSymmetricLaw.toMeasure
  rw [Measure.sum_apply_of_countable]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun γ => (μ.pos γ).le)
    μ.summable_prob, μ.tsum_prob, ENNReal.ofReal_one]

private theorem hit_path_probability (μ : ExpTailSymmetricLaw) :
    IsProbabilityMeasure (pathMeasure μ) := by
  letI := hit_step_probability μ
  unfold pathMeasure
  infer_instance

private theorem hit_step_singleton (μ : ExpTailSymmetricLaw) (γ : W9) :
    μ.toMeasure {γ} = ENNReal.ofReal (μ.prob γ) := by
  unfold ExpTailSymmetricLaw.toMeasure
  rw [Measure.sum_apply_of_countable, tsum_eq_single γ]
  · simp [Measure.smul_apply]
  · intro δ hδ
    simp [Measure.smul_apply, Measure.dirac_apply, hδ]

private theorem hit_real_range (μ : ExpTailSymmetricLaw) (s : Set (ℕ → W9)) :
    0 ≤ (pathMeasure μ).real s ∧ (pathMeasure μ).real s ≤ 1 := by
  letI := hit_path_probability μ
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have h := ENNReal.toReal_mono (measure_ne_top (pathMeasure μ) Set.univ)
    (measure_mono (Set.subset_univ s))
  change (pathMeasure μ s).toReal ≤ 1
  simpa only [measure_univ, ENNReal.toReal_one] using h

private theorem hit_real_limit (μ : ExpTailSymmetricLaw)
    (s : ℕ → Set (ℕ → W9)) (hs : Monotone s) :
    Tendsto (fun n => (pathMeasure μ).real (s n)) atTop
      (𝓝 ((pathMeasure μ).real (⋃ n, s n))) := by
  letI := hit_path_probability μ
  have h := tendsto_measure_iUnion_atTop (μ := pathMeasure μ) hs
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

private def hitTail (ω : ℕ → W9) : ℕ → W9 := fun i => ω (i + 1)

private def hitHead (γ : W9) (s : Set (ℕ → W9)) : Set (ℕ → W9) :=
  {ω | ω 0 = γ ∧ hitTail ω ∈ s}

private def hitScale (μ : ExpTailSymmetricLaw) (s : Set (ℕ → W9)) : Prop :=
  MeasurableSet s ∧ ∀ γ : W9,
    MeasurableSet (hitHead γ s) ∧
    pathMeasure μ (hitHead γ s) =
      ENNReal.ofReal (μ.prob γ) * pathMeasure μ s

private theorem hitHead_union {α : Type} (γ : W9)
    (s : α → Set (ℕ → W9)) :
    hitHead γ (⋃ i, s i) = ⋃ i, hitHead γ (s i) := by
  ext ω
  simp only [hitHead, Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨h, i, hi⟩
    exact ⟨i, h, hi⟩
  · rintro ⟨i, h, hi⟩
    exact ⟨h, i, hi⟩

private theorem hitScale_disjoint {α : Type} [Countable α]
    (μ : ExpTailSymmetricLaw) (s : α → Set (ℕ → W9))
    (hs : ∀ i, hitScale μ (s i))
    (hd : Pairwise (fun i j => Disjoint (s i) (s j))) :
    hitScale μ (⋃ i, s i) := by
  refine ⟨MeasurableSet.iUnion (fun i => (hs i).1), ?_⟩
  intro γ
  rw [hitHead_union]
  have hd' : Pairwise (fun i j =>
      Disjoint (hitHead γ (s i)) (hitHead γ (s j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact Set.disjoint_left.mp (hd hij) hi.2 hj.2
  have hm := fun i => ((hs i).2 γ).1
  refine ⟨MeasurableSet.iUnion hm, ?_⟩
  rw [measure_iUnion hd' hm, measure_iUnion hd (fun i => (hs i).1),
    ← ENNReal.tsum_mul_left]
  exact tsum_congr (fun i => ((hs i).2 γ).2)

private theorem hitScale_monotone (μ : ExpTailSymmetricLaw)
    (s : ℕ → Set (ℕ → W9)) (hs : ∀ n, hitScale μ (s n))
    (hm : Monotone s) :
    hitScale μ (⋃ n, s n) := by
  letI := hit_path_probability μ
  refine ⟨MeasurableSet.iUnion (fun n => (hs n).1), ?_⟩
  intro γ
  rw [hitHead_union]
  refine ⟨MeasurableSet.iUnion (fun n => ((hs n).2 γ).1), ?_⟩
  have hm' : Monotone (fun n => hitHead γ (s n)) := by
    intro i j hij ω hω
    exact ⟨hω.1, hm hij hω.2⟩
  have he (n : ℕ) :
      (pathMeasure μ).real (hitHead γ (s n)) =
        μ.prob γ * (pathMeasure μ).real (s n) := by
    change (pathMeasure μ (hitHead γ (s n))).toReal =
      μ.prob γ * (pathMeasure μ (s n)).toReal
    rw [((hs n).2 γ).2, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (μ.pos γ).le]
  have h₁ := hit_real_limit μ _ hm'
  have h₂ := (hit_real_limit μ s hm).const_mul (μ.prob γ)
  have hreal :
      (pathMeasure μ).real (⋃ n, hitHead γ (s n)) =
        μ.prob γ * (pathMeasure μ).real (⋃ n, s n) := by
    apply tendsto_nhds_unique h₁
    simpa only [he] using h₂
  have h := congrArg ENNReal.ofReal hreal
  change ENNReal.ofReal ((pathMeasure μ (⋃ n, hitHead γ (s n))).toReal) =
    ENNReal.ofReal (μ.prob γ * (pathMeasure μ (⋃ n, s n)).toReal) at h
  rw [ENNReal.ofReal_mul (μ.pos γ).le,
    ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  exact h

private def hitCylinder (n : ℕ) (v : ℕ → W9) : Set (ℕ → W9) :=
  {ω | ∀ i < n, ω i = v i}

private theorem hitCylinder_measurable (n : ℕ) (v : ℕ → W9) :
    MeasurableSet (hitCylinder n v) := by
  simp only [hitCylinder, Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro _
  have hi : Measurable (fun ω : ℕ → W9 => ω i) := measurable_pi_apply i
  change MeasurableSet ((fun ω : ℕ → W9 => ω i) ⁻¹' {v i})
  exact (measurableSet_singleton (v i)).preimage hi

private theorem hitCylinder_measure (μ : ExpTailSymmetricLaw)
    (n : ℕ) (v : ℕ → W9) :
    pathMeasure μ (hitCylinder n v) =
      ∏ i ∈ Finset.range n, ENNReal.ofReal (μ.prob (v i)) := by
  letI := hit_step_probability μ
  have he : hitCylinder n v =
      Set.pi (↑(Finset.range n) : Set ℕ) (fun i => {v i}) := by
    ext ω
    simp [hitCylinder, Set.mem_pi]
  rw [he]
  unfold pathMeasure
  calc
    _ = ∏ i ∈ Finset.range n, μ.toMeasure {v i} := by
      apply Measure.infinitePi_pi
      all_goals intros; exact measurableSet_singleton _
    _ = _ := by simp_rw [hit_step_singleton]

private theorem hitScale_cylinder (μ : ExpTailSymmetricLaw)
    (n : ℕ) (v : ℕ → W9) :
    hitScale μ (hitCylinder n v) := by
  refine ⟨hitCylinder_measurable n v, ?_⟩
  intro γ
  let u : ℕ → W9 := fun i => if i = 0 then γ else v (i - 1)
  have he : hitHead γ (hitCylinder n v) = hitCylinder (n + 1) u := by
    ext ω
    constructor
    · rintro ⟨h₀, h⟩ i hi
      cases i with
      | zero => simpa [u] using h₀
      | succ i =>
        have hi' := h i (by omega)
        simpa [u, hitTail] using hi'
    · intro h
      constructor
      · simpa [u] using h 0 (by omega)
      · intro i hi
        simpa [u, hitTail] using h (i + 1) (by omega)
  rw [he]
  refine ⟨hitCylinder_measurable _ _, ?_⟩
  rw [hitCylinder_measure, hitCylinder_measure, Finset.prod_range_succ']
  simp [u, mul_comm]

private theorem hitScale_prefix (μ : ExpTailSymmetricLaw)
    (n : ℕ) (s : Set (ℕ → W9))
    (hs : ∀ ω ω' : ℕ → W9, (∀ i < n, ω i = ω' i) →
      (ω ∈ s ↔ ω' ∈ s)) :
    hitScale μ s := by
  let extend : (Fin n → W9) → ℕ → W9 := fun v i =>
    if hi : i < n then v ⟨i, hi⟩ else 1
  let I := {v : Fin n → W9 // extend v ∈ s}
  let A : I → Set (ℕ → W9) := fun v => hitCylinder n (extend v.val)
  have he : s = ⋃ v, A v := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · intro hω
      let v : Fin n → W9 := fun i => ω i.val
      have hv : ∀ i < n, ω i = extend v i := by
        intro i hi
        simp [extend, hi, v]
      exact ⟨⟨v, (hs ω (extend v) hv).mp hω⟩, hv⟩
    · rintro ⟨v, hv⟩
      exact (hs ω (extend v.val) hv).mpr v.property
  have hd : Pairwise (fun v w => Disjoint (A v) (A w)) := by
    intro v w hvw
    apply Set.disjoint_left.mpr
    intro ω hv hw
    apply hvw
    apply Subtype.ext
    funext i
    have h := (hv i.val i.isLt).symm.trans (hw i.val i.isLt)
    simpa [extend, i.isLt] using h
  rw [he]
  exact hitScale_disjoint μ A (fun v => hitScale_cylinder μ n _) hd

private def hitStepSet {ι : Type} (C : Comb ι)
    (V : CombSite C → Set (ℕ → W9)) (y : CombSite C) : Set (ℕ → W9) :=
  {ω | hitTail ω ∈ V (combSiteAction C (ω 0)⁻¹ y)}

private theorem hitStep_real {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (V : CombSite C → Set (ℕ → W9))
    (hV : ∀ y, hitScale μ (V y)) (y : CombSite C) :
    (pathMeasure μ).real (hitStepSet C V y) =
      hitP C μ (fun x => (pathMeasure μ).real (V x)) y := by
  letI := hit_path_probability μ
  let s : W9 → Set (ℕ → W9) := fun γ => V (combSiteAction C γ⁻¹ y)
  let A : W9 → Set (ℕ → W9) := fun γ => hitHead γ (s γ)
  have he : hitStepSet C V y = ⋃ γ, A γ := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨ω 0, rfl, h⟩
    · rintro ⟨γ, hγ, h⟩
      subst γ
      exact h
  have hd : Pairwise (fun γ δ => Disjoint (A γ) (A δ)) := by
    intro γ δ h
    apply Set.disjoint_left.mpr
    intro ω hγ hδ
    exact h (hγ.1.symm.trans hδ.1)
  have hm (γ : W9) : MeasurableSet (A γ) :=
    ((hV (combSiteAction C γ⁻¹ y)).2 γ).1
  let f := fun γ : W9 => μ.prob γ * (pathMeasure μ).real (s γ)
  have hf (γ : W9) : 0 ≤ f γ :=
    mul_nonneg (μ.pos γ).le (hit_real_range μ _).1
  have hsf : Summable f := by
    refine Summable.of_nonneg_of_le hf ?_ μ.summable_prob
    intro γ
    exact mul_le_of_le_one_right (μ.pos γ).le (hit_real_range μ _).2
  have hA (γ : W9) : pathMeasure μ (A γ) = ENNReal.ofReal (f γ) := by
    change pathMeasure μ (hitHead γ (s γ)) =
      ENNReal.ofReal (μ.prob γ * (pathMeasure μ (s γ)).toReal)
    rw [ENNReal.ofReal_mul (μ.pos γ).le,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ((hV (combSiteAction C γ⁻¹ y)).2 γ).2
  have hmeasure : pathMeasure μ (hitStepSet C V y) =
      ENNReal.ofReal (∑' γ, f γ) := by
    rw [he, measure_iUnion hd hm, ENNReal.ofReal_tsum_of_nonneg hf hsf]
    exact tsum_congr hA
  change (pathMeasure μ (hitStepSet C V y)).toReal = _
  rw [hmeasure, ENNReal.toReal_ofReal (tsum_nonneg hf)]
  exact hit_inverse_average μ
    (fun γ => (pathMeasure μ).real (V (combSiteAction C γ y)))

private theorem hit_walk_prefix (ω ω' : ℕ → W9) (n : ℕ)
    (h : ∀ i < n, ω i = ω' i) (t : ℕ) (ht : t ≤ n) :
    walkPos ω t = walkPos ω' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [walkPos, walkPos, ih (by omega), h t (by omega)]

private theorem hit_walk_shift (ω : ℕ → W9) (t : ℕ) :
    walkPos ω (t + 1) = ω 0 * walkPos (hitTail ω) t := by
  induction t with
  | zero => simp [walkPos]
  | succ t ih =>
    rw [walkPos, ih, walkPos, mul_assoc]
    rfl

private theorem hit_chain_zero {ι : Type} (C : Comb ι)
    (y : CombSite C) (ω : ℕ → W9) :
    siteChainFrom C y ω 0 = y := by
  simp [siteChainFrom, walkPos, combSiteAction]

private theorem hit_chain_shift {ι : Type} (C : Comb ι)
    (y : CombSite C) (ω : ℕ → W9) (t : ℕ) :
    siteChainFrom C y ω (t + 1) =
      siteChainFrom C (combSiteAction C (ω 0)⁻¹ y) (hitTail ω) t := by
  unfold siteChainFrom combSiteAction
  rw [hit_walk_shift, mul_inv_rev, map_mul, Equiv.Perm.mul_apply]

private def hitBy {ι : Type} (C : Comb ι) (B A : Set (CombSite C))
    (n : ℕ) (y : CombSite C) : Set (ℕ → W9) :=
  {ω | ∃ t ≤ n, siteChainFrom C y ω t ∈ B ∧
    ∀ i ≤ t, siteChainFrom C y ω i ∉ A}

private def hitBefore {ι : Type} (C : Comb ι) (B A : Set (CombSite C))
    (y : CombSite C) : Set (ℕ → W9) :=
  ⋃ n, hitBy C B A n y

private theorem hitBy_mono {ι : Type} (C : Comb ι)
    (B A : Set (CombSite C)) (y : CombSite C) :
    Monotone (fun n => hitBy C B A n y) := by
  intro n m h ω hω
  obtain ⟨t, ht, hB, hA⟩ := hω
  exact ⟨t, ht.trans h, hB, hA⟩

private theorem hitBy_scale {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (B A : Set (CombSite C))
    (n : ℕ) (y : CombSite C) :
    hitScale μ (hitBy C B A n y) := by
  apply hitScale_prefix μ n
  intro ω ω' h
  have he (t : ℕ) (ht : t ≤ n) :
      siteChainFrom C y ω t = siteChainFrom C y ω' t := by
    unfold siteChainFrom
    rw [hit_walk_prefix ω ω' n h t ht]
  constructor
  · rintro ⟨t, ht, hB, hA⟩
    refine ⟨t, ht, ?_, ?_⟩
    · rw [← he t ht]
      exact hB
    · intro i hi
      rw [← he i (hi.trans ht)]
      exact hA i hi
  · rintro ⟨t, ht, hB, hA⟩
    refine ⟨t, ht, ?_, ?_⟩
    · rw [he t ht]
      exact hB
    · intro i hi
      rw [he i (hi.trans ht)]
      exact hA i hi

private theorem hitBefore_scale {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (B A : Set (CombSite C))
    (y : CombSite C) :
    hitScale μ (hitBefore C B A y) :=
  hitScale_monotone μ _ (fun n => hitBy_scale C μ B A n y)
    (hitBy_mono C B A y)

private theorem hitBefore_mem {ι : Type} (C : Comb ι)
    (B A : Set (CombSite C)) (y : CombSite C) (ω : ℕ → W9) :
    ω ∈ hitBefore C B A y ↔
      ∃ t, siteChainFrom C y ω t ∈ B ∧
        ∀ i ≤ t, siteChainFrom C y ω i ∉ A := by
  rw [hitBefore, Set.mem_iUnion]
  constructor
  · rintro ⟨n, t, _, hB, hA⟩
    exact ⟨t, hB, hA⟩
  · rintro ⟨t, hB, hA⟩
    exact ⟨t, t, le_rfl, hB, hA⟩

private theorem hitStep_before_mem {ι : Type} (C : Comb ι)
    (B A : Set (CombSite C)) (y : CombSite C) (ω : ℕ → W9) :
    ω ∈ hitStepSet C (hitBefore C B A) y ↔
      ∃ t, 0 < t ∧ siteChainFrom C y ω t ∈ B ∧
        ∀ i, 0 < i → i ≤ t → siteChainFrom C y ω i ∉ A := by
  change hitTail ω ∈ hitBefore C B A (combSiteAction C (ω 0)⁻¹ y) ↔ _
  rw [hitBefore_mem]
  constructor
  · rintro ⟨t, hB, hA⟩
    refine ⟨t + 1, by omega, ?_, ?_⟩
    · rw [hit_chain_shift]
      exact hB
    · intro i hi hit
      cases i with
      | zero => omega
      | succ i =>
        rw [hit_chain_shift]
        exact hA i (by omega)
  · rintro ⟨t, ht, hB, hA⟩
    cases t with
    | zero => omega
    | succ t =>
      refine ⟨t, ?_, ?_⟩
      · rw [← hit_chain_shift]
        exact hB
      · intro i hi
        rw [← hit_chain_shift]
        exact hA (i + 1) (by omega) (by omega)

private theorem hitBefore_next {ι : Type} (C : Comb ι)
    (B A : Set (CombSite C)) (y : CombSite C)
    (hyB : y ∉ B) (hyA : y ∉ A) :
    hitBefore C B A y = hitStepSet C (hitBefore C B A) y := by
  ext ω
  rw [hitBefore_mem, hitStep_before_mem]
  constructor
  · rintro ⟨t, hB, hA⟩
    have ht : 0 < t := by
      by_contra h
      have hz : t = 0 := by omega
      rw [hz, hit_chain_zero] at hB
      exact hyB hB
    exact ⟨t, ht, hB, fun i _ hi => hA i hi⟩
  · rintro ⟨t, ht, hB, hA⟩
    refine ⟨t, hB, ?_⟩
    intro i hi
    by_cases hz : i = 0
    · rw [hz, hit_chain_zero]
      exact hyA
    · exact hA i (by omega) hi

private theorem hitBy_root_next {ι : Type} (C : Comb ι)
    (n : ℕ) (y : CombSite C) (hy : y ≠ CombSite.root) :
    hitBy C {CombSite.root} ∅ (n + 1) y =
      hitStepSet C (hitBy C {CombSite.root} ∅ n) y := by
  ext ω
  constructor
  · rintro ⟨t, ht, hB, _⟩
    cases t with
    | zero =>
      rw [hit_chain_zero] at hB
      exact False.elim (hy hB)
    | succ t =>
      rw [hit_chain_shift] at hB
      exact ⟨t, by omega, hB, fun _ _ => Set.notMem_empty _⟩
  · rintro ⟨t, ht, hB, _⟩
    refine ⟨t + 1, by omega, ?_, fun _ _ => Set.notMem_empty _⟩
    rw [hit_chain_shift]
    exact hB

private theorem hit_reachable {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (y : CombSite C) :
    ∃ γ : W9, combSiteAction C γ CombSite.root = y := by
  by_contra h
  have hn (ω : ℕ → W9) (t : ℕ) : siteChain C ω t ≠ y := by
    intro he
    exact h ⟨(walkPos ω t)⁻¹, he⟩
  have hz (ω : ℕ → W9) :
      ((Finset.range (returnTime C ω 1)).filter
        (fun t => siteChain C ω t = y)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact hn ω t (Finset.mem_filter.mp ht).2
  have he := (lem_basic_a C μ).2 y
  simp [excursionVisits, hz] at he

private theorem hit_recurrent_test {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) :
    ∃ w : ℕ → CombSite C → ℝ,
      (∀ n y, 0 ≤ w n y ∧ w n y ≤ 1) ∧
      (∀ n, Summable (w n)) ∧
      (∀ n, w n CombSite.root = 1) ∧
      (∀ n y, y ≠ CombSite.root → w n y ≤ hitP C μ (w n) y) ∧
      (∀ y, Tendsto (fun n => w n y) atTop (𝓝 1)) ∧
      Tendsto (fun n => hitP C μ (w n) CombSite.root) atTop (𝓝 1) := by
  letI := hit_path_probability μ
  let V := fun n => hitBy C {CombSite.root} ∅ n
  let w := fun (n : ℕ) (y : CombSite C) => (pathMeasure μ).real (V n y)
  have hw (n : ℕ) (y : CombSite C) : 0 ≤ w n y ∧ w n y ≤ 1 :=
    hit_real_range μ _
  have hroot (n : ℕ) : w n CombSite.root = 1 := by
    have he : V n CombSite.root = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω
      refine ⟨0, Nat.zero_le _, ?_, fun _ _ => Set.notMem_empty _⟩
      rw [hit_chain_zero]
      exact Set.mem_singleton _
    change (pathMeasure μ (V n CombSite.root)).toReal = 1
    rw [he, measure_univ, ENNReal.toReal_one]
  have hstep (n : ℕ) (y : CombSite C) :
      (pathMeasure μ).real (hitStepSet C (V n) y) =
        hitP C μ (w n) y :=
    hitStep_real C μ (V n) (hitBy_scale C μ _ _ n) y
  have hnext (n : ℕ) (y : CombSite C) (hy : y ≠ CombSite.root) :
      w (n + 1) y = hitP C μ (w n) y := by
    rw [← hstep]
    apply congrArg (pathMeasure μ).real
    exact hitBy_root_next C n y hy
  have hs (n : ℕ) : Summable (w n) := by
    induction n with
    | zero =>
      apply summable_of_ne_finset_zero (s := {CombSite.root})
      intro y hy
      have hy' : y ≠ CombSite.root := by simpa using hy
      have he : V 0 y = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro ω hω
        obtain ⟨t, ht, hB, _⟩ := hω
        have hz : t = 0 := by omega
        rw [hz, hit_chain_zero] at hB
        exact hy' hB
      change (pathMeasure μ (V 0 y)).toReal = 0
      rw [he, measure_empty, ENNReal.toReal_zero]
    | succ n ih =>
      have hp := (hitP_mass C μ (w n) (fun y => (hw n y).1) ih).1
      let D := fun y => w (n + 1) y - hitP C μ (w n) y
      have hd : Summable D := by
        apply summable_of_ne_finset_zero (s := {CombSite.root})
        intro y hy
        unfold D
        rw [hnext n y (by simpa using hy), sub_self]
      have he : w (n + 1) = fun y => D y + hitP C μ (w n) y := by
        funext y
        unfold D
        rw [sub_add_cancel]
      rw [he]
      exact hd.add hp
  have hsub (n : ℕ) (y : CombSite C) (hy : y ≠ CombSite.root) :
      w n y ≤ hitP C μ (w n) y := by
    rw [← hnext n y hy]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (hitBy_mono C {CombSite.root} ∅ y (Nat.le_succ n)))
  let E := fun n => hitStepSet C (V n) CombSite.root
  have hmono : Monotone E := by
    intro n m hnm ω hω
    exact hitBy_mono C {CombSite.root} ∅
      (combSiteAction C (ω 0)⁻¹ CombSite.root) hnm hω
  have hfull : pathMeasure μ (⋃ n, E n) = 1 := by
    have hae : (⋃ n, E n) =ᵐ[pathMeasure μ] Set.univ := by
      filter_upwards [(lem_basic_a C μ).1] with ω hω
      constructor
      · intro _
        exact Set.mem_univ _
      · intro _
        obtain ⟨t, ht, he⟩ := hω 0
        rw [returnTime] at ht
        cases t with
        | zero => omega
        | succ t =>
          change siteChainFrom C CombSite.root ω (t + 1) = CombSite.root at he
          rw [hit_chain_shift] at he
          exact Set.mem_iUnion.mpr
            ⟨t, t, le_rfl, he, fun _ _ => Set.notMem_empty _⟩
    rw [measure_congr hae, measure_univ]
  have hreturn : Tendsto (fun n => hitP C μ (w n) CombSite.root)
      atTop (𝓝 1) := by
    have h := hit_real_limit μ E hmono
    have he : (pathMeasure μ).real (⋃ n, E n) = 1 := by
      change (pathMeasure μ (⋃ n, E n)).toReal = 1
      rw [hfull, ENNReal.toReal_one]
    rw [he] at h
    have hE (n : ℕ) : (pathMeasure μ).real (E n) =
        hitP C μ (w n) CombSite.root := hstep n _
    simp_rw [hE] at h
    exact h
  refine ⟨w, hw, hs, hroot, hsub, ?_, hreturn⟩
  intro y
  obtain ⟨γ, hγ⟩ := hit_reachable C μ y
  have hlow (n : ℕ) :
      1 - (1 - hitP C μ (w n) CombSite.root) / μ.prob γ ≤ w n y := by
    have h := hitP_drop C μ (w n) (hw n) CombSite.root
      (fun x => (hw n x).2.trans (hroot n).ge) γ
    rw [hroot, hγ] at h
    have h' : 1 - w n y ≤
        (1 - hitP C μ (w n) CombSite.root) / μ.prob γ := by
      rw [le_div_iff₀ (μ.pos γ), mul_comm]
      exact h
    linarith
  have hlim : Tendsto (fun n =>
      1 - (1 - hitP C μ (w n) CombSite.root) / μ.prob γ)
      atTop (𝓝 1) := by
    have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).sub hreturn
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (h₁.div_const (μ.prob γ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim
    tendsto_const_nhds hlow (fun n => (hw n y).2)

private theorem hit_divergence {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (f : CombSite C → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (s : Finset (CombSite C))
    (hout : ∀ y ∉ s, hitP C μ f y ≤ f y) :
    (∑ y ∈ s, (f y - hitP C μ f y)) ≤ 0 := by
  obtain ⟨w, hw, hs, hroot, hsub, hlim, hreturn⟩ :=
    hit_recurrent_test C μ
  have h₁ : Tendsto (fun n =>
      ∑ y ∈ s, w n y * (f y - hitP C μ f y)) atTop
      (𝓝 (∑ y ∈ s, (f y - hitP C μ f y))) := by
    apply tendsto_finsetSum
    intro y _
    simpa only [one_mul] using
      (hlim y).mul_const (f y - hitP C μ f y)
  have h₂ : Tendsto (fun n => 1 - hitP C μ (w n) CombSite.root)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hreturn
  exact le_of_tendsto_of_tendsto h₁ h₂
    (Eventually.of_forall fun n =>
      hit_finite_divergence C μ (w n) f (hw n) (hs n)
        (hroot n) (hsub n) hf s hout)

private theorem hit_divergence_eq {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (f : CombSite C → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (s : Finset (CombSite C))
    (hout : ∀ y ∉ s, hitP C μ f y = f y) :
    (∑ y ∈ s, (f y - hitP C μ f y)) = 0 := by
  have h₁ := hit_divergence C μ f hf s (fun y hy => (hout y hy).le)
  have hc (y : CombSite C) : 0 ≤ 1 - f y ∧ 1 - f y ≤ 1 := by
    constructor <;> linarith [(hf y).1, (hf y).2]
  have h₂ := hit_divergence C μ (fun y => 1 - f y) hc s
    (fun y hy => by rw [hitP_compl C μ f hf, hout y hy])
  simp_rw [hitP_compl C μ f hf,
    show ∀ a b : ℝ, 1 - a - (1 - b) = -(a - b) from
      fun a b => by ring, Finset.sum_neg_distrib] at h₂
  linarith

private theorem hit_equilibrium_edge {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (f : CombSite C → ℝ) (p : ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hzero : f CombSite.root = 0)
    (hroot : hitP C μ f CombSite.root = p)
    (hsuper : ∀ y, y ≠ CombSite.root → hitP C μ f y ≤ f y)
    (y : CombSite C) (hy : y ≠ CombSite.root) (i : Fin 9) :
    f y ≤ f (combGenSiteFun C i y) + p / μ.eta := by
  let g := fun x => min (f x) (f y)
  have hg (x : CombSite C) : 0 ≤ g x ∧ g x ≤ 1 :=
    ⟨le_min (hf x).1 (hf y).1, (min_le_left _ _).trans (hf x).2⟩
  have hgy : g y = f y := min_self _
  have hg₀ : g CombSite.root = 0 := by
    simp [g, hzero, (hf y).1]
  have hm := hitP_mono C μ g f hg hf (fun x => min_le_left _ _)
  have hs (x : CombSite C) (hx : x ≠ CombSite.root) :
      hitP C μ g x ≤ g x := by
    apply le_min ((hm x).trans (hsuper x hx))
    unfold hitP
    calc
      _ ≤ ∑' γ : W9, μ.prob γ * f y :=
        (hitP_summable C μ g hg x).tsum_le_tsum
          (fun γ => mul_le_mul_of_nonneg_left (min_le_right _ _) (μ.pos γ).le)
          (μ.summable_prob.mul_right _)
      _ = f y := by rw [tsum_mul_right, μ.tsum_prob, one_mul]
  have hd := hit_divergence C μ g hg {y, CombSite.root}
    (fun x hx => hs x (by
      intro he
      subst x
      simp at hx))
  rw [Finset.sum_insert (by simpa using hy : y ∉
    ({CombSite.root} : Finset (CombSite C))), Finset.sum_singleton, hg₀] at hd
  have hdrop := hitP_drop C μ g hg y
    (fun x => by rw [hgy]; exact min_le_right _ _) (FreeInvolutions.gen i)
  have he : combSiteAction C (FreeInvolutions.gen i) y =
      combGenSiteFun C i y := by
    change (([i].map (combGenPerm C)).prod) y = _
    simp [combGenPerm]
  rw [he] at hdrop
  have h₁ := hm CombSite.root
  rw [hroot] at h₁
  have h₂ : μ.eta * (g y - g (combGenSiteFun C i y)) ≤ p := by
    have hle : g (combGenSiteFun C i y) ≤ g y := by
      rw [hgy]
      exact min_le_right _ _
    apply (mul_le_mul_of_nonneg_right (hit_eta_le μ i)
      (sub_nonneg.mpr hle)).trans
    linarith
  rw [hgy] at h₂
  have h₃ : f y - g (combGenSiteFun C i y) ≤ p / μ.eta := by
    rw [le_div_iff₀ (hit_eta_pos μ), mul_comm]
    exact h₂
  have h₄ : g (combGenSiteFun C i y) ≤ f (combGenSiteFun C i y) :=
    min_le_left _ _
  linarith

set_option maxHeartbeats 800000 in
private theorem hit_distance_predecessor {ι : Type} [DecidableEq ι]
    (C : Comb ι) (y : CombSite C) (hy : y ≠ CombSite.root) :
    ∃ i : Fin 9, combDist CombSite.root (combGenSiteFun C i y) + 1 =
      combDist CombSite.root y := by
  cases y with
  | spine z =>
    have hz : z ≠ 0 := by
      intro h
      subst z
      exact hy rfl
    by_cases h : Even z
    · by_cases hp : 0 < z
      · refine ⟨6, ?_⟩
        simp [combGenSiteFun, CombSite.root, combDist, swapOddEven, h]
        <;> omega
      · refine ⟨5, ?_⟩
        simp [combGenSiteFun, CombSite.root, combDist, swapEvenOdd, h]
        <;> omega
    · by_cases hp : 0 < z
      · refine ⟨5, ?_⟩
        simp [combGenSiteFun, CombSite.root, combDist, swapEvenOdd, h]
        <;> omega
      · refine ⟨6, ?_⟩
        simp [combGenSiteFun, CombSite.root, combDist, swapOddEven, h]
        <;> omega
  | tooth j k hk hl =>
    by_cases h : k = 1
    · subst k
      exact ⟨4, by simp [combGenSiteFun, CombSite.root, combDist]⟩
    · by_cases he : k % 2 = 0
      · have ho : toothSwapOdd (C.len j) k + 1 = k := by
          unfold toothSwapOdd
          split_ifs <;> omega
        cases hc : C.colour j with
        | red =>
          refine ⟨0, ?_⟩
          simp [combGenSiteFun, hc, CombSite.root, combDist, Nat.add_assoc, ho]
        | blue =>
          refine ⟨2, ?_⟩
          simp [combGenSiteFun, hc, CombSite.root, combDist, Nat.add_assoc, ho]
      · have ho : toothSwapEven (C.len j) k + 1 = k := by
          unfold toothSwapEven
          split_ifs <;> omega
        cases hc : C.colour j with
        | red =>
          refine ⟨1, ?_⟩
          simp [combGenSiteFun, hc, CombSite.root, combDist, Nat.add_assoc, ho]
        | blue =>
          refine ⟨3, ?_⟩
          simp [combGenSiteFun, hc, CombSite.root, combDist, Nat.add_assoc, ho]

private theorem hit_equilibrium_bound {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (f : CombSite C → ℝ) (p : ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hzero : f CombSite.root = 0)
    (hroot : hitP C μ f CombSite.root = p)
    (hsuper : ∀ y, y ≠ CombSite.root → hitP C μ f y ≤ f y)
    (y : CombSite C) :
    f y ≤ p * ((combDist CombSite.root y : ℝ) / μ.eta) := by
  suffices h : ∀ n : ℕ, ∀ x : CombSite C,
      combDist CombSite.root x = n → f x ≤ p * ((n : ℝ) / μ.eta) from
    h _ y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx
    by_cases h : x = CombSite.root
    · subst x
      simp [CombSite.root, combDist] at hx
      subst n
      simp [hzero]
    obtain ⟨i, hi⟩ := hit_distance_predecessor C x h
    rw [hx] at hi
    have h₁ := ih _ (by omega :
      combDist CombSite.root (combGenSiteFun C i x) < n)
      (combGenSiteFun C i x) rfl
    have h₂ := hit_equilibrium_edge C μ f p hf hzero hroot hsuper x h i
    rw [← hi, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ _ := h₂
      _ ≤ p * ((combDist CombSite.root (combGenSiteFun C i x) : ℝ) /
          μ.eta) + p / μ.eta := add_le_add_left h₁ _
      _ = _ := by ring

private theorem hit_equilibrium_exists {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (B : Set (CombSite C))
    (hB : CombSite.root ∉ B) :
    ∃ f : CombSite C → ℝ,
      (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧
      f CombSite.root = 0 ∧
      (∀ y ∈ B, f y = 1) ∧
      (∀ y, y ≠ CombSite.root → y ∉ B → hitP C μ f y = f y) ∧
      hitP C μ f CombSite.root = (pathMeasure μ).real
        (excursionVisitsSet C B) := by
  letI := hit_path_probability μ
  let A : Set (CombSite C) := {CombSite.root}
  let V := hitBefore C B A
  let f := fun y => (pathMeasure μ).real (V y)
  have hf (y : CombSite C) : 0 ≤ f y ∧ f y ≤ 1 :=
    hit_real_range μ _
  have hstep (y : CombSite C) :
      (pathMeasure μ).real (hitStepSet C V y) = hitP C μ f y :=
    hitStep_real C μ V (hitBefore_scale C μ B A) y
  have hzero : f CombSite.root = 0 := by
    have he : V CombSite.root = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro ω hω
      obtain ⟨t, _, hA⟩ := (hitBefore_mem C B A _ ω).mp hω
      have h := hA 0 (Nat.zero_le _)
      rw [hit_chain_zero] at h
      exact h (Set.mem_singleton _)
    change (pathMeasure μ (V CombSite.root)).toReal = 0
    rw [he, measure_empty, ENNReal.toReal_zero]
  have hone (y : CombSite C) (hy : y ∈ B) : f y = 1 := by
    have hy' : y ≠ CombSite.root := by
      intro he
      subst y
      exact hB hy
    have he : V y = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω
      apply (hitBefore_mem C B A y ω).mpr
      refine ⟨0, ?_, ?_⟩
      · rw [hit_chain_zero]
        exact hy
      · intro i hi
        have hz : i = 0 := by omega
        rw [hz, hit_chain_zero]
        exact hy'
    change (pathMeasure μ (V y)).toReal = 1
    rw [he, measure_univ, ENNReal.toReal_one]
  have hharm (y : CombSite C) (hy : y ≠ CombSite.root) (hyB : y ∉ B) :
      hitP C μ f y = f y := by
    rw [← hstep]
    exact congrArg (pathMeasure μ).real
      (hitBefore_next C B A y hyB hy).symm
  refine ⟨f, hf, hzero, hone, hharm, ?_⟩
  rw [← hstep]
  have hae : hitStepSet C V CombSite.root =ᵐ[pathMeasure μ]
      excursionVisitsSet C B := by
    filter_upwards [(lem_basic_a C μ).1] with ω hω
    have ht : ∃ t, 0 < t ∧ siteChain C ω t = CombSite.root := by
      simpa only [returnTime] using hω 0
    have hτ : returnTime C ω 1 = Nat.find ht := by
      rw [returnTime]
      exact dif_pos (hω 0)
    have hspec := Nat.find_spec ht
    change ω ∈ hitStepSet C (hitBefore C B A) CombSite.root ↔
      ω ∈ excursionVisitsSet C B
    rw [hitStep_before_mem]
    constructor
    · rintro ⟨t, ht₀, hBt, hAt⟩
      refine ⟨t, ?_, hBt⟩
      rw [hτ]
      by_contra hn
      exact hAt (Nat.find ht) hspec.1 (by omega) hspec.2
    · rintro ⟨t, htτ, hBt⟩
      rw [hτ] at htτ
      have ht₀ : 0 < t := by
        by_contra hn
        have hz : t = 0 := by omega
        change siteChainFrom C CombSite.root ω t ∈ B at hBt
        rw [hz, hit_chain_zero] at hBt
        exact hB hBt
      refine ⟨t, ht₀, hBt, ?_⟩
      intro i hi hit hiA
      have hle : Nat.find ht ≤ i := Nat.find_min' ht ⟨hi, hiA⟩
      omega
  change (pathMeasure μ (hitStepSet C V CombSite.root)).toReal =
    (pathMeasure μ (excursionVisitsSet C B)).toReal
  rw [measure_congr hae]

private theorem hit_stopped_potential {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (j : ι) (r : ℕ)
    (hr : 4 * r ≤ C.len j) :
    let p := (pathMeasure μ).real (excursionVisitsSet C (tipBall C j r))
    p ≤ 1 ∧ ∃ f : CombSite C → ℝ,
      (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧
      (∀ y ∈ tipBall C j r, f y = 1) ∧
      (∀ y, f y ≤ p * ((combDist CombSite.root y : ℝ) / μ.eta)) ∧
      |p * (C.len j : ℝ) - hitForm C μ j f| ≤
        p * ((r : ℝ) + |lineB (C.colour j) μ|) := by
  let p := (pathMeasure μ).real (excursionVisitsSet C (tipBall C j r))
  let T := hitTooth C j
  obtain ⟨f, hf, hzero, hball, hharm, hroot⟩ :=
    hit_equilibrium_exists C μ (tipBall C j r) (hit_root_not_mem C j r)
  change hitP C μ f CombSite.root = p at hroot
  have hp := (hitP_range C μ f hf CombSite.root).2
  rw [hroot] at hp
  have hsuper (y : CombSite C) (hy : y ≠ CombSite.root) :
      hitP C μ f y ≤ f y := by
    by_cases h : y ∈ tipBall C j r
    · rw [hball y h]
      exact (hitP_range C μ f hf y).2
    · exact (hharm y hy h).le
  have hnot : CombSite.root ∉ T := by
    simp [T, hitTooth_mem, hitDepth, CombSite.root]
  have hsub (y : CombSite C) (hy : y ∈ tipBall C j r) : y ∈ T := by
    obtain ⟨k, hk, hl, rfl, _⟩ := hy
    rw [show T = hitTooth C j from rfl, hitTooth_mem, hitDepth_tooth]
    exact hk
  have hd := hit_divergence_eq C μ f hf (insert CombSite.root T)
    (fun y hy => hharm y
      (fun h => hy (Finset.mem_insert.mpr (Or.inl h)))
      (fun h => hy (Finset.mem_insert.mpr (Or.inr (hsub y h)))))
  rw [Finset.sum_insert hnot, hzero, hroot] at hd
  let d := fun y => f y - hitP C μ f y
  have hsum : ∑ y ∈ T, d y = p := by
    unfold d
    linarith
  have hnonneg (y : CombSite C) (hy : y ∈ T) : 0 ≤ d y := by
    apply sub_nonneg.mpr
    exact hsuper y (fun h => hnot (h ▸ hy))
  refine ⟨hp, f, hf, hball,
    hit_equilibrium_bound C μ f p hf hzero hroot hsuper, ?_⟩
  change |p * (C.len j : ℝ) - ∑ y ∈ T, hitPhi C μ j y * d y| ≤
    p * ((r : ℝ) + |lineB (C.colour j) μ|)
  rw [← hsum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro y hy
  by_cases h : y ∈ tipBall C j r
  · rw [mul_comm (hitPhi C μ j y), ← mul_sub, abs_mul,
      abs_of_nonneg (hnonneg y hy), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hitPhi_ball C μ j r y h) (hnonneg y hy)
  · have hz : d y = 0 := by
      unfold d
      rw [hharm y (fun e => hnot (e ▸ hy)) h, sub_self]
    simp [hz]

private theorem hit_uniform_upper (μ : ExpTailSymmetricLaw) :
    ∃ U : ℝ, 0 < U ∧
      ∀ {ι : Type} [Countable ι] [DecidableEq ι]
        (C : Comb ι) (j : ι) (r : ℕ),
        4 * r ≤ C.len j →
        (pathMeasure μ).real (excursionVisitsSet C (tipBall C j r)) ≤
          U / (C.len j : ℝ) := by
  obtain ⟨M, hM, hform⟩ := hitForm_uniform μ
  let B := |lineB .red μ| + |lineB .blue μ|
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨2 * (M + B), by positivity, ?_⟩
  intro ι _ _ C j r hr
  let p := (pathMeasure μ).real (excursionVisitsSet C (tipBall C j r))
  have hp : 0 ≤ p := hit_prob_nonneg C μ j r
  obtain ⟨hp₁, f, hf, _, _, hstop⟩ := hit_stopped_potential C μ j r hr
  have hf' (y : CombSite C) : |f y| ≤ 1 := by
    rw [abs_of_nonneg (hf y).1]
    exact (hf y).2
  have h₁ := (le_abs_self _).trans (hform C j f hf')
  have h₂ := (le_abs_self _).trans hstop
  have hc : |lineB (C.colour j) μ| ≤ B := by
    unfold B
    cases C.colour j with
    | red => exact le_add_of_nonneg_right (abs_nonneg _)
    | blue => exact le_add_of_nonneg_left (abs_nonneg _)
  have h₃ : p * |lineB (C.colour j) μ| ≤ B :=
    (mul_le_of_le_one_left (abs_nonneg _) hp₁).trans hc
  have hr' : (4 : ℝ) * (r : ℝ) ≤ (C.len j : ℝ) := by exact_mod_cast hr
  have h₄ := mul_le_mul_of_nonneg_left hr' hp
  have hl : 0 < (C.len j : ℝ) := by
    linarith [hit_length_real C j]
  change p ≤ _
  change p * (C.len j : ℝ) - hitForm C μ j f ≤
    p * ((r : ℝ) + |lineB (C.colour j) μ|) at h₂
  rw [le_div_iff₀ hl]
  nlinarith

private theorem hit_exp_linear (b : ℝ) (hb : 0 < b) (x : ℝ) (hx : 0 ≤ x) :
    (1 + x) * Real.exp (-b * x) ≤
      (1 + (b / 2)⁻¹) * Real.exp (-(b / 2) * x) := by
  have h : 0 < b / 2 := by positivity
  have h₁ := Real.add_one_le_exp (b / 2 * x)
  have h₂ : x ≤ (b / 2)⁻¹ * Real.exp (b / 2 * x) := by
    rw [← div_eq_inv_mul, le_div_iff₀ h]
    linarith
  have h₃ : 1 ≤ Real.exp (b / 2 * x) :=
    Real.one_le_exp_iff.mpr (mul_nonneg h.le hx)
  calc
    _ ≤ ((1 + (b / 2)⁻¹) * Real.exp (b / 2 * x)) *
        Real.exp (-b * x) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [add_mul, one_mul]
      exact add_le_add h₃ h₂
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

private theorem hit_exp_split (b : ℝ) (hb : 0 < b) (x r : ℝ)
    (hr : r ≤ x) :
    Real.exp (-b * x) ≤
      Real.exp (-(b / 2) * r) * Real.exp (-(b / 2) * x) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith

private def hitCut {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (y : CombSite C) : ℝ :=
  if C.len j / 2 < hitDepth j y then 1 else 0

private theorem hitCut_range {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (y : CombSite C) :
    0 ≤ hitCut C j y ∧ hitCut C j y ≤ 1 := by
  unfold hitCut
  split <;> simp

private theorem hitCut_off {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (y : CombSite C) (hy : y ∉ hitTooth C j) :
    hitCut C j y = 0 := by
  rw [hitTooth_mem] at hy
  exact if_neg (by omega)

private theorem hitCut_ball {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (r : ℕ) (hr : 4 * r ≤ C.len j)
    (y : CombSite C) (hy : y ∈ tipBall C j r) :
    hitCut C j y = 1 := by
  have hl := C.len_ge_three j
  rw [hit_mem_iff C j r (by omega)] at hy
  exact if_pos (by omega)

private theorem hit_distance_tooth {ι : Type} [DecidableEq ι]
    (C : Comb ι) (j : ι) (y : CombSite C) (hy : y ∈ hitTooth C j) :
    (combDist CombSite.root y : ℝ) =
      (C.attach j : ℝ) + (hitDepth j y : ℝ) := by
  obtain ⟨k, hk, hl, rfl⟩ := hitDepth_pos j y ((hitTooth_mem C j y).mp hy)
  rw [hitDepth_tooth]
  simp only [CombSite.root, combDist, Nat.cast_add]
  have ha := C.attach_pos j
  have h : (((0 : ℤ) - C.attach j).natAbs : ℤ) = C.attach j := by omega
  have h' := congrArg (fun n : ℤ => (n : ℝ)) h
  simp only [Int.cast_natCast] at h'
  rw [h']

set_option maxHeartbeats 800000 in
private theorem hit_distance_gen {ι : Type} [DecidableEq ι]
    (C : Comb ι) (i : Fin 9) (y : CombSite C) :
    combDist CombSite.root (combGenSiteFun C i y) ≤
      combDist CombSite.root y + 1 := by
  cases y with
  | spine z =>
    by_cases h : ∃ j, C.attach j = z
    · have he := h.choose_spec
      fin_cases i <;>
        simp [combGenSiteFun, CombSite.root, combDist, h, he,
          swapEvenOdd, swapOddEven] <;>
        split_ifs <;> omega
    · fin_cases i <;>
        simp [combGenSiteFun, CombSite.root, combDist, h,
          swapEvenOdd, swapOddEven] <;>
        split_ifs <;> omega
  | tooth j k hk hl =>
    have ho := hit_swapOdd_dist (C.len j) k
    have he := hit_swapEven_dist (C.len j) k
    fin_cases i <;>
      simp [combGenSiteFun, CombSite.root, combDist] <;>
      split_ifs <;> simp_all [combDist] <;> omega

private theorem hit_distance_action {ι : Type} [DecidableEq ι]
    (C : Comb ι) (γ : W9) (y : CombSite C) :
    combDist CombSite.root (combSiteAction C γ y) ≤
      combDist CombSite.root y + γ.wordLength := by
  suffices h : ∀ w : List (Fin 9),
      combDist CombSite.root ((w.map (combGenPerm C)).prod y) ≤
        combDist CombSite.root y + w.length from h γ.word
  intro w
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      List.length_cons]
    apply (hit_distance_gen C i ((w.map (combGenPerm C)).prod y)).trans
    omega

private theorem hit_quadratic_tail (μ : ExpTailSymmetricLaw) (B : ℝ)
    (hB : 0 ≤ B) :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧
      ∀ (n : ℕ) (F : W9 → ℝ),
        (∀ γ, γ.wordLength < n → F γ = 0) →
        (∀ γ, |F γ| ≤ μ.prob γ *
          (((γ.wordLength : ℝ) + B) * (1 + 2 * (γ.wordLength : ℝ)))) →
        |∑' γ, F γ| ≤ K * Real.exp (-b * (n : ℝ)) := by
  obtain ⟨a, ha, hs⟩ := μ.exp_moment
  let b := a / 3
  have hb : 0 < b := by unfold b; positivity
  have hab : a = 3 * b := by unfold b; ring
  let A := (b⁻¹ + B) * (1 + 2 * b⁻¹)
  have hA : 0 < A := by unfold A; positivity
  let M := ∑' γ : W9, Real.exp (a * (γ.wordLength : ℝ)) * μ.prob γ
  have hM : 0 ≤ M :=
    tsum_nonneg fun γ => mul_nonneg (Real.exp_pos _).le (μ.pos γ).le
  refine ⟨A * (M + 1), b, by positivity, hb, ?_⟩
  intro n F hz hF
  have hmajor (γ : W9) : ‖F γ‖ ≤
      (A * Real.exp (-b * (n : ℝ))) *
        (Real.exp (a * (γ.wordLength : ℝ)) * μ.prob γ) := by
    rw [Real.norm_eq_abs]
    by_cases hn : γ.wordLength < n
    · rw [hz γ hn, abs_zero]
      exact mul_nonneg (mul_nonneg hA.le (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (μ.pos γ).le)
    let x := (γ.wordLength : ℝ)
    have hx : 0 ≤ x := Nat.cast_nonneg _
    have hnx : (n : ℝ) ≤ x := by
      unfold x
      exact_mod_cast (le_of_not_gt hn)
    have h₁ : x ≤ b⁻¹ * Real.exp (b * x) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hb]
      linarith [Real.add_one_le_exp (b * x)]
    have h₂ : 1 ≤ Real.exp (b * x) :=
      Real.one_le_exp_iff.mpr (mul_nonneg hb.le hx)
    have h₃ : x + B ≤ (b⁻¹ + B) * Real.exp (b * x) := by
      rw [add_mul]
      linarith [mul_le_mul_of_nonneg_left h₂ hB]
    have h₄ : 1 + 2 * x ≤ (1 + 2 * b⁻¹) * Real.exp (b * x) := by
      rw [add_mul]
      linarith
    have h₅ : Real.exp (b * x) * Real.exp (b * x) ≤
        Real.exp (-b * (n : ℝ)) * Real.exp (a * x) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hab]
      nlinarith
    apply (hF γ).trans
    calc
      _ ≤ μ.prob γ *
          (((b⁻¹ + B) * Real.exp (b * x)) *
            ((1 + 2 * b⁻¹) * Real.exp (b * x))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h₃ h₄ (by positivity) (by positivity)) (μ.pos γ).le
      _ = μ.prob γ * (A * (Real.exp (b * x) * Real.exp (b * x))) := by
        unfold A
        ring
      _ ≤ μ.prob γ * (A * (Real.exp (-b * (n : ℝ)) * Real.exp (a * x))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h₅ hA.le) (μ.pos γ).le
      _ = _ := by unfold x; ring
  have hs' := hs.mul_left (A * Real.exp (-b * (n : ℝ)))
  have hsum : Summable F := Summable.of_norm_bounded hs' hmajor
  rw [← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hsum.norm).trans
  apply (hsum.norm.tsum_le_tsum hmajor hs').trans
  rw [tsum_mul_left]
  change A * Real.exp (-b * (n : ℝ)) * M ≤ _
  have hp := mul_pos hA (Real.exp_pos (-b * (n : ℝ)))
  linarith

private theorem hit_off_weighted (μ : ExpTailSymmetricLaw) (c : Colour) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {ι : Type} [DecidableEq ι] (C : Comb ι) (j : ι),
        C.colour j = c →
        ∀ (p : ℝ) (f : CombSite C → ℝ),
          0 ≤ p →
          (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
          (∀ y, f y ≤ p * ((combDist CombSite.root y : ℝ) / μ.eta)) →
          |∑ y ∈ hitTooth C j, ∑' γ : W9, μ.prob γ *
            (if combSiteAction C γ y ∈ hitTooth C j then 0
             else hitPhi C μ j y * f (combSiteAction C γ y))| ≤
            K * (p * (C.attach j : ℝ)) := by
  obtain ⟨K, b, hK, hb, ht⟩ := hit_quadratic_tail μ |lineB c μ| (abs_nonneg _)
  obtain ⟨M, hM, hsum⟩ := hit_exp_sum_bound b hb
  have hη := hit_eta_pos μ
  refine ⟨K * M / μ.eta, by positivity, ?_⟩
  intro ι _ C j hc p f hp hf hgreen
  let T := hitTooth C j
  let A := p * (C.attach j : ℝ) / μ.eta
  have ha := hit_attach_real C j
  have ha₀ : 0 < (C.attach j : ℝ) := by linarith
  have hA : 0 ≤ A := by unfold A; positivity
  let F := fun (y : CombSite C) (γ : W9) => μ.prob γ *
    (if combSiteAction C γ y ∈ T then 0
     else hitPhi C μ j y * f (combSiteAction C γ y))
  have hbound (y : CombSite C) (hy : y ∈ T) (γ : W9) :
      |F y γ| ≤ A * (μ.prob γ *
        (((γ.wordLength : ℝ) + |lineB c μ|) *
          (1 + 2 * (γ.wordLength : ℝ)))) := by
    let z := combSiteAction C γ y
    have hμ := μ.pos γ
    unfold F
    by_cases hz : z ∈ T
    · rw [if_pos hz, mul_zero, abs_zero]
      positivity
    rw [if_neg hz, abs_mul, abs_of_pos hμ, abs_mul,
      abs_of_nonneg (hf _).1]
    have hz₀ : hitDepth j z = 0 := by
      unfold T at hz
      rw [hitTooth_mem] at hz
      omega
    have hd := (hitDepth_action C j γ y).2
    change hitDepth j y ≤ hitDepth j z + γ.wordLength at hd
    rw [hz₀, zero_add] at hd
    have hd' : (hitDepth j y : ℝ) ≤ (γ.wordLength : ℝ) := by
      exact_mod_cast hd
    have hφ : |hitPhi C μ j y| ≤ (γ.wordLength : ℝ) + |lineB c μ| := by
      have h := hitPhi_depth_error C μ j y
      rw [hc] at h
      have h' := abs_le.mp h
      have hn : 0 ≤ (hitDepth j y : ℝ) := Nat.cast_nonneg _
      apply abs_le.mpr
      constructor <;> linarith
    have hd₁ : (combDist CombSite.root z : ℝ) ≤
        (combDist CombSite.root y : ℝ) + (γ.wordLength : ℝ) := by
      exact_mod_cast hit_distance_action C γ y
    rw [hit_distance_tooth C j y hy] at hd₁
    have hd₂ : (combDist CombSite.root z : ℝ) ≤
        (C.attach j : ℝ) * (1 + 2 * (γ.wordLength : ℝ)) := by
      have hn : 0 ≤ (γ.wordLength : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right ha hn]
    have hfz : f z ≤ A * (1 + 2 * (γ.wordLength : ℝ)) := by
      apply (hgreen z).trans
      calc
        _ ≤ p * (((C.attach j : ℝ) * (1 + 2 * (γ.wordLength : ℝ))) /
            μ.eta) := mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hd₂ hη.le) hp
        _ = _ := by unfold A; ring
    calc
      _ ≤ μ.prob γ * (((γ.wordLength : ℝ) + |lineB c μ|) *
          (A * (1 + 2 * (γ.wordLength : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hφ hfz (hf z).1
          (by positivity)) hμ.le
      _ = _ := by ring
  have hrow (y : CombSite C) (hy : y ∈ T) :
      |∑' γ, F y γ| ≤ A * (K * Real.exp (-b * (hitDepth j y : ℝ))) := by
    by_cases h : A = 0
    · have hz (γ : W9) : F y γ = 0 := by
        have h' := hbound y hy γ
        rw [h, zero_mul] at h'
        exact abs_nonpos_iff.mp h'
      simp [hz, h]
    have hA' : 0 < A := lt_of_le_of_ne hA (Ne.symm h)
    have htail := ht (hitDepth j y) (fun γ => F y γ / A)
      (fun γ hγ => by
        have hd := (hitDepth_action C j γ y).2
        have hz : combSiteAction C γ y ∈ T := by
          unfold T
          rw [hitTooth_mem]
          omega
        simp [F, hz])
      (fun γ => by
        rw [abs_div, abs_of_pos hA', div_le_iff₀ hA', mul_comm]
        exact hbound y hy γ)
    rw [tsum_div_const, abs_div, abs_of_pos hA', div_le_iff₀ hA',
      mul_comm _ A] at htail
    exact htail
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y ∈ T, A * (K * Real.exp (-b * (hitDepth j y : ℝ))) :=
      Finset.sum_le_sum hrow
    _ = A * (K * ∑ y ∈ T, Real.exp (-b * (hitDepth j y : ℝ))) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ A * (K * M) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (hit_exp_sum_inj T (hitDepth j) (hitTooth_depth_inj C j) b M hsum)
        hK.le) hA
    _ = _ := by unfold A; ring

private theorem hit_tooth_weighted (μ : ExpTailSymmetricLaw) (c : Colour) :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧
      ∀ {ι : Type} [DecidableEq ι] (C : Comb ι) (j : ι) (r : ℕ),
        C.colour j = c →
        4 * r ≤ C.len j →
        ∀ (p : ℝ) (f : CombSite C → ℝ),
          0 ≤ p →
          (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
          (∀ y ∈ tipBall C j r, f y = 1) →
          (∀ y, f y ≤ p * ((combDist CombSite.root y : ℝ) / μ.eta)) →
          |∑ y ∈ hitTooth C j,
              (f y - hitCut C j y) * hitError C μ j y| ≤
            K * (Real.exp (-b * (r : ℝ)) + p * (C.attach j : ℝ)) := by
  obtain ⟨K, b, hK, hb, he⟩ := hitError_tooth_exp μ c
  have hb' : 0 < b / 2 := by positivity
  obtain ⟨M, hM, hsum⟩ := hit_exp_sum_bound (b / 2) hb'
  have hη := hit_eta_pos μ
  let A := (1 + (b / 2)⁻¹) / μ.eta
  have hA : 0 < A := by unfold A; positivity
  refine ⟨K * (1 + A) * (2 * M), b / 2, by positivity, hb', ?_⟩
  intro ι _ C j r hc hr p f hp hf hball hgreen
  let T := hitTooth C j
  let d := fun y : CombSite C =>
    min (hitDepth j y) (C.len j - hitDepth j y)
  let E := Real.exp (-(b / 2) * (r : ℝ))
  let P := p * (C.attach j : ℝ)
  have hE : 0 < E := Real.exp_pos _
  have ha := hit_attach_real C j
  have ha' : 0 < (C.attach j : ℝ) := by linarith
  have hP : 0 ≤ P := by unfold P; positivity
  have hrow (y : CombSite C) (hy : y ∈ T) :
      |(f y - hitCut C j y) * hitError C μ j y| ≤
        (K * (1 + A) * (E + P)) * Real.exp (-(b / 2) * (d y : ℝ)) := by
    have he' : |hitError C μ j y| ≤ K * Real.exp (-b * (d y : ℝ)) := by
      obtain ⟨k, hk, hl, rfl⟩ := hitDepth_pos j y ((hitTooth_mem C j y).mp hy)
      unfold d
      rw [hitDepth_tooth]
      exact he C j hc k hk hl
    rw [abs_mul]
    by_cases h : C.len j / 2 < hitDepth j y
    · rw [show hitCut C j y = 1 from if_pos h]
      by_cases hmem : y ∈ tipBall C j r
      · rw [hball y hmem, sub_self, abs_zero, zero_mul]
        positivity
      have hl := C.len_ge_three j
      rw [hit_mem_iff C j r (by omega)] at hmem
      have hd : r ≤ d y := by unfold d; omega
      have hd' : (r : ℝ) ≤ (d y : ℝ) := by exact_mod_cast hd
      have hdiff : |f y - 1| ≤ 1 := by
        rw [abs_of_nonpos (sub_nonpos.mpr (hf y).2)]
        linarith [(hf y).1]
      have hcoeff : K * E ≤ K * (1 + A) * (E + P) := by
        calc
          _ ≤ K * (E + P) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hP) hK.le
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right hK.le (by linarith)) (by positivity)
      calc
        _ ≤ |hitError C μ j y| :=
          mul_le_of_le_one_left (abs_nonneg _) hdiff
        _ ≤ _ := he'
        _ ≤ K * (E * Real.exp (-(b / 2) * (d y : ℝ))) :=
          mul_le_mul_of_nonneg_left (hit_exp_split b hb _ _ hd') hK.le
        _ = K * E * Real.exp (-(b / 2) * (d y : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
    · rw [show hitCut C j y = 0 from if_neg h, sub_zero,
        abs_of_nonneg (hf y).1]
      have hd : d y = hitDepth j y := by
        unfold d
        exact min_eq_left (by omega)
      have hd₀ : 0 ≤ (d y : ℝ) := Nat.cast_nonneg _
      have hfg : f y ≤ (P / μ.eta) * (1 + (d y : ℝ)) := by
        apply (hgreen y).trans
        rw [hit_distance_tooth C j y hy, ← hd]
        have h₁ : (C.attach j : ℝ) + (d y : ℝ) ≤
            (C.attach j : ℝ) * (1 + (d y : ℝ)) := by
          nlinarith [mul_le_mul_of_nonneg_right ha hd₀]
        calc
          _ ≤ p * (((C.attach j : ℝ) * (1 + (d y : ℝ))) / μ.eta) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right h₁ hη.le) hp
          _ = _ := by unfold P; ring
      have hcoeff : K * A * P ≤ K * (1 + A) * (E + P) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (by linarith) hK.le)
          (le_add_of_nonneg_left hE.le) hP (by positivity)
      calc
        _ ≤ ((P / μ.eta) * (1 + (d y : ℝ))) *
            (K * Real.exp (-b * (d y : ℝ))) :=
          mul_le_mul hfg he' (abs_nonneg _) (by positivity)
        _ = (K * P / μ.eta) *
            ((1 + (d y : ℝ)) * Real.exp (-b * (d y : ℝ))) := by ring
        _ ≤ (K * P / μ.eta) *
            ((1 + (b / 2)⁻¹) * Real.exp (-(b / 2) * (d y : ℝ))) :=
          mul_le_mul_of_nonneg_left (hit_exp_linear b hb _ hd₀) (by positivity)
        _ = K * A * P * Real.exp (-(b / 2) * (d y : ℝ)) := by
          unfold A
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y ∈ T, (K * (1 + A) * (E + P)) *
          Real.exp (-(b / 2) * (d y : ℝ)) := Finset.sum_le_sum hrow
    _ = (K * (1 + A) * (E + P)) *
          ∑ y ∈ T, Real.exp (-(b / 2) * (d y : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ (K * (1 + A) * (E + P)) * (2 * M) :=
      mul_le_mul_of_nonneg_left
        (hit_exp_sum_tooth C j (b / 2) M hsum) (by positivity)
    _ = _ := by unfold E P; ring

private theorem hitForm_cut_difference {ι : Type} [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (j : ι)
    (f : CombSite C → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    hitForm C μ j f - hitForm C μ j (hitCut C j) =
      -(∑ y ∈ hitTooth C j, (f y - hitCut C j y) * hitError C μ j y) -
        ∑ y ∈ hitTooth C j, ∑' γ : W9, μ.prob γ *
          (if combSiteAction C γ y ∈ hitTooth C j then 0
           else hitPhi C μ j y * f (combSiteAction C γ y)) := by
  have hf' (y : CombSite C) : |f y| ≤ 1 := by
    rw [abs_of_nonneg (hf y).1]
    exact (hf y).2
  have hg (y : CombSite C) : |hitCut C j y| ≤ 1 := by
    rw [abs_of_nonneg (hitCut_range C j y).1]
    exact (hitCut_range C j y).2
  have hz (y : CombSite C) (γ : W9) :
      μ.prob γ * (if combSiteAction C γ y ∈ hitTooth C j then 0
        else hitPhi C μ j y * hitCut C j (combSiteAction C γ y)) = 0 := by
    split
    · simp
    next h => simp [hitCut_off C j _ h]
  rw [hitForm_exchange C μ j f 1 hf',
    hitForm_exchange C μ j (hitCut C j) 1 hg]
  simp_rw [hz, tsum_zero, Finset.sum_const_zero, sub_mul,
    Finset.sum_sub_distrib]
  ring

private theorem hitForm_cut_weight (μ : ExpTailSymmetricLaw) (c : Colour) :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧
      ∀ {ι : Type} [DecidableEq ι] (C : Comb ι) (j : ι) (r : ℕ),
        C.colour j = c →
        4 * r ≤ C.len j →
        ∀ (p : ℝ) (f : CombSite C → ℝ),
          0 ≤ p →
          (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
          (∀ y ∈ tipBall C j r, f y = 1) →
          (∀ y, f y ≤ p * ((combDist CombSite.root y : ℝ) / μ.eta)) →
          |hitForm C μ j f - hitForm C μ j (hitCut C j)| ≤
            K * (Real.exp (-b * (r : ℝ)) + p * (C.attach j : ℝ)) := by
  obtain ⟨K, b, hK, hb, ht⟩ := hit_tooth_weighted μ c
  obtain ⟨L, hL, ho⟩ := hit_off_weighted μ c
  refine ⟨K + L, b, by positivity, hb, ?_⟩
  intro ι _ C j r hc hr p f hp hf hball hgreen
  rw [hitForm_cut_difference C μ j f hf]
  apply (abs_sub _ _).trans
  rw [abs_neg, add_mul]
  apply add_le_add (ht C j r hc hr p f hp hf hball hgreen)
  exact (ho C j hc p f hp hf hgreen).trans
    (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.exp_pos _).le) hL.le)

private def hitUpper {ι : Type} [DecidableEq ι] (C : Comb ι) (j : ι) :
    Finset (CombSite C) :=
  (hitTooth C j).filter fun y => C.len j / 2 < hitDepth j y

private theorem hitUpper_mem {ι : Type} [DecidableEq ι]
    (C : Comb ι) (j : ι) (y : CombSite C) :
    y ∈ hitUpper C j ↔ C.len j / 2 < hitDepth j y := by
  simp only [hitUpper, Finset.mem_filter, hitTooth_mem]
  omega

private def hitCrossRow {ι : Type} [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (j : ι)
    (y : CombSite C) (γ : W9) : ℝ :=
  if combSiteAction C γ y ∈ hitUpper C j then 0
  else hitPhi C μ j y - hitPhi C μ j (combSiteAction C γ y)

private theorem hit_internal_exchange {ι : Type} (C : Comb ι)
    (s : Finset (CombSite C)) (H : CombSite C → ℝ) (γ : W9) :
    (∑ y ∈ s, if combSiteAction C γ y ∈ s then
      H y - H (combSiteAction C γ y) else 0) =
    -(∑ y ∈ s, if combSiteAction C γ⁻¹ y ∈ s then
      H y - H (combSiteAction C γ⁻¹ y) else 0) := by
  let F := fun y => if y ∈ s then
    (if combSiteAction C γ y ∈ s then H y - H (combSiteAction C γ y) else 0)
    else 0
  have hback (y : CombSite C) :
      F (combSiteAction C γ⁻¹ y) =
        if y ∈ s then
          -(if combSiteAction C γ⁻¹ y ∈ s then
            H y - H (combSiteAction C γ⁻¹ y) else 0)
        else 0 := by
    have h := hit_action_inverse C γ⁻¹ y
    rw [inv_inv] at h
    unfold F
    rw [h]
    split_ifs <;> ring
  calc
    _ = ∑ y ∈ s, F y := by
      apply Finset.sum_congr rfl
      intro y hy
      simp only [F, if_pos hy]
    _ = ∑' y, F y := (tsum_eq_sum (fun y hy => by simp [F, hy])).symm
    _ = ∑' y, F (combSiteAction C γ⁻¹ y) :=
      ((combSitePerm C γ⁻¹).tsum_eq F).symm
    _ = ∑ y ∈ s, F (combSiteAction C γ⁻¹ y) := by
      apply tsum_eq_sum
      intro y hy
      rw [hback, if_neg hy]
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro y hy
      rw [hback, if_pos hy]

private theorem hitForm_cut_rows {ι : Type} [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (j : ι) :
    hitForm C μ j (hitCut C j) =
      ∑ y ∈ hitUpper C j, ∑' γ : W9, μ.prob γ * hitCrossRow C μ j y γ := by
  let S := hitUpper C j
  let H := hitPhi C μ j
  let g := combSiteAction C
  let F := fun (y : CombSite C) (γ : W9) =>
    if g γ y ∈ S then H y - H (g γ y) else 0
  let A := (C.len j : ℝ) + |lineB (C.colour j) μ|
  have hA : 0 ≤ A := by unfold A; positivity
  have hF (y : CombSite C) :
      Summable (fun γ => μ.prob γ * F y γ) := by
    apply hit_bounded_summable μ _ (A + A)
    intro γ
    unfold F
    split
    · exact (abs_sub _ _).trans
        (add_le_add (hitPhi_bound C μ j _) (hitPhi_bound C μ j _))
    · rw [abs_zero]
      positivity
  have hR (y : CombSite C) :
      Summable (fun γ => μ.prob γ * hitCrossRow C μ j y γ) := by
    apply hit_bounded_summable μ _ (A + A)
    intro γ
    unfold hitCrossRow
    split
    · rw [abs_zero]
      positivity
    · exact (abs_sub _ _).trans
        (add_le_add (hitPhi_bound C μ j _) (hitPhi_bound C μ j _))
  have hzero : (∑ y ∈ S, ∑' γ : W9, μ.prob γ * F y γ) = 0 := by
    rw [← (hit_sum_average μ S F (fun y _ => hF y)).tsum_eq]
    let G := fun γ : W9 => ∑ y ∈ S, F y γ
    have hinv (γ : W9) : G γ = -G γ⁻¹ :=
      hit_internal_exchange C S H γ
    have he : (∑' γ, μ.prob γ * G γ) =
        -(∑' γ, μ.prob γ * G γ) := by
      calc
        _ = ∑' γ, μ.prob γ * (-G γ⁻¹) := by
          apply tsum_congr
          intro γ
          exact congrArg (μ.prob γ * ·) (hinv γ)
        _ = -(∑' γ, μ.prob γ * G γ⁻¹) := by
          simp only [mul_neg, tsum_neg]
        _ = _ := by rw [hit_inverse_average μ G]
    change (∑' γ, μ.prob γ * G γ) = 0
    linarith
  have hsplit (y : CombSite C) :
      -hitError C μ j y =
        (∑' γ, μ.prob γ * F y γ) +
          ∑' γ, μ.prob γ * hitCrossRow C μ j y γ := by
    rw [← (hF y).tsum_add (hR y)]
    unfold hitError
    rw [neg_sub]
    calc
      _ = (∑' γ, μ.prob γ * H y) -
          ∑' γ, μ.prob γ * H (g γ y) := by
        rw [tsum_mul_right, μ.tsum_prob, one_mul]
      _ = _ := by
        have hsH : Summable (fun γ => μ.prob γ * H (g γ y)) :=
          hitPhi_summable C μ j y
        rw [← (μ.summable_prob.mul_right (H y)).tsum_sub hsH]
        apply tsum_congr
        intro γ
        unfold F hitCrossRow S g H
        split <;> ring
  have hcut (y : CombSite C) : |hitCut C j y| ≤ 1 := by
    rw [abs_of_nonneg (hitCut_range C j y).1]
    exact (hitCut_range C j y).2
  have hout (y : CombSite C) (γ : W9) :
      μ.prob γ * (if combSiteAction C γ y ∈ hitTooth C j then 0
        else H y * hitCut C j (combSiteAction C γ y)) = 0 := by
    split
    · simp
    next h => simp [hitCut_off C j _ h]
  have hform : hitForm C μ j (hitCut C j) =
      ∑ y ∈ S, -hitError C μ j y := by
    rw [hitForm_exchange C μ j (hitCut C j) 1 hcut]
    change -(∑ y ∈ hitTooth C j, hitCut C j y * hitError C μ j y) -
      (∑ y ∈ hitTooth C j, ∑' γ, μ.prob γ *
        (if combSiteAction C γ y ∈ hitTooth C j then 0
         else H y * hitCut C j (combSiteAction C γ y))) = _
    simp_rw [hout, tsum_zero, Finset.sum_const_zero, sub_zero]
    unfold S hitUpper
    rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro y _
    unfold hitCut
    split <;> simp
  rw [hform]
  simp_rw [hsplit, Finset.sum_add_distrib, hzero, zero_add]
  rfl

private def hitLineCross (c : Colour) (μ : ExpTailSymmetricLaw)
    (m k : ℤ) (γ : W9) : ℝ :=
  if lineAction c γ k ≤ m then
    lineH c μ k - lineH c μ (lineAction c γ k)
  else 0

private theorem hitLineCross_bound (c : Colour) (μ : ExpTailSymmetricLaw)
    (m k : ℤ) (γ : W9) :
    |hitLineCross c μ m k γ| ≤
      (γ.wordLength : ℝ) + 2 * |lineB c μ| := by
  unfold hitLineCross
  split
  · rw [abs_sub_comm]
    exact hit_lineH_word_bound c μ γ k
  · rw [abs_zero]
    positivity

private theorem hitLineCross_summable (c : Colour) (μ : ExpTailSymmetricLaw)
    (m k : ℤ) :
    Summable (fun γ => μ.prob γ * hitLineCross c μ m k γ) := by
  apply Summable.of_norm_bounded (hit_weight_summable μ (2 * |lineB c μ|))
  intro γ
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (μ.pos γ)]
  exact mul_le_mul_of_nonneg_left (hitLineCross_bound c μ m k γ) (μ.pos γ).le

private theorem hitCrossRow_bound {ι : Type} [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (j : ι)
    (y : CombSite C) (γ : W9) :
    |hitCrossRow C μ j y γ| ≤
      (γ.wordLength : ℝ) + 2 * |lineB (C.colour j) μ| := by
  unfold hitCrossRow
  split
  · rw [abs_zero]
    positivity
  · rw [abs_sub_comm]
    exact hitPhi_action_bound C μ j γ y

private theorem hitCrossRow_summable {ι : Type} [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (j : ι) (y : CombSite C) :
    Summable (fun γ => μ.prob γ * hitCrossRow C μ j y γ) := by
  apply Summable.of_norm_bounded
    (hit_weight_summable μ (2 * |lineB (C.colour j) μ|))
  intro γ
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (μ.pos γ)]
  exact mul_le_mul_of_nonneg_left (hitCrossRow_bound C μ j y γ) (μ.pos γ).le

private theorem hit_cross_interior {ι : Type} [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (j : ι) (r : ℕ)
    (hr : 4 * r ≤ C.len j) (y : CombSite C) (hy : y ∈ hitUpper C j)
    (γ : W9)
    (hγ : γ.wordLength < max r (hitDepth j y - C.len j / 2)) :
    hitCrossRow C μ j y γ =
      hitLineCross (C.colour j) μ (C.len j / 2 : ℕ) (hitDepth j y : ℤ) γ := by
  have htop := (hitUpper_mem C j y).mp hy
  by_cases h : γ.wordLength < hitDepth j y - C.len j / 2
  · have hd := (hitDepth_action C j γ y).2
    have hmem : combSiteAction C γ y ∈ hitUpper C j :=
      (hitUpper_mem C j _).mpr (by omega)
    have hline := (abs_le.mp
      (lineAction_dist_le (C.colour j) γ (hitDepth j y : ℤ))).1
    have hnat : C.len j / 2 + γ.wordLength < hitDepth j y := by omega
    have hint : ((C.len j / 2 : ℕ) : ℤ) + (γ.wordLength : ℤ) <
        (hitDepth j y : ℤ) := by exact_mod_cast hnat
    have hn : ¬lineAction (C.colour j) γ (hitDepth j y : ℤ) ≤
        ((C.len j / 2 : ℕ) : ℤ) := by omega
    simp only [hitCrossRow, hitLineCross, if_pos hmem, if_neg hn]
  have hsmall : γ.wordLength < min (hitDepth j y) (C.len j - hitDepth j y) := by
    omega
  obtain ⟨k, hk, hl, rfl⟩ := hitDepth_pos j y (by omega)
  rw [hitDepth_tooth] at hsmall
  obtain ⟨k', hk', hl', hcomb, hline⟩ :=
    hit_action_interior C j γ k hk hl hsmall
  unfold hitCrossRow hitLineCross
  rw [hitDepth_tooth, hcomb, hitPhi_tooth, hitPhi_tooth, ← hline]
  simp only [hitUpper_mem, hitDepth_tooth]
  split_ifs <;> first | rfl | omega

private theorem hit_cross_row_error (μ : ExpTailSymmetricLaw) (c : Colour) :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧
      ∀ {ι : Type} [DecidableEq ι] (C : Comb ι) (j : ι) (r : ℕ),
        C.colour j = c → 4 * r ≤ C.len j →
        ∀ y ∈ hitUpper C j,
          |(∑' γ, μ.prob γ * hitCrossRow C μ j y γ) -
            ∑' γ, μ.prob γ * hitLineCross c μ
              (C.len j / 2 : ℕ) (hitDepth j y : ℤ) γ| ≤
          K * Real.exp (-b * ((max r
            (hitDepth j y - C.len j / 2) : ℕ) : ℝ)) := by
  obtain ⟨K, b, hK, hb, ht⟩ :=
    hit_exp_tail μ (2 * |lineB c μ|) (by positivity)
  refine ⟨2 * K, b, by positivity, hb, ?_⟩
  intro ι _ C j r hc hr y hy
  let n := max r (hitDepth j y - C.len j / 2)
  let R := hitCrossRow C μ j y
  let L := hitLineCross c μ (C.len j / 2 : ℕ) (hitDepth j y : ℤ)
  let F := fun γ => μ.prob γ * R γ - μ.prob γ * L γ
  let G := fun γ : W9 => if n ≤ γ.wordLength then
    μ.prob γ * ((γ.wordLength : ℝ) + 2 * |lineB c μ|) else 0
  have hsR : Summable (fun γ => μ.prob γ * R γ) :=
    hitCrossRow_summable C μ j y
  have hsL : Summable (fun γ => μ.prob γ * L γ) :=
    hitLineCross_summable c μ _ _
  have hsF : Summable F := hsR.sub hsL
  have hsG : Summable G := by
    apply Summable.of_nonneg_of_le _ _
      (hit_weight_summable μ (2 * |lineB c μ|))
    · intro γ
      unfold G
      split
      · exact mul_nonneg (μ.pos γ).le (by positivity)
      · exact le_rfl
    · intro γ
      unfold G
      split
      · exact le_rfl
      · exact mul_nonneg (μ.pos γ).le (by positivity)
  have hbound (γ : W9) : ‖F γ‖ ≤ 2 * G γ := by
    rw [Real.norm_eq_abs]
    unfold F G
    by_cases h : n ≤ γ.wordLength
    · rw [if_pos h, ← mul_sub, abs_mul, abs_of_pos (μ.pos γ)]
      have h₁ := hitCrossRow_bound C μ j y γ
      rw [hc] at h₁
      have h₂ := hitLineCross_bound c μ
        (C.len j / 2 : ℕ) (hitDepth j y : ℤ) γ
      have h₃ : |R γ - L γ| ≤
          2 * ((γ.wordLength : ℝ) + 2 * |lineB c μ|) := by
        apply (abs_sub _ _).trans
        unfold R L
        linarith
      calc
        _ ≤ μ.prob γ * (2 * ((γ.wordLength : ℝ) + 2 * |lineB c μ|)) :=
          mul_le_mul_of_nonneg_left h₃ (μ.pos γ).le
        _ = _ := by ring
    · have he := hit_cross_interior C μ j r hr y hy γ (lt_of_not_ge h)
      rw [hc] at he
      change R γ = L γ at he
      simp [he, h]
  change |(∑' γ, μ.prob γ * R γ) - ∑' γ, μ.prob γ * L γ| ≤
    2 * K * Real.exp (-b * (n : ℝ))
  rw [← hsR.tsum_sub hsL, ← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hsF.norm).trans
  apply (hsF.norm.tsum_le_tsum hbound (hsG.mul_left 2)).trans
  rw [tsum_mul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ht n) (by norm_num)

private theorem hit_cross_finite_error (μ : ExpTailSymmetricLaw) (c : Colour) :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧
      ∀ {ι : Type} [DecidableEq ι] (C : Comb ι) (j : ι) (r : ℕ),
        C.colour j = c → 4 * r ≤ C.len j →
        |hitForm C μ j (hitCut C j) -
          ∑ y ∈ hitUpper C j, ∑' γ, μ.prob γ * hitLineCross c μ
            (C.len j / 2 : ℕ) (hitDepth j y : ℤ) γ| ≤
          K * Real.exp (-b * (r : ℝ)) := by
  obtain ⟨K, b, hK, hb, he⟩ := hit_cross_row_error μ c
  have hb' : 0 < b / 2 := by positivity
  obtain ⟨M, hM, hs⟩ := hit_exp_sum_bound (b / 2) hb'
  refine ⟨K * M, b / 2, by positivity, hb', ?_⟩
  intro ι _ C j r hc hr
  let S := hitUpper C j
  let d := fun y : CombSite C => hitDepth j y - C.len j / 2
  have hinj : Set.InjOn d (↑S : Set (CombSite C)) := by
    intro x hx y hy h
    have hx' := (hitUpper_mem C j x).mp hx
    have hy' := (hitUpper_mem C j y).mp hy
    apply hitTooth_depth_inj C j
      ((hitTooth_mem C j x).mpr (by omega))
      ((hitTooth_mem C j y).mpr (by omega))
    unfold d at h
    omega
  rw [hitForm_cut_rows, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y ∈ S, (K * Real.exp (-(b / 2) * (r : ℝ))) *
          Real.exp (-(b / 2) * (d y : ℝ)) := by
      apply Finset.sum_le_sum
      intro y hy
      apply (he C j r hc hr y hy).trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hK.le
      rw [← Real.exp_add, Real.exp_le_exp]
      have h₁ : (r : ℝ) ≤ ((max r (d y) : ℕ) : ℝ) := by
        exact_mod_cast le_max_left r (d y)
      have h₂ : (d y : ℝ) ≤ ((max r (d y) : ℕ) : ℝ) := by
        exact_mod_cast le_max_right r (d y)
      change -b * ((max r (d y) : ℕ) : ℝ) ≤ _
      nlinarith
    _ = (K * Real.exp (-(b / 2) * (r : ℝ))) *
          ∑ y ∈ S, Real.exp (-(b / 2) * (d y : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ (K * Real.exp (-(b / 2) * (r : ℝ))) * M :=
      mul_le_mul_of_nonneg_left (hit_exp_sum_inj S d hinj _ M hs) (by positivity)
    _ = _ := by ring

private theorem hit_line_cross_flux (μ : ExpTailSymmetricLaw) (c : Colour)
    (m : ℤ) :
    (∑' k : {k : ℤ // m < k}, ∑' γ, μ.prob γ *
      hitLineCross c μ m k.val γ) = conductanceD c μ := by
  obtain ⟨hs, he⟩ := line_flux_identity c μ m
  let L := {z : ℤ // z ≤ m}
  let R := {z : ℤ // m < z}
  let flux : L × R → ℝ := fun p =>
    lineP c μ p.1.val p.2.val * (lineH c μ p.2.val - lineH c μ p.1.val)
  have hs' : Summable (fun p : R × L => flux (p.2, p.1)) :=
    hs.comp_injective (Equiv.prodComm R L).injective
  rw [← he]
  change _ = ∑' p : L × R, flux p
  rw [← (Equiv.prodComm R L).tsum_eq flux]
  change _ = ∑' p : R × L, flux (p.2, p.1)
  rw [hs'.tsum_prod]
  apply tsum_congr
  intro k
  let H := fun z : ℤ => if z ≤ m then lineH c μ k.val - lineH c μ z else 0
  have hH : Summable (fun γ =>
      μ.prob γ * H (lineAction c γ k.val)) :=
    hitLineCross_summable c μ m k.val
  change (∑' γ, μ.prob γ * H (lineAction c γ k.val)) = _
  rw [hit_line_push c μ k.val H hH]
  let s : Set ℤ := {z | z ≤ m}
  let F := fun z : ℤ => lineP c μ z k.val * (lineH c μ k.val - lineH c μ z)
  change _ = ∑' z : s, F z.val
  rw [tsum_subtype]
  apply tsum_congr
  intro z
  rw [lineP_symm c μ k.val z]
  by_cases h : z ≤ m
  · simp [Set.indicator, H, F, s, h]
  · simp [Set.indicator, H, F, s, h]

private theorem hit_line_row_exp (μ : ExpTailSymmetricLaw) (c : Colour) :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧
      ∀ (m k : ℤ), m < k →
        |∑' γ, μ.prob γ * hitLineCross c μ m k γ| ≤
          K * Real.exp (-b * ((k - m).toNat : ℝ)) := by
  obtain ⟨K, b, hK, hb, ht⟩ :=
    hit_exp_tail μ (2 * |lineB c μ|) (by positivity)
  refine ⟨K, b, hK, hb, ?_⟩
  intro m k hk
  let n := (k - m).toNat
  let G := fun γ : W9 => if n ≤ γ.wordLength then
    μ.prob γ * ((γ.wordLength : ℝ) + 2 * |lineB c μ|) else 0
  have hs := hitLineCross_summable c μ m k
  have hG : Summable G := by
    refine Summable.of_nonneg_of_le ?_ ?_
      (hit_weight_summable μ (2 * |lineB c μ|))
    · intro γ
      unfold G
      split
      · exact mul_nonneg (μ.pos γ).le (by positivity)
      · exact le_rfl
    · intro γ
      unfold G
      split
      · exact le_rfl
      · exact mul_nonneg (μ.pos γ).le (by positivity)
  have hbound (γ : W9) :
      ‖μ.prob γ * hitLineCross c μ m k γ‖ ≤ G γ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (μ.pos γ)]
    unfold G
    split
    · exact mul_le_mul_of_nonneg_left (hitLineCross_bound c μ m k γ)
        (μ.pos γ).le
    next h =>
      have hd := (abs_le.mp (lineAction_dist_le c γ k)).1
      have hn : ¬lineAction c γ k ≤ m := by
        unfold n at h
        omega
      simp [hitLineCross, hn]
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs.norm).trans
    ((hs.norm.tsum_le_tsum hbound hG).trans (ht n))

private theorem hit_line_omitted_tail (μ : ExpTailSymmetricLaw) (c : Colour) :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧
      ∀ {ι : Type} [DecidableEq ι] (C : Comb ι) (j : ι) (r : ℕ),
        4 * r ≤ C.len j →
        |(∑ y ∈ hitUpper C j, ∑' γ, μ.prob γ * hitLineCross c μ
            (C.len j / 2 : ℕ) (hitDepth j y : ℤ) γ) -
          conductanceD c μ| ≤ K * Real.exp (-b * (r : ℝ)) := by
  obtain ⟨K, b, hK, hb, he⟩ := hit_line_row_exp μ c
  have hb' : 0 < b / 2 := by positivity
  obtain ⟨M, hM, hsum⟩ := hit_exp_sum_bound (b / 2) hb'
  refine ⟨K * M, b / 2, by positivity, hb', ?_⟩
  intro ι _ C j r hr
  let m : ℤ := (C.len j / 2 : ℕ)
  let R := {k : ℤ // m < k}
  let S := hitUpper C j
  let d : R → ℕ := fun k => (k.val - m).toNat
  let F : R → ℝ := fun k =>
    ∑' γ, μ.prob γ * hitLineCross c μ m k.val γ
  let u : CombSite C → R := fun y =>
    if h : m < (hitDepth j y : ℤ) then ⟨_, h⟩ else ⟨m + 1, by omega⟩
  have hu (y : CombSite C) (hy : y ∈ S) :
      (u y).val = (hitDepth j y : ℤ) := by
    have h : m < (hitDepth j y : ℤ) := by
      unfold m
      exact_mod_cast (hitUpper_mem C j y).mp hy
    simp [u, h]
  have hinj : Set.InjOn u (↑S : Set (CombSite C)) := by
    intro x hx y hy h
    have h' := congrArg Subtype.val h
    rw [hu x hx, hu y hy] at h'
    apply hitTooth_depth_inj C j
      (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
    exact_mod_cast h'
  let T := S.image u
  have hfinite :
      (∑ y ∈ hitUpper C j, ∑' γ, μ.prob γ * hitLineCross c μ
        (C.len j / 2 : ℕ) (hitDepth j y : ℤ) γ) = ∑ k ∈ T, F k := by
    unfold T
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro y hy
    unfold F
    rw [hu y hy]
  have hfull : (∑' k, F k) = conductanceD c μ :=
    hit_line_cross_flux μ c m
  have hsF : Summable F := by
    by_contra h
    have hz := tsum_eq_zero_of_not_summable h
    exact (conductanceD_pos c μ).ne' (hfull.symm.trans hz)
  have hdist : Function.Injective d := by
    intro x y h
    apply Subtype.ext
    have hx := x.property
    have hy := y.property
    unfold d at h
    omega
  have hfar (k : R) (hk : k ∉ T) : r ≤ d k := by
    have hkm := k.property
    have hml : m = ((C.len j / 2 : ℕ) : ℤ) := rfl
    have hbig : (C.len j : ℤ) < k.val := by
      by_contra hn
      have hk₁ : 1 ≤ k.val.toNat := by omega
      have hk₂ : k.val.toNat ≤ C.len j := by omega
      let y : CombSite C := .tooth j k.val.toNat hk₁ hk₂
      have hdepth : hitDepth j y = k.val.toNat :=
        hitDepth_tooth j _ _ _
      have hy : y ∈ S := by
        apply (hitUpper_mem C j y).mpr
        omega
      apply hk
      refine Finset.mem_image.mpr ⟨y, hy, ?_⟩
      apply Subtype.ext
      rw [hu y hy, hdepth]
      omega
    unfold d
    omega
  let I : R → ℝ := fun k => if k ∈ T then F k else 0
  let O : R → ℝ := fun k => F k - I k
  have hsI : Summable I := by
    apply summable_of_ne_finset_zero (s := T)
    intro k hk
    simp [I, hk]
  have hsO : Summable O := hsF.sub hsI
  have heI : (∑' k, I k) = ∑ k ∈ T, F k := by
    rw [tsum_eq_sum (s := T) (fun k hk => by simp [I, hk])]
    apply Finset.sum_congr rfl
    intro k hk
    simp [I, hk]
  have heO : (∑' k, O k) = conductanceD c μ - ∑ k ∈ T, F k := by
    unfold O
    rw [hsF.tsum_sub hsI, hfull, heI]
  let A := K * Real.exp (-(b / 2) * (r : ℝ))
  have hA : 0 ≤ A := by unfold A; positivity
  have hrow (k : R) :
      ‖O k‖ ≤ A * Real.exp (-(b / 2) * (d k : ℝ)) := by
    by_cases hk : k ∈ T
    · simp only [O, I, if_pos hk, sub_self, norm_zero]
      positivity
    · simp only [O, I, if_neg hk, sub_zero, Real.norm_eq_abs]
      have hdk : (r : ℝ) ≤ (d k : ℝ) := by
        exact_mod_cast hfar k hk
      apply (he m k.val k.property).trans
      change K * Real.exp (-b * (d k : ℝ)) ≤ _
      unfold A
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hit_exp_split b hb _ _ hdk) hK.le
  have hpartial (s : Finset R) : (∑ k ∈ s, ‖O k‖) ≤ A * M := by
    apply (Finset.sum_le_sum (fun k _ => hrow k)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (hit_exp_sum_inj s d hdist.injOn _ M hsum) hA
  have hlim : Tendsto (fun s : Finset R => ∑ k ∈ s, ‖O k‖)
      atTop (𝓝 (∑' k, ‖O k‖)) := hsO.norm.hasSum
  have htotal : (∑' k, ‖O k‖) ≤ A * M :=
    le_of_tendsto hlim (Eventually.of_forall hpartial)
  rw [hfinite, abs_sub_comm, ← heO, ← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hsO.norm).trans
  apply htotal.trans
  unfold A
  exact le_of_eq (by ring)

private theorem hit_cut_flux (μ : ExpTailSymmetricLaw) (c : Colour) :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧
      ∀ {ι : Type} [DecidableEq ι] (C : Comb ι) (j : ι) (r : ℕ),
        C.colour j = c → 4 * r ≤ C.len j →
        |hitForm C μ j (hitCut C j) - conductanceD c μ| ≤
          K * Real.exp (-b * (r : ℝ)) := by
  obtain ⟨K, b, hK, hb, he⟩ := hit_cross_finite_error μ c
  obtain ⟨L, d, hL, hd, ht⟩ := hit_line_omitted_tail μ c
  refine ⟨K + L, min b d, by positivity, lt_min hb hd, ?_⟩
  intro ι _ C j r hc hr
  have h₁ := he C j r hc hr
  have h₂ := ht C j r hr
  apply (abs_sub_le _ (∑ y ∈ hitUpper C j, ∑' γ, μ.prob γ *
    hitLineCross c μ (C.len j / 2 : ℕ) (hitDepth j y : ℤ) γ) _).trans
  rw [add_mul]
  apply add_le_add
  · apply h₁.trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
        (Nat.cast_nonneg _))
  · apply h₂.trans
    apply mul_le_mul_of_nonneg_left _ hL.le
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _))
        (Nat.cast_nonneg _))

private theorem hit_weighted_error (μ : ExpTailSymmetricLaw) (c : Colour) :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧
      ∀ {ι : Type} [DecidableEq ι] (C : Comb ι) (j : ι) (r : ℕ),
        C.colour j = c →
        (C.attach j : ℝ) ≤ (C.len j : ℝ) →
        (Real.log (C.len j : ℝ)) ^ 2 ≤ (r : ℝ) →
        4 * r ≤ C.len j →
        ∀ (p : ℝ) (f : CombSite C → ℝ),
          0 ≤ p → p ≤ 1 →
          (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
          (∀ y ∈ tipBall C j r, f y = 1) →
          (∀ y, f y ≤ p * ((combDist CombSite.root y : ℝ) / μ.eta)) →
          |hitForm C μ j f - conductanceD c μ| ≤
            K * (Real.exp (-b * (r : ℝ)) +
              p * ((r : ℝ) + (C.attach j : ℝ))) := by
  obtain ⟨K, b, hK, hb, hw⟩ := hitForm_cut_weight μ c
  obtain ⟨L, d, hL, hd, he⟩ := hit_cut_flux μ c
  refine ⟨K + L, min b d, by positivity, lt_min hb hd, ?_⟩
  intro ι _ C j r hc _ _ hr p f hp _ hf hball hgreen
  have h₁ := hw C j r hc hr p f hp hf hball hgreen
  have h₂ := he C j r hc hr
  have ha : 0 ≤ (C.attach j : ℝ) := by linarith [hit_attach_real C j]
  have hr' : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  apply (abs_sub_le _ (hitForm C μ j (hitCut C j)) _).trans
  rw [add_mul]
  apply add_le_add
  · apply h₁.trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply add_le_add
    · exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hr')
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hr') hp
  · apply h₂.trans
    apply mul_le_mul_of_nonneg_left _ hL.le
    apply le_trans _ (le_add_of_nonneg_right
      (mul_nonneg hp (add_nonneg hr' ha)))
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hr')

private theorem hit_flux_colour (μ : ExpTailSymmetricLaw) (c : Colour) :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧
      ∀ {ι : Type} [Countable ι] [DecidableEq ι]
        (C : Comb ι) (j : ι) (r : ℕ),
        C.colour j = c →
        (C.attach j : ℝ) ≤ (C.len j : ℝ) →
        (Real.log (C.len j : ℝ)) ^ 2 ≤ (r : ℝ) →
        4 * r ≤ C.len j →
        let p := (pathMeasure μ).real (excursionVisitsSet C (tipBall C j r))
        |p * (C.len j : ℝ) - conductanceD c μ| ≤
          K * (Real.exp (-b * (r : ℝ)) +
            p * ((r : ℝ) + (C.attach j : ℝ))) := by
  obtain ⟨K, b, hK, hb, he⟩ := hit_weighted_error μ c
  let B := 1 + |lineB c μ|
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B + K, b, by positivity, hb, ?_⟩
  intro ι _ _ C j r hc ha hlog hr
  let p := (pathMeasure μ).real (excursionVisitsSet C (tipBall C j r))
  have hp : 0 ≤ p := hit_prob_nonneg C μ j r
  obtain ⟨hp₁, f, hf, hball, hgreen, hstop⟩ :=
    hit_stopped_potential C μ j r hr
  have h₁ := he C j r hc ha hlog hr p f hp hp₁ hf hball hgreen
  rw [hc] at hstop
  have ha' := hit_attach_real C j
  have hr' : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have h₂ : (r : ℝ) + |lineB c μ| ≤
      B * ((r : ℝ) + (C.attach j : ℝ)) := by
    unfold B
    nlinarith [mul_nonneg (abs_nonneg (lineB c μ)) hr',
      mul_le_mul_of_nonneg_left ha' (abs_nonneg (lineB c μ))]
  have h₃ : p * ((r : ℝ) + |lineB c μ|) ≤
      B * (Real.exp (-b * (r : ℝ)) +
        p * ((r : ℝ) + (C.attach j : ℝ))) := by
    have h₄ := mul_le_mul_of_nonneg_left h₂ hp
    have h₅ := mul_pos hB (Real.exp_pos (-b * (r : ℝ)))
    nlinarith
  change |p * (C.len j : ℝ) - conductanceD c μ| ≤ _
  apply (abs_sub_le _ (hitForm C μ j f) _).trans
  rw [add_mul]
  exact add_le_add (hstop.trans h₃) h₁

private theorem hit_flux_and_stopping (μ : ExpTailSymmetricLaw) :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧
      ∀ {ι : Type} [Countable ι] [DecidableEq ι]
        (C : Comb ι) (j : ι) (r : ℕ),
        (C.attach j : ℝ) ≤ (C.len j : ℝ) →
        (Real.log (C.len j : ℝ)) ^ 2 ≤ (r : ℝ) →
        4 * r ≤ C.len j →
        let p := (pathMeasure μ).real (excursionVisitsSet C (tipBall C j r))
        |p * (C.len j : ℝ) - conductanceD (C.colour j) μ| ≤
          K * (Real.exp (-b * (r : ℝ)) +
            p * ((r : ℝ) + (C.attach j : ℝ))) := by
  obtain ⟨R, bR, hR, hbR, hr⟩ := hit_flux_colour μ .red
  obtain ⟨B, bB, hB, hbB, hb⟩ := hit_flux_colour μ .blue
  refine ⟨max R B, min bR bB, hR.trans_le (le_max_left _ _),
    lt_min hbR hbB, ?_⟩
  intro ι _ _ C j r ha hlog hrad
  let p := (pathMeasure μ).real (excursionVisitsSet C (tipBall C j r))
  have hp : 0 ≤ p := hit_prob_nonneg C μ j r
  have ha' : 0 ≤ (C.attach j : ℝ) := by linarith [hit_attach_real C j]
  have hr' : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have hmono (K b : ℝ) (hK : 0 < K) (hK' : K ≤ max R B)
      (hb' : min bR bB ≤ b) :
      K * (Real.exp (-b * (r : ℝ)) +
        p * ((r : ℝ) + (C.attach j : ℝ))) ≤
      max R B * (Real.exp (-min bR bB * (r : ℝ)) +
        p * ((r : ℝ) + (C.attach j : ℝ))) := by
    apply mul_le_mul hK' _ (by positivity) (hK.le.trans hK')
    apply add_le_add_left
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hb') hr'
  change |p * (C.len j : ℝ) - conductanceD (C.colour j) μ| ≤ _
  cases hc : C.colour j with
  | red =>
    exact (hr C j r hc ha hlog hrad).trans
      (hmono R bR hR (le_max_left _ _) (min_le_left _ _))
  | blue =>
    exact (hb C j r hc ha hlog hrad).trans
      (hmono B bB hB (le_max_right _ _) (min_le_right _ _))

private theorem hit_colour_constant (μ : ExpTailSymmetricLaw)
    (K U : ℝ) (hK : 0 < K) (hU : 0 < U) :
    ∃ A : ℝ, 0 < A ∧
      ∀ c : Colour, K * (1 + U) / conductanceD c μ ≤ A := by
  let A := K * (1 + U) / conductanceD .red μ
  let B := K * (1 + U) / conductanceD .blue μ
  have hred := conductanceD_pos .red μ
  have hblue := conductanceD_pos .blue μ
  have hA : 0 < A := by unfold A; positivity
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  intro c
  cases c with
  | red => exact le_max_left _ _
  | blue => exact le_max_right _ _

/-- Lemma 3.2 (`lem:hit`): for a tooth `j` of colour `c`, length `l`, and attachment point `a ≤ l`,
with `log² l ≤ r ≤ l / 4` and `l ≥ l₀(μ)`,
`|P_0(excursion visits B) - D_c(μ) / l| ≤ C_hit · (D_c(μ) / l) · ((r + a) / l)`. -/
theorem lem_hit (μ : ExpTailSymmetricLaw) :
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
  obtain ⟨U, hU, hupper⟩ := hit_uniform_upper μ
  obtain ⟨K, b, hK, hb, hbalance⟩ := hit_flux_and_stopping μ
  obtain ⟨l₀, htail⟩ := hit_exp_log_sq b hb
  obtain ⟨A, hA, hcolour⟩ := hit_colour_constant μ K U hK hU
  refine ⟨l₀, A, hA, ?_⟩
  intro ι _ _ C j r hl ha hlog hr
  have hl' := hit_length_real C j
  have ha' := hit_attach_real C j
  have hD := conductanceD_pos (C.colour j) μ
  have hp := hit_prob_nonneg C μ j r
  have h₁ := hupper C j r hr
  have h₂ := hbalance C j r ha hlog hr
  have h₃ := htail (C.len j) r hl hlog
  have h₄ := hit_scalar_estimate
    ((pathMeasure μ).real (excursionVisitsSet C (tipBall C j r)))
    (conductanceD (C.colour j) μ) (C.len j : ℝ) (r : ℝ)
    (C.attach j : ℝ) K U (Real.exp (-b * (r : ℝ)))
    hp hD (by linarith) (Nat.cast_nonneg _) ha' hK hU h₃ h₁ h₂
  apply h₄.trans
  have hl₀ : 0 < (C.len j : ℝ) := by linarith
  have ha₀ : 0 ≤ (C.attach j : ℝ) := by linarith
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (hcolour (C.colour j)) (by positivity)


section MarksProof
open scoped ENNReal Classical

open scoped ENNReal

private theorem marks_step_probability (μ : ExpTailSymmetricLaw) :
    IsProbabilityMeasure μ.toMeasure := by
  constructor
  rw [ExpTailSymmetricLaw.toMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (μ.pos i).le) μ.summable_prob,
    μ.tsum_prob, ENNReal.ofReal_one]

private theorem marks_path_probability (μ : ExpTailSymmetricLaw) :
    IsProbabilityMeasure (pathMeasure μ) := by
  letI := marks_step_probability μ
  unfold pathMeasure
  infer_instance

attribute [local instance] marks_path_probability

private theorem marks_eval_sum {α Ω : Type} [MeasurableSpace Ω]
    (s : Finset α) (ν : α → Measure Ω) (A : Set Ω) :
    (∑ a ∈ s, ν a) A = ∑ a ∈ s, ν a A := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_apply, ih]

private theorem marks_cancel_one {a b c : ℝ≥0∞}
    (h : a + b = 1) (k : a + c = 1) : b = c := by
  have ha : a ≠ ∞ := by
    intro e
    simp [e] at h
  have hb : b ≠ ∞ := by
    intro e
    simp [e] at h
  have hc : c ≠ ∞ := by
    intro e
    simp [e] at k
  have h' := congrArg ENNReal.toReal h
  have k' := congrArg ENNReal.toReal k
  rw [ENNReal.toReal_add ha hb] at h'
  rw [ENNReal.toReal_add ha hc] at k'
  have e : b.toReal = c.toReal := by linarith
  rw [← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_toReal hc, e]

private theorem marks_div_mul {a b : ℝ≥0∞} (hab : a ≤ b) (hb : b ≠ ∞) :
    a / b * b = a := by
  by_cases h : b = 0
  · have ha : a = 0 := le_antisymm (h ▸ hab) bot_le
    simp [ha]
  · exact ENNReal.div_mul_cancel h hb

private theorem marks_div_le_one {a b : ℝ≥0∞} (hab : a ≤ b) (hb : b ≠ ∞) :
    a / b ≤ 1 := by
  by_cases h : b = 0
  · have ha : a = 0 := le_antisymm (h ▸ hab) bot_le
    simp [ha]
  · calc
      a / b ≤ b / b := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_left hab _
      _ = 1 := ENNReal.div_self h hb

private theorem marks_split_measure {Ω α : Type} [MeasurableSpace Ω] [Fintype α]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (A : α → Set Ω) (hA : ∀ a, MeasurableSet (A a))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (q d : α → ℝ≥0∞)
    (hq : ∑ a, q a = 1)
    (hdq : ∀ a, d a ≤ q a)
    (hdP : ∀ a, d a ≤ P (A a)) :
    ∃ Q : α → Measure Ω, (∑ a, Q a) = P ∧
      (∀ a, Q a Set.univ = q a) ∧
      (∀ a, d a ≤ Q a (A a)) := by
  let c (a : α) := d a / P (A a)
  have hc (a : α) : c a ≤ 1 :=
    marks_div_le_one (hdP a) (measure_ne_top P _)
  let N (a : α) : Measure Ω := c a • P.restrict (A a)
  let F (a : α) : Measure Ω := (1 - c a) • P.restrict (A a)
  have hN (a : α) : N a Set.univ = d a := by
    simp only [N, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact marks_div_mul (hdP a) (measure_ne_top P _)
  have hNA (a : α) : N a (A a) = d a := by
    simp only [N, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hA a),
      Set.inter_self]
    exact marks_div_mul (hdP a) (measure_ne_top P _)
  have hNF (a : α) : N a + F a = P.restrict (A a) := by
    unfold N F
    rw [← add_smul, add_tsub_cancel_of_le (hc a), one_smul]
  have hpart : (∑ a, P.restrict (A a)) = P.restrict (⋃ a, A a) := by
    ext S hS
    rw [marks_eval_sum, Measure.restrict_apply hS, Set.inter_iUnion]
    simp only [Measure.restrict_apply hS]
    have hdis : Pairwise (fun i j => Disjoint (S ∩ A i) (S ∩ A j)) := by
      intro i j hij
      exact (hd hij).mono Set.inter_subset_right Set.inter_subset_right
    rw [measure_iUnion hdis (fun i => hS.inter (hA i)), tsum_fintype]
  let R : Measure Ω := (∑ a, F a) + P.restrict (⋃ a, A a)ᶜ
  have hR : (∑ a, N a) + R = P := by
    unfold R
    rw [← add_assoc, ← Finset.sum_add_distrib]
    simp only [hNF]
    rw [hpart, Measure.restrict_add_restrict_compl (MeasurableSet.iUnion hA)]
  have hmass : (∑ a, d a) + R Set.univ = 1 := by
    have h := congrArg (fun ν : Measure Ω => ν Set.univ) hR
    simp only [Measure.add_apply, marks_eval_sum, hN, measure_univ] at h
    exact h
  let r (a : α) := q a - d a
  have hr : (∑ a, d a) + ∑ a, r a = 1 := by
    rw [← Finset.sum_add_distrib]
    simpa only [r, add_tsub_cancel_of_le (hdq _)] using hq
  have hrs : ∑ a, r a = R Set.univ := marks_cancel_one hr hmass
  have hRf : R Set.univ ≠ ∞ := by
    intro e
    simp [e] at hmass
  have hrle (a : α) : r a ≤ R Set.univ := by
    rw [← hrs]
    exact Finset.single_le_sum (fun i _ => bot_le) (Finset.mem_univ a)
  let L (a : α) : Measure Ω := (r a / R Set.univ) • R
  have hL (a : α) : L a Set.univ = r a := by
    rw [show L a = (r a / R Set.univ) • R from rfl,
      Measure.smul_apply, smul_eq_mul]
    exact marks_div_mul (hrle a) hRf
  have hLs : (∑ a, L a) = R := by
    by_cases hzero : R Set.univ = 0
    · have hRzero : R = 0 := by
        ext S _
        have hs := measure_mono (μ := R) (Set.subset_univ S)
        rw [hzero] at hs
        exact le_antisymm hs bot_le
      simp [L, hRzero]
    · unfold L
      rw [← Finset.sum_smul]
      have hcoeff : (∑ a, r a / R Set.univ) = 1 := by
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, hrs, ← div_eq_mul_inv, ENNReal.div_self hzero hRf]
      rw [hcoeff, one_smul]
  refine ⟨fun a => N a + L a, ?_, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, hLs, hR]
  · intro a
    rw [Measure.add_apply, hN, hL]
    exact add_tsub_cancel_of_le (hdq a)
  · intro a
    rw [Measure.add_apply, hNA]
    exact le_add_right le_rfl

private theorem marks_joint {Ω α : Type} [MeasurableSpace Ω] [Fintype α]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (A : α → Set Ω) (hA : ∀ a, MeasurableSet (A a))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (q d : α → ℝ≥0∞)
    (hq : ∑ a, q a = 1)
    (hdq : ∀ a, d a ≤ q a)
    (hdP : ∀ a, d a ≤ P (A a))
    (G : Ω → α → Prop) (hG : ∀ a ω, ω ∈ A a → G ω a) :
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (L : Measure Ξ) (_ : IsProbabilityMeasure L)
      (X : Ξ → Ω) (Y : Ξ → α),
      Measurable X ∧ Measure.map X L = P ∧
      (∀ a, L {ξ | Y ξ = a} = q a) ∧
      (∑ a, d a) ≤ L {ξ | G (X ξ) (Y ξ)} := by
  obtain ⟨Q, hQ, hQm, hQa⟩ :=
    marks_split_measure P A hA hd q d hq hdq hdP
  letI : MeasurableSpace α := ⊤
  let e (a : α) (ω : Ω) : Ω × α := (ω, a)
  have he (a : α) : Measurable (e a) :=
    measurable_id.prodMk measurable_const
  let L : Measure (Ω × α) := ∑ a, Measure.map (e a) (Q a)
  have hL (S : Set (Ω × α)) (hS : MeasurableSet S) :
      L S = ∑ a, Q a (e a ⁻¹' S) := by
    unfold L
    rw [marks_eval_sum]
    exact Finset.sum_congr rfl (fun a _ => Measure.map_apply (he a) hS)
  have hproj : Measure.map Prod.fst L = P := by
    ext S hS
    rw [Measure.map_apply measurable_fst hS, hL _ (measurable_fst hS)]
    have h := congrArg (fun ν : Measure Ω => ν S) hQ
    rw [marks_eval_sum] at h
    exact h
  have hprob : IsProbabilityMeasure L := by
    constructor
    have h := congrArg (fun ν : Measure Ω => ν Set.univ) hproj
    have hP : P Set.univ = 1 := measure_univ
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,
      Set.preimage_univ, hP] at h
    exact h
  refine ⟨Ω × α, inferInstance, L, hprob, Prod.fst, Prod.snd,
    measurable_fst, hproj, ?_, ?_⟩
  · intro a
    have hs : MeasurableSet ({a} : Set α) := trivial
    change L (Prod.snd ⁻¹' ({a} : Set α)) = q a
    rw [hL _ (measurable_snd hs), Finset.sum_eq_single a]
    · simpa [e, Set.preimage] using hQm a
    · intro b _ hba
      simp [e, Set.preimage, hba]
    · simp
  · let U : Set (Ω × α) := {ξ | G ξ.1 ξ.2}
    change (∑ a, d a) ≤ L U
    have hm : L (toMeasurable L U) = L U := by
      apply measure_toMeasurable
    have hs : MeasurableSet (toMeasurable L U) := by
      apply measurableSet_toMeasurable
    have hu : U ⊆ toMeasurable L U := by
      apply subset_toMeasurable
    rw [← hm, hL _ hs]
    apply Finset.sum_le_sum
    intro a _
    refine (hQa a).trans (measure_mono ?_)
    intro ω hω
    exact hu (show e a ω ∈ U from hG a ω hω)

private theorem marks_real_union {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A B : Set Ω) :
    P.real (A ∪ B) ≤ P.real A + P.real B := by
  have h := measure_union_le (μ := P) A B
  have hf : P A + P B ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩
  have k := ENNReal.toReal_mono hf h
  rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at k
  exact k

private theorem marks_real_iUnion {Ω α : Type} [MeasurableSpace Ω] [Fintype α]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : α → Set Ω) :
    P.real (⋃ i, A i) ≤ ∑ i, P.real (A i) := by
  have h := measure_iUnion_le (μ := P) A
  rw [tsum_fintype] at h
  have hf : (∑ i, P (A i)) ≠ ∞ := by
    exact ENNReal.sum_ne_top.mpr (fun i _ => measure_ne_top P _)
  have k := ENNReal.toReal_mono hf h
  rw [ENNReal.toReal_sum (fun i _ => measure_ne_top P _)] at k
  exact k

private theorem marks_real_mono {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {A B : Set Ω} (h : A ⊆ B) :
    P.real A ≤ P.real B :=
  ENNReal.toReal_mono (measure_ne_top P _) (measure_mono h)

private theorem marks_ofReal_prod {α : Type} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (∏ a ∈ s, f a) = ∏ a ∈ s, ENNReal.ofReal (f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.ofReal_mul (hf a), ih]

private theorem marks_prod_sum {α β : Type} [Fintype α] [Fintype β]
    (p : β → ℝ) :
    (∑ v : α → β, ∏ i, p (v i)) = (∑ b, p b) ^ Fintype.card α := by
  classical
  rw [← Fintype.prod_sum (fun (_ : α) (b : β) => p b)]
  simp

private theorem marks_power_lower (x δ : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hd : 0 ≤ δ) (he : 1 - δ ≤ x) (n : ℕ) :
    1 - (n : ℝ) * δ ≤ x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hm := mul_le_mul_of_nonneg_right ih hx
    have hn : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hd
    have hk := mul_le_mul_of_nonneg_left hx' hn
    nlinarith

private def marks_skip (n : ℕ) (ω : ℕ → W9) : ℕ → W9 :=
  fun i => ω (n + i)

private def marks_prefix (n : ℕ) (x : ℕ → W9) : Set (ℕ → W9) :=
  {ω | ∀ i < n, ω i = x i}

private def marks_frame (n : ℕ) (x : ℕ → W9) (U : Set (ℕ → W9)) :
    Set (ℕ → W9) :=
  marks_prefix n x ∩ marks_skip n ⁻¹' U

private theorem marks_prefix_measurable (n : ℕ) (x : ℕ → W9) :
    MeasurableSet (marks_prefix n x) := by
  unfold marks_prefix
  simp only [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro _
  have hm : Measurable (fun ω : ℕ → W9 => ω i) := measurable_pi_apply i
  have hs := hm (measurableSet_singleton (x i))
  exact hs

private theorem marks_skip_measurable (n : ℕ) :
    Measurable (marks_skip n) := by
  apply measurable_pi_lambda
  intro i
  exact measurable_pi_apply (n + i)

private theorem marks_frame_measurable (n : ℕ) (x : ℕ → W9)
    {U : Set (ℕ → W9)} (hU : MeasurableSet U) :
    MeasurableSet (marks_frame n x U) :=
  (marks_prefix_measurable n x).inter (marks_skip_measurable n hU)

private def marks_join (k : ℕ) (x y : ℕ → W9) : ℕ → W9 :=
  fun i => if i < k then x i else y (i - k)

private theorem marks_frame_frame (k n : ℕ) (x y : ℕ → W9)
    (U : Set (ℕ → W9)) :
    marks_frame k x (marks_frame n y U) =
      marks_frame (k + n) (marks_join k x y) U := by
  ext ω
  have he : marks_skip n (marks_skip k ω) = marks_skip (k + n) ω := by
    funext i
    simp [marks_skip, Nat.add_assoc]
  change ((∀ i < k, ω i = x i) ∧
      (∀ i < n, ω (k + i) = y i) ∧ marks_skip n (marks_skip k ω) ∈ U) ↔
    (∀ i < k + n, ω i = marks_join k x y i) ∧ marks_skip (k + n) ω ∈ U
  rw [he]
  constructor
  · rintro ⟨hx, hy, hu⟩
    refine ⟨?_, hu⟩
    intro i hi
    by_cases h : i < k
    · simp [marks_join, h, hx i h]
    · have h' := hy (i - k) (by omega)
      rw [show k + (i - k) = i by omega] at h'
      simpa [marks_join, h] using h'
  · rintro ⟨h, hu⟩
    refine ⟨?_, ?_, hu⟩
    · intro i hi
      simpa [marks_join, hi] using h i (by omega)
    · intro i hi
      simpa [marks_join] using h (k + i) (by omega)

private theorem marks_prefix_mass (μ : ExpTailSymmetricLaw)
    (n : ℕ) (x : ℕ → W9) :
    pathMeasure μ (marks_prefix n x) =
      ∏ i ∈ Finset.range n, μ.toMeasure {x i} := by
  letI := marks_step_probability μ
  have he : marks_prefix n x =
      Set.pi (↑(Finset.range n) : Set ℕ) (fun i => ({x i} : Set W9)) := by
    ext ω
    simp [marks_prefix, Set.mem_pi]
  rw [he, pathMeasure, Measure.infinitePi_pi]
  all_goals intros; exact measurableSet_singleton _

private theorem marks_prefix_mul (μ : ExpTailSymmetricLaw)
    (k n : ℕ) (x y : ℕ → W9) :
    pathMeasure μ (marks_prefix (k + n) (marks_join k x y)) =
      pathMeasure μ (marks_prefix k x) * pathMeasure μ (marks_prefix n y) := by
  rw [marks_prefix_mass, marks_prefix_mass, marks_prefix_mass,
    Finset.prod_range_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp [marks_join, Finset.mem_range.mp hi]
  · apply Finset.prod_congr rfl
    intro i _
    simp [marks_join]

private def marks_fresh (μ : ExpTailSymmetricLaw) (U : Set (ℕ → W9))
    (p : ℝ≥0∞) : Prop :=
  MeasurableSet U ∧ ∀ k x, pathMeasure μ (marks_frame k x U) =
    pathMeasure μ (marks_prefix k x) * p

private theorem marks_fresh_mass (μ : ExpTailSymmetricLaw)
    {U : Set (ℕ → W9)} {p : ℝ≥0∞} (h : marks_fresh μ U p) :
    pathMeasure μ U = p := by
  have h0 := h.2 0 (fun _ => 1)
  have hp : marks_prefix 0 (fun _ => 1) = Set.univ := by
    ext ω
    simp [marks_prefix]
  have hs : marks_skip 0 = id := by
    funext ω i
    simp [marks_skip]
  simpa [marks_frame, hp, hs] using h0

private theorem marks_time_spec {ι : Type} (C : Comb ι)
    (ω : ℕ → W9) (s : ℕ) :
    returnTime C ω s ≤ returnTime C ω (s + 1) ∧
    (returnTime C ω s < returnTime C ω (s + 1) →
      siteChain C ω (returnTime C ω (s + 1)) = CombSite.root) ∧
    ∀ n, returnTime C ω s < n → siteChain C ω n = CombSite.root →
      returnTime C ω s < returnTime C ω (s + 1) ∧ returnTime C ω (s + 1) ≤ n := by
  rw [returnTime]
  dsimp only
  split
  next h =>
    have hs := Nat.find_spec h
    exact ⟨hs.1.le, fun _ => hs.2, fun n hn hr =>
      ⟨hs.1, Nat.find_min' h ⟨hn, hr⟩⟩⟩
  next h =>
    refine ⟨le_rfl, fun h' => False.elim (lt_irrefl _ h'), ?_⟩
    intro n hn hr
    exact False.elim (h ⟨n, hn, hr⟩)

private theorem marks_site_prefix {ι : Type} (C : Comb ι)
    {n : ℕ} {x ω : ℕ → W9} (h : ω ∈ marks_prefix n x)
    (t : ℕ) (ht : t ≤ n) :
    siteChain C ω t = siteChain C x t := by
  have hw : walkPos ω t = walkPos x t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [walkPos, walkPos, ih (by omega), h t (by omega)]
  simp only [siteChain, siteChainFrom, hw]

private theorem marks_time_prefix {ι : Type} (C : Comb ι)
    {n : ℕ} {x ω : ℕ → W9} (h : ω ∈ marks_prefix n x)
    (hn : 0 < n) (hx : returnTime C x 1 = n) :
    returnTime C ω 1 = n := by
  have a := marks_time_spec C x 0
  have b := marks_time_spec C ω 0
  have hz : returnTime C x 0 = 0 := rfl
  have hz' : returnTime C ω 0 = 0 := rfl
  rw [hz, hx] at a
  rw [hz'] at b
  have hr : siteChain C ω n = CombSite.root :=
    (marks_site_prefix C h n le_rfl).trans (a.2.1 hn)
  obtain ⟨hp, hle⟩ := b.2.2 n hn hr
  have hr' : siteChain C x (returnTime C ω 1) = CombSite.root :=
    (marks_site_prefix C h _ hle).symm.trans (b.2.1 hp)
  exact le_antisymm hle (a.2.2 _ hp hr').2

private theorem marks_flatMap_eq {α β : Type} (l : List α)
    {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp),
      ih (fun b hb => h b (by simp [hb]))]

private theorem marks_word_prefix {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    {n : ℕ} {x ω : ℕ → W9} (h : ω ∈ marks_prefix n x)
    (hn : 0 < n) (hx : returnTime C x 1 = n) :
    excursionWord B ω 0 = excursionWord B x 0 := by
  have hw := marks_time_prefix C h hn hx
  have hz : returnTime C x 0 = 0 := rfl
  have hz' : returnTime C ω 0 = 0 := rfl
  simp only [excursionWord, hz, hz', hx, hw, Nat.sub_zero, Nat.zero_add]
  apply marks_flatMap_eq
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [h i hi', marks_site_prefix C h i hi'.le]

private theorem marks_site_skip {ι : Type} (C : Comb ι)
    (ω : ℕ → W9) (k : ℕ) (hk : siteChain C ω k = CombSite.root)
    (t : ℕ) :
    siteChain C ω (k + t) = siteChain C (marks_skip k ω) t := by
  have hw : walkPos ω (k + t) = walkPos ω k * walkPos (marks_skip k ω) t := by
    induction t with
    | zero => simp [walkPos]
    | succ t ih =>
      rw [← Nat.add_assoc, walkPos, ih, walkPos, mul_assoc]
      rfl
  unfold siteChain siteChainFrom combSiteAction at hk ⊢
  rw [hw, mul_inv_rev, map_mul]
  change combSitePerm C (walkPos (marks_skip k ω) t)⁻¹
    (combSitePerm C (walkPos ω k)⁻¹ CombSite.root) = _
  rw [hk]

private theorem marks_time_skip {ι : Type} (C : Comb ι)
    (ω : ℕ → W9) (k : ℕ) (hk : returnTime C ω 1 = k)
    (hr : siteChain C ω k = CombSite.root) (s : ℕ) :
    returnTime C ω (s + 1) = k + returnTime C (marks_skip k ω) s := by
  induction s with
  | zero => simpa only [show returnTime C (marks_skip k ω) 0 = 0 from rfl,
      Nat.add_zero] using hk
  | succ s ih =>
    have a := marks_time_spec C ω (s + 1)
    have b := marks_time_spec C (marks_skip k ω) s
    rw [ih] at a
    let x := returnTime C ω (s + 1 + 1)
    let y := returnTime C (marks_skip k ω) (s + 1)
    let z := returnTime C (marks_skip k ω) s
    change k + z ≤ x ∧ (k + z < x → siteChain C ω x = CombSite.root) ∧
      ∀ n, k + z < n → siteChain C ω n = CombSite.root →
        k + z < x ∧ x ≤ n at a
    change z ≤ y ∧ (z < y → siteChain C (marks_skip k ω) y = CombSite.root) ∧
      ∀ n, z < n → siteChain C (marks_skip k ω) n = CombSite.root →
        z < y ∧ y ≤ n at b
    change x = k + y
    have hax := a.1
    have hby := b.1
    have hxy : k + z < x → z < y ∧ k + y ≤ x := by
      intro h
      have hs := a.2.1 h
      have hs' : siteChain C (marks_skip k ω) (x - k) = CombSite.root := by
        rw [← marks_site_skip C ω k hr, show k + (x - k) = x by omega]
        exact hs
      have h' := b.2.2 (x - k) (by omega) hs'
      omega
    have hyx : z < y → k + z < x ∧ x ≤ k + y := by
      intro h
      apply a.2.2 (k + y) (by omega)
      rw [marks_site_skip C ω k hr]
      exact b.2.1 h
    by_cases h : z < y
    · have h₁ := hyx h
      have h₂ := hxy h₁.1
      omega
    · have h' : ¬ k + z < x := fun e => h (hxy e).1
      omega

private theorem marks_word_skip {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (ω : ℕ → W9) (k : ℕ) (hk : returnTime C ω 1 = k)
    (hr : siteChain C ω k = CombSite.root) (s : ℕ) :
    excursionWord B ω (s + 1) = excursionWord B (marks_skip k ω) s := by
  have ht := marks_time_skip C ω k hk hr
  simp only [excursionWord, ht, Nat.add_sub_add_left, Nat.add_assoc,
    marks_site_skip C ω k hr]
  rfl

private def marks_tape (l : List W9) (i : ℕ) : W9 :=
  l[i]?.getD 1

private theorem marks_tape_get (l : List W9) (i : ℕ) (hi : i < l.length) :
    marks_tape l i = l[i] := by
  simp [marks_tape, List.getElem?_eq_getElem hi]

private theorem marks_tape_exists (ω : ℕ → W9) (n : ℕ) :
    ∃ l : List W9, l.length = n ∧ ω ∈ marks_prefix n (marks_tape l) := by
  let l := List.ofFn (fun i : Fin n => ω i.val)
  have hl : l.length = n := by simp [l]
  refine ⟨l, hl, ?_⟩
  intro i hi
  rw [marks_tape_get l i (by omega)]
  simp [l]

private def marks_first {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (g : List ι → Prop) : Set (ℕ → W9) :=
  {ω | 0 < returnTime C ω 1 ∧ g (excursionWord B ω 0)}

private def marks_codes {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (g : List ι → Prop) :=
  {l : List W9 // 0 < l.length ∧ returnTime C (marks_tape l) 1 = l.length ∧
    g (excursionWord B (marks_tape l) 0)}

private theorem marks_compose {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (μ : ExpTailSymmetricLaw) (g : List ι → Prop)
    {U : Set (ℕ → W9)} {p : ℝ≥0∞} (hU : marks_fresh μ U p) :
    marks_fresh μ
      {ω | ω ∈ marks_first B g ∧ marks_skip (returnTime C ω 1) ω ∈ U}
      (pathMeasure μ (marks_first B g) * p) := by
  let I := marks_codes B g
  letI : Countable I := by
    unfold I marks_codes
    infer_instance
  let D (v : I) := marks_prefix v.val.length (marks_tape v.val)
  let E (v : I) := marks_frame v.val.length (marks_tape v.val) U
  let H := {ω | ω ∈ marks_first B g ∧ marks_skip (returnTime C ω 1) ω ∈ U}
  have hD (v : I) : MeasurableSet (D v) :=
    marks_prefix_measurable _ _
  have hE (v : I) : MeasurableSet (E v) :=
    marks_frame_measurable _ _ hU.1
  have htime (v : I) (ω : ℕ → W9) (h : ω ∈ D v) :
      returnTime C ω 1 = v.val.length :=
    marks_time_prefix C h v.property.1 v.property.2.1
  have hfirst (v : I) (ω : ℕ → W9) (h : ω ∈ D v) :
      ω ∈ marks_first B g := by
    refine ⟨by rw [htime v ω h]; exact v.property.1, ?_⟩
    rw [marks_word_prefix B h v.property.1 v.property.2.1]
    exact v.property.2.2
  have hcode (ω : ℕ → W9) (h : ω ∈ marks_first B g) :
      ∃ v : I, ω ∈ D v := by
    obtain ⟨l, hl, hh⟩ := marks_tape_exists ω (returnTime C ω 1)
    have hn : 0 < l.length := hl.symm ▸ h.1
    have hx : marks_tape l ∈ marks_prefix l.length ω := by
      intro i hi
      exact (hh i (by omega)).symm
    have ht := marks_time_prefix C hx hn hl.symm
    have hg : g (excursionWord B (marks_tape l) 0) := by
      rw [marks_word_prefix B hx hn hl.symm]
      exact h.2
    refine ⟨⟨l, hn, ht, hg⟩, ?_⟩
    change ω ∈ marks_prefix l.length (marks_tape l)
    rw [hl]
    exact hh
  have hdis : Pairwise (fun v w : I => Disjoint (D v) (D w)) := by
    intro v w hvw
    refine Set.disjoint_left.mpr ?_
    intro ω hv hw
    apply hvw
    apply Subtype.ext
    have hn := (htime v ω hv).symm.trans (htime w ω hw)
    apply List.ext_getElem hn
    intro i hi hj
    have he := (hv i hi).symm.trans (hw i hj)
    rw [marks_tape_get _ _ hi, marks_tape_get _ _ hj] at he
    exact he
  have hdisE : Pairwise (fun v w : I => Disjoint (E v) (E w)) := by
    intro v w hvw
    exact (hdis hvw).mono Set.inter_subset_left Set.inter_subset_left
  have hfirst_eq : marks_first B g = ⋃ v : I, D v := by
    ext ω
    rw [Set.mem_iUnion]
    exact ⟨hcode ω, fun ⟨v, hv⟩ => hfirst v ω hv⟩
  have hH : H = ⋃ v : I, E v := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨h, hu⟩
      obtain ⟨v, hv⟩ := hcode ω h
      rw [htime v ω hv] at hu
      exact ⟨v, hv, hu⟩
    · rintro ⟨v, hv, hu⟩
      refine ⟨hfirst v ω hv, ?_⟩
      rw [htime v ω hv]
      exact hu
  change marks_fresh μ H _
  refine ⟨hH.symm ▸ MeasurableSet.iUnion hE, ?_⟩
  intro k x
  have hfr : marks_frame k x H = ⋃ v : I, marks_frame k x (E v) := by
    rw [hH]
    simp only [marks_frame, Set.preimage_iUnion, Set.inter_iUnion]
  have hfd : Pairwise (fun v w : I =>
      Disjoint (marks_frame k x (E v)) (marks_frame k x (E w))) := by
    intro v w hvw
    refine Set.disjoint_left.mpr ?_
    intro ω hv hw
    exact Set.disjoint_left.mp (hdisE hvw) hv.2 hw.2
  rw [hfr, measure_iUnion hfd (fun v => marks_frame_measurable _ _ (hE v)),
    hfirst_eq, measure_iUnion hdis hD, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro v
  unfold E D
  rw [marks_frame_frame, hU.2, marks_prefix_mul]
  simp only [mul_assoc]

private def marks_run {ι α : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (g : α → List ι → Prop) {n : ℕ} (v : Fin n → α) : Set (ℕ → W9) :=
  {ω | ∀ i : Fin n, returnTime C ω i.val < returnTime C ω (i.val + 1) ∧
    g (v i) (excursionWord B ω i.val)}

private theorem marks_run_succ {ι α : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (g : α → List ι → Prop) {n : ℕ} (v : Fin (n + 1) → α) :
    marks_run B g v =
      {ω | ω ∈ marks_first B (g (v 0)) ∧
        marks_skip (returnTime C ω 1) ω ∈ marks_run B g (fun i : Fin n => v i.succ)} := by
  ext ω
  let k := returnTime C ω 1
  have hrest (h : 0 < k) (i : Fin n) :
      (returnTime C ω i.succ.val < returnTime C ω (i.succ.val + 1) ∧
        g (v i.succ) (excursionWord B ω i.succ.val)) ↔
      (returnTime C (marks_skip k ω) i.val <
          returnTime C (marks_skip k ω) (i.val + 1) ∧
        g (v i.succ) (excursionWord B (marks_skip k ω) i.val)) := by
    have hr : siteChain C ω k = CombSite.root :=
      (marks_time_spec C ω 0).2.1 h
    have ht := marks_time_skip C ω k rfl hr
    rw [Fin.val_succ, ht, ht, Nat.add_lt_add_iff_left,
      marks_word_skip B ω k rfl hr]
  constructor
  · intro h
    have h0 := h 0
    refine ⟨h0, ?_⟩
    intro i
    exact (hrest h0.1 i).mp (h i.succ)
  · rintro ⟨h0, h⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h0
    · exact (hrest h0.1 j).mpr (h j)

private theorem marks_run_fresh {ι α : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (μ : ExpTailSymmetricLaw) (g : α → List ι → Prop)
    (n : ℕ) (v : Fin n → α) :
    marks_fresh μ (marks_run B g v)
      (∏ i, pathMeasure μ (marks_first B (g (v i)))) := by
  induction n with
  | zero =>
    have he : marks_run B g v = Set.univ := by
      ext ω
      simp [marks_run]
    rw [he]
    refine ⟨MeasurableSet.univ, ?_⟩
    intro k x
    simp [marks_frame]
  | succ n ih =>
    rw [marks_run_succ, Fin.prod_univ_succ]
    exact marks_compose B μ (g (v 0)) (ih (fun i => v i.succ))

private theorem marks_product_coupling {ι α : Type} [DecidableEq ι] [Fintype α]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (μ : ExpTailSymmetricLaw) (n : ℕ)
    (g : α → List ι → Prop)
    (hg : ∀ a b w, g a w → g b w → a = b)
    (q d : α → ℝ)
    (hq0 : ∀ a, 0 ≤ q a) (hq : ∑ a, q a = 1)
    (hd0 : ∀ a, 0 ≤ d a) (hdq : ∀ a, d a ≤ q a)
    (hdP : ∀ a, d a ≤ (pathMeasure μ).real (marks_first B (g a)))
    (δ : ℝ) (hδ : 0 ≤ δ) (hds : 1 - δ ≤ ∑ a, d a) :
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (L : Measure Ξ) (_ : IsProbabilityMeasure L)
      (X : Ξ → (ℕ → W9)) (Y : Ξ → Fin n → α),
      Measurable X ∧ Measure.map X L = pathMeasure μ ∧
      (∀ v, L.real {ξ | Y ξ = v} = ∏ i, q (v i)) ∧
      1 - (n : ℝ) * δ ≤
        L.real {ξ | ∀ i : Fin n, g (Y ξ i) (excursionWord B (X ξ) i.val)} := by
  let A (v : Fin n → α) := marks_run B g v
  let Q (v : Fin n → α) := ENNReal.ofReal (∏ i, q (v i))
  let D (v : Fin n → α) := ENNReal.ofReal (∏ i, d (v i))
  have hA (v : Fin n → α) : MeasurableSet (A v) :=
    (marks_run_fresh B μ g n v).1
  have hdis : Pairwise (fun v w => Disjoint (A v) (A w)) := by
    intro v w hvw
    refine Set.disjoint_left.mpr ?_
    intro ω hv hw
    apply hvw
    funext i
    exact hg _ _ _ (hv i).2 (hw i).2
  have hsQ : ∑ v, Q v = 1 := by
    unfold Q
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun v _ => Finset.prod_nonneg (fun i _ => hq0 (v i))),
      ← Fintype.prod_sum (fun (_ : Fin n) (b : α) => q b), hq]
    simp
  have hDQ (v : Fin n → α) : D v ≤ Q v := by
    unfold D Q
    rw [marks_ofReal_prod _ _ (fun i => hd0 (v i)),
      marks_ofReal_prod _ _ (fun i => hq0 (v i))]
    apply Finset.prod_le_prod'
    intro i _
    exact ENNReal.ofReal_le_ofReal (hdq (v i))
  have hDA (v : Fin n → α) : D v ≤ pathMeasure μ (A v) := by
    unfold D A
    rw [marks_fresh_mass μ (marks_run_fresh B μ g n v),
      marks_ofReal_prod _ _ (fun i => hd0 (v i))]
    apply Finset.prod_le_prod'
    intro i _
    have h := ENNReal.ofReal_le_ofReal (hdP (v i))
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
    exact h
  let G (ω : ℕ → W9) (v : Fin n → α) :=
    ∀ i : Fin n, g (v i) (excursionWord B ω i.val)
  have hG (v : Fin n → α) (ω : ℕ → W9) (h : ω ∈ A v) : G ω v :=
    fun i => (h i).2
  obtain ⟨Ξ, m, L, hprob, X, Y, hX, hmap, hY, hgood⟩ :=
    marks_joint (pathMeasure μ) A hA hdis Q D hsQ hDQ hDA G hG
  letI := m
  letI := hprob
  refine ⟨Ξ, m, L, hprob, X, Y, hX, hmap, ?_, ?_⟩
  · intro v
    rw [Measure.real, hY]
    exact ENNReal.toReal_ofReal (Finset.prod_nonneg (fun i _ => hq0 (v i)))
  · have hd1 : (∑ a, d a) ≤ 1 := by
      rw [← hq]
      exact Finset.sum_le_sum (fun i _ => hdq i)
    have hdn : 0 ≤ ∑ a, d a := Finset.sum_nonneg (fun i _ => hd0 i)
    have hpow := marks_power_lower _ _ hdn hd1 hδ hds n
    have hsum : (∑ v, D v) = ENNReal.ofReal ((∑ a, d a) ^ n) := by
      unfold D
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun v _ => Finset.prod_nonneg (fun i _ => hd0 (v i))),
        ← Fintype.prod_sum (fun (_ : Fin n) (b : α) => d b)]
      simp
    rw [hsum] at hgood
    have hreal := ENNReal.toReal_mono (measure_ne_top L _) hgood
    rw [ENNReal.toReal_ofReal (pow_nonneg hdn _)] at hreal
    exact hpow.trans hreal

private theorem marks_tooth_injective {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u) :
    Function.Injective B.toothOf := by
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg Sum.inl (B.redTeeth.injective h)
    | inr j => exact False.elim (B.disjoint_colours i j h)
  | inr i =>
    cases b with
    | inl j => exact False.elim (B.disjoint_colours j i h.symm)
    | inr j => exact congrArg Sum.inr (B.blueTeeth.injective h)

private theorem marks_tooth_new {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u) (b : BatchIdx T) :
    B.toothOf b ∉ B.oldTeeth := by
  cases b with
  | inl i => exact B.old_disjoint_red i
  | inr i => exact B.old_disjoint_blue i

private theorem marks_tooth_len {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u) (b : BatchIdx T) :
    C.len (B.toothOf b) = batchLen T u := by
  cases b with
  | inl i => exact B.red_len i
  | inr i => exact B.blue_len i

private theorem marks_tooth_attach {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u) (b : BatchIdx T) :
    (C.attach (B.toothOf b) : ℝ) ≤ (T : ℝ) ^ (3 / 4 : ℝ) := by
  cases b with
  | inl i => exact (B.red_attach i).2
  | inr i => exact (B.blue_attach i).2

private theorem marks_some_prob {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (μ : ExpTailSymmetricLaw) (b : BatchIdx T) :
    markProb μ u (some b) =
      conductanceD (C.colour (B.toothOf b)) μ / (2 * (batchLen T u : ℝ)) := by
  cases b with
  | inl i => simp [markProb, BatchConfig.toothOf, B.red_colour]
  | inr i => simp [markProb, BatchConfig.toothOf, B.blue_colour]

private theorem marks_sum (μ : ExpTailSymmetricLaw) (T : ℕ) (u : ℝ) :
    ∑ a : Option (BatchIdx T), markProb μ u a = 1 := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [markProb, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private theorem marks_count_replicate {ι : Type} [DecidableEq ι] (x j : ι) (n : ℕ) :
    (List.replicate n x).count j = if x = j then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : x = j
    · subst x
      simp [List.replicate_succ, List.count_cons, ih]
    · simp [List.replicate_succ, List.count_cons, ih, h, Ne.symm h]

private theorem marks_good_count {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    {w : List ι} {m : Option (BatchIdx T)} (h : GoodExcursionWord B w m)
    (b : BatchIdx T) :
    Odd (w.count (B.toothOf b)) ↔ m = some b := by
  obtain ⟨w₁, w₂, h₁, h₂, hw⟩ := h
  have h₁' : w₁.count (B.toothOf b) = 0 :=
    List.count_eq_zero_of_not_mem (fun hmem => marks_tooth_new B b (h₁ _ hmem))
  have h₂' : w₂.count (B.toothOf b) = 0 :=
    List.count_eq_zero_of_not_mem (fun hmem => marks_tooth_new B b (h₂ _ hmem))
  cases m with
  | none =>
    change w = w₁ ++ w₂ ∨
      ∃ (a : BatchIdx T) (r : ℕ), w = w₁ ++ List.replicate (2 * r) (B.toothOf a) ++ w₂ at hw
    rcases hw with rfl | ⟨a, r, rfl⟩
    · simp [List.count_append, h₁', h₂']
    · simp only [List.count_append, h₁', h₂', zero_add, add_zero,
        marks_count_replicate]
      split <;> simp [Nat.odd_iff] <;> omega
  | some a =>
    change ∃ r : ℕ, w = w₁ ++ List.replicate (2 * r + 1) (B.toothOf a) ++ w₂ at hw
    obtain ⟨r, rfl⟩ := hw
    simp only [List.count_append, h₁', h₂', zero_add, add_zero,
      marks_count_replicate, Option.some.injEq]
    by_cases h : a = b
    · subst a
      simp [Nat.odd_iff]
    · have h' : B.toothOf a ≠ B.toothOf b :=
        fun he => h (marks_tooth_injective B he)
      simp [h, h']

private theorem marks_good_unique {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (m m' : Option (BatchIdx T)) (w : List ι)
    (h : GoodExcursionWord B w m) (h' : GoodExcursionWord B w m') :
    m = m' := by
  cases m with
  | some b =>
    exact ((marks_good_count B h' b).mp ((marks_good_count B h b).mpr rfl)).symm
  | none =>
    cases m' with
    | none => rfl
    | some b =>
      exact (marks_good_count B h b).mp ((marks_good_count B h' b).mpr rfl)

private def marks_radius (T : ℕ) : ℕ :=
  Nat.floor ((T : ℝ) ^ (3 / 4 : ℝ))

private def marks_scale (T : ℕ) (u : ℝ) : ℝ :=
  u ^ 2 * (T : ℝ) ^ (-(5 / 4 : ℝ))

private def marks_odd {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (b : BatchIdx T) : Set (ℕ → W9) :=
  {ω | Odd ((excursionWord B ω 0).count (B.toothOf b))}

private def marks_failure {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u) : Set (ℕ → W9) :=
  {ω | ¬ (0 < returnTime C ω 1 ∧
    ∃ m : Option (BatchIdx T), GoodExcursionWord B (excursionWord B ω 0) m)}

private def marks_atom {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (m : Option (BatchIdx T)) : Set (ℕ → W9) :=
  marks_first B (fun w => GoodExcursionWord B w m)

private theorem marks_odd_cover {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (b : BatchIdx T) :
    marks_odd B b ⊆ marks_atom B (some b) ∪ (marks_failure B ∩ marks_odd B b) := by
  intro ω h
  by_cases hf : ω ∈ marks_failure B
  · exact Or.inr ⟨hf, h⟩
  · have hv : 0 < returnTime C ω 1 ∧
        ∃ m, GoodExcursionWord B (excursionWord B ω 0) m :=
      Classical.byContradiction hf
    obtain ⟨ht, m, hm⟩ := hv
    have he := (marks_good_count B hm b).mp h
    subst m
    exact Or.inl ⟨ht, hm⟩

private theorem marks_none_cover {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u) :
    Set.univ ⊆ marks_atom B none ∪ (marks_failure B ∪ ⋃ b, marks_odd B b) := by
  intro ω _
  by_cases hf : ω ∈ marks_failure B
  · exact Or.inr (Or.inl hf)
  · have hv : 0 < returnTime C ω 1 ∧
        ∃ m, GoodExcursionWord B (excursionWord B ω 0) m :=
      Classical.byContradiction hf
    obtain ⟨ht, m, hm⟩ := hv
    cases m with
    | none => exact Or.inl ⟨ht, hm⟩
    | some b =>
      exact Or.inr (Or.inr (Set.mem_iUnion.mpr
        ⟨b, (marks_good_count B hm b).mpr rfl⟩))

private theorem marks_prefix_same {n : ℕ} {x y : ℕ → W9}
    (h : y ∈ marks_prefix n x) :
    marks_prefix n y = marks_prefix n x := by
  ext ω
  constructor
  · intro hω i hi
    exact (hω i hi).trans (h i hi)
  · intro hω i hi
    exact (hω i hi).trans (h i hi).symm

private theorem marks_prefix_cover (A : Set (ℕ → W9))
    (g : Set (ℕ → W9) → Prop)
    (h : ∀ ω ∈ A, ∃ n, g (marks_prefix n ω)) :
    ∃ (I : Type) (_ : Countable I) (n : I → ℕ) (x : I → ℕ → W9),
      A ⊆ ⋃ i, marks_prefix (n i) (x i) ∧
      (∀ i, g (marks_prefix (n i) (x i))) ∧
      Pairwise (fun i j =>
        Disjoint (marks_prefix (n i) (x i)) (marks_prefix (n j) (x j))) := by
  let I := {l : List W9 //
    g (marks_prefix l.length (marks_tape l)) ∧
    ∀ k < l.length, ¬ g (marks_prefix k (marks_tape l))}
  have hI : Countable I := by
    unfold I
    infer_instance
  refine ⟨I, hI, fun v => v.val.length, fun v => marks_tape v.val,
    ?_, fun v => v.property.1, ?_⟩
  · intro ω hω
    let n := Nat.find (h ω hω)
    have hn : g (marks_prefix n ω) := Nat.find_spec (h ω hω)
    obtain ⟨l, hl, hh⟩ := marks_tape_exists ω n
    have he (k : ℕ) (hk : k ≤ n) :
        marks_prefix k ω = marks_prefix k (marks_tape l) :=
      marks_prefix_same (fun i hi => hh i (lt_of_lt_of_le hi hk))
    have hg : g (marks_prefix l.length (marks_tape l)) := by
      rw [hl, ← he n le_rfl]
      exact hn
    have hm : ∀ k < l.length, ¬ g (marks_prefix k (marks_tape l)) := by
      intro k hk
      have hkn : k < n := hk.trans_le hl.le
      rw [← he k hkn.le]
      exact Nat.find_min (h ω hω) hkn
    apply Set.mem_iUnion.mpr
    refine ⟨⟨l, hg, hm⟩, ?_⟩
    change ω ∈ marks_prefix l.length (marks_tape l)
    rw [hl]
    exact hh
  · intro v w hvw
    apply Set.disjoint_left.mpr
    intro ω hv hw
    change ω ∈ marks_prefix v.val.length (marks_tape v.val) at hv
    change ω ∈ marks_prefix w.val.length (marks_tape w.val) at hw
    have hle (a b : I)
        (ha : ω ∈ marks_prefix a.val.length (marks_tape a.val))
        (hb : ω ∈ marks_prefix b.val.length (marks_tape b.val)) :
        b.val.length ≤ a.val.length := by
      by_contra! hlt
      have he : marks_prefix a.val.length (marks_tape a.val) =
          marks_prefix a.val.length (marks_tape b.val) := by
        rw [← marks_prefix_same ha]
        exact marks_prefix_same (fun i hi => hb i (hi.trans hlt))
      exact b.property.2 _ hlt (he ▸ a.property.1)
    have hn := le_antisymm (hle w v hw hv) (hle v w hv hw)
    apply hvw
    apply Subtype.ext
    apply List.ext_getElem hn
    intro i hi hj
    have he := (hv i hi).symm.trans (hw i hj)
    rw [marks_tape_get _ _ hi, marks_tape_get _ _ hj] at he
    exact he

private def marks_detectable (U : Set (ℕ → W9)) : Prop :=
  ∀ ω ∈ U, ∃ n, marks_prefix n ω ⊆ U

private theorem marks_detectable_fresh (μ : ExpTailSymmetricLaw)
    (U : Set (ℕ → W9)) (hU : marks_detectable U) :
    marks_fresh μ U (pathMeasure μ U) := by
  obtain ⟨I, hI, n, x, hcov, hsub, hd⟩ :=
    marks_prefix_cover U (fun S => S ⊆ U) hU
  letI := hI
  have he : U = ⋃ i, marks_prefix (n i) (x i) :=
    Set.Subset.antisymm hcov (Set.iUnion_subset hsub)
  have hm (i : I) : MeasurableSet (marks_prefix (n i) (x i)) :=
    marks_prefix_measurable _ _
  refine ⟨he.symm ▸ MeasurableSet.iUnion hm, ?_⟩
  intro k y
  have hf : marks_frame k y U =
      ⋃ i, marks_frame k y (marks_prefix (n i) (x i)) := by
    rw [he]
    simp only [marks_frame, Set.preimage_iUnion, Set.inter_iUnion]
  have hfd : Pairwise (fun i j =>
      Disjoint (marks_frame k y (marks_prefix (n i) (x i)))
        (marks_frame k y (marks_prefix (n j) (x j)))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact Set.disjoint_left.mp (hd hij) hi.2 hj.2
  rw [hf, measure_iUnion hfd (fun i => marks_frame_measurable _ _ (hm i)),
    he, measure_iUnion hd hm, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  have he' : marks_frame k y (marks_prefix (n i) (x i)) =
      marks_prefix (k + n i) (marks_join k y (x i)) := by
    simpa only [marks_frame, Set.preimage_univ, Set.inter_univ] using
      marks_frame_frame k (n i) y (x i) Set.univ
  rw [he', marks_prefix_mul]

private theorem marks_stop_bound (μ : ExpTailSymmetricLaw)
    (A F : Set (ℕ → W9)) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ ω ∈ A, ∃ (n : ℕ) (U : Set (ℕ → W9)),
      marks_prefix n ω ⊆ F ∧
      A ∩ marks_prefix n ω ⊆ marks_frame n ω U ∧
      marks_detectable U ∧ (pathMeasure μ).real U ≤ r) :
    (pathMeasure μ).real A ≤ (pathMeasure μ).real F * r := by
  let P := pathMeasure μ
  let g (S : Set (ℕ → W9)) :=
    S ⊆ F ∧ P (A ∩ S) ≤ P S * ENNReal.ofReal r
  have hg (ω : ℕ → W9) (hω : ω ∈ A) : ∃ n, g (marks_prefix n ω) := by
    obtain ⟨n, U, hF, hsub, hU, hp⟩ := h ω hω
    refine ⟨n, hF, (measure_mono hsub).trans ?_⟩
    change pathMeasure μ (marks_frame n ω U) ≤ _
    rw [(marks_detectable_fresh μ U hU).2]
    have hp' := ENNReal.ofReal_le_ofReal hp
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hp'
    exact mul_le_mul_right hp' _
  obtain ⟨I, hI, n, x, hcov, hgood, hd⟩ := marks_prefix_cover A g hg
  letI := hI
  let D (i : I) := marks_prefix (n i) (x i)
  have hm (i : I) : MeasurableSet (D i) := marks_prefix_measurable _ _
  have hc : A ⊆ ⋃ i, A ∩ D i := by
    intro ω hω
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hω)
    exact Set.mem_iUnion.mpr ⟨i, hω, hi⟩
  have hf : (⋃ i, D i) ⊆ F := Set.iUnion_subset (fun i => (hgood i).1)
  have he : P A ≤ P F * ENNReal.ofReal r := by
    calc
      P A ≤ P (⋃ i, A ∩ D i) := measure_mono hc
      _ ≤ ∑' i, P (A ∩ D i) := measure_iUnion_le _
      _ ≤ ∑' i, P (D i) * ENNReal.ofReal r :=
        ENNReal.tsum_le_tsum (fun i => (hgood i).2)
      _ = P (⋃ i, D i) * ENNReal.ofReal r := by
        rw [ENNReal.tsum_mul_right, measure_iUnion hd hm]
      _ ≤ _ := mul_le_mul_left (measure_mono hf) _
  have ht : P F * ENNReal.ofReal r ≠ ∞ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
  have he' := ENNReal.toReal_mono ht he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr] at he'
  exact he'

private theorem marks_site_from_prefix {ι : Type} (C : Comb ι)
    (y : CombSite C) {n : ℕ} {x ω : ℕ → W9}
    (h : ω ∈ marks_prefix n x) (t : ℕ) (ht : t ≤ n) :
    siteChainFrom C y ω t = siteChainFrom C y x t := by
  have hw : walkPos ω t = walkPos x t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [walkPos, walkPos, ih (by omega), h t (by omega)]
  simp only [siteChainFrom, hw]

private theorem marks_site_offset {ι : Type} (C : Comb ι)
    (ω : ℕ → W9) (k t : ℕ) :
    siteChain C ω (k + t) =
      siteChainFrom C (siteChain C ω k) (marks_skip k ω) t := by
  have hw : walkPos ω (k + t) = walkPos ω k * walkPos (marks_skip k ω) t := by
    induction t with
    | zero => simp [walkPos]
    | succ t ih =>
      rw [← Nat.add_assoc, walkPos, ih, walkPos, mul_assoc]
      rfl
  unfold siteChain siteChainFrom combSiteAction
  rw [hw, mul_inv_rev, map_mul]
  rfl

private theorem marks_before_return {ι : Type} (C : Comb ι)
    (ω : ℕ → W9) (t : ℕ) (ht : 0 < t) (ht' : t < returnTime C ω 1) :
    siteChain C ω t ≠ CombSite.root := by
  intro he
  have hle := ((marks_time_spec C ω 0).2.2 t ht he).2
  exact (not_le_of_gt ht') hle

private theorem marks_nonreturn_null {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) :
    (pathMeasure μ).real {ω | ¬ 0 < returnTime C ω 1} = 0 := by
  have hae : ∀ᵐ ω ∂pathMeasure μ, 0 < returnTime C ω 1 := by
    filter_upwards [(lem_basic_a C μ).1] with ω hω
    obtain ⟨t, ht, he⟩ := hω 0
    exact ((marks_time_spec C ω 0).2.2 t ht he).1
  have hz : pathMeasure μ {ω | ¬ 0 < returnTime C ω 1} = 0 := hae
  rw [Measure.real, hz, ENNReal.toReal_zero]

private def marks_post {ι : Type} (C : Comb ι)
    (y : CombSite C) (S : Set (CombSite C)) : Set (ℕ → W9) :=
  {ω | ∃ t, siteChainFrom C y ω t ∈ S ∧
    ∀ s ≤ t, siteChainFrom C y ω s ≠ CombSite.root}

private theorem marks_post_detectable {ι : Type} (C : Comb ι)
    (y : CombSite C) (S : Set (CombSite C)) :
    marks_detectable (marks_post C y S) := by
  rintro ω ⟨t, ht, hs⟩
  refine ⟨t, ?_⟩
  intro x hx
  refine ⟨t, ?_, ?_⟩
  · rw [marks_site_from_prefix C y hx t le_rfl]
    exact ht
  · intro s hst
    rw [marks_site_from_prefix C y hx s hst]
    exact hs s hst

private def marks_known (n : ℕ) (A : Set (ℕ → W9)) : Prop :=
  ∀ ω ∈ A, marks_prefix n ω ⊆ A

private theorem marks_known_measurable (μ : ExpTailSymmetricLaw)
    {n : ℕ} {A : Set (ℕ → W9)} (h : marks_known n A) :
    MeasurableSet A :=
  (marks_detectable_fresh μ A (fun ω hω => ⟨n, h ω hω⟩)).1

private theorem marks_fixed_factor (μ : ExpTailSymmetricLaw)
    {n : ℕ} {A U : Set (ℕ → W9)}
    (hA : marks_known n A) (hU : marks_detectable U) :
    pathMeasure μ (A ∩ marks_skip n ⁻¹' U) =
      pathMeasure μ A * pathMeasure μ U := by
  let g (S : Set (ℕ → W9)) := ∃ x ∈ A, S = marks_prefix n x
  obtain ⟨I, hI, k, x, hcov, hg, hd⟩ :=
    marks_prefix_cover A g (fun ω hω => ⟨n, ω, hω, rfl⟩)
  letI := hI
  let D (i : I) := marks_prefix (k i) (x i)
  have hD (i : I) : MeasurableSet (D i) := marks_prefix_measurable _ _
  have hsub (i : I) : D i ⊆ A := by
    obtain ⟨y, hy, he⟩ := hg i
    change D i = marks_prefix n y at he
    rw [he]
    exact hA y hy
  have he : A = ⋃ i, D i :=
    Set.Subset.antisymm hcov (Set.iUnion_subset hsub)
  have hfr := marks_detectable_fresh μ U hU
  have hmul (i : I) :
      pathMeasure μ (D i ∩ marks_skip n ⁻¹' U) =
        pathMeasure μ (D i) * pathMeasure μ U := by
    obtain ⟨y, _, hi⟩ := hg i
    change D i = marks_prefix n y at hi
    rw [hi]
    exact hfr.2 n y
  have hdis : Pairwise (fun i j =>
      Disjoint (D i ∩ marks_skip n ⁻¹' U) (D j ∩ marks_skip n ⁻¹' U)) := by
    intro i j hij
    exact (hd hij).mono Set.inter_subset_left Set.inter_subset_left
  have hmeas (i : I) : MeasurableSet (D i ∩ marks_skip n ⁻¹' U) :=
    (hD i).inter (marks_skip_measurable n hfr.1)
  rw [he, Set.iUnion_inter, measure_iUnion hdis hmeas,
    measure_iUnion hd hD, ← ENNReal.tsum_mul_right]
  exact tsum_congr hmul

private def marks_alive {ι : Type} (C : Comb ι)
    (ω : ℕ → W9) (n : ℕ) : Prop :=
  ∀ t, 0 < t → t ≤ n → siteChain C ω t ≠ CombSite.root

private def marks_at {ι : Type} (C : Comb ι)
    (y : CombSite C) (n : ℕ) : Set (ℕ → W9) :=
  {ω | marks_alive C ω n ∧ siteChain C ω n = y}

private def marks_arrival {ι : Type} (C : Comb ι)
    (y : CombSite C) (n : ℕ) : Set (ℕ → W9) :=
  {ω | ω ∈ marks_at C y n ∧ ∀ i < n, ω ∉ marks_at C y i}

private def marks_reach {ι : Type} (C : Comb ι)
    (y : CombSite C) : Set (ℕ → W9) :=
  ⋃ n, marks_at C y n

private def marks_killed_at {ι : Type} (C : Comb ι)
    (y : CombSite C) (n : ℕ) : Set (ℕ → W9) :=
  {ω | (∀ t ≤ n, siteChainFrom C y ω t ≠ CombSite.root) ∧
    siteChainFrom C y ω n = y}

private theorem marks_at_known {ι : Type} (C : Comb ι)
    (y : CombSite C) (n : ℕ) : marks_known n (marks_at C y n) := by
  rintro ω ⟨ha, he⟩ x hx
  refine ⟨?_, (marks_site_prefix C hx n le_rfl).trans he⟩
  intro t ht htn
  rw [marks_site_prefix C hx t htn]
  exact ha t ht htn

private theorem marks_arrival_known {ι : Type} (C : Comb ι)
    (y : CombSite C) (n : ℕ) : marks_known n (marks_arrival C y n) := by
  rintro ω ⟨ha, hn⟩ x hx
  refine ⟨marks_at_known C y n ω ha hx, ?_⟩
  intro i hi hxi
  apply hn i hi
  apply marks_at_known C y i x hxi
  intro j hj
  exact (hx j (hj.trans hi)).symm

private theorem marks_arrival_disjoint {ι : Type} (C : Comb ι)
    (y : CombSite C) :
    Pairwise (fun i j => Disjoint (marks_arrival C y i) (marks_arrival C y j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro ω hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj.2 i h hi.1
  · exact hi.2 j h hj.1

private theorem marks_reach_eq {ι : Type} (C : Comb ι)
    (y : CombSite C) :
    marks_reach C y = ⋃ n, marks_arrival C y n := by
  ext ω
  simp only [marks_reach, Set.mem_iUnion]
  constructor
  · intro h
    exact ⟨Nat.find h, Nat.find_spec h, fun i hi => Nat.find_min h hi⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, hn.1⟩

private theorem marks_at_pos {ι : Type} (C : Comb ι)
    (y : CombSite C) (hy : y ≠ CombSite.root)
    {n : ℕ} {ω : ℕ → W9} (h : ω ∈ marks_at C y n) : 0 < n := by
  cases n with
  | zero =>
    have he := h.2
    have h0 : siteChain C ω 0 = CombSite.root := by
      simp [siteChain, siteChainFrom, combSiteAction, walkPos]
    exact False.elim (hy (he.symm.trans h0))
  | succ n => exact Nat.succ_pos _

private theorem marks_alive_iff {ι : Type} (C : Comb ι)
    (ω : ℕ → W9) (hω : 0 < returnTime C ω 1) (n : ℕ) :
    marks_alive C ω n ↔ n < returnTime C ω 1 := by
  constructor
  · intro h
    by_contra! hle
    exact h _ hω hle ((marks_time_spec C ω 0).2.1 hω)
  · intro h t ht htn
    exact marks_before_return C ω t ht (htn.trans_lt h)

private theorem marks_killed_known {ι : Type} (C : Comb ι)
    (y : CombSite C) (n : ℕ) :
    marks_known n (marks_killed_at C y n) := by
  rintro ω ⟨ha, he⟩ x hx
  refine ⟨?_, (marks_site_from_prefix C y hx n le_rfl).trans he⟩
  intro t ht
  rw [marks_site_from_prefix C y hx t ht]
  exact ha t ht

private theorem marks_ae_return {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) :
    ∀ᵐ ω ∂pathMeasure μ, 0 < returnTime C ω 1 := by
  filter_upwards [(lem_basic_a C μ).1] with ω hω
  obtain ⟨t, ht, he⟩ := hω 0
  exact ((marks_time_spec C ω 0).2.2 t ht he).1

private theorem marks_count_integral (μ : ExpTailSymmetricLaw)
    (A : ℕ → Set (ℕ → W9)) (hA : ∀ n, MeasurableSet (A n))
    (hfin : ∀ᵐ ω ∂pathMeasure μ, ∃ N : ℕ, ∀ n ≥ N, ω ∉ A n) :
    (∫ ω, (∑' n, if ω ∈ A n then (1 : ℝ) else 0) ∂pathMeasure μ) =
      (∑' n, pathMeasure μ (A n)).toReal := by
  let f (n : ℕ) := (A n).indicator (fun _ => (1 : ℝ≥0∞))
  let F (ω : ℕ → W9) := ∑' n, f n ω
  let G (ω : ℕ → W9) := ∑' n, if ω ∈ A n then (1 : ℝ) else 0
  have hm (n : ℕ) : Measurable (f n) :=
    measurable_const.indicator (hA n)
  have hF : Measurable F := by
    simp only [F, ENNReal.tsum_eq_iSup_sum]
    apply Measurable.iSup
    intro s
    exact Finset.measurable_fun_sum s (fun i _ => hm i)
  have he : ∀ᵐ ω ∂pathMeasure μ, ENNReal.ofReal (G ω) = F ω := by
    filter_upwards [hfin] with ω hω
    obtain ⟨N, hN⟩ := hω
    have hr (n : ℕ) (hn : n ∉ Finset.range N) :
        (if ω ∈ A n then (1 : ℝ) else 0) = 0 := by
      rw [if_neg (hN n (by simpa using hn))]
    have hen (n : ℕ) (hn : n ∉ Finset.range N) : f n ω = 0 :=
      Set.indicator_of_notMem (hN n (by simpa using hn)) _
    unfold G F
    rw [tsum_eq_sum hr, tsum_eq_sum hen,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => by split <;> norm_num)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : ω ∈ A i <;> simp [f, Set.indicator, hi]
  have hG0 (ω : ℕ → W9) : 0 ≤ G ω := by
    apply tsum_nonneg
    intro n
    split <;> norm_num
  have hG : AEStronglyMeasurable G (pathMeasure μ) := by
    apply hF.ennreal_toReal.aestronglyMeasurable.congr
    filter_upwards [he] with ω hω
    rw [← hω, ENNReal.toReal_ofReal (hG0 ω)]
  change (∫ ω, G ω ∂pathMeasure μ) = _
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall hG0) hG, lintegral_congr_ae he]
  unfold F
  rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
  congr 1
  apply tsum_congr
  intro n
  unfold f
  rw [lintegral_indicator_const (hA n), one_mul]

private theorem marks_visits_mass {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (y : CombSite C) :
    (∑' n, pathMeasure μ (marks_at C y n)) = 1 := by
  have hm (n : ℕ) : MeasurableSet (marks_at C y n) :=
    marks_known_measurable μ (marks_at_known C y n)
  have hfin : ∀ᵐ ω ∂pathMeasure μ,
      ∃ N : ℕ, ∀ n ≥ N, ω ∉ marks_at C y n := by
    filter_upwards [marks_ae_return C μ] with ω hω
    refine ⟨returnTime C ω 1, ?_⟩
    intro n hn h
    exact (not_lt_of_ge hn) ((marks_alive_iff C ω hω n).mp h.1)
  have hcount := marks_count_integral μ (marks_at C y) hm hfin
  have he : excursionVisits C μ y =
      (∫ ω, (∑' n, if ω ∈ marks_at C y n then (1 : ℝ) else 0)
        ∂pathMeasure μ) := by
    unfold excursionVisits
    apply integral_congr_ae
    filter_upwards [marks_ae_return C μ] with ω hω
    let s := (Finset.range (returnTime C ω 1)).filter
      (fun t => siteChain C ω t = y)
    have hs (n : ℕ) : ω ∈ marks_at C y n ↔ n ∈ s := by
      simp only [marks_at, Set.mem_setOf_eq, marks_alive_iff C ω hω,
        s, Finset.mem_filter, Finset.mem_range]
    have hz (n : ℕ) (hn : n ∉ s) :
        (if ω ∈ marks_at C y n then (1 : ℝ) else 0) = 0 :=
      if_neg (fun h => hn ((hs n).mp h))
    rw [tsum_eq_sum hz]
    change (s.card : ℝ) = _
    calc
      (s.card : ℝ) = ∑ _n ∈ s, (1 : ℝ) := by simp
      _ = _ := Finset.sum_congr rfl (fun n hn => (if_pos ((hs n).mpr hn)).symm)
  have hreal : (∑' n, pathMeasure μ (marks_at C y n)).toReal = 1 :=
    hcount.symm.trans (he.symm.trans ((lem_basic_a C μ).2 y))
  have hf : (∑' n, pathMeasure μ (marks_at C y n)) ≠ ∞ := by
    intro h
    rw [h, ENNReal.toReal_top] at hreal
    norm_num at hreal
  rw [← ENNReal.ofReal_toReal hf, hreal, ENNReal.ofReal_one]

private theorem marks_reach_positive {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (y : CombSite C) :
    pathMeasure μ (marks_reach C y) ≠ 0 := by
  intro h
  have hz (n : ℕ) : pathMeasure μ (marks_at C y n) = 0 := by
    apply measure_mono_null _ h
    exact Set.subset_iUnion (marks_at C y) n
  have he := marks_visits_mass C μ y
  simp [hz] at he

private def marks_kill {ι : Type} (C : Comb ι) (y : CombSite C) :
    Set (ℕ → W9) :=
  {ω | ∃ t, siteChainFrom C y ω t = CombSite.root}

private theorem marks_kill_detectable {ι : Type} (C : Comb ι)
    (y : CombSite C) : marks_detectable (marks_kill C y) := by
  rintro ω ⟨t, ht⟩
  refine ⟨t, ?_⟩
  intro x hx
  exact ⟨t, (marks_site_from_prefix C y hx t le_rfl).trans ht⟩

private theorem marks_restart_mass {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (y : CombSite C)
    (U : Set (ℕ → W9)) (hU : marks_detectable U) :
    pathMeasure μ (⋃ n, marks_arrival C y n ∩ marks_skip n ⁻¹' U) =
      pathMeasure μ (marks_reach C y) * pathMeasure μ U := by
  have hd := marks_arrival_disjoint C y
  have hm (n : ℕ) : MeasurableSet (marks_arrival C y n) :=
    marks_known_measurable μ (marks_arrival_known C y n)
  have hdis : Pairwise (fun i j =>
      Disjoint (marks_arrival C y i ∩ marks_skip i ⁻¹' U)
        (marks_arrival C y j ∩ marks_skip j ⁻¹' U)) := by
    intro i j hij
    exact (hd hij).mono Set.inter_subset_left Set.inter_subset_left
  have hmeas (n : ℕ) : MeasurableSet
      (marks_arrival C y n ∩ marks_skip n ⁻¹' U) :=
    (hm n).inter (marks_skip_measurable n (marks_detectable_fresh μ U hU).1)
  rw [measure_iUnion hdis hmeas, marks_reach_eq, measure_iUnion hd hm,
    ← ENNReal.tsum_mul_right]
  exact tsum_congr (fun n => marks_fixed_factor μ (marks_arrival_known C y n) hU)

private theorem marks_kill_ae {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (y : CombSite C) (hy : y ≠ CombSite.root) :
    ∀ᵐ ω ∂pathMeasure μ, ω ∈ marks_kill C y := by
  let P := pathMeasure μ
  let A := marks_reach C y
  let U := marks_kill C y
  let R := ⋃ n, marks_arrival C y n ∩ marks_skip n ⁻¹' U
  have he : P R = P A * P U :=
    marks_restart_mass C μ y U (marks_kill_detectable C y)
  have hae : A =ᵐ[P] R := by
    filter_upwards [marks_ae_return C μ] with ω hω
    constructor
    · intro h
      change ω ∈ marks_reach C y at h
      rw [marks_reach_eq] at h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
      have hlt := (marks_alive_iff C ω hω n).mp hn.1.1
      apply Set.mem_iUnion.mpr
      refine ⟨n, hn, returnTime C ω 1 - n, ?_⟩
      have hsite := marks_site_offset C ω n (returnTime C ω 1 - n)
      rw [Nat.add_sub_of_le hlt.le, hn.1.2] at hsite
      exact hsite.symm.trans ((marks_time_spec C ω 0).2.1 hω)
    · intro h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
      exact Set.mem_iUnion.mpr ⟨n, hn.1.1⟩
  have hmul : P A = P A * P U := (measure_congr hae).trans he
  have hA : P A ≠ 0 := marks_reach_positive C μ y
  have hAf : P A ≠ ∞ := measure_ne_top _ _
  have hp : (P A).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hA, hAf⟩
  have hreal := congrArg ENNReal.toReal hmul
  rw [ENNReal.toReal_mul] at hreal
  have hU : (P U).toReal = 1 := by
    apply mul_left_cancel₀ hp
    rw [mul_one]
    exact hreal.symm
  have hPU : P U = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P U), hU, ENNReal.ofReal_one]
  have hm : MeasurableSet U :=
    (marks_detectable_fresh μ U (marks_kill_detectable C y)).1
  have hz : P Uᶜ = 0 := by
    rw [measure_compl hm (measure_ne_top P U), measure_univ, hPU, tsub_self]
  exact hz

private theorem marks_green_mass {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (y : CombSite C) (hy : y ≠ CombSite.root) :
    combGreen C μ y y =
      (∑' n, pathMeasure μ (marks_killed_at C y n)).toReal := by
  have hm (n : ℕ) : MeasurableSet (marks_killed_at C y n) :=
    marks_known_measurable μ (marks_killed_known C y n)
  have hfin : ∀ᵐ ω ∂pathMeasure μ,
      ∃ N : ℕ, ∀ n ≥ N, ω ∉ marks_killed_at C y n := by
    filter_upwards [marks_kill_ae C μ y hy] with ω hω
    obtain ⟨t, ht⟩ := hω
    exact ⟨t, fun n hn h => h.1 t hn ht⟩
  unfold combGreen
  simpa only [marks_killed_at, Set.mem_setOf_eq] using
    marks_count_integral μ (marks_killed_at C y) hm hfin

private theorem marks_arrival_offset {ι : Type} (C : Comb ι)
    (y : CombSite C) (hy : y ≠ CombSite.root) (n k : ℕ) :
    marks_arrival C y n ∩ marks_at C y (n + k) =
      marks_arrival C y n ∩ marks_skip n ⁻¹' marks_killed_at C y k := by
  ext ω
  constructor
  · rintro ⟨hn, ha, he⟩
    have hp := marks_at_pos C y hy hn.1
    have hoff (t : ℕ) :
        siteChainFrom C y (marks_skip n ω) t = siteChain C ω (n + t) := by
      rw [marks_site_offset C ω n t, hn.1.2]
    refine ⟨hn, ?_, (hoff k).trans he⟩
    intro t ht
    rw [hoff]
    exact ha _ (by omega) (by omega)
  · rintro ⟨hn, ha, he⟩
    have hoff (t : ℕ) :
        siteChainFrom C y (marks_skip n ω) t = siteChain C ω (n + t) := by
      rw [marks_site_offset C ω n t, hn.1.2]
    refine ⟨hn, ?_, (hoff k).symm.trans he⟩
    intro t ht htk
    by_cases htn : t ≤ n
    · exact hn.1.1 t ht htn
    · have h := ha (t - n) (by omega)
      rw [hoff, Nat.add_sub_of_le (by omega)] at h
      exact h

set_option maxHeartbeats 1200000 in
private theorem marks_arrival_row {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (y : CombSite C) (hy : y ≠ CombSite.root)
    (n : ℕ) :
    (∑' t, pathMeasure μ (marks_arrival C y n ∩ marks_at C y t)) =
      pathMeasure μ (marks_arrival C y n) *
        ∑' k, pathMeasure μ (marks_killed_at C y k) := by
  let f (t : ℕ) := pathMeasure μ (marks_arrival C y n ∩ marks_at C y t)
  have hz : ∑ t ∈ Finset.range n, f t = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have he : marks_arrival C y n ∩ marks_at C y t = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨hn, ha⟩
      exact hn.2 t (Finset.mem_range.mp ht) ha
    simp [f, he]
  have hshift : (∑' t, f t) = ∑' k, f (n + k) := by
    have hsum (r : ℕ) (g : ℕ → ℝ≥0∞) :
        (∑' t, g t) = ⨆ m : ℕ, ∑ t ∈ Finset.range (r + m), g t := by
      refine ENNReal.tsum_eq_iSup_sum' (f := g)
        (fun m : ℕ => Finset.range (r + m)) ?_
      intro s
      refine ⟨s.sup id + 1, ?_⟩
      intro i hi
      have hle : i ≤ s.sup id := Finset.le_sup (f := id) hi
      exact Finset.mem_range.mpr (by omega)
    rw [hsum n f, hsum 0 (fun k => f (n + k))]
    apply iSup_congr
    intro m
    rw [Nat.zero_add, Finset.sum_range_add, hz, zero_add]
  change (∑' t, f t) = _
  rw [hshift, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  unfold f
  rw [marks_arrival_offset C y hy]
  exact marks_fixed_factor μ (marks_arrival_known C y n)
    (fun ω hω => ⟨k, marks_killed_known C y k ω hω⟩)

private theorem marks_arrival_column {ι : Type} (C : Comb ι)
    (μ : ExpTailSymmetricLaw) (y : CombSite C) (t : ℕ) :
    (∑' n, pathMeasure μ (marks_arrival C y n ∩ marks_at C y t)) =
      pathMeasure μ (marks_at C y t) := by
  have hd : Pairwise (fun i j =>
      Disjoint (marks_arrival C y i ∩ marks_at C y t)
        (marks_arrival C y j ∩ marks_at C y t)) := by
    intro i j hij
    exact (marks_arrival_disjoint C y hij).mono
      Set.inter_subset_left Set.inter_subset_left
  have hm (n : ℕ) : MeasurableSet (marks_arrival C y n ∩ marks_at C y t) :=
    (marks_known_measurable μ (marks_arrival_known C y n)).inter
      (marks_known_measurable μ (marks_at_known C y t))
  rw [← measure_iUnion hd hm, ← Set.iUnion_inter, ← marks_reach_eq]
  have hs : marks_at C y t ⊆ marks_reach C y :=
    Set.subset_iUnion (marks_at C y) t
  rw [Set.inter_eq_self_of_subset_right hs]

private theorem marks_reach_green {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (y : CombSite C) (hy : y ≠ CombSite.root) :
    (pathMeasure μ).real (marks_reach C y) * combGreen C μ y y = 1 := by
  let P := pathMeasure μ
  have hm (n : ℕ) : MeasurableSet (marks_arrival C y n) :=
    marks_known_measurable μ (marks_arrival_known C y n)
  have he : P (marks_reach C y) * (∑' k, P (marks_killed_at C y k)) = 1 := by
    rw [marks_reach_eq, measure_iUnion (marks_arrival_disjoint C y) hm,
      ← ENNReal.tsum_mul_right]
    calc
      _ = ∑' n, ∑' t, P (marks_arrival C y n ∩ marks_at C y t) :=
        tsum_congr (fun n => (marks_arrival_row C μ y hy n).symm)
      _ = ∑' t, ∑' n, P (marks_arrival C y n ∩ marks_at C y t) :=
        ENNReal.tsum_comm
      _ = ∑' t, P (marks_at C y t) :=
        tsum_congr (fun t => marks_arrival_column C μ y t)
      _ = 1 := marks_visits_mass C μ y
  rw [marks_green_mass C μ y hy, Measure.real, ← ENNReal.toReal_mul]
  exact (congrArg ENNReal.toReal he).trans ENNReal.toReal_one

private theorem marks_green_transfer {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw)
    (y : CombSite C) (hy : y ≠ CombSite.root) (S : Set (CombSite C)) :
    (pathMeasure μ).real (marks_post C y S) ≤
      combGreen C μ y y * (pathMeasure μ).real (excursionVisitsSet C S) := by
  let P := pathMeasure μ
  let U := marks_post C y S
  let A := marks_reach C y
  let R := ⋃ n, marks_arrival C y n ∩ marks_skip n ⁻¹' U
  let Z := {ω | ¬ 0 < returnTime C ω 1}
  have hmass : P R = P A * P U :=
    marks_restart_mass C μ y U (marks_post_detectable C y S)
  have hsub : R ⊆ excursionVisitsSet C S ∪ Z := by
    intro ω hω
    obtain ⟨n, hn, k, hk, hs⟩ := Set.mem_iUnion.mp hω
    by_cases hret : 0 < returnTime C ω 1
    · left
      have hoff (t : ℕ) :
          siteChainFrom C y (marks_skip n ω) t = siteChain C ω (n + t) := by
        rw [marks_site_offset C ω n t, hn.1.2]
      have ha : marks_alive C ω (n + k) := by
        intro t ht htk
        by_cases htn : t ≤ n
        · exact hn.1.1 t ht htn
        · have h := hs (t - n) (by omega)
          rw [hoff, Nat.add_sub_of_le (by omega)] at h
          exact h
      exact ⟨n + k, (marks_alive_iff C ω hret _).mp ha, (hoff k) ▸ hk⟩
    · exact Or.inr hret
  have hle : P.real A * P.real U ≤ P.real (excursionVisitsSet C S) := by
    have h := (marks_real_mono P hsub).trans
      (marks_real_union P (excursionVisitsSet C S) Z)
    have hz : P.real Z = 0 := marks_nonreturn_null C μ
    rw [hz, add_zero] at h
    have he : P.real R = P.real A * P.real U := by
      simp only [Measure.real, hmass, ENNReal.toReal_mul]
    rw [he] at h
    exact h
  have hG : 0 ≤ combGreen C μ y y := by
    rw [marks_green_mass C μ y hy]
    exact ENNReal.toReal_nonneg
  have hAG : P.real A * combGreen C μ y y = 1 :=
    marks_reach_green C μ y hy
  calc
    P.real U = (P.real A * combGreen C μ y y) * P.real U := by
      rw [hAG, one_mul]
    _ = combGreen C μ y y * (P.real A * P.real U) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle hG

private def marks_low {ι : Type} [DecidableEq ι] (C : Comb ι) (T : ℕ)
    (y : CombSite C) : Prop :=
  (combDist CombSite.root y : ℝ) ≤ 3 * (T : ℝ) ^ (3 / 4 : ℝ)

private def marks_ball {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (b : BatchIdx T) : Set (CombSite C) :=
  tipBall C (B.toothOf b) (marks_radius T)

private def marks_pair {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (b c : BatchIdx T) : Set (ℕ → W9) :=
  {ω | ∃ i s k : ℕ, i ≤ s ∧ s ≤ k ∧ k < returnTime C ω 1 ∧
    siteChain C ω i ∈ marks_ball B b ∧
    marks_low C T (siteChain C ω s) ∧ siteChain C ω k ∈ marks_ball B c}

private theorem marks_ball_time_pos {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (b : BatchIdx T) (ω : ℕ → W9) (i : ℕ)
    (hi : siteChain C ω i ∈ marks_ball B b) : 0 < i := by
  by_contra! h
  have he : i = 0 := by omega
  subst i
  obtain ⟨k, hk, hkl, he, _⟩ := hi
  have h0 : siteChain C ω 0 = CombSite.root := by
    simp [siteChain, siteChainFrom, combSiteAction, walkPos]
  rw [h0] at he
  cases he

private theorem marks_eta_pos (μ : ExpTailSymmetricLaw) : 0 < μ.eta := by
  unfold ExpTailSymmetricLaw.eta
  apply lt_min
  · exact μ.pos _
  · simp only [Finset.lt_inf'_iff]
    exact fun i _ => μ.pos _

set_option maxHeartbeats 800000 in
private theorem marks_pair_bound {ι : Type} [Countable ι] [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (μ : ExpTailSymmetricLaw) (H : ℝ) (hH : 0 ≤ H)
    (hhit : ∀ b, (pathMeasure μ).real (excursionVisitsSet C (marks_ball B b)) ≤ H)
    (b c : BatchIdx T) :
    (pathMeasure μ).real (marks_pair B b c) ≤
      H * ((3 * (T : ℝ) ^ (3 / 4 : ℝ) / μ.eta) * H) := by
  let P := pathMeasure μ
  let F := excursionVisitsSet C (marks_ball B b) ∪
    {ω | ¬ 0 < returnTime C ω 1}
  let r := (3 * (T : ℝ) ^ (3 / 4 : ℝ) / μ.eta) * H
  have hη := marks_eta_pos μ
  have hr : 0 ≤ r := by unfold r; positivity
  have hF : P.real F ≤ H := by
    refine (marks_real_union P _ _).trans ?_
    have hz := marks_nonreturn_null C μ
    change P.real {ω | ¬ 0 < returnTime C ω 1} = 0 at hz
    rw [hz, add_zero]
    exact hhit b
  refine le_trans (marks_stop_bound μ (marks_pair B b c) F r hr ?_)
    (mul_le_mul_of_nonneg_right hF hr)
  intro ω hω
  obtain ⟨i₀, s₀, k₀, hi₀, hs₀, hk₀, hb₀, hl₀, hc₀⟩ := hω
  let g (s : ℕ) := ∃ i ≤ s, siteChain C ω i ∈ marks_ball B b ∧
    marks_low C T (siteChain C ω s)
  have hex : ∃ s, g s := ⟨s₀, i₀, hi₀, hb₀, hl₀⟩
  let s := Nat.find hex
  have hmin (t : ℕ) (ht : g t) : s ≤ t := Nat.find_min' hex ht
  have hss : s ≤ s₀ := hmin _ ⟨i₀, hi₀, hb₀, hl₀⟩
  obtain ⟨i, hi, hb, hl⟩ := Nat.find_spec hex
  change i ≤ s at hi
  change marks_low C T (siteChain C ω s) at hl
  have hip := marks_ball_time_pos B b ω i hb
  have hsp : 0 < s := hip.trans_le hi
  have hst : s < returnTime C ω 1 := by omega
  let y := siteChain C ω s
  have hy : y ≠ CombSite.root := marks_before_return C ω s hsp hst
  have hsurv (x : ℕ → W9) (hx : x ∈ marks_prefix s ω)
      (t : ℕ) (ht : 0 < t) (hts : t ≤ s) :
      siteChain C x t ≠ CombSite.root := by
    rw [marks_site_prefix C hx t hts]
    exact marks_before_return C ω t ht (hts.trans_lt hst)
  refine ⟨s, marks_post C y (marks_ball B c), ?_, ?_,
    marks_post_detectable _ _ _, ?_⟩
  · intro x hx
    by_cases ht : 0 < returnTime C x 1
    · have hxs : s < returnTime C x 1 := by
        by_contra! hle
        exact hsurv x hx _ ht hle ((marks_time_spec C x 0).2.1 ht)
      left
      refine ⟨i, hi.trans_lt hxs, ?_⟩
      rw [marks_site_prefix C hx _ hi]
      exact hb
    · exact Or.inr ht
  · rintro x ⟨⟨i', s', k', hi', hs', hk', hb', hl', hc'⟩, hx⟩
    have hss' : s ≤ s' := by
      by_contra! hlt
      have hg : g s' := by
        refine ⟨i', hi', ?_, ?_⟩
        · rw [← marks_site_prefix C hx _ (hi'.trans hlt.le)]
          exact hb'
        · rw [← marks_site_prefix C hx _ hlt.le]
          exact hl'
      exact (not_le_of_gt hlt) (hmin _ hg)
    have hsk : s ≤ k' := hss'.trans hs'
    have he (t : ℕ) :
        siteChainFrom C y (marks_skip s x) t = siteChain C x (s + t) := by
      rw [marks_site_offset C x s t, marks_site_prefix C hx s le_rfl]
    refine ⟨hx, k' - s, ?_, ?_⟩
    · rw [he, Nat.add_sub_of_le hsk]
      exact hc'
    · intro t ht
      rw [he]
      exact marks_before_return C x _ (by omega) (by omega)
  · have hgreen := marks_green_transfer C μ y hy (marks_ball B c)
    have hdiag := (lem_basic_c C μ y y y hy hy).2.1
    have hdist : (combDist CombSite.root y : ℝ) ≤
        3 * (T : ℝ) ^ (3 / 4 : ℝ) := hl
    have hdiag' := hdiag.trans (div_le_div_of_nonneg_right hdist hη.le)
    exact hgreen.trans (mul_le_mul hdiag' (hhit c) ENNReal.toReal_nonneg
      (by positivity))

private def marks_clean {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (ω : ℕ → W9) : Prop :=
  0 < returnTime C ω 1 ∧
  ∃ f : ℕ → List ι,
    excursionWord B ω 0 = (List.range (returnTime C ω 1)).flatMap f ∧
    (∀ t < returnTime C ω 1, ∀ j ∈ f t, j ∈ B.oldTeeth ∨
      ∃ b, j = B.toothOf b ∧ siteChain C ω t ∈ marks_ball B b) ∧
    (∀ b i t, i ≤ t → t < returnTime C ω 1 →
      siteChain C ω i ∈ marks_ball B b →
      (∀ s, i ≤ s → s ≤ t → ¬ marks_low C T (siteChain C ω s)) →
      ∀ j ∈ f t, j = B.toothOf b)

private theorem marks_step_atom (μ : ExpTailSymmetricLaw) (γ : W9) :
    μ.toMeasure {γ} = ENNReal.ofReal (μ.prob γ) := by
  rw [ExpTailSymmetricLaw.toMeasure, Measure.sum_apply _ (measurableSet_singleton γ)]
  rw [tsum_eq_single γ]
  · simp
  · intro δ hδ
    simp [Measure.smul_apply, Measure.dirac_apply, hδ]

private theorem marks_step_zero_mass (μ : ExpTailSymmetricLaw) (γ : W9) :
    pathMeasure μ {ω | ω 0 = γ} = ENNReal.ofReal (μ.prob γ) := by
  have he : {ω : ℕ → W9 | ω 0 = γ} = marks_prefix 1 (fun _ => γ) := by
    ext ω
    simp [marks_prefix]
  rw [he, marks_prefix_mass]
  simp [marks_step_atom]

private theorem marks_step_bound {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (y : CombSite C) (γ : W9) :
    pathMeasure μ {ω | ∃ t < returnTime C ω 1,
      siteChain C ω t = y ∧ ω t = γ} ≤ ENNReal.ofReal (μ.prob γ) := by
  let U := {ω : ℕ → W9 | ω 0 = γ}
  have hU : marks_detectable U := by
    intro ω hω
    refine ⟨1, ?_⟩
    intro x hx
    exact (hx 0 (by decide)).trans hω
  have hsub : {ω | ∃ t < returnTime C ω 1, siteChain C ω t = y ∧ ω t = γ} ⊆
      ⋃ t, marks_at C y t ∩ marks_skip t ⁻¹' U := by
    rintro ω ⟨t, ht, he, hg⟩
    have hp : 0 < returnTime C ω 1 := by omega
    apply Set.mem_iUnion.mpr
    refine ⟨t, ⟨(marks_alive_iff C ω hp t).mpr ht, he⟩, ?_⟩
    change ω (t + 0) = γ
    simpa using hg
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  calc
    _ = ∑' t, pathMeasure μ (marks_at C y t) * pathMeasure μ U :=
      tsum_congr (fun t => marks_fixed_factor μ (marks_at_known C y t) hU)
    _ = pathMeasure μ U := by
      rw [ENNReal.tsum_mul_right, marks_visits_mass C μ y, one_mul]
    _ ≤ ENNReal.ofReal (μ.prob γ) := (marks_step_zero_mass μ γ).le

private theorem marks_step_finset_bound {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (s : Finset (CombSite C)) (γ : W9) :
    pathMeasure μ {ω | ∃ t < returnTime C ω 1,
      siteChain C ω t ∈ s ∧ ω t = γ} ≤
      (s.card : ℝ≥0∞) * ENNReal.ofReal (μ.prob γ) := by
  let A (y : CombSite C) := {ω | ∃ t < returnTime C ω 1,
    siteChain C ω t = y ∧ ω t = γ}
  have hsub : {ω | ∃ t < returnTime C ω 1, siteChain C ω t ∈ s ∧ ω t = γ} ⊆
      ⋃ y ∈ s, A y := by
    rintro ω ⟨t, ht, hs, hg⟩
    exact Set.mem_iUnion.mpr ⟨siteChain C ω t,
      Set.mem_iUnion.mpr ⟨hs, t, ht, rfl, hg⟩⟩
  refine (measure_mono hsub).trans ?_
  calc
    _ ≤ ∑ y ∈ s, pathMeasure μ (A y) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ s, ENNReal.ofReal (μ.prob γ) :=
      Finset.sum_le_sum (fun y _ => marks_step_bound C μ y γ)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private def marks_height {ι : Type} [DecidableEq ι] {C : Comb ι}
    (j : ι) : CombSite C → ℕ
  | .spine _ => 0
  | .tooth i k _ _ => if i = j then k else 0

private theorem marks_height_pos {ι : Type} [DecidableEq ι] {C : Comb ι}
    (j : ι) (y : CombSite C) (h : 0 < marks_height j y) :
    ∃ k hk hl, y = CombSite.tooth j k hk hl ∧ marks_height j y = k := by
  cases y with
  | spine z => simp [marks_height] at h
  | tooth i k hk hl =>
    by_cases he : i = j
    · subst i
      exact ⟨k, hk, hl, rfl, by simp [marks_height]⟩
    · simp [marks_height, he] at h

private theorem marks_height_tip {ι : Type} [DecidableEq ι] {C : Comb ι}
    (j : ι) (y : CombSite C) (r : ℕ)
    (hr : r < C.len j)
    (h : C.len j ≤ marks_height j y + r) :
    y ∈ tipBall C j r := by
  obtain ⟨k, hk, hl, he, hh⟩ := marks_height_pos j y (by omega)
  exact ⟨k, hk, hl, he, by omega⟩

private theorem marks_swap_odd_dist (l k : ℕ) :
    toothSwapOdd l k ≤ k + 1 ∧ k ≤ toothSwapOdd l k + 1 := by
  unfold toothSwapOdd
  split_ifs <;> omega

private theorem marks_swap_even_dist (l k : ℕ) :
    toothSwapEven l k ≤ k + 1 ∧ k ≤ toothSwapEven l k + 1 := by
  unfold toothSwapEven
  split_ifs <;> omega

set_option maxHeartbeats 800000 in
private theorem marks_height_gen {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (a : Fin 9) (y : CombSite C) :
    marks_height j (combGenSiteFun C a y) ≤ marks_height j y + 1 ∧
    marks_height j y ≤ marks_height j (combGenSiteFun C a y) + 1 := by
  obtain ⟨a, ha⟩ := a
  have hc : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨
      a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
  cases y with
  | spine z =>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [combGenSiteFun, marks_height] <;>
      (try split_ifs) <;> (try simp only [marks_height]) <;>
      (try split_ifs) <;> omega
  | tooth i k hk hl =>
    have ho := marks_swap_odd_dist (C.len i) k
    have he := marks_swap_even_dist (C.len i) k
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [combGenSiteFun, marks_height] <;>
      (try split_ifs) <;> (try simp only [marks_height]) <;>
      (try split_ifs) <;> omega

private def marks_follow {ι : Type} (C : Comb ι) :
    List (Fin 9) → CombSite C → CombSite C
  | [], y => y
  | a :: l, y => marks_follow C l (combGenSiteFun C a y)

private theorem marks_follow_eq {ι : Type} (C : Comb ι)
    (l : List (Fin 9)) (y : CombSite C) :
    marks_follow C l y = (l.reverse.map (combGenPerm C)).prod y := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih =>
    rw [marks_follow, ih, List.reverse_cons, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rfl

private theorem marks_next_site {ι : Type} (C : Comb ι)
    (ω : ℕ → W9) (t : ℕ) :
    siteChain C ω (t + 1) =
      marks_follow C (ω t).word (siteChain C ω t) := by
  rw [marks_follow_eq]
  unfold siteChain siteChainFrom combSiteAction
  rw [walkPos, mul_inv_rev, map_mul]
  rfl

private theorem marks_follow_height {ι : Type} [DecidableEq ι] (C : Comb ι)
    (j : ι) (l : List (Fin 9)) (y : CombSite C) :
    marks_height j y ≤ marks_height j (marks_follow C l y) + l.length := by
  induction l generalizing y with
  | nil => simp [marks_follow]
  | cons a l ih =>
    have h := (marks_height_gen C j a y).2
    have h' := ih (combGenSiteFun C a y)
    rw [marks_follow, List.length_cons]
    omega

private def marks_on_batch {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u) :
    Finset (CombSite C) :=
  Finset.univ.biUnion (fun b : BatchIdx T =>
    (Finset.univ : Finset (Fin (C.len (B.toothOf b)))).image
      (fun k => CombSite.tooth (B.toothOf b) (k.val + 1)
        (Nat.succ_pos _) k.isLt))

private theorem marks_on_batch_mem {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (b : BatchIdx T) (y : CombSite C) (h : 0 < marks_height (B.toothOf b) y) :
    y ∈ marks_on_batch B := by
  obtain ⟨k, hk, hl, he, _⟩ := marks_height_pos _ _ h
  apply Finset.mem_biUnion.mpr
  refine ⟨b, Finset.mem_univ _, ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
  cases k with
  | zero => omega
  | succ k => exact he.symm

private theorem marks_on_batch_card {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u) :
    (marks_on_batch B).card ≤ 2 * batchJ T * batchLen T u := by
  unfold marks_on_batch
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _b : BatchIdx T, batchLen T u := by
      apply Finset.sum_le_sum
      intro b _
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, Fintype.card_fin, marks_tooth_len B b]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, BatchIdx,
        Fintype.card_sum, Fintype.card_fin, smul_eq_mul]
      ring

private def marks_sources {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u) :
    List (Fin 9) → Finset (CombSite C)
  | [] => ∅
  | a :: l =>
    (Finset.univ.image (fun b : BatchIdx T => (CombSite.tip (C := C) (B.toothOf b)))) ∪
      (marks_sources B l).image (combGenSiteFun C a)

private theorem marks_sources_card {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (l : List (Fin 9)) :
    (marks_sources B l).card ≤ 2 * batchJ T * l.length := by
  induction l with
  | nil => simp [marks_sources]
  | cons a l ih =>
    rw [marks_sources, List.length_cons]
    refine (Finset.card_union_le _ _).trans ?_
    have htip : (Finset.univ.image (fun b : BatchIdx T =>
        CombSite.tip (C := C) (B.toothOf b))).card ≤ 2 * batchJ T := by
      refine Finset.card_image_le.trans ?_
      simp only [Finset.card_univ, BatchIdx, Fintype.card_sum, Fintype.card_fin]
      omega
    have hrest := (Finset.card_image_le
      (s := marks_sources B l) (f := combGenSiteFun C a)).trans ih
    rw [Nat.mul_succ]
    omega

private theorem marks_trace_letters {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (l : List (Fin 9)) (y : CombSite C) (j : ι)
    (h : j ∈ excursionWord.stepWord B l y) :
    (j ∈ B.oldTeeth ∨ ∃ b, B.toothOf b = j) ∧
    C.len j ≤ marks_height j y + l.length ∧
    ((∃ b, B.toothOf b = j) → y ∈ marks_sources B l) ∧
    (∀ i, l.length < marks_height i y → j = i) := by
  induction l generalizing y with
  | nil => simp [excursionWord.stepWord] at h
  | cons a l ih =>
    rw [excursionWord.stepWord.eq_def] at h
    simp only [List.mem_append] at h
    rcases h with h | h
    · by_cases ha : a.val = 7
      · simp only [if_pos ha] at h
        cases y with
        | spine z => simp at h
        | tooth i k hk hl =>
          by_cases hi : k = C.len i ∧ (i ∈ B.oldTeeth ∨ ∃ b, B.toothOf b = i)
          · simp only [if_pos hi, List.mem_singleton] at h
            subst j
            refine ⟨hi.2, ?_, ?_, ?_⟩
            · rw [marks_height, if_pos rfl]
              exact hi.1.ge.trans (Nat.le_add_right _ _)
            · rintro ⟨b, hb⟩
              rw [marks_sources]
              apply Finset.mem_union_left
              apply Finset.mem_image.mpr
              refine ⟨b, Finset.mem_univ _, ?_⟩
              rw [hb]
              have he := hi.1
              subst k
              rfl
            · intro j hj
              by_contra hne
              simp [marks_height, hne] at hj
          · simp only [if_neg hi, List.not_mem_nil] at h
      · simp [ha] at h
    · obtain ⟨hj, hd, hs, he⟩ := ih (combGenSiteFun C a y) h
      refine ⟨hj, ?_, ?_, ?_⟩
      · have hh := (marks_height_gen C j a y).1
        rw [List.length_cons]
        omega
      · intro hb
        rw [marks_sources]
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr
          ⟨combGenSiteFun C a y, hs hb, combGenSiteFun_invol C a y⟩
      · intro i hi
        apply he i
        have hh := (marks_height_gen C i a y).2
        rw [List.length_cons] at hi
        omega

private def marks_danger {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (γ : W9) : Finset (CombSite C) :=
  marks_on_batch B ∪ marks_sources B γ.word

private theorem marks_danger_card {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (γ : W9) :
    (marks_danger B γ).card ≤ 2 * batchJ T * (batchLen T u + γ.wordLength) := by
  unfold marks_danger FreeInvolutions.wordLength
  rw [mul_add]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (marks_on_batch_card B) (marks_sources_card B γ.word))

private theorem marks_high_tooth {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (b : BatchIdx T) (y : CombSite C)
    (hy : 0 < marks_height (B.toothOf b) y)
    (hlow : ¬ marks_low C T y) :
    marks_radius T < marks_height (B.toothOf b) y := by
  obtain ⟨k, hk, hl, he, hh⟩ := marks_height_pos _ _ hy
  rw [hh]
  subst y
  have ha := marks_tooth_attach B b
  have hp := C.attach_pos (B.toothOf b)
  have hd : (0 - C.attach (B.toothOf b)).natAbs =
      (C.attach (B.toothOf b)).toNat := by omega
  unfold marks_low at hlow
  simp only [CombSite.root, combDist, hd, Nat.cast_add] at hlow
  have hac : ((C.attach (B.toothOf b)).toNat : ℝ) =
      (C.attach (B.toothOf b) : ℝ) := by
    have he := Int.toNat_of_nonneg (by omega : 0 ≤ C.attach (B.toothOf b))
    exact_mod_cast he
  have hr : (marks_radius T : ℝ) ≤ (T : ℝ) ^ (3 / 4 : ℝ) :=
    Nat.floor_le (by positivity)
  have hR : 0 ≤ (T : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hk' : (marks_radius T : ℝ) < (k : ℝ) := by linarith
  exact_mod_cast hk'

set_option maxHeartbeats 800000 in
private theorem marks_clean_of_short {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (ω : ℕ → W9) (ht : 0 < returnTime C ω 1)
    (hr : marks_radius T < batchLen T u)
    (hshort : ∀ t < returnTime C ω 1,
      siteChain C ω t ∈ marks_danger B (ω t) →
        (ω t).wordLength ≤ marks_radius T) :
    marks_clean B ω := by
  let f (t : ℕ) := excursionWord.stepWord B (ω t).word (siteChain C ω t)
  refine ⟨ht, f, ?_, ?_, ?_⟩
  · have hz : returnTime C ω 0 = 0 := rfl
    simp only [excursionWord, hz, Nat.sub_zero, Nat.zero_add, f]
  · intro t htn j hj
    obtain ⟨h, hd, hs, _⟩ := marks_trace_letters B (ω t).word (siteChain C ω t) j hj
    rcases h with ho | ⟨b, hb⟩
    · exact Or.inl ho
    · right
      refine ⟨b, hb.symm, ?_⟩
      have hmem : siteChain C ω t ∈ marks_danger B (ω t) :=
        Finset.mem_union_right _ (hs ⟨b, hb⟩)
      have hl := hshort t htn hmem
      unfold FreeInvolutions.wordLength at hl
      subst j
      apply marks_height_tip
      · rw [marks_tooth_len B b]
        exact hr
      · omega
  · intro b i t hit ht' hi hlow
    have hstart : 0 < marks_height (B.toothOf b) (siteChain C ω i) := by
      obtain ⟨k, hk, hl, he, _⟩ := hi
      rw [he]
      simpa [marks_height] using (show 0 < k by omega)
    have hstay (s : ℕ) (his : i ≤ s) (hst : s ≤ t) :
        0 < marks_height (B.toothOf b) (siteChain C ω s) := by
      induction s, his using Nat.le_induction with
      | base => exact hstart
      | succ s his ih =>
        have hs := ih (by omega)
        have hh := marks_high_tooth B b (siteChain C ω s) hs
          (hlow s his (by omega))
        have hm : siteChain C ω s ∈ marks_danger B (ω s) :=
          Finset.mem_union_left _ (marks_on_batch_mem B b _ hs)
        have hl := hshort s (by omega) hm
        unfold FreeInvolutions.wordLength at hl
        have hf := marks_follow_height C (B.toothOf b) (ω s).word (siteChain C ω s)
        rw [marks_next_site]
        omega
    have hs := hstay t hit le_rfl
    have hh := marks_high_tooth B b (siteChain C ω t) hs (hlow t hit le_rfl)
    have hm : siteChain C ω t ∈ marks_danger B (ω t) :=
      Finset.mem_union_left _ (marks_on_batch_mem B b _ hs)
    have hl := hshort t ht' hm
    intro j hj
    exact (marks_trace_letters B (ω t).word (siteChain C ω t) j hj).2.2.2
      (B.toothOf b) (hl.trans_lt hh)

private theorem marks_exp_power_bound (a : ℝ) (ha : 0 < a)
    (x : ℝ) (hx : 0 ≤ x) :
    x ^ 16 ≤ (16 / a) ^ 16 * Real.exp (a * x) := by
  have h : x ≤ 16 / a * Real.exp (a * x / 16) := by
    have he := Real.add_one_le_exp (a * x / 16)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ ha).mpr
    nlinarith
  have hp := pow_le_pow_left₀ hx h 16
  rw [mul_pow, ← Real.exp_nat_mul] at hp
  norm_num at hp
  convert hp using 2 <;> ring

private theorem marks_length_upper (T : ℕ) (u : ℝ)
    (ht : 1 ≤ (T : ℝ)) (hu : 1 ≤ u) :
    (batchJ T : ℝ) ≤ (T : ℝ) ∧
      (batchLen T u : ℝ) ≤ 2 * (T : ℝ) ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hj : batchJ T ≤ T := by
    unfold batchJ
    apply Nat.ceil_le.mpr
    simpa using Real.rpow_le_rpow_of_exponent_le ht
      (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have hj' : (batchJ T : ℝ) ≤ (T : ℝ) := by exact_mod_cast hj
  refine ⟨hj', ?_⟩
  have hdiv : (batchJ T : ℝ) * (T : ℝ) / u ≤ (T : ℝ) ^ 2 := by
    apply (div_le_iff₀ hu0).mpr
    calc
      _ ≤ (T : ℝ) * (T : ℝ) := mul_le_mul_of_nonneg_right hj' (by positivity)
      _ = (T : ℝ) ^ 2 := (sq _).symm
      _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) hu
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ (batchJ T : ℝ) * (T : ℝ) / u by positivity)
  have h1 : 1 ≤ (T : ℝ) ^ 2 := one_le_pow₀ ht
  unfold batchLen
  linarith

private theorem marks_large_word_bound (T : ℕ) (u : ℝ)
    (ht : 1 ≤ (T : ℝ)) (hu : 1 ≤ u) (m : ℕ) (hm : marks_radius T < m) :
    (2 * (batchJ T : ℝ) * ((batchLen T u : ℝ) + (m : ℝ))) *
      (batchLen T u : ℝ) ^ 2 ≤ 24 * (m : ℝ) ^ 16 := by
  let x := (m : ℝ)
  have hx : 1 ≤ x := by
    unfold x
    exact_mod_cast (show 1 ≤ m by omega)
  have hx0 : 0 ≤ x := by linarith
  have hr : (T : ℝ) ^ (3 / 4 : ℝ) ≤ x := by
    have h := Nat.lt_floor_add_one ((T : ℝ) ^ (3 / 4 : ℝ))
    change (T : ℝ) ^ (3 / 4 : ℝ) < (marks_radius T : ℝ) + 1 at h
    have hm' : (marks_radius T : ℝ) + 1 ≤ x := by
      unfold x
      exact_mod_cast (show marks_radius T + 1 ≤ m by omega)
    exact h.le.trans hm'
  have htx : (T : ℝ) ≤ x ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hr 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (T : ℝ))] at h
    have h' := Real.rpow_le_rpow_of_exponent_le ht
      (by norm_num : (1 : ℝ) ≤ (3 / 4 : ℝ) * (↑(2 : ℕ) : ℝ))
    rw [Real.rpow_one] at h'
    exact h'.trans h
  obtain ⟨hj, hl⟩ := marks_length_upper T u ht hu
  have hjx := hj.trans htx
  have hlx : (batchLen T u : ℝ) ≤ 2 * x ^ 4 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (T : ℝ)) htx 2
    nlinarith
  have hx4 : x ≤ x ^ 4 := by
    have h := pow_le_pow_right₀ hx (by decide : 1 ≤ 4)
    simpa using h
  have hsum : (batchLen T u : ℝ) + x ≤ 3 * x ^ 4 := by linarith
  change 2 * (batchJ T : ℝ) * ((batchLen T u : ℝ) + x) *
    (batchLen T u : ℝ) ^ 2 ≤ 24 * x ^ 16
  calc
    _ ≤ 2 * x ^ 2 * (3 * x ^ 4) * (2 * x ^ 4) ^ 2 := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hlx 2)
        (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hjx (by norm_num))
        hsum (by positivity) (by positivity)
    _ = 24 * x ^ 14 := by ring
    _ ≤ 24 * x ^ 16 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 14 ≤ 16))
        (by norm_num)

private theorem marks_danger_estimate {ι : Type} [Countable ι] [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (μ : ExpTailSymmetricLaw) (a : ℝ) (ha : 0 < a)
    (hs : Summable (fun γ : W9 => Real.exp (a * (γ.wordLength : ℝ)) * μ.prob γ))
    (ht : 1 ≤ (T : ℝ)) (hu : 1 ≤ u) (hl : 0 < (batchLen T u : ℝ)) :
    (pathMeasure μ).real
      {ω | ∃ t < returnTime C ω 1, siteChain C ω t ∈ marks_danger B (ω t) ∧
        marks_radius T < (ω t).wordLength} ≤
      (24 * (16 / a) ^ 16 *
        (∑' γ : W9, Real.exp (a * (γ.wordLength : ℝ)) * μ.prob γ)) /
        (batchLen T u : ℝ) ^ 2 := by
  let P := pathMeasure μ
  let L := (batchLen T u : ℝ)
  let K := 24 * (16 / a) ^ 16 / L ^ 2
  let f (γ : W9) := Real.exp (a * (γ.wordLength : ℝ)) * μ.prob γ
  let A (γ : W9) := {ω | marks_radius T < γ.wordLength ∧
    ∃ t < returnTime C ω 1, siteChain C ω t ∈ marks_danger B γ ∧ ω t = γ}
  have hK : 0 ≤ K := by unfold K L; positivity
  have hf (γ : W9) : 0 ≤ f γ :=
    mul_nonneg (Real.exp_pos _).le (μ.pos γ).le
  have hsub : {ω | ∃ t < returnTime C ω 1,
      siteChain C ω t ∈ marks_danger B (ω t) ∧ marks_radius T < (ω t).wordLength} ⊆
      ⋃ γ, A γ := by
    rintro ω ⟨t, ht', hm, hlen⟩
    exact Set.mem_iUnion.mpr ⟨ω t, hlen, t, ht', hm, rfl⟩
  have hbound (γ : W9) : P (A γ) ≤ ENNReal.ofReal (K * f γ) := by
    by_cases hm : marks_radius T < γ.wordLength
    · have hsub' : A γ ⊆ {ω | ∃ t < returnTime C ω 1,
          siteChain C ω t ∈ marks_danger B γ ∧ ω t = γ} :=
        fun _ h => h.2
      refine (measure_mono hsub').trans
        ((marks_step_finset_bound C μ (marks_danger B γ) γ).trans ?_)
      have hc : ((marks_danger B γ).card : ℝ) ≤
          2 * (batchJ T : ℝ) * ((batchLen T u : ℝ) + (γ.wordLength : ℝ)) := by
        exact_mod_cast marks_danger_card B γ
      have hlarge := marks_large_word_bound T u ht hu γ.wordLength hm
      have hexp := marks_exp_power_bound a ha (γ.wordLength : ℝ) (by positivity)
      have hcard : ((marks_danger B γ).card : ℝ) ≤
          K * Real.exp (a * (γ.wordLength : ℝ)) := by
        have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg (batchLen T u : ℝ))
        unfold K L
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
        exact (hh.trans hlarge).trans (by nlinarith)
      have hp := mul_le_mul_of_nonneg_right hcard (μ.pos γ).le
      rw [mul_assoc] at hp
      have he := ENNReal.ofReal_le_ofReal hp
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] at he
      exact he
    · have he : A γ = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun _ h => hm h.1
      rw [he, measure_empty]
      exact bot_le
  have hsum : Summable (fun γ => K * f γ) := hs.mul_left K
  have he : P {ω | ∃ t < returnTime C ω 1,
      siteChain C ω t ∈ marks_danger B (ω t) ∧ marks_radius T < (ω t).wordLength} ≤
      ENNReal.ofReal (K * ∑' γ, f γ) := by
    refine (measure_mono hsub).trans ((measure_iUnion_le A).trans ?_)
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun γ => mul_nonneg hK (hf γ)) hsum]
    exact ENNReal.tsum_le_tsum hbound
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal (mul_nonneg hK (tsum_nonneg hf))] at hr
  refine hr.trans ?_
  unfold K L f
  exact le_of_eq (by ring)

private theorem marks_unclean_estimate (μ : ExpTailSymmetricLaw) :
    ∃ N : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ {ι : Type} [Countable ι] [DecidableEq ι] (C : Comb ι)
        (T : ℕ) (u : ℝ) (B : BatchConfig C T u),
        N ≤ T → 1 ≤ u → u ≤ (T : ℝ) ^ (1 / 100 : ℝ) →
        (pathMeasure μ).real {ω | ¬ marks_clean B ω} ≤
          K * (T : ℝ) ^ (3 / 4 : ℝ) / (batchLen T u : ℝ) ^ 2 := by
  obtain ⟨a, ha, hs⟩ := μ.exp_moment
  let M := ∑' γ : W9, Real.exp (a * (γ.wordLength : ℝ)) * μ.prob γ
  have hM : 0 ≤ M :=
    tsum_nonneg (fun γ => mul_nonneg (Real.exp_pos _).le (μ.pos γ).le)
  let K := 24 * (16 / a) ^ 16 * M
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨2, K + 1, by positivity, ?_⟩
  intro ι _ _ C T u B hT hu hu'
  have ht : 1 < (T : ℝ) := by exact_mod_cast (show 1 < T by omega)
  have ht0 : 0 < (T : ℝ) := by linarith
  have hu0 : 0 < u := by linarith
  have huJ : u ≤ (batchJ T : ℝ) := by
    refine hu'.trans ((Real.rpow_le_rpow_of_exponent_le ht.le
      (by norm_num : (1 / 100 : ℝ) ≤ 1 / 3)).trans ?_)
    exact Nat.le_ceil _
  have htl : (T : ℝ) ≤ (batchLen T u : ℝ) := by
    apply le_of_mul_le_mul_right _ hu0
    calc
      _ = u * (T : ℝ) := mul_comm _ _
      _ ≤ (batchJ T : ℝ) * (T : ℝ) :=
        mul_le_mul_of_nonneg_right huJ ht0.le
      _ ≤ _ := (div_le_iff₀ hu0).mp (Nat.le_ceil _)
  have hl := ht0.trans_le htl
  have hr : marks_radius T < batchLen T u := by
    have hpow := Real.rpow_lt_rpow_of_exponent_lt ht
      (by norm_num : (3 / 4 : ℝ) < 1)
    rw [Real.rpow_one] at hpow
    have hfloor : (marks_radius T : ℝ) ≤ (T : ℝ) ^ (3 / 4 : ℝ) :=
      Nat.floor_le (by positivity)
    exact_mod_cast (hfloor.trans_lt (hpow.trans_le htl))
  let A := {ω | ∃ t < returnTime C ω 1, siteChain C ω t ∈ marks_danger B (ω t) ∧
    marks_radius T < (ω t).wordLength}
  let Z := {ω | ¬ 0 < returnTime C ω 1}
  have hsub : {ω | ¬ marks_clean B ω} ⊆ Z ∪ A := by
    intro ω hω
    by_cases hz : 0 < returnTime C ω 1
    · right
      by_contra hn
      apply hω
      apply marks_clean_of_short B ω hz hr
      intro t ht' hm
      by_contra! hh
      exact hn ⟨t, ht', hm, hh⟩
    · exact Or.inl hz
  have hA : (pathMeasure μ).real A ≤ K / (batchLen T u : ℝ) ^ 2 :=
    marks_danger_estimate B μ a ha hs ht.le hu hl
  have hZ : (pathMeasure μ).real Z = 0 := marks_nonreturn_null C μ
  have hR : 1 ≤ (T : ℝ) ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow ht.le (by norm_num)
  refine (marks_real_mono (pathMeasure μ) hsub).trans
    ((marks_real_union (pathMeasure μ) Z A).trans ?_)
  rw [hZ, zero_add]
  refine hA.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  exact (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans
    (le_mul_of_one_le_right (by positivity) hR)

private theorem marks_list_replicate {ι : Type} (a : ι) (l : List ι)
    (h : ∀ j ∈ l, j = a) : l = List.replicate l.length a := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hj := h j (by simp)
    have hl := ih (fun k hk => h k (by simp [hk]))
    rw [List.length_cons, List.replicate_succ, ← hl, hj]

private theorem marks_replicate_add {ι : Type} (a : ι) (m n : ℕ) :
    List.replicate (m + n) a = List.replicate m a ++ List.replicate n a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ,
      List.cons_append]

private theorem marks_list_block {ι : Type} (old : ι → Prop) (a : ι)
    (f : ℕ → List ι) (i k : ℕ) (hik : i ≤ k) (n : ℕ)
    (hmid : ∀ t < n, i ≤ t → t ≤ k → ∀ j ∈ f t, j = a)
    (hout : ∀ t < n, t < i ∨ k < t → ∀ j ∈ f t, old j) :
    ∃ (v w : List ι) (m : ℕ),
      (∀ j ∈ v, old j) ∧ (∀ j ∈ w, old j) ∧
      (List.range n).flatMap f = v ++ List.replicate m a ++ w ∧
      (n ≤ i → m = 0) ∧ (n ≤ k + 1 → w = []) := by
  induction n with
  | zero => exact ⟨[], [], 0, by simp, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨v, w, m, hv, hw, he, hm, hw'⟩ :=
      ih (fun t ht => hmid t (by omega)) (fun t ht => hout t (by omega))
    have hs : (List.range (n + 1)).flatMap f =
        (List.range n).flatMap f ++ f n := by
      simp [List.range_succ]
    rw [hs, he]
    by_cases hni : n < i
    · have hm0 := hm hni.le
      have hw0 := hw' (by omega)
      subst m
      subst w
      refine ⟨v ++ f n, [], 0, ?_, by simp, by simp, by simp, by simp⟩
      intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · exact hv _ hj
      · exact hout n (by omega) (Or.inl hni) j hj
    · by_cases hnk : n ≤ k
      · have hw0 := hw' (by omega)
        subst w
        have hn := marks_list_replicate a (f n)
          (hmid n (by omega) (by omega) hnk)
        refine ⟨v, [], m + (f n).length, hv, by simp, ?_, ?_, by simp⟩
        · rw [marks_replicate_add, ← hn]
          simp [List.append_assoc]
        · intro h
          omega
      · refine ⟨v, w ++ f n, m, hv, ?_, by simp [List.append_assoc], ?_, ?_⟩
        · intro j hj
          rcases List.mem_append.mp hj with hj | hj
          · exact hw _ hj
          · exact hout n (by omega) (Or.inr (by omega)) j hj
        · intro h
          omega
        · intro h
          omega

private theorem marks_block_good {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (b : BatchIdx T) (v w : List ι) (m : ℕ)
    (hv : ∀ j ∈ v, j ∈ B.oldTeeth) (hw : ∀ j ∈ w, j ∈ B.oldTeeth) :
    ∃ a, GoodExcursionWord B (v ++ List.replicate m (B.toothOf b) ++ w) a := by
  by_cases h : m % 2 = 0
  · refine ⟨none, v, w, hv, hw, Or.inr ⟨b, m / 2, ?_⟩⟩
    rw [show 2 * (m / 2) = m by omega]
  · refine ⟨some b, v, w, hv, hw, m / 2, ?_⟩
    rw [show 2 * (m / 2) + 1 = m by omega]

private def marks_incident {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (b : BatchIdx T) : Set (ℕ → W9) :=
  ⋃ c, marks_pair B b c ∪ marks_pair B c b

set_option maxHeartbeats 800000 in
private theorem marks_clean_good {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (ω : ℕ → W9) (hω : marks_clean B ω) (b : BatchIdx T)
    (hb : B.toothOf b ∈ excursionWord B ω 0)
    (hn : ω ∉ marks_incident B b) :
    ∃ a, GoodExcursionWord B (excursionWord B ω 0) a := by
  obtain ⟨ht, f, he, hletters, hstay⟩ := hω
  let n := returnTime C ω 1
  let A := (Finset.range n).filter (fun t => B.toothOf b ∈ f t)
  have hA (t : ℕ) : t ∈ A ↔ t < n ∧ B.toothOf b ∈ f t := by
    simp [A]
  have hne : A.Nonempty := by
    rw [he] at hb
    obtain ⟨t, ht', hb'⟩ := List.mem_flatMap.mp hb
    exact ⟨t, (hA t).mpr ⟨List.mem_range.mp ht', hb'⟩⟩
  let i := A.min' hne
  let k := A.max' hne
  have hi : i ∈ A := Finset.min'_mem _ _
  have hk : k ∈ A := Finset.max'_mem _ _
  have hik : i ≤ k := Finset.min'_le _ _ hk
  have hit (t : ℕ) (ht' : t ∈ A) : siteChain C ω t ∈ marks_ball B b := by
    obtain ⟨htn, hmem⟩ := (hA t).mp ht'
    rcases hletters t htn _ hmem with ho | ⟨c, hc, hball⟩
    · exact False.elim (marks_tooth_new B b ho)
    · have hbc := marks_tooth_injective B hc
      subst c
      exact hball
  have hi' := hit i hi
  have hk' := hit k hk
  have hin := ((hA i).mp hi).1
  have hkn := ((hA k).mp hk).1
  have hmid (t : ℕ) (htn : t < n) (hit' : i ≤ t) (htk : t ≤ k) :
      ∀ j ∈ f t, j = B.toothOf b := by
    apply hstay b i t hit' htn hi'
    intro s his hst hs
    apply hn
    apply Set.mem_iUnion.mpr
    exact ⟨b, Or.inl ⟨i, s, k, his, hst.trans htk, hkn, hi', hs, hk'⟩⟩
  have hout (t : ℕ) (htn : t < n) (ht : t < i ∨ k < t) :
      ∀ j ∈ f t, j ∈ B.oldTeeth := by
    intro j hj
    rcases hletters t htn j hj with ho | ⟨c, hc, hball⟩
    · exact ho
    have heq : j = B.toothOf b := by
      rcases le_total i t with hit' | hti
      · apply hstay b i t hit' htn hi' _ j hj
        intro s his hst hs
        apply hn
        apply Set.mem_iUnion.mpr
        exact ⟨c, Or.inl ⟨i, s, t, his, hst, htn, hi', hs, hball⟩⟩
      · have hno : ∀ s, t ≤ s → s ≤ i → ¬ marks_low C T (siteChain C ω s) := by
          intro s hts hsi hs
          apply hn
          apply Set.mem_iUnion.mpr
          exact ⟨c, Or.inr ⟨t, s, i, hts, hsi, hin, hball, hs, hi'⟩⟩
        have hh := hstay c t i hti hin hball hno _ ((hA i).mp hi).2
        exact hc.trans hh.symm
    have hmem : t ∈ A := (hA t).mpr ⟨htn, heq ▸ hj⟩
    have h₁ : i ≤ t := Finset.min'_le _ _ hmem
    have h₂ : t ≤ k := Finset.le_max' _ _ hmem
    omega
  obtain ⟨v, w, m, hv, hw, hword, _, _⟩ :=
    marks_list_block (fun j => j ∈ B.oldTeeth) (B.toothOf b) f i k hik n hmid hout
  rw [he]
  change ∃ a, GoodExcursionWord B ((List.range n).flatMap f) a
  rw [hword]
  exact marks_block_good B b v w m hv hw

private theorem marks_failure_cover {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u) :
    marks_failure B ⊆ {ω | ¬ marks_clean B ω} ∪ ⋃ b, marks_incident B b := by
  intro ω hf
  by_cases hc : marks_clean B ω
  · right
    by_contra hn
    have hold : ∀ j ∈ excursionWord B ω 0, j ∈ B.oldTeeth := by
      intro j hj
      obtain ⟨f, he, hletters, _⟩ := hc.2
      rw [he] at hj
      obtain ⟨t, ht, hj'⟩ := List.mem_flatMap.mp hj
      rcases hletters t (List.mem_range.mp ht) j hj' with ho | ⟨b, hb, _⟩
      · exact ho
      have hmem : B.toothOf b ∈ excursionWord B ω 0 := by
        rw [← hb, he]
        exact List.mem_flatMap.mpr ⟨t, ht, hj'⟩
      have hn' : ω ∉ marks_incident B b :=
        fun h => hn (Set.mem_iUnion.mpr ⟨b, h⟩)
      exact False.elim (hf ⟨hc.1, marks_clean_good B ω hc b hmem hn'⟩)
    exact hf ⟨hc.1, none, excursionWord B ω 0, [], hold, by simp,
      Or.inl (by simp)⟩
  · exact Or.inl hc

private theorem marks_failure_odd_cover {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (b : BatchIdx T) :
    marks_failure B ∩ marks_odd B b ⊆
      {ω | ¬ marks_clean B ω} ∪ marks_incident B b := by
  rintro ω ⟨hf, ho⟩
  by_cases hc : marks_clean B ω
  · right
    by_contra hn
    have hmem : B.toothOf b ∈ excursionWord B ω 0 := by
      by_contra h
      have hz := List.count_eq_zero_of_not_mem h
      change Odd ((excursionWord B ω 0).count (B.toothOf b)) at ho
      rw [hz] at ho
      simp at ho
    exact hf ⟨hc.1, marks_clean_good B ω hc b hmem hn⟩
  · exact Or.inl hc

private theorem marks_failure_count {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (μ : ExpTailSymmetricLaw) (e : ℝ) (he : 0 ≤ e)
    (hJ : 1 ≤ (batchJ T : ℝ))
    (hbad : (pathMeasure μ).real {ω | ¬ marks_clean B ω} ≤ e)
    (hp : ∀ b c, (pathMeasure μ).real (marks_pair B b c) ≤ e) :
    (pathMeasure μ).real (marks_failure B) +
      (∑ b : BatchIdx T, (pathMeasure μ).real (marks_failure B ∩ marks_odd B b)) ≤
      19 * (batchJ T : ℝ) ^ 2 * e := by
  let P := pathMeasure μ
  let Z := {ω | ¬ marks_clean B ω}
  let J := (batchJ T : ℝ)
  have hc : (Fintype.card (BatchIdx T) : ℝ) = 2 * J := by
    simp only [BatchIdx, Fintype.card_sum, Fintype.card_fin, Nat.cast_add, J]
    ring
  have hinc (b : BatchIdx T) : P.real (marks_incident B b) ≤ 4 * J * e := by
    unfold marks_incident
    refine (marks_real_iUnion P _).trans ?_
    calc
      _ ≤ ∑ _c : BatchIdx T, (e + e) := by
        apply Finset.sum_le_sum
        intro c _
        exact (marks_real_union P _ _).trans (add_le_add (hp b c) (hp c b))
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
        ring
  have hfail : P.real (marks_failure B) ≤ e + 8 * J ^ 2 * e := by
    refine (marks_real_mono P (marks_failure_cover B)).trans ?_
    refine (marks_real_union P Z _).trans (add_le_add hbad ?_)
    refine (marks_real_iUnion P _).trans ?_
    calc
      _ ≤ ∑ _b : BatchIdx T, 4 * J * e :=
        Finset.sum_le_sum (fun b _ => hinc b)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
        ring
  have hodd (b : BatchIdx T) :
      P.real (marks_failure B ∩ marks_odd B b) ≤ e + 4 * J * e := by
    refine (marks_real_mono P (marks_failure_odd_cover B b)).trans ?_
    exact (marks_real_union P Z _).trans (add_le_add hbad (hinc b))
  have hsum : (∑ b : BatchIdx T, P.real (marks_failure B ∩ marks_odd B b)) ≤
      2 * J * (e + 4 * J * e) := by
    calc
      _ ≤ ∑ _b : BatchIdx T, (e + 4 * J * e) :=
        Finset.sum_le_sum (fun b _ => hodd b)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
  refine (add_le_add hfail hsum).trans ?_
  change e + 8 * J ^ 2 * e + 2 * J * (e + 4 * J * e) ≤ 19 * J ^ 2 * e
  have hJ' : 1 ≤ J := hJ
  have h₁ : 1 ≤ J ^ 2 := one_le_pow₀ hJ'
  have h₂ : J ≤ J ^ 2 := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_right h₁ he
  have h₄ := mul_le_mul_of_nonneg_right h₂ he
  nlinarith

private theorem marks_parameters (D : ℝ) (hD : 0 < D) (l₀ : ℕ) :
    ∃ N : ℕ, ∀ (T : ℕ) (u : ℝ), N ≤ T → 1 ≤ u →
      u ≤ (T : ℝ) ^ (1 / 100 : ℝ) →
      0 < (T : ℝ) ∧ (T : ℝ) ≤ (batchLen T u : ℝ) ∧
      l₀ ≤ batchLen T u ∧
      (T : ℝ) ^ (3 / 4 : ℝ) ≤ (batchLen T u : ℝ) ∧
      (Real.log (batchLen T u : ℝ)) ^ 2 ≤ (marks_radius T : ℝ) ∧
      4 * marks_radius T ≤ batchLen T u ∧
      (batchJ T : ℝ) * D ≤ 2 * (batchLen T u : ℝ) ∧
      (batchJ T : ℝ) * (T : ℝ) ≤ (batchLen T u : ℝ) * u := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((145 + D) ^ 4)
  refine ⟨max N l₀, ?_⟩
  intro T u hT hu hu'
  have hNT : N ≤ T := (le_max_left _ _).trans hT
  have hlT : l₀ ≤ T := (le_max_right _ _).trans hT
  have hlarge : (145 + D) ^ 4 < (T : ℝ) :=
    hN.trans_le (by exact_mod_cast hNT)
  have ht : 0 < (T : ℝ) := lt_trans (by positivity) hlarge
  let x := (T : ℝ) ^ (1 / 4 : ℝ)
  have hx0 : 0 < x := Real.rpow_pos_of_pos ht _
  have hx4 : x ^ 4 = (T : ℝ) := by
    unfold x
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have hx3 : x ^ 3 = (T : ℝ) ^ (3 / 4 : ℝ) := by
    unfold x
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have hx : 145 + D ≤ x := by
    by_contra! h
    have hh := pow_le_pow_left₀ hx0.le h.le 4
    rw [hx4] at hh
    exact (not_le_of_gt hlarge) hh
  have hx1 : 1 ≤ x := by linarith
  have h145 : 145 ≤ x := by linarith
  have ht1 : 1 ≤ (T : ℝ) := by
    rw [← hx4]
    exact one_le_pow₀ hx1
  have ht2 : 2 ≤ (T : ℝ) := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 145) h145 4
    rw [hx4] at hh
    norm_num at hh
    exact_mod_cast (show 2 ≤ T by omega)
  have hu0 : 0 < u := by linarith
  have hux : u ≤ x :=
    hu'.trans (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num))
  have huJ : u ≤ (batchJ T : ℝ) := by
    refine hu'.trans ((Real.rpow_le_rpow_of_exponent_le ht1
      (by norm_num : (1 / 100 : ℝ) ≤ 1 / 3)).trans ?_)
    exact Nat.le_ceil _
  have hjT : batchJ T ≤ T := by
    unfold batchJ
    apply Nat.ceil_le.mpr
    simpa using Real.rpow_le_rpow_of_exponent_le ht1
      (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have hjT' : (batchJ T : ℝ) ≤ (T : ℝ) := by exact_mod_cast hjT
  have hlu : (batchJ T : ℝ) * (T : ℝ) ≤ (batchLen T u : ℝ) * u := by
    apply (div_le_iff₀ hu0).mp
    exact Nat.le_ceil _
  have htl : (T : ℝ) ≤ (batchLen T u : ℝ) := by
    apply le_of_mul_le_mul_right _ hu0
    calc
      (T : ℝ) * u = u * (T : ℝ) := mul_comm _ _
      _ ≤ (batchJ T : ℝ) * (T : ℝ) :=
        mul_le_mul_of_nonneg_right huJ ht.le
      _ ≤ _ := hlu
  have hl₀ : l₀ ≤ batchLen T u := by
    have htt : T ≤ batchLen T u := by exact_mod_cast htl
    exact hlT.trans htt
  have hlpos := ht.trans_le htl
  have hupper : (batchLen T u : ℝ) ≤ (T : ℝ) ^ 3 := by
    have hceil := Nat.ceil_lt_add_one
      (show 0 ≤ (batchJ T : ℝ) * (T : ℝ) / u by positivity)
    have hdiv : (batchJ T : ℝ) * (T : ℝ) / u ≤ (T : ℝ) ^ 2 := by
      apply (div_le_iff₀ hu0).mpr
      calc
        (batchJ T : ℝ) * (T : ℝ) ≤ (T : ℝ) * (T : ℝ) :=
          mul_le_mul_of_nonneg_right hjT' ht.le
        _ = (T : ℝ) ^ 2 := (sq _).symm
        _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) hu
    have hsq : 1 ≤ (T : ℝ) ^ 2 := one_le_pow₀ ht1
    have hmul := mul_le_mul_of_nonneg_right ht2 (sq_nonneg (T : ℝ))
    unfold batchLen
    nlinarith
  have hlog : Real.log (batchLen T u : ℝ) ≤ 12 * x := by
    have h := Real.log_le_log hlpos hupper
    rw [Real.log_pow] at h
    have he : Real.log x = (1 / 4 : ℝ) * Real.log (T : ℝ) :=
      Real.log_rpow ht _
    have hh := Real.log_le_sub_one_of_pos hx0
    norm_num at h
    linarith
  have hlog0 := Real.log_nonneg (ht1.trans htl)
  have hs := pow_le_pow_left₀ hlog0 hlog 2
  have hfloor := Nat.lt_floor_add_one ((T : ℝ) ^ (3 / 4 : ℝ))
  have hr : (marks_radius T : ℝ) ≤ (T : ℝ) ^ (3 / 4 : ℝ) :=
    Nat.floor_le (by positivity)
  have hsqx : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have hxx := mul_le_mul_of_nonneg_right h145 (sq_nonneg x)
  have hlogr : (Real.log (batchLen T u : ℝ)) ^ 2 ≤ (marks_radius T : ℝ) := by
    change (T : ℝ) ^ (3 / 4 : ℝ) < (marks_radius T : ℝ) + 1 at hfloor
    rw [← hx3] at hfloor
    nlinarith
  have h4x : 4 * x ^ 3 ≤ x ^ 4 := by
    have h4 : 4 ≤ x := by linarith
    have h := mul_le_mul_of_nonneg_right h4 (pow_nonneg hx0.le 3)
    nlinarith
  have h4r : 4 * (marks_radius T : ℝ) ≤ (batchLen T u : ℝ) := by
    rw [hx3, hx4] at h4x
    linarith
  have hR : (T : ℝ) ^ (3 / 4 : ℝ) ≤ (batchLen T u : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le ht1
      (by norm_num : (3 / 4 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h
    exact h.trans htl
  have hDu : D * u ≤ (T : ℝ) := by
    have hDx : D ≤ x := by linarith
    calc
      D * u ≤ x * x := mul_le_mul hDx hux hu0.le hx0.le
      _ = x ^ 2 := (sq _).symm
      _ ≤ x ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left hsqx (sq_nonneg x)]
      _ = (T : ℝ) := hx4
  have hJD : (batchJ T : ℝ) * D ≤ 2 * (batchLen T u : ℝ) := by
    have hj0 : 0 ≤ (batchJ T : ℝ) := Nat.cast_nonneg _
    have hh := mul_le_mul_of_nonneg_left hDu hj0
    have h' : (batchJ T : ℝ) * D ≤ (batchLen T u : ℝ) := by
      apply le_of_mul_le_mul_right _ hu0
      rw [mul_assoc]
      exact hh.trans hlu
    linarith
  exact ⟨ht, htl, hl₀, hR, hlogr, by exact_mod_cast h4r, hJD, hlu⟩

private theorem marks_pair_scale (T : ℕ) (u K : ℝ)
    (ht : 0 < (T : ℝ)) (hK : 0 ≤ K)
    (hl : 0 < (batchLen T u : ℝ))
    (hlu : (batchJ T : ℝ) * (T : ℝ) ≤ (batchLen T u : ℝ) * u) :
    19 * (batchJ T : ℝ) ^ 2 *
      (K * (T : ℝ) ^ (3 / 4 : ℝ) / (batchLen T u : ℝ) ^ 2) ≤
      19 * K * marks_scale T u := by
  have he : (T : ℝ) ^ (3 / 4 : ℝ) =
      (T : ℝ) ^ (-(5 / 4 : ℝ)) * (T : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht]
    norm_num
  have hs := pow_le_pow_left₀
    (by positivity : 0 ≤ (batchJ T : ℝ) * (T : ℝ)) hlu 2
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (sq_pos_of_pos hl)).mpr
  calc
    _ = 19 * K * (T : ℝ) ^ (-(5 / 4 : ℝ)) *
        ((batchJ T : ℝ) * (T : ℝ)) ^ 2 := by
      rw [he]
      ring
    _ ≤ 19 * K * (T : ℝ) ^ (-(5 / 4 : ℝ)) *
        ((batchLen T u : ℝ) * u) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      unfold marks_scale
      ring

set_option maxHeartbeats 800000 in
private theorem marks_failure_estimate (μ : ExpTailSymmetricLaw) :
    ∃ N : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ {ι : Type} [Countable ι] [DecidableEq ι] (C : Comb ι)
        (T : ℕ) (u : ℝ) (B : BatchConfig C T u),
        N ≤ T → 1 ≤ u → u ≤ (T : ℝ) ^ (1 / 100 : ℝ) →
        (pathMeasure μ).real (marks_failure B) +
          (∑ b : BatchIdx T, (pathMeasure μ).real (marks_failure B ∩ marks_odd B b)) ≤
          K * marks_scale T u := by
  obtain ⟨l₀, H, hH, hhit⟩ := lem_hit μ
  obtain ⟨Nb, Kb, hKb, hb⟩ := marks_unclean_estimate μ
  let D := conductanceD .red μ + conductanceD .blue μ
  have hD : 0 < D := add_pos (conductanceD_pos _ _) (conductanceD_pos _ _)
  obtain ⟨Ng, hg⟩ := marks_parameters D hD l₀
  let A := (1 + 2 * H) * D
  have hA : 0 < A := by unfold A; positivity
  have hη := marks_eta_pos μ
  let K := Kb + 3 * A ^ 2 / μ.eta
  have hK : 0 < K := by unfold K; positivity
  refine ⟨max Ng Nb, 19 * K, by positivity, ?_⟩
  intro ι _ _ C T u B hT hu hu'
  have hNg : Ng ≤ T := (le_max_left _ _).trans hT
  have hNb : Nb ≤ T := (le_max_right _ _).trans hT
  obtain ⟨ht, htl, hl₀, hR, hlog, h4, _, hlu⟩ := hg T u hNg hu hu'
  let L := (batchLen T u : ℝ)
  let R := (T : ℝ) ^ (3 / 4 : ℝ)
  have hL : 0 < L := ht.trans_le htl
  have hR0 : 0 < R := Real.rpow_pos_of_pos ht _
  have hJ0 : 0 < (batchJ T : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos ht (1 / 3 : ℝ)) (Nat.le_ceil _)
  have hJnat : 0 < batchJ T := by exact_mod_cast hJ0
  have hJ : 1 ≤ (batchJ T : ℝ) := by
    exact_mod_cast (show 1 ≤ batchJ T by omega)
  have hball (b : BatchIdx T) :
      (pathMeasure μ).real (excursionVisitsSet C (marks_ball B b)) ≤ A / L := by
    let j := B.toothOf b
    let c := conductanceD (C.colour j) μ
    have hc : 0 < c := conductanceD_pos _ _
    have hcD : c ≤ D := by
      unfold c D
      cases C.colour j with
      | red => exact le_add_of_nonneg_right (conductanceD_pos _ _).le
      | blue => exact le_add_of_nonneg_left (conductanceD_pos _ _).le
    have hj : (C.attach j : ℝ) ≤ R := marks_tooth_attach B b
    have hlen : C.len j = batchLen T u := marks_tooth_len B b
    have hr : (marks_radius T : ℝ) ≤ R := Nat.floor_le (by positivity)
    have hh := hhit C j (marks_radius T)
      (by rw [hlen]; exact hl₀)
      (by rw [hlen]; exact hj.trans hR)
      (by rw [hlen]; exact hlog)
      (by rw [hlen]; exact h4)
    rw [hlen] at hh
    let p := (pathMeasure μ).real (excursionVisitsSet C (marks_ball B b))
    change |p - c / L| ≤ H * (c / L) *
      (((marks_radius T : ℝ) + (C.attach j : ℝ)) / L) at hh
    have hRL : R ≤ L := hR
    have hratio : ((marks_radius T : ℝ) + (C.attach j : ℝ)) / L ≤ 2 := by
      apply (div_le_iff₀ hL).mpr
      linarith
    have hh' := (abs_le.mp hh).2.trans
      (mul_le_mul_of_nonneg_left hratio (by positivity))
    change p ≤ A / L
    calc
      p ≤ c / L + H * (c / L) * 2 := by linarith
      _ = (1 + 2 * H) * c / L := by ring
      _ ≤ A / L := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcD (by positivity)) hL.le
  let e := K * R / L ^ 2
  have he : 0 ≤ e := by unfold e; positivity
  have hbad : (pathMeasure μ).real {ω | ¬ marks_clean B ω} ≤ e := by
    refine (hb C T u B hNb hu hu').trans ?_
    have hle : Kb ≤ K := le_add_of_nonneg_right (by positivity)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle hR0.le) (sq_nonneg L)
  have hpair (b c : BatchIdx T) :
      (pathMeasure μ).real (marks_pair B b c) ≤ e := by
    refine (marks_pair_bound B μ (A / L) (by positivity) hball b c).trans ?_
    change A / L * (3 * R / μ.eta * (A / L)) ≤ K * R / L ^ 2
    calc
      _ = (3 * A ^ 2 / μ.eta) * R / L ^ 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hKb.le) hR0.le)
        (sq_nonneg L)
  exact (marks_failure_count B μ e he hJ hbad hpair).trans
    (marks_pair_scale T u K ht hK.le hL hlu)

private theorem marks_error_sum (T : ℕ) (u K : ℝ)
    (ht : 0 < (T : ℝ)) (hu : 1 ≤ u) (hK : 0 ≤ K)
    (htl : (T : ℝ) ≤ (batchLen T u : ℝ))
    (hlu : (batchJ T : ℝ) * (T : ℝ) ≤ (batchLen T u : ℝ) * u) :
    (∑ _b : BatchIdx T, K * (T : ℝ) ^ (3 / 4 : ℝ) / (batchLen T u : ℝ) ^ 2) ≤
      2 * K * marks_scale T u := by
  have hl := ht.trans_le htl
  have hu0 : 0 ≤ u := by linarith
  have he : (T : ℝ) ^ (3 / 4 : ℝ) =
      (T : ℝ) ^ (-(5 / 4 : ℝ)) * (T : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht]
    norm_num
  have hbase : (batchJ T : ℝ) * (T : ℝ) ^ 2 ≤ (batchLen T u : ℝ) ^ 2 * u ^ 2 := by
    calc
      (batchJ T : ℝ) * (T : ℝ) ^ 2 =
          ((batchJ T : ℝ) * (T : ℝ)) * (T : ℝ) := by ring
      _ ≤ ((batchLen T u : ℝ) * u) * (batchLen T u : ℝ) :=
        mul_le_mul hlu htl ht.le (mul_nonneg hl.le hu0)
      _ = (batchLen T u : ℝ) ^ 2 * u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith : u ≤ u ^ 2) (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_left hbase
    (show 0 ≤ 2 * K * (T : ℝ) ^ (-(5 / 4 : ℝ)) by positivity)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add]
  rw [he, ← mul_div_assoc]
  apply (div_le_iff₀ (sq_pos_of_pos hl)).mpr
  unfold marks_scale
  nlinarith

private theorem marks_prob_nonneg (μ : ExpTailSymmetricLaw) (T : ℕ) (u : ℝ)
    (hl : 0 < (batchLen T u : ℝ))
    (hD : (batchJ T : ℝ) * (conductanceD .red μ + conductanceD .blue μ) ≤
      2 * (batchLen T u : ℝ)) :
    ∀ m : Option (BatchIdx T), 0 ≤ markProb μ u m := by
  intro m
  cases m with
  | none =>
    rw [markProb]
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hD)
  | some b =>
    cases b with
    | inl i =>
      rw [markProb]
      exact div_nonneg (conductanceD_pos _ _).le (by positivity)
    | inr i =>
      rw [markProb]
      exact div_nonneg (conductanceD_pos _ _).le (by positivity)

private theorem marks_atom_lower {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (μ : ExpTailSymmetricLaw) (e : ℝ) (he : 0 ≤ e)
    (hq0 : ∀ a : Option (BatchIdx T), 0 ≤ markProb μ u a)
    (hodd : ∀ b : BatchIdx T,
      |(pathMeasure μ).real (marks_odd B b) - markProb μ u (some b)| ≤ e) :
    ∃ d : Option (BatchIdx T) → ℝ,
      (∀ a, 0 ≤ d a) ∧ (∀ a, d a ≤ markProb μ u a) ∧
      (∀ a, d a ≤ (pathMeasure μ).real (marks_atom B a)) ∧
      1 - ((pathMeasure μ).real (marks_failure B) +
        (∑ b : BatchIdx T, (pathMeasure μ).real (marks_failure B ∩ marks_odd B b)) +
        2 * ∑ _b : BatchIdx T, e) ≤ ∑ a, d a := by
  let P := pathMeasure μ
  let q : Option (BatchIdx T) → ℝ := markProb μ u
  let F := marks_failure B
  let loss (b : BatchIdx T) := P.real (F ∩ marks_odd B b)
  let δ : Option (BatchIdx T) → ℝ
    | none => P.real F + ∑ _b : BatchIdx T, e
    | some b => e + loss b
  let d (a : Option (BatchIdx T)) := max 0 (q a - δ a)
  have hδ (a : Option (BatchIdx T)) : 0 ≤ δ a := by
    cases a with
    | none =>
      exact add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg (fun _ _ => he))
    | some b => exact add_nonneg he ENNReal.toReal_nonneg
  have hsome (b : BatchIdx T) :
      q (some b) - δ (some b) ≤ P.real (marks_atom B (some b)) := by
    have h₁ := marks_real_mono P (marks_odd_cover B b)
    have h₂ := marks_real_union P (marks_atom B (some b)) (F ∩ marks_odd B b)
    have h₃ : -e ≤ P.real (marks_odd B b) - q (some b) :=
      (abs_le.mp (hodd b)).1
    change P.real (marks_odd B b) ≤
      P.real (marks_atom B (some b) ∪ (F ∩ marks_odd B b)) at h₁
    change q (some b) - (e + P.real (F ∩ marks_odd B b)) ≤ _
    linarith
  have hnone : q none - δ none ≤ P.real (marks_atom B none) := by
    have h₁ := marks_real_mono P (marks_none_cover B)
    have h₂ := marks_real_union P (marks_atom B none) (F ∪ ⋃ b, marks_odd B b)
    have h₃ := marks_real_union P F (⋃ b, marks_odd B b)
    have h₄ := marks_real_iUnion P (marks_odd B)
    have h₅ : (∑ b, P.real (marks_odd B b)) ≤
        ∑ b : BatchIdx T, (q (some b) + e) := by
      apply Finset.sum_le_sum
      intro b _
      have h : P.real (marks_odd B b) - q (some b) ≤ e :=
        (abs_le.mp (hodd b)).2
      linarith
    rw [Finset.sum_add_distrib] at h₅
    have hq : q none + ∑ b, q (some b) = 1 := by
      rw [← Fintype.sum_option]
      exact marks_sum μ T u
    have hp : P.real Set.univ = 1 := by simp [Measure.real]
    change P.real Set.univ ≤
      P.real (marks_atom B none ∪ (F ∪ ⋃ b, marks_odd B b)) at h₁
    change q none - (P.real F + ∑ _b : BatchIdx T, e) ≤ _
    linarith
  refine ⟨d, fun a => le_max_left _ _, ?_, ?_, ?_⟩
  · intro a
    exact max_le (hq0 a) (sub_le_self _ (hδ a))
  · intro a
    apply max_le ENNReal.toReal_nonneg
    cases a with
    | none => exact hnone
    | some b => exact hsome b
  · have hs : (∑ a, (q a - δ a)) ≤ ∑ a, d a :=
      Finset.sum_le_sum (fun a _ => le_max_right _ _)
    rw [Finset.sum_sub_distrib, show ∑ a, q a = 1 from marks_sum μ T u,
      Fintype.sum_option] at hs
    simp only [δ, Finset.sum_add_distrib] at hs
    change 1 - (P.real F + (∑ b, loss b) + 2 * ∑ _b : BatchIdx T, e) ≤ _
    linarith

private theorem marks_real_compl {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω)
    (hA : MeasurableSet A) :
    P.real A + P.real Aᶜ = 1 := by
  have he : P A + P Aᶜ = 1 := by
    rw [← measure_union disjoint_compl_right hA.compl,
      Set.union_compl_self, measure_univ]
  have h := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
    ENNReal.toReal_one] at h
  exact h

private theorem marks_from_offset {ι : Type} (C : Comb ι)
    (y : CombSite C) (ω : ℕ → W9) (s t : ℕ) :
    siteChainFrom C y ω (s + t) =
      siteChainFrom C (siteChainFrom C y ω s) (marks_skip s ω) t := by
  have hw : walkPos ω (s + t) = walkPos ω s * walkPos (marks_skip s ω) t := by
    induction t with
    | zero => simp [walkPos]
    | succ t ih =>
      rw [← Nat.add_assoc, walkPos, ih, walkPos, mul_assoc]
      rfl
  unfold siteChainFrom combSiteAction
  rw [hw, mul_inv_rev, map_mul]
  rfl

private def marks_end {ι : Type} (C : Comb ι)
    (y : CombSite C) (ω : ℕ → W9) (n : ℕ) : Prop :=
  siteChainFrom C y ω n = CombSite.root ∧
    ∀ i < n, siteChainFrom C y ω i ≠ CombSite.root

private theorem marks_end_unique {ι : Type} (C : Comb ι)
    (y : CombSite C) (ω : ℕ → W9) {n m : ℕ}
    (hn : marks_end C y ω n) (hm : marks_end C y ω m) :
    n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact False.elim (hm.2 n h hn.1)
  · exact h
  · exact False.elim (hn.2 m h hm.1)

private def marks_escape {ι : Type} (C : Comb ι) (y : CombSite C) :
    Set (ℕ → W9) :=
  {ω | ∃ n, marks_end C y ω n ∧
    ∀ i, 0 < i → i < n → siteChainFrom C y ω i ≠ y}

private theorem marks_escape_detectable {ι : Type} (C : Comb ι)
    (y : CombSite C) : marks_detectable (marks_escape C y) := by
  rintro ω ⟨n, ⟨hn, ha⟩, he⟩
  refine ⟨n, ?_⟩
  intro x hx
  refine ⟨n, ⟨(marks_site_from_prefix C y hx n le_rfl).trans hn, ?_⟩, ?_⟩
  · intro i hi
    rw [marks_site_from_prefix C y hx i hi.le]
    exact ha i hi
  · intro i hi hin
    rw [marks_site_from_prefix C y hx i hin.le]
    exact he i hi hin

set_option maxHeartbeats 800000 in
private theorem marks_escape_bound {ι : Type} [Countable ι] [DecidableEq ι]
    (C : Comb ι) (μ : ExpTailSymmetricLaw) (y : CombSite C)
    (hy : y ≠ CombSite.root) :
    (pathMeasure μ).real (marks_escape C y) ≤
      (pathMeasure μ).real (marks_reach C y) := by
  let P := pathMeasure μ
  let U := marks_escape C y
  let A (i : ℕ) := marks_at C y i ∩ marks_skip i ⁻¹' U
  have hU : marks_detectable U := marks_escape_detectable C y
  have hm (i : ℕ) : MeasurableSet (A i) :=
    (marks_known_measurable μ (marks_at_known C y i)).inter
      (marks_skip_measurable i (marks_detectable_fresh μ U hU).1)
  have hlt (ω : ℕ → W9) (i j : ℕ) (hij : i < j)
      (hi : ω ∈ A i) (hj : ω ∈ A j) : False := by
    obtain ⟨hai, ⟨n, hn, he⟩⟩ := hi
    have hip := marks_at_pos C y hy hai
    have hoff (k : ℕ) :
        siteChainFrom C y (marks_skip i ω) k = siteChain C ω (i + k) := by
      rw [marks_site_offset C ω i k, hai.2]
    have hnj : j < i + n := by
      by_contra! h
      have hr := hn.1
      rw [hoff] at hr
      exact hj.1.1 _ (by omega) h hr
    have hne := he (j - i) (by omega) (by omega)
    rw [hoff, Nat.add_sub_of_le hij.le] at hne
    exact hne hj.1.2
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt ω i j h hi hj
    · exact hlt ω j i h hj hi
  have hs : (⋃ i, A i) ⊆ marks_reach C y := by
    intro ω hω
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hω
    exact Set.mem_iUnion.mpr ⟨i, hi.1⟩
  have he : P (⋃ i, A i) = P U := by
    rw [measure_iUnion hd hm]
    calc
      _ = ∑' i, P (marks_at C y i) * P U :=
        tsum_congr (fun i => marks_fixed_factor μ (marks_at_known C y i) hU)
      _ = P U := by
        rw [ENNReal.tsum_mul_right, show (∑' i, P (marks_at C y i)) = 1
          from marks_visits_mass C μ y, one_mul]
  have h := measure_mono (μ := P) hs
  rw [he] at h
  exact ENNReal.toReal_mono (measure_ne_top P _) h

private def marks_number {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (b : BatchIdx T) (y : CombSite C) (ω : ℕ → W9) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n,
    (excursionWord.stepWord B (ω i).word (siteChainFrom C y ω i)).count
      (B.toothOf b)

private theorem marks_number_prefix {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (b : BatchIdx T) (y : CombSite C) {n : ℕ} {x ω : ℕ → W9}
    (hx : x ∈ marks_prefix n ω) :
    marks_number B b y x n = marks_number B b y ω n := by
  unfold marks_number
  apply Finset.sum_congr rfl
  intro i hi
  have hit := Finset.mem_range.mp hi
  rw [hx i hit, marks_site_from_prefix C y hx i hit.le]

private theorem marks_number_add {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (b : BatchIdx T) (y : CombSite C) (ω : ℕ → W9) (s t : ℕ) :
    marks_number B b y ω (s + t) =
      marks_number B b y ω s +
        marks_number B b (siteChainFrom C y ω s) (marks_skip s ω) t := by
  unfold marks_number
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [marks_from_offset C y ω s i]
  rfl

private theorem marks_number_word {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (b : BatchIdx T) (ω : ℕ → W9) :
    (excursionWord B ω 0).count (B.toothOf b) =
      marks_number B b CombSite.root ω (returnTime C ω 1) := by
  let f (i : ℕ) := excursionWord.stepWord B (ω i).word (siteChain C ω i)
  have he (n : ℕ) :
      ((List.range n).flatMap f).count (B.toothOf b) =
        ∑ i ∈ Finset.range n, (f i).count (B.toothOf b) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.count_append,
        Finset.sum_range_succ, ih]
      simp
  have hz : returnTime C ω 0 = 0 := rfl
  simp only [excursionWord, hz, Nat.sub_zero, Nat.zero_add]
  exact he (returnTime C ω 1)

private def marks_par {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (b : BatchIdx T) (y : CombSite C) (d : ℕ) : Set (ℕ → W9) :=
  {ω | ∃ n, marks_end C y ω n ∧ marks_number B b y ω n % 2 = d}

private theorem marks_par_detectable {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (b : BatchIdx T) (y : CombSite C) (d : ℕ) :
    marks_detectable (marks_par B b y d) := by
  rintro ω ⟨n, ⟨hn, ha⟩, hd⟩
  refine ⟨n, ?_⟩
  intro x hx
  refine ⟨n, ⟨(marks_site_from_prefix C y hx n le_rfl).trans hn, ?_⟩, ?_⟩
  · intro i hi
    rw [marks_site_from_prefix C y hx i hi.le]
    exact ha i hi
  · rw [marks_number_prefix B b y hx]
    exact hd

private theorem marks_par_shift {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (b : BatchIdx T) (y z : CombSite C) (ω : ℕ → W9)
    (s n d : ℕ) (hs : s ≤ n) (hz : siteChainFrom C y ω s = z)
    (hn : siteChainFrom C y ω n = CombSite.root)
    (ha : ∀ i, s ≤ i → i < n → siteChainFrom C y ω i ≠ CombSite.root)
    (hd : marks_number B b y ω n % 2 = d) :
    marks_skip s ω ∈ marks_par B b z ((d + marks_number B b y ω s) % 2) := by
  have hoff (k : ℕ) :
      siteChainFrom C z (marks_skip s ω) k = siteChainFrom C y ω (s + k) := by
    rw [marks_from_offset C y ω s k, hz]
  refine ⟨n - s, ⟨?_, ?_⟩, ?_⟩
  · rw [hoff, Nat.add_sub_of_le hs]
    exact hn
  · intro i hi
    rw [hoff]
    exact ha _ (by omega) (by omega)
  · have he := marks_number_add B b y ω s (n - s)
    rw [Nat.add_sub_of_le hs, hz] at he
    omega

set_option maxHeartbeats 800000 in
private theorem marks_par_stop {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (μ : ExpTailSymmetricLaw) (b : BatchIdx T) (y z : CombSite C)
    (d : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ e : ℕ, e ≤ 1 → (pathMeasure μ).real (marks_par B b z e) ≤ M)
    (A F : Set (ℕ → W9)) (hA : A ⊆ marks_par B b y d)
    (hstop : ∀ ω ∈ A, ∃ s, marks_prefix s ω ⊆ F ∧
      siteChainFrom C y ω s = z ∧
      ∀ i < s, siteChainFrom C y ω i ≠ CombSite.root) :
    (pathMeasure μ).real A ≤ (pathMeasure μ).real F * M := by
  apply marks_stop_bound μ A F M hM
  intro ω hω
  obtain ⟨s, hF, hz, ha⟩ := hstop ω hω
  let e := (d + marks_number B b y ω s) % 2
  refine ⟨s, marks_par B b z e, hF, ?_,
    marks_par_detectable B b z e, hp e (by unfold e; omega)⟩
  rintro x ⟨hx, hpre⟩
  obtain ⟨n, ⟨hn, hbefore⟩, hd⟩ := hA hx
  have hsn : s ≤ n := by
    by_contra! h
    have he := marks_site_from_prefix C y hpre n h.le
    exact ha n h (he.symm.trans hn)
  have hzx := (marks_site_from_prefix C y hpre s le_rfl).trans hz
  refine ⟨hpre, ?_⟩
  change marks_skip s x ∈ marks_par B b z e
  unfold e
  rw [← marks_number_prefix B b y hpre]
  exact marks_par_shift B b y z x s n d hsn hzx hn
    (fun i _ hi => hbefore i hi) hd

private def marks_flip : W9 := FreeInvolutions.gen 7

private theorem marks_flip_step {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (b : BatchIdx T) (ω : ℕ → W9) (hω : ω 0 = marks_flip) :
    let z : CombSite C := CombSite.tip (B.toothOf b)
    siteChainFrom C z ω 1 = z ∧ marks_number B b z ω 1 = 1 := by
  let z : CombSite C := CombSite.tip (B.toothOf b)
  have hzero : siteChainFrom C z ω 0 = z := by
    simp [siteChainFrom, combSiteAction, walkPos]
  have hs : excursionWord.stepWord B marks_flip.word z = [B.toothOf b] := by
    have hm : B.toothOf b ∈ B.oldTeeth ∨
        ∃ c : BatchIdx T, B.toothOf c = B.toothOf b :=
      Or.inr ⟨b, rfl⟩
    change excursionWord.stepWord B [(7 : Fin 9)] (CombSite.tip (B.toothOf b)) = _
    simp [excursionWord.stepWord, CombSite.tip, hm]
  change siteChainFrom C z ω 1 = z ∧ marks_number B b z ω 1 = 1
  constructor
  · simp only [siteChainFrom, walkPos, one_mul, hω]
    rfl
  · rw [marks_number, Finset.sum_range_one, hzero, hω, hs]
    simp

private theorem marks_par_disjoint {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (b : BatchIdx T) (y : CombSite C) (d e : ℕ) (hne : d ≠ e) :
    marks_par B b y e ⊆ (marks_par B b y d)ᶜ := by
  rintro ω ⟨n, hn, he⟩ ⟨m, hm, hd⟩
  have h := marks_end_unique C y ω hn hm
  subst m
  exact hne (hd.symm.trans he)

set_option maxHeartbeats 1400000 in
private theorem marks_tip_parity {ι : Type} [Countable ι] [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (μ : ExpTailSymmetricLaw) (b : BatchIdx T) (d : ℕ) (hd : d ≤ 1) :
    let z : CombSite C := CombSite.tip (B.toothOf b)
    (pathMeasure μ).real (marks_par B b z d) ≤
      1 / 2 + (pathMeasure μ).real (marks_reach C z) / (2 * μ.prob marks_flip) := by
  let z : CombSite C := CombSite.tip (B.toothOf b)
  let P := pathMeasure μ
  let p := μ.prob marks_flip
  let E := marks_escape C z
  let V := marks_par B b z d
  let W := marks_par B b z (1 - d)
  let L := {ω : ℕ → W9 | ω 0 = marks_flip}
  let A := {ω | ω ∈ V ∧ ω ∉ E ∧ ω ∉ L}
  let H := P.real V
  let r := P.real (marks_reach C z)
  have hz : z ≠ CombSite.root := by
    unfold z CombSite.tip CombSite.root
    intro h
    cases h
  have hp : 0 < p := μ.pos _
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  have hH : 0 ≤ H := ENNReal.toReal_nonneg
  change H ≤ 1 / 2 + r / (2 * p)
  by_cases hsmall : H ≤ 1 / 2
  · exact hsmall.trans (le_add_of_nonneg_right (by positivity))
  have hV : MeasurableSet V :=
    (marks_detectable_fresh μ V (marks_par_detectable B b z d)).1
  have hW : P.real W ≤ 1 - H := by
    have hs : W ⊆ Vᶜ :=
      marks_par_disjoint B b z d (1 - d) (by omega)
    have he : H + P.real Vᶜ = 1 := marks_real_compl P V hV
    linarith [marks_real_mono P hs]
  have hmax (e : ℕ) (he : e ≤ 1) : P.real (marks_par B b z e) ≤ H := by
    by_cases h : e = d
    · subst e
      exact le_rfl
    · have h' : e = 1 - d := by omega
      rw [h']
      change P.real W ≤ H
      linarith
  have hL : marks_known 1 L := by
    intro ω hω x hx
    exact (hx 0 (by decide)).trans hω
  have hLm : MeasurableSet L := marks_known_measurable μ hL
  have hLp : P.real L = p := by
    change (pathMeasure μ {ω | ω 0 = marks_flip}).toReal = μ.prob marks_flip
    rw [marks_step_zero_mass, ENNReal.toReal_ofReal (μ.pos _).le]
  have hLc : P.real Lᶜ = 1 - p := by
    have h := marks_real_compl P L hLm
    linarith
  have hA : P.real A ≤ (1 - p) * H := by
    rw [← hLc]
    apply marks_par_stop B μ b z z d H hH hmax A Lᶜ (fun _ h => h.1)
    rintro ω ⟨⟨n, hn, hmod⟩, hne, hnl⟩
    have hex : ∃ s, 0 < s ∧ s < n ∧ siteChainFrom C z ω s = z := by
      by_contra h
      apply hne
      refine ⟨n, hn, ?_⟩
      intro i hi hin hi'
      exact h ⟨i, hi, hin, hi'⟩
    obtain ⟨s, hs, hsn, hsz⟩ := hex
    refine ⟨s, ?_, hsz, fun i hi => hn.2 i (hi.trans hsn)⟩
    intro x hx hxl
    apply hnl
    exact (hx 0 hs).symm.trans hxl
  have hloop : P.real (L ∩ marks_skip 1 ⁻¹' W) = p * P.real W := by
    have he : P (L ∩ marks_skip 1 ⁻¹' W) = P L * P W :=
      marks_fixed_factor μ hL (marks_par_detectable B b z (1 - d))
    rw [← hLp]
    simp only [Measure.real, he, ENNReal.toReal_mul]
  have hcov : V ⊆ E ∪ ((L ∩ marks_skip 1 ⁻¹' W) ∪ A) := by
    intro ω hω
    by_cases he : ω ∈ E
    · exact Or.inl he
    right
    by_cases hl : ω ∈ L
    · left
      refine ⟨hl, ?_⟩
      obtain ⟨n, hn, hmod⟩ := hω
      have hn0 : 1 ≤ n := by
        by_contra! h
        have he0 : n = 0 := by omega
        have hroot := hn.1
        rw [he0] at hroot
        apply hz
        simpa [siteChainFrom, combSiteAction, walkPos] using hroot
      obtain ⟨hs, hc⟩ := marks_flip_step B b ω hl
      have htail := marks_par_shift B b z z ω 1 n d hn0 hs hn.1
        (fun i _ hi => hn.2 i hi) hmod
      change marks_number B b z ω 1 = 1 at hc
      rw [hc, show (d + 1) % 2 = 1 - d by omega] at htail
      exact htail
    · exact Or.inr ⟨hω, he, hl⟩
  have hesc : P.real E ≤ r := marks_escape_bound C μ z hz
  have hbound : H ≤ r + (p * (1 - H) + (1 - p) * H) := by
    refine (marks_real_mono P hcov).trans ?_
    refine (marks_real_union P _ _).trans (add_le_add hesc ?_)
    refine (marks_real_union P _ _).trans (add_le_add ?_ hA)
    rw [hloop]
    exact mul_le_mul_of_nonneg_left hW hp.le
  have hh : H - 1 / 2 ≤ r / (2 * p) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * p)).mpr
    nlinarith
  linarith

private theorem marks_par_before_tip {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (μ : ExpTailSymmetricLaw) (b : BatchIdx T) (y z : CombSite C)
    (d : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ e : ℕ, e ≤ 1 → (pathMeasure μ).real (marks_par B b z e) ≤ M) :
    (pathMeasure μ).real (marks_par B b y d) ≤
      (1 - (pathMeasure μ).real (marks_post C y {z})) + M := by
  let P := pathMeasure μ
  let S := marks_post C y {z}
  let V := marks_par B b y d
  have hm : MeasurableSet S :=
    (marks_detectable_fresh μ S (marks_post_detectable C y {z})).1
  have hc : P.real Sᶜ = 1 - P.real S := by
    linarith [marks_real_compl P S hm]
  have hsub : V ⊆ Sᶜ ∪ (V ∩ S) := by
    intro ω hω
    by_cases h : ω ∈ S
    · exact Or.inr ⟨hω, h⟩
    · exact Or.inl h
  have hVS : P.real (V ∩ S) ≤ M := by
    have h := marks_par_stop B μ b y z d M hM hp (V ∩ S) Set.univ
      Set.inter_subset_left (by
        rintro ω ⟨_, s, hs, ha⟩
        exact ⟨s, Set.subset_univ _, hs, fun i hi => ha i hi.le⟩)
    have hu : (pathMeasure μ).real Set.univ = 1 := by simp [Measure.real]
    rw [hu, one_mul] at h
    exact h
  refine (marks_real_mono P hsub).trans ((marks_real_union P _ _).trans ?_)
  rw [hc]
  exact add_le_add le_rfl hVS

private theorem marks_reach_ball {ι : Type} [Countable ι] [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (μ : ExpTailSymmetricLaw) (b : BatchIdx T) :
    (pathMeasure μ).real (marks_reach C (CombSite.tip (B.toothOf b))) ≤
      (pathMeasure μ).real (excursionVisitsSet C (marks_ball B b)) := by
  let z : CombSite C := CombSite.tip (B.toothOf b)
  let F := excursionVisitsSet C (marks_ball B b)
  let Z := {ω | ¬ 0 < returnTime C ω 1}
  have hz : z ∈ marks_ball B b := by
    refine ⟨C.len (B.toothOf b), ?_, le_rfl, rfl, ?_⟩
    · exact le_trans (by decide : 1 ≤ 3) (C.len_ge_three _)
    · omega
  have hsub : marks_reach C z ⊆ F ∪ Z := by
    intro ω hω
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hω
    by_cases h : 0 < returnTime C ω 1
    · left
      refine ⟨n, (marks_alive_iff C ω h n).mp hn.1, ?_⟩
      rw [hn.2]
      exact hz
    · exact Or.inr h
  refine (marks_real_mono (pathMeasure μ) hsub).trans ?_
  refine (marks_real_union (pathMeasure μ) F Z).trans ?_
  have hZ : (pathMeasure μ).real Z = 0 := marks_nonreturn_null C μ
  rw [hZ, add_zero]

private theorem marks_ball_miss {ι : Type} [Countable ι] [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (μ : ExpTailSymmetricLaw) (b : BatchIdx T)
    (hL : 0 < (batchLen T u : ℝ))
    (y : CombSite C) (hy : y ∈ marks_ball B b) :
    1 - (pathMeasure μ).real
      (marks_post C y {CombSite.tip (B.toothOf b)}) ≤
      |μ.secondMoment| * (T : ℝ) ^ (3 / 4 : ℝ) /
        (μ.eta * (batchLen T u : ℝ)) := by
  let j := B.toothOf b
  let z : CombSite C := CombSite.tip j
  have hz : z ≠ CombSite.root := by
    unfold z CombSite.tip CombSite.root
    intro h
    cases h
  obtain ⟨k, hk, hkl, he, hr⟩ := hy
  subst y
  let y : CombSite C := CombSite.tooth (B.toothOf b) k hk hkl
  have hy0 : y ≠ CombSite.root := by
    unfold y CombSite.root
    intro h
    cases h
  have hlen : C.len j = batchLen T u := marks_tooth_len B b
  have hd : combDist y z ≤ marks_radius T := by
    unfold y z j
    rw [CombSite.tip, combDist, if_pos rfl]
    omega
  have hd' : (combDist y z : ℝ) ≤ (T : ℝ) ^ (3 / 4 : ℝ) := by
    have h : (combDist y z : ℝ) ≤ (marks_radius T : ℝ) := by exact_mod_cast hd
    exact h.trans (Nat.floor_le (by positivity))
  have hroot : (batchLen T u : ℝ) ≤ (combDist CombSite.root z : ℝ) := by
    have h : batchLen T u ≤ combDist CombSite.root z := by
      unfold z
      simp only [CombSite.tip, CombSite.root, combDist, hlen]
      omega
    exact_mod_cast h
  have hη := marks_eta_pos μ
  have hd0 := hL.trans_le hroot
  have hc := (lem_basic_c C μ y y z hy0 hz).2.2.2
  have hpost : (pathMeasure μ).real (marks_post C y {z}) =
      combGreen C μ y z / combGreen C μ z z := hc.1
  have hh :
      1 - (pathMeasure μ).real (marks_post C y {z}) ≤
        μ.secondMoment * (combDist y z : ℝ) /
          (μ.eta * (combDist CombSite.root z : ℝ)) := by
    rw [hpost]
    linarith [hc.2]
  refine hh.trans ?_
  have hnum := mul_le_mul (le_abs_self μ.secondMoment) hd'
    (Nat.cast_nonneg _) (abs_nonneg _)
  refine (div_le_div_of_nonneg_right hnum (by positivity :
    0 ≤ μ.eta * (combDist CombSite.root z : ℝ))).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left hroot hη.le)

set_option maxHeartbeats 1000000 in
private theorem marks_ball_par_stop {ι : Type} [Countable ι] [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (μ : ExpTailSymmetricLaw) (b : BatchIdx T) (d : ℕ)
    (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ y ∈ marks_ball B b, ∀ e : ℕ, e ≤ 1 →
      (pathMeasure μ).real (marks_par B b y e) ≤ M) :
    (pathMeasure μ).real
      {ω | ω ∈ excursionVisitsSet C (marks_ball B b) ∧
        (excursionWord B ω 0).count (B.toothOf b) % 2 = d} ≤
      (pathMeasure μ).real (excursionVisitsSet C (marks_ball B b)) * M := by
  let P := pathMeasure μ
  let F := excursionVisitsSet C (marks_ball B b)
  let Z := {ω | ¬ 0 < returnTime C ω 1}
  let A := {ω | ω ∈ F ∧ (excursionWord B ω 0).count (B.toothOf b) % 2 = d}
  have hF : P.real (F ∪ Z) ≤ P.real F := by
    refine (marks_real_union P F Z).trans ?_
    have hz : P.real Z = 0 := marks_nonreturn_null C μ
    rw [hz, add_zero]
  refine (marks_stop_bound μ A (F ∪ Z) M hM ?_).trans
    (mul_le_mul_of_nonneg_right hF hM)
  rintro ω ⟨⟨s, hs, hb⟩, _⟩
  let y := siteChain C ω s
  let e := (d + marks_number B b CombSite.root ω s) % 2
  have hs0 := marks_ball_time_pos B b ω s hb
  have hsurv (x : ℕ → W9) (hx : x ∈ marks_prefix s ω) :
      marks_alive C x s := by
    intro i hi his
    rw [marks_site_prefix C hx i his]
    exact marks_before_return C ω i hi (his.trans_lt hs)
  refine ⟨s, marks_par B b y e, ?_, ?_,
    marks_par_detectable B b y e, hp y hb e (by unfold e; omega)⟩
  · intro x hx
    by_cases ht : 0 < returnTime C x 1
    · left
      refine ⟨s, (marks_alive_iff C x ht s).mp (hsurv x hx), ?_⟩
      rw [marks_site_prefix C hx s le_rfl]
      exact hb
    · exact Or.inr ht
  · rintro x ⟨⟨⟨i, hi, _⟩, hd⟩, hx⟩
    have ht : 0 < returnTime C x 1 := by omega
    have hsn := (marks_alive_iff C x ht s).mp (hsurv x hx)
    have hy : siteChainFrom C CombSite.root x s = y :=
      marks_site_prefix C hx s le_rfl
    have hn : siteChainFrom C CombSite.root x (returnTime C x 1) = CombSite.root :=
      (marks_time_spec C x 0).2.1 ht
    rw [marks_number_word B b x] at hd
    refine ⟨hx, ?_⟩
    change marks_skip s x ∈ marks_par B b y e
    unfold e
    rw [← marks_number_prefix B b CombSite.root hx]
    exact marks_par_shift B b CombSite.root y x s (returnTime C x 1) d
      hsn.le hy hn
      (fun k hsk hk => marks_before_return C x k (hs0.trans_le hsk) hk) hd

private theorem marks_odd_clean_ball {ι : Type} [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (b : BatchIdx T) :
    marks_odd B b ⊆ {ω | ¬ marks_clean B ω} ∪
      {ω | ω ∈ excursionVisitsSet C (marks_ball B b) ∧
        (excursionWord B ω 0).count (B.toothOf b) % 2 = 1} := by
  intro ω hω
  by_cases h : marks_clean B ω
  · right
    have hodd : Odd ((excursionWord B ω 0).count (B.toothOf b)) := hω
    refine ⟨?_, Nat.odd_iff.mp hodd⟩
    have hm : B.toothOf b ∈ excursionWord B ω 0 := by
      by_contra hn
      rw [List.count_eq_zero_of_not_mem hn] at hodd
      simp at hodd
    obtain ⟨_, f, he, hletters, _⟩ := h
    rw [he] at hm
    obtain ⟨t, ht, hj⟩ := List.mem_flatMap.mp hm
    have ht' := List.mem_range.mp ht
    rcases hletters t ht' _ hj with ho | ⟨c, hc, hb⟩
    · exact False.elim (marks_tooth_new B b ho)
    · have hbc := marks_tooth_injective B hc
      subst c
      exact ⟨t, ht', hb⟩
  · exact Or.inl h

set_option maxHeartbeats 1200000 in
private theorem marks_parity_local {ι : Type} [Countable ι] [DecidableEq ι]
    {C : Comb ι} {T : ℕ} {u : ℝ} (B : BatchConfig C T u)
    (μ : ExpTailSymmetricLaw) (b : BatchIdx T)
    (hL : 0 < (batchLen T u : ℝ)) :
    let F := excursionVisitsSet C (marks_ball B b)
    let p := (pathMeasure μ).real F
    |(pathMeasure μ).real (marks_odd B b) - p / 2| ≤
      (pathMeasure μ).real {ω | ¬ marks_clean B ω} +
        p * (p / (2 * μ.prob marks_flip) +
          |μ.secondMoment| * (T : ℝ) ^ (3 / 4 : ℝ) /
            (μ.eta * (batchLen T u : ℝ))) := by
  let P := pathMeasure μ
  let F := excursionVisitsSet C (marks_ball B b)
  let p := P.real F
  let z : CombSite C := CombSite.tip (B.toothOf b)
  let a := p / (2 * μ.prob marks_flip)
  let c := |μ.secondMoment| * (T : ℝ) ^ (3 / 4 : ℝ) /
    (μ.eta * (batchLen T u : ℝ))
  let M := 1 / 2 + a + c
  let A (d : ℕ) := {ω | ω ∈ F ∧
    (excursionWord B ω 0).count (B.toothOf b) % 2 = d}
  let U := {ω | ¬ marks_clean B ω}
  have hp : 0 ≤ p := ENNReal.toReal_nonneg
  have hη := marks_eta_pos μ
  have hflip := μ.pos marks_flip
  have ha : 0 ≤ a := by unfold a; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have htip (d : ℕ) (hd : d ≤ 1) :
      P.real (marks_par B b z d) ≤ 1 / 2 + a := by
    refine (marks_tip_parity B μ b d hd).trans ?_
    exact add_le_add le_rfl
      (div_le_div_of_nonneg_right (marks_reach_ball B μ b) (by positivity))
  have hnear (y : CombSite C) (hy : y ∈ marks_ball B b)
      (d : ℕ) (_ : d ≤ 1) : P.real (marks_par B b y d) ≤ M := by
    have h := marks_par_before_tip B μ b y z d (1 / 2 + a)
      (by positivity) htip
    have hmiss : 1 - P.real (marks_post C y {z}) ≤ c :=
      marks_ball_miss B μ b hL y hy
    change P.real (marks_par B b y d) ≤
      (1 - P.real (marks_post C y {z})) + (1 / 2 + a) at h
    unfold M
    linarith
  have hA (d : ℕ) : P.real (A d) ≤ p * M :=
    marks_ball_par_stop B μ b d M hM hnear
  have hodd : P.real (marks_odd B b) ≤ P.real U + p * M := by
    refine (marks_real_mono P (marks_odd_clean_ball B b)).trans ?_
    exact (marks_real_union P U (A 1)).trans (add_le_add le_rfl (hA 1))
  have hsub : F ⊆ marks_odd B b ∪ A 0 := by
    intro ω hω
    by_cases h : Odd ((excursionWord B ω 0).count (B.toothOf b))
    · exact Or.inl h
    · right
      refine ⟨hω, ?_⟩
      rw [Nat.odd_iff] at h
      omega
  have heven : p ≤ P.real (marks_odd B b) + p * M := by
    refine (marks_real_mono P hsub).trans ?_
    exact (marks_real_union P _ _).trans (add_le_add le_rfl (hA 0))
  have hU : 0 ≤ P.real U := ENNReal.toReal_nonneg
  change |P.real (marks_odd B b) - p / 2| ≤ P.real U + p * (a + c)
  unfold M at hodd heven
  apply abs_le.mpr
  constructor <;> nlinarith

private theorem marks_parity_algebra (p L R A K m η q : ℝ)
    (hp : 0 ≤ p) (hL : 0 < L) (hR : 1 ≤ R) (hA : 0 < A)
    (hm : 0 ≤ m) (hη : 0 < η) (hq : 0 < q)
    (hbound : p ≤ A / L) :
    K * R / L ^ 2 + p * (p / (2 * q) + m * R / (η * L)) ≤
      (K + A ^ 2 / (2 * q) + A * m / η) * R / L ^ 2 := by
  have hR0 : 0 ≤ R := by linarith
  have hp' : p / (2 * q) ≤ A / L / (2 * q) :=
    div_le_div_of_nonneg_right hbound (by positivity)
  have hmul := mul_le_mul hbound
    (add_le_add hp' (le_refl (m * R / (η * L))))
    (by positivity) (by positivity)
  calc
    _ ≤ K * R / L ^ 2 +
        A / L * (A / L / (2 * q) + m * R / (η * L)) :=
      add_le_add le_rfl hmul
    _ = K * R / L ^ 2 + A ^ 2 / (2 * q) / L ^ 2 +
        A * m / η * R / L ^ 2 := by ring
    _ ≤ K * R / L ^ 2 + A ^ 2 / (2 * q) / L ^ 2 * R +
        A * m / η * R / L ^ 2 := by
      apply add_le_add _ le_rfl
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hR)
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
private theorem marks_parity_estimate (μ : ExpTailSymmetricLaw) :
    ∃ N : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ {ι : Type} [Countable ι] [DecidableEq ι] (C : Comb ι)
        (T : ℕ) (u : ℝ) (B : BatchConfig C T u),
        N ≤ T → 1 ≤ u → u ≤ (T : ℝ) ^ (1 / 100 : ℝ) →
        ∀ b : BatchIdx T,
        |(pathMeasure μ).real (marks_odd B b) -
          (pathMeasure μ).real
            (excursionVisitsSet C (tipBall C (B.toothOf b) (marks_radius T))) / 2| ≤
          K * (T : ℝ) ^ (3 / 4 : ℝ) / (batchLen T u : ℝ) ^ 2 := by
  obtain ⟨l₀, H, hH, hhit⟩ := lem_hit μ
  obtain ⟨Nb, Kb, hKb, hb⟩ := marks_unclean_estimate μ
  let D := conductanceD .red μ + conductanceD .blue μ
  have hD : 0 < D := add_pos (conductanceD_pos _ _) (conductanceD_pos _ _)
  obtain ⟨Ng, hg⟩ := marks_parameters D hD l₀
  let A := (1 + 2 * H) * D
  have hA : 0 < A := by unfold A; positivity
  have hη := marks_eta_pos μ
  have hq := μ.pos marks_flip
  let K := Kb + A ^ 2 / (2 * μ.prob marks_flip) +
    A * |μ.secondMoment| / μ.eta
  have hK : 0 < K := by unfold K; positivity
  refine ⟨max Ng Nb, K, hK, ?_⟩
  intro ι _ _ C T u B hT hu hu' b
  have hNg : Ng ≤ T := (le_max_left _ _).trans hT
  have hNb : Nb ≤ T := (le_max_right _ _).trans hT
  obtain ⟨ht, htl, hl₀, hR, hlog, h4, _, _⟩ := hg T u hNg hu hu'
  let L := (batchLen T u : ℝ)
  let R := (T : ℝ) ^ (3 / 4 : ℝ)
  let j := B.toothOf b
  let p := (pathMeasure μ).real (excursionVisitsSet C (marks_ball B b))
  let c := conductanceD (C.colour j) μ
  have hL : 0 < L := ht.trans_le htl
  have htNat : 0 < T := by exact_mod_cast ht
  have ht1 : 1 ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  have hR1 : 1 ≤ R := Real.one_le_rpow ht1 (by norm_num)
  have hp : 0 ≤ p := ENNReal.toReal_nonneg
  have hc : 0 < c := conductanceD_pos _ _
  have hcD : c ≤ D := by
    unfold c D
    cases C.colour j with
    | red => exact le_add_of_nonneg_right (conductanceD_pos _ _).le
    | blue => exact le_add_of_nonneg_left (conductanceD_pos _ _).le
  have hj : (C.attach j : ℝ) ≤ R := marks_tooth_attach B b
  have hlen : C.len j = batchLen T u := marks_tooth_len B b
  have hr : (marks_radius T : ℝ) ≤ R := Nat.floor_le (by positivity)
  have hh := hhit C j (marks_radius T)
    (by rw [hlen]; exact hl₀)
    (by rw [hlen]; exact hj.trans hR)
    (by rw [hlen]; exact hlog)
    (by rw [hlen]; exact h4)
  rw [hlen] at hh
  change |p - c / L| ≤ H * (c / L) *
    (((marks_radius T : ℝ) + (C.attach j : ℝ)) / L) at hh
  have hRL : R ≤ L := hR
  have hratio : ((marks_radius T : ℝ) + (C.attach j : ℝ)) / L ≤ 2 := by
    apply (div_le_iff₀ hL).mpr
    linarith
  have hh' := (abs_le.mp hh).2.trans
    (mul_le_mul_of_nonneg_left hratio (by positivity))
  have hbound : p ≤ A / L := by
    calc
      p ≤ c / L + H * (c / L) * 2 := by linarith
      _ = (1 + 2 * H) * c / L := by ring
      _ ≤ A / L := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcD (by positivity)) hL.le
  have hbad : (pathMeasure μ).real {ω | ¬ marks_clean B ω} ≤ Kb * R / L ^ 2 :=
    hb C T u B hNb hu hu'
  have hlocal := marks_parity_local B μ b hL
  change |(pathMeasure μ).real (marks_odd B b) - p / 2| ≤
    (pathMeasure μ).real {ω | ¬ marks_clean B ω} +
      p * (p / (2 * μ.prob marks_flip) +
        |μ.secondMoment| * R / (μ.eta * L)) at hlocal
  change |(pathMeasure μ).real (marks_odd B b) - p / 2| ≤ K * R / L ^ 2
  refine hlocal.trans ((add_le_add hbad le_rfl).trans ?_)
  exact marks_parity_algebra p L R A Kb |μ.secondMoment| μ.eta
    (μ.prob marks_flip) hp hL hR1 hA (abs_nonneg _) hη hq hbound

private theorem marks_one_excursion (μ : ExpTailSymmetricLaw) :
    ∃ N : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ {ι : Type} [Countable ι] [DecidableEq ι] (C : Comb ι)
        (T : ℕ) (u : ℝ) (B : BatchConfig C T u),
        N ≤ T → 1 ≤ u → u ≤ (T : ℝ) ^ (1 / 100 : ℝ) →
        0 < (T : ℝ) ∧
        (∀ a : Option (BatchIdx T), 0 ≤ markProb μ u a) ∧
        ∃ d : Option (BatchIdx T) → ℝ,
          (∀ a, 0 ≤ d a) ∧ (∀ a, d a ≤ markProb μ u a) ∧
          (∀ a, d a ≤ (pathMeasure μ).real (marks_atom B a)) ∧
          1 - K * marks_scale T u ≤ ∑ a, d a := by
  obtain ⟨l₀, H, hH, hhit⟩ := lem_hit μ
  obtain ⟨Np, Kp, hKp, hp⟩ := marks_parity_estimate μ
  obtain ⟨Nf, Kf, hKf, hf⟩ := marks_failure_estimate μ
  let D := conductanceD .red μ + conductanceD .blue μ
  have hD : 0 < D := add_pos (conductanceD_pos _ _) (conductanceD_pos _ _)
  obtain ⟨Ng, hg⟩ := marks_parameters D hD l₀
  let K := Kp + H * D
  have hK : 0 < K := add_pos hKp (mul_pos hH hD)
  refine ⟨max Ng (max Np Nf), Kf + 4 * K, by positivity, ?_⟩
  intro ι _ _ C T u B hT hu hu'
  have hNg : Ng ≤ T := (le_max_left _ _).trans hT
  have hNp : Np ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hNf : Nf ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  obtain ⟨ht, htl, hl₀, hR, hlog, h4, hJD, hlu⟩ := hg T u hNg hu hu'
  have hl := ht.trans_le htl
  have hq0 := marks_prob_nonneg μ T u hl hJD
  let e := K * (T : ℝ) ^ (3 / 4 : ℝ) / (batchLen T u : ℝ) ^ 2
  have he : 0 ≤ e := by unfold e; positivity
  have hodd (b : BatchIdx T) :
      |(pathMeasure μ).real (marks_odd B b) - markProb μ u (some b)| ≤ e := by
    let j := B.toothOf b
    let L := (batchLen T u : ℝ)
    let R := (T : ℝ) ^ (3 / 4 : ℝ)
    let p := (pathMeasure μ).real
      (excursionVisitsSet C (tipBall C j (marks_radius T)))
    let c := conductanceD (C.colour j) μ
    have hc : 0 < c := conductanceD_pos _ _
    have hcD : c ≤ D := by
      unfold c D
      cases C.colour j with
      | red => exact le_add_of_nonneg_right (conductanceD_pos _ _).le
      | blue => exact le_add_of_nonneg_left (conductanceD_pos _ _).le
    have hj : (C.attach j : ℝ) ≤ R := marks_tooth_attach B b
    have hlen : C.len j = batchLen T u := marks_tooth_len B b
    have hr : (marks_radius T : ℝ) ≤ R := Nat.floor_le (by positivity)
    have hhit' := hhit C j (marks_radius T)
      (by rw [hlen]; exact hl₀)
      (by rw [hlen]; exact hj.trans hR)
      (by rw [hlen]; exact hlog)
      (by rw [hlen]; exact h4)
    rw [hlen] at hhit'
    change |p - c / L| ≤ H * (c / L) *
      (((marks_radius T : ℝ) + (C.attach j : ℝ)) / L) at hhit'
    have hL : 0 < L := hl
    have hR0 : 0 ≤ R := by unfold R; positivity
    have hbound :
        |p - c / L| ≤ 2 * H * D * R / L ^ 2 := by
      refine hhit'.trans ?_
      calc
        H * (c / L) * (((marks_radius T : ℝ) + (C.attach j : ℝ)) / L) ≤
            H * (c / L) * ((2 * R) / L) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right (by linarith) hL.le
        _ ≤ H * (D / L) * ((2 * R) / L) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcD hL.le) hH.le
        _ = 2 * H * D * R / L ^ 2 := by ring
    have hhalf : |p / 2 - c / (2 * L)| ≤ H * D * R / L ^ 2 := by
      rw [show p / 2 - c / (2 * L) = (p - c / L) / 2 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine (div_le_div_of_nonneg_right hbound
        (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
      exact le_of_eq (by ring)
    have hpar := hp C T u B hNp hu hu' b
    change |(pathMeasure μ).real (marks_odd B b) - p / 2| ≤ Kp * R / L ^ 2 at hpar
    rw [marks_some_prob B μ b]
    change |(pathMeasure μ).real (marks_odd B b) - c / (2 * L)| ≤
      (Kp + H * D) * R / L ^ 2
    calc
      _ ≤ |(pathMeasure μ).real (marks_odd B b) - p / 2| +
          |p / 2 - c / (2 * L)| := abs_sub_le _ _ _
      _ ≤ Kp * R / L ^ 2 + H * D * R / L ^ 2 := add_le_add hpar hhalf
      _ = _ := by ring
  obtain ⟨d, hd0, hdq, hdP, hds⟩ := marks_atom_lower B μ e he hq0 hodd
  have hes : (∑ _b : BatchIdx T, e) ≤ 2 * K * marks_scale T u :=
    marks_error_sum T u K ht hu hK.le htl hlu
  have hfail := hf C T u B hNf hu hu'
  refine ⟨ht, hq0, d, hd0, hdq, hdP, ?_⟩
  linarith

private theorem marks_total_error (T : ℕ) (u K : ℝ) (hK : 0 < K)
    (hT : 0 < (T : ℝ)) :
    (batchTPlus T : ℝ) * (K * marks_scale T u) ≤
      K * u ^ 2 * (T : ℝ) ^ (-(3 / 20 : ℝ)) := by
  have hfloor : (batchTPlus T : ℝ) ≤ (T : ℝ) ^ (11 / 10 : ℝ) :=
    Nat.floor_le (by positivity)
  have hscale : 0 ≤ K * marks_scale T u := by
    unfold marks_scale
    positivity
  calc
    _ ≤ (T : ℝ) ^ (11 / 10 : ℝ) * (K * marks_scale T u) :=
      mul_le_mul_of_nonneg_right hfloor hscale
    _ = K * u ^ 2 * ((T : ℝ) ^ (11 / 10 : ℝ) *
        (T : ℝ) ^ (-(5 / 4 : ℝ))) := by
      unfold marks_scale
      ring
    _ = _ := by
      rw [← Real.rpow_add hT]
      norm_num

end MarksProof

/-- Lemma 3.3 (`lem:marks`, coupling of site chain with i.i.d. marks on `s = 0, …, T^+ - 1`):
for `T ≥ T(μ)` and `1 ≤ u ≤ T^{1/100}`, there exists a probability coupling space `(Ω_c, P_c)`
carrying a path `Φ : Ω_c → (ℕ → W9)` distributed as `pathMeasure μ` and i.i.d. marks
`M : Ω_c → Fin (batchTPlus T) → Option (BatchIdx T)` with marginal `markProb μ u`, such that
`GoodExcursionWord B (excursionWord B (Φ ω) s) (M ω s)` holds for all `s < T^+` with probability
at least `1 - C_m u² T^{-3/20}`. -/
theorem lem_marks (μ : ExpTailSymmetricLaw) :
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
  obtain ⟨N, K, hK, h⟩ := marks_one_excursion μ
  refine ⟨N, K, hK, ?_⟩
  intro ι _ _ C T u B hT hu hu'
  obtain ⟨ht, hq0, d, hd0, hdq, hdP, hds⟩ := h C T u B hT hu hu'
  have hδ : 0 ≤ K * marks_scale T u := by
    unfold marks_scale
    positivity
  obtain ⟨Ξ, m, L, hprob, X, Y, hX, hmap, hY, hgood⟩ :=
    marks_product_coupling B μ (batchTPlus T)
      (fun a w => GoodExcursionWord B w a) (marks_good_unique B)
      (markProb μ u) d hq0 (marks_sum μ T u) hd0 hdq hdP
      (K * marks_scale T u) hδ hds
  refine ⟨Ξ, m, L, hprob, X, Y, hX, hmap, hY, ?_⟩
  exact (sub_le_sub_left (marks_total_error T u K hK ht) 1).trans hgood

end LiouvilleRegularCovers
