-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiouvilleRegularCovers.Defs

@[expose] public noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology

namespace LiouvilleRegularCovers

/-!
# Section 2.1: Two Lines `Λ_red`, `Λ_blue` and Lemma 2.2 (`lem:line`)

Proves Lemma 2.2 completely from Lean's three axioms:
- Translation and reflection symmetries of `lineAction c γ` on `ℤ`
- Symmetry of `lineP c μ`
- Positivity of `lineParityFlip c μ`, `lineSigmaSq c μ`, `conductanceD c μ`, and `0 < ψ(μ) < 1`
- Harmonicity of `lineH c μ y = y + b_c (-1)^y`
- Constancy of the variance `σ_c² = E_y[(h(S_1) - h(y))²]`
- The flux identity (2.3): `∑_{y ≤ m < y'} P(y, y') (h(y') - h(y)) = D_c(μ) = (1/2) σ_c²`
- Uniqueness of `lineH c μ` among period-2-perturbed odd-reflection harmonic functions (used in Prop 2.3).
-/

theorem swapOddEven_add_two (y : ℤ) : swapOddEven (y + 2) = swapOddEven y + 2 := by
  unfold swapOddEven
  by_cases hy : Even y
  · have hy2 : Even (y + 2) := by rcases hy with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
    simp [hy, hy2]; omega
  · have hy2 : ¬ Even (y + 2) := by rintro ⟨k, hk⟩; exact hy ⟨k - 1, by omega⟩
    simp [hy, hy2]; omega

theorem swapEvenOdd_add_two (y : ℤ) : swapEvenOdd (y + 2) = swapEvenOdd y + 2 := by
  unfold swapEvenOdd
  by_cases hy : Even y
  · have hy2 : Even (y + 2) := by rcases hy with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
    simp [hy, hy2]; omega
  · have hy2 : ¬ Even (y + 2) := by rintro ⟨k, hk⟩; exact hy ⟨k - 1, by omega⟩
    simp [hy, hy2]; omega

theorem swapOddEven_one_sub (y : ℤ) : swapOddEven (1 - y) = 1 - swapOddEven y := by
  unfold swapOddEven
  by_cases hy : Even y
  · have hy1 : ¬ Even (1 - y) := by rcases hy with ⟨k, rfl⟩; rintro ⟨m, hm⟩; omega
    simp [hy, hy1]; omega
  · have hy1 : Even (1 - y) := by
      rw [Int.not_even_iff_odd] at hy; rcases hy with ⟨k, rfl⟩; exact ⟨-k, by omega⟩
    simp [hy, hy1]

theorem swapEvenOdd_one_sub (y : ℤ) : swapEvenOdd (1 - y) = 1 - swapEvenOdd y := by
  unfold swapEvenOdd
  by_cases hy : Even y
  · have hy1 : ¬ Even (1 - y) := by rcases hy with ⟨k, rfl⟩; rintro ⟨m, hm⟩; omega
    simp [hy, hy1]
  · have hy1 : Even (1 - y) := by
      rw [Int.not_even_iff_odd] at hy; rcases hy with ⟨k, rfl⟩; exact ⟨-k, by omega⟩
    simp [hy, hy1]; omega

private theorem lineGen_cases (c : Colour) (i : Fin 9) :
    lineGenFun c i = swapOddEven ∨ lineGenFun c i = swapEvenOdd ∨
      lineGenFun c i = id := by
  rcases i with ⟨n, hn⟩
  cases c <;> rcases n with _ | _ | _ | _ | k <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)

private theorem lineGen_add_two (c : Colour) (i : Fin 9) (y : ℤ) :
    lineGenPerm c i (y + 2) = lineGenPerm c i y + 2 := by
  change lineGenFun c i (y + 2) = lineGenFun c i y + 2
  rcases lineGen_cases c i with h | h | h
  · rw [h, swapOddEven_add_two]
  · rw [h, swapEvenOdd_add_two]
  · rw [h]
    rfl

private theorem lineGen_one_sub (c : Colour) (i : Fin 9) (y : ℤ) :
    lineGenPerm c i (1 - y) = 1 - lineGenPerm c i y := by
  change lineGenFun c i (1 - y) = 1 - lineGenFun c i y
  rcases lineGen_cases c i with h | h | h
  · rw [h, swapOddEven_one_sub]
  · rw [h, swapEvenOdd_one_sub]
  · rw [h]
    rfl

private theorem lineGen_dist (c : Colour) (i : Fin 9) (y : ℤ) :
    |lineGenPerm c i y - y| ≤ 1 := by
  change |lineGenFun c i y - y| ≤ 1
  rcases lineGen_cases c i with h | h | h
  · rw [h, abs_le]
    unfold swapOddEven
    split <;> omega
  · rw [h, abs_le]
    unfold swapEvenOdd
    split <;> omega
  · simp [h]

theorem lineAction_add_two (c : Colour) (γ : W9) (y : ℤ) :
    lineAction c γ (y + 2) = lineAction c γ y + 2 := by
  change (γ.word.map (lineGenPerm c)).prod (y + 2) =
    (γ.word.map (lineGenPerm c)).prod y + 2
  induction γ.word with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih,
      lineGen_add_two]

theorem lineAction_one_sub (c : Colour) (γ : W9) (y : ℤ) :
    lineAction c γ (1 - y) = 1 - lineAction c γ y := by
  change (γ.word.map (lineGenPerm c)).prod (1 - y) =
    1 - (γ.word.map (lineGenPerm c)).prod y
  induction γ.word with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih,
      lineGen_one_sub]

theorem lineAction_three_sub (c : Colour) (γ : W9) (y : ℤ) :
    lineAction c γ (3 - y) = 3 - lineAction c γ y := by
  have h1 := lineAction_add_two c γ (1 - y)
  have h2 := lineAction_one_sub c γ y
  have h3 : (1 - y) + 2 = 3 - y := by omega
  rw [h3] at h1
  omega

theorem lineAction_dist_le (c : Colour) (γ : W9) (y : ℤ) :
    |lineAction c γ y - y| ≤ (γ.wordLength : ℤ) := by
  change |(γ.word.map (lineGenPerm c)).prod y - y| ≤ (γ.word.length : ℤ)
  induction γ.word with
  | nil =>
    change |y - y| ≤ (0 : ℤ)
    simp
  | cons i l ih =>
    have h := lineGen_dist c i ((l.map (lineGenPerm c)).prod y)
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [abs_le] at h ih ⊢
    omega

private theorem lineAction_inv_iff (c : Colour) (γ : W9) (y y' : ℤ) :
    lineAction c γ⁻¹ y = y' ↔ lineAction c γ y' = y := by
  unfold lineAction
  rw [map_inv]
  change (linePerm c γ).symm y = y' ↔ (linePerm c γ) y' = y
  constructor
  · intro h
    rw [← h, Equiv.apply_symm_apply]
  · intro h
    rw [← h, Equiv.symm_apply_apply]

theorem lineP_symm (c : Colour) (μ : ExpTailSymmetricLaw) (y y' : ℤ) :
    lineP c μ y y' = lineP c μ y' y := by
  unfold lineP
  rw [← (Equiv.inv W9).tsum_eq
    (fun γ : W9 => if lineAction c γ y = y' then μ.prob γ else 0)]
  apply tsum_congr
  intro γ
  change (if lineAction c γ⁻¹ y = y' then μ.prob γ⁻¹ else 0) =
    (if lineAction c γ y' = y then μ.prob γ else 0)
  simp only [lineAction_inv_iff, μ.symm]

private theorem lineAction_gen (c : Colour) (i : Fin 9) (y : ℤ) :
    lineAction c (FreeInvolutions.gen i) y = lineGenFun c i y := by
  change ([i].map (lineGenPerm c)).prod y = lineGenFun c i y
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rfl

private theorem lineAction_mul (c : Colour) (γ δ : W9) (y : ℤ) :
    lineAction c (γ * δ) y = lineAction c γ (lineAction c δ y) := by
  unfold lineAction
  rw [map_mul, Equiv.Perm.mul_apply]

private theorem line_reachable (c : Colour) :
    (∃ γ : W9, lineAction c γ 0 = -1) ∧
    (∃ γ : W9, lineAction c γ 0 = 2) := by
  obtain ⟨i, j, hi, hj⟩ :
      ∃ i j : Fin 9, lineGenFun c i = swapOddEven ∧
        lineGenFun c j = swapEvenOdd := by
    cases c
    · exact ⟨0, 1, rfl, rfl⟩
    · exact ⟨2, 3, rfl, rfl⟩
  constructor
  · refine ⟨FreeInvolutions.gen i, ?_⟩
    rw [lineAction_gen, hi]
    simp [swapOddEven]
  · refine ⟨FreeInvolutions.gen i * FreeInvolutions.gen j, ?_⟩
    rw [lineAction_mul, lineAction_gen, lineAction_gen, hi, hj]
    have h : ¬ Even (1 : ℤ) := by
      rintro ⟨k, hk⟩
      omega
    simp [swapOddEven, swapEvenOdd, h]

private theorem flip_summable (c : Colour) (μ : ExpTailSymmetricLaw) :
    Summable (fun γ : W9 =>
      if Odd (lineAction c γ 0) then μ.prob γ else 0) := by
  refine Summable.of_nonneg_of_le ?_ ?_ μ.summable_prob
  · intro γ
    split
    · exact (μ.pos γ).le
    · exact le_rfl
  · intro γ
    split
    · exact le_rfl
    · exact (μ.pos γ).le

theorem lineParityFlip_pos (c : Colour) (μ : ExpTailSymmetricLaw) :
    0 < lineParityFlip c μ := by
  obtain ⟨γ, hγ⟩ := (line_reachable c).1
  have ho : Odd (lineAction c γ 0) := by
    rw [hγ]
    exact ⟨-1, by norm_num⟩
  have h := (flip_summable c μ).le_tsum γ (by
    intro δ _
    split
    · exact (μ.pos δ).le
    · exact le_rfl)
  rw [if_pos ho] at h
  exact lt_of_lt_of_le (μ.pos γ) h

private theorem line_even_mod (z : ℤ) : Even z ↔ z % 2 = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    omega
  · intro h
    exact ⟨z / 2, by omega⟩

private theorem periodic_two_value {α : Type} (f : ℤ → α)
    (hf : ∀ z, f (z + 2) = f z) (z : ℤ) :
    f z = if Even z then f 0 else f 1 := by
  have hn (x : ℤ) (n : ℕ) :
      f (x + 2 * (n : ℤ)) = f x ∧ f (x - 2 * (n : ℤ)) = f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      constructor
      · rw [show x + 2 * ((n + 1 : ℕ) : ℤ) = (x + 2 * (n : ℤ)) + 2 by omega,
          hf, ih.1]
      · calc
          f (x - 2 * ((n + 1 : ℕ) : ℤ)) =
              f ((x - 2 * ((n + 1 : ℕ) : ℤ)) + 2) := (hf _).symm
          _ = f (x - 2 * (n : ℤ)) := by
            congr 1
            omega
          _ = f x := ih.2
  have hi (x k : ℤ) : f (x + 2 * k) = f x := by
    by_cases hk : 0 ≤ k
    · rw [show x + 2 * k = x + 2 * (k.toNat : ℤ) by omega]
      exact (hn x k.toNat).1
    · rw [show x + 2 * k = x - 2 * ((-k).toNat : ℤ) by omega]
      exact (hn x (-k).toNat).2
  by_cases hz : Even z
  · rw [if_pos hz]
    obtain ⟨k, hk⟩ := hz
    rw [show z = 0 + 2 * k by omega]
    exact hi 0 k
  · rw [if_neg hz]
    rw [Int.not_even_iff_odd] at hz
    obtain ⟨k, hk⟩ := hz
    rw [show z = 1 + 2 * k by omega]
    exact hi 1 k

private theorem lineAction_formula (c : Colour) (γ : W9) (y : ℤ) :
    lineAction c γ y =
      if Even y then y + lineAction c γ 0 else y - lineAction c γ 0 := by
  have hp := periodic_two_value (fun z => lineAction c γ z - z) (by
    intro z
    rw [lineAction_add_two]
    omega) y
  have h1 : lineAction c γ 1 = 1 - lineAction c γ 0 := by
    simpa using lineAction_one_sub c γ 0
  simp only [h1, sub_zero] at hp
  split_ifs at hp ⊢ <;> omega

private theorem line_phase (z : ℤ) :
    (-1 : ℝ) ^ z = if Even z then 1 else -1 := by
  have h : ∀ x : ℤ, (-1 : ℝ) ^ (x + 2) = (-1 : ℝ) ^ x := by
    intro x
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    norm_num
  simpa using periodic_two_value (fun x => (-1 : ℝ) ^ x) h z

private def lineInc (b : ℝ) (z : ℤ) : ℝ :=
  if Even z then (z : ℝ) else (z : ℝ) - 2 * b

private def lineEvenPart (z : ℤ) : ℝ :=
  if Even z then (z : ℝ) else 0

private theorem lineInc_zero (z : ℤ) : lineInc 0 z = (z : ℝ) := by
  simp [lineInc]

private theorem lineH_diff (c : Colour) (μ : ExpTailSymmetricLaw) (x y : ℤ) :
    lineH c μ y - lineH c μ x =
      if Even x then lineInc (lineB c μ) (y - x)
      else -lineInc (lineB c μ) (x - y) := by
  unfold lineH
  rw [line_phase y, line_phase x]
  unfold lineInc
  simp only [line_even_mod, Int.cast_sub]
  split_ifs <;> first | omega | ring

private theorem lineH_diff_zero (c : Colour) (μ : ExpTailSymmetricLaw) (z : ℤ) :
    lineH c μ z - lineH c μ 0 = lineInc (lineB c μ) z := by
  rw [lineH_diff, if_pos (show Even (0 : ℤ) from ⟨0, by omega⟩), sub_zero]

private theorem lineH_action_diff (c : Colour) (μ : ExpTailSymmetricLaw)
    (γ : W9) (y : ℤ) :
    lineH c μ (lineAction c γ y) - lineH c μ y =
      if Even y then lineInc (lineB c μ) (lineAction c γ 0)
      else -lineInc (lineB c μ) (lineAction c γ 0) := by
  rw [lineH_diff, lineAction_formula c γ y]
  by_cases hy : Even y <;> simp [hy]

private theorem word_second_summable (μ : ExpTailSymmetricLaw) :
    Summable (fun γ : W9 => μ.prob γ * (γ.wordLength : ℝ) ^ 2) := by
  obtain ⟨a, ha, hs⟩ := μ.exp_moment
  have hb : 0 < a / 2 := by linarith
  have hb2 : 0 < (a / 2) ^ 2 := by positivity
  refine Summable.of_nonneg_of_le
    (fun γ => mul_nonneg (μ.pos γ).le (sq_nonneg _)) ?_
    (hs.mul_left (((a / 2) ^ 2)⁻¹))
  intro γ
  let x : ℝ := a / 2 * (γ.wordLength : ℝ)
  have hx : 0 ≤ x := mul_nonneg hb.le (Nat.cast_nonneg _)
  have hx' : x ≤ Real.exp x := by
    linarith [Real.add_one_le_exp x]
  have hxx := mul_self_le_mul_self hx hx'
  rw [← Real.exp_add, show x + x = a * (γ.wordLength : ℝ) by
    dsimp [x]
    ring] at hxx
  change μ.prob γ * (γ.wordLength : ℝ) ^ 2 ≤
    ((a / 2) ^ 2)⁻¹ * (Real.exp (a * (γ.wordLength : ℝ)) * μ.prob γ)
  rw [mul_comm (((a / 2) ^ 2)⁻¹), ← div_eq_mul_inv, le_div_iff₀ hb2]
  calc
    _ = x * x * μ.prob γ := by
      dsimp [x]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hxx (μ.pos γ).le

private theorem lineInc_sq_summable (c : Colour) (μ : ExpTailSymmetricLaw) (b : ℝ) :
    Summable (fun γ : W9 => μ.prob γ * (lineInc b (lineAction c γ 0)) ^ 2) := by
  refine Summable.of_nonneg_of_le
    (fun γ => mul_nonneg (μ.pos γ).le (sq_nonneg _)) ?_
    (((word_second_summable μ).mul_left 2).add
      (μ.summable_prob.mul_right (8 * b ^ 2)))
  intro γ
  have hdist := lineAction_dist_le c γ 0
  rw [sub_zero] at hdist
  have hz : |(lineAction c γ 0 : ℝ)| ≤ (γ.wordLength : ℝ) := by
    exact_mod_cast hdist
  have hz2 : (lineAction c γ 0 : ℝ) ^ 2 ≤ (γ.wordLength : ℝ) ^ 2 := by
    calc
      _ = |(lineAction c γ 0 : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ _ := by
        rw [sq, sq]
        exact mul_self_le_mul_self (abs_nonneg _) hz
  have hinc : (lineInc b (lineAction c γ 0)) ^ 2 ≤
      2 * (γ.wordLength : ℝ) ^ 2 + 8 * b ^ 2 := by
    unfold lineInc
    split
    · nlinarith [sq_nonneg b, sq_nonneg (γ.wordLength : ℝ)]
    · nlinarith [sq_nonneg ((lineAction c γ 0 : ℝ) + 2 * b)]
  calc
    _ ≤ μ.prob γ * (2 * (γ.wordLength : ℝ) ^ 2 + 8 * b ^ 2) :=
      mul_le_mul_of_nonneg_left hinc (μ.pos γ).le
    _ = _ := by ring

private theorem lineSmall_summable (c : Colour) (μ : ExpTailSymmetricLaw)
    (f : ℤ → ℝ) (hf : ∀ z, |f z| ≤ |(z : ℝ)|) :
    Summable (fun γ : W9 => μ.prob γ * f (lineAction c γ 0)) := by
  refine Summable.of_norm_bounded
    ((lineInc_sq_summable c μ 0).add μ.summable_prob) ?_
  intro γ
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (μ.pos γ), lineInc_zero]
  have hz : |(lineAction c γ 0 : ℝ)| ≤ (lineAction c γ 0 : ℝ) ^ 2 + 1 := by
    rw [abs_le]
    constructor <;>
      nlinarith [sq_nonneg ((lineAction c γ 0 : ℝ) - 1),
        sq_nonneg ((lineAction c γ 0 : ℝ) + 1)]
  calc
    _ ≤ μ.prob γ * ((lineAction c γ 0 : ℝ) ^ 2 + 1) :=
      mul_le_mul_of_nonneg_left ((hf _).trans hz) (μ.pos γ).le
    _ = _ := by ring

private theorem lineInc_hasSum (c : Colour) (μ : ExpTailSymmetricLaw) (b : ℝ) :
    HasSum (fun γ : W9 => μ.prob γ * lineInc b (lineAction c γ 0))
      (lineDrift c μ - lineParityFlip c μ * (2 * b)) := by
  have hd : HasSum (fun γ : W9 => μ.prob γ * (lineAction c γ 0 : ℝ))
      (lineDrift c μ) :=
    (lineSmall_summable c μ (fun z => (z : ℝ)) (fun _ => le_rfl)).hasSum
  have hp : HasSum (fun γ : W9 =>
      if Odd (lineAction c γ 0) then μ.prob γ else 0) (lineParityFlip c μ) :=
    (flip_summable c μ).hasSum
  have heq : (fun γ : W9 => μ.prob γ * lineInc b (lineAction c γ 0)) =
      (fun γ : W9 => μ.prob γ * (lineAction c γ 0 : ℝ) -
        (if Odd (lineAction c γ 0) then μ.prob γ else 0) * (2 * b)) := by
    funext γ
    by_cases h : Even (lineAction c γ 0)
    · have ho : ¬ Odd (lineAction c γ 0) :=
        fun ho => (Int.not_even_iff_odd.mpr ho) h
      rw [lineInc, if_pos h, if_neg ho, zero_mul, sub_zero]
    · rw [lineInc, if_neg h, if_pos (Int.not_even_iff_odd.mp h), mul_sub]
  rw [heq]
  exact hd.sub (hp.mul_right (2 * b))

private theorem lineInc_mean_zero (c : Colour) (μ : ExpTailSymmetricLaw) :
    HasSum (fun γ : W9 => μ.prob γ * lineInc (lineB c μ) (lineAction c γ 0)) 0 := by
  have hp : 2 * lineParityFlip c μ ≠ 0 := by
    have h := lineParityFlip_pos c μ
    positivity
  have h := lineInc_hasSum c μ (lineB c μ)
  have he : lineDrift c μ - lineParityFlip c μ * (2 * lineB c μ) = 0 := by
    unfold lineB
    have hd := div_mul_cancel₀ (lineDrift c μ) hp
    linarith
  rw [he] at h
  exact h

private theorem lineP_hasSum (c : Colour) (μ : ExpTailSymmetricLaw) (y : ℤ)
    (f : ℤ → ℝ) {a : ℝ}
    (hf : HasSum (fun γ : W9 => μ.prob γ * f (lineAction c γ y)) a) :
    HasSum (fun z : ℤ => lineP c μ y z * f z) a := by
  let g : W9 → ℤ := fun γ => lineAction c γ y
  let e : (Σ z : ℤ, {γ : W9 // g γ = z}) ≃ W9 := Equiv.sigmaFiberEquiv g
  let u : (Σ z : ℤ, {γ : W9 // g γ = z}) → ℝ :=
    fun p => μ.prob p.2.val * f (g p.2.val)
  have hu : HasSum u a := by
    exact e.hasSum_iff.mpr hf
  have hm (z : ℤ) :
      (∑' γ : {γ : W9 // g γ = z}, μ.prob γ.val) = lineP c μ y z := by
    change (∑' γ : ↥{γ : W9 | g γ = z}, μ.prob γ.val) = _
    rw [tsum_subtype]
    unfold lineP
    apply tsum_congr
    intro γ
    by_cases h : lineAction c γ y = z <;> simp [Set.indicator, g, h]
  have hrow (z : ℤ) :
      (∑' i : {γ : W9 // g γ = z}, u ⟨z, i⟩) = lineP c μ y z * f z := by
    calc
      _ = ∑' i : {γ : W9 // g γ = z}, μ.prob i.val * f z := by
        apply tsum_congr
        intro i
        change μ.prob i.val * f (g i.val) = _
        rw [i.property]
      _ = _ := by rw [tsum_mul_right, hm]
  have hs : HasSum (fun z : ℤ => ∑' i : {γ : W9 // g γ = z}, u ⟨z, i⟩) a := by
    rw [← hu.tsum_eq, hu.summable.tsum_sigma]
    exact hu.summable.sigma.hasSum
  simpa only [hrow] using hs

theorem lineH_harmonic (c : Colour) (μ : ExpTailSymmetricLaw) (y : ℤ) :
    Summable (fun y' : ℤ => lineP c μ y y' * lineH c μ y') ∧
    ∑' y' : ℤ, lineP c μ y y' * lineH c μ y' = lineH c μ y := by
  have hd : HasSum (fun γ : W9 =>
      μ.prob γ * (lineH c μ (lineAction c γ y) - lineH c μ y)) 0 := by
    by_cases hy : Even y
    · simpa only [lineH_action_diff, if_pos hy] using lineInc_mean_zero c μ
    · simpa only [lineH_action_diff, if_neg hy, mul_neg, neg_zero] using
        (lineInc_mean_zero c μ).neg
  have hh := hd.add (μ.summable_prob.hasSum.mul_right (lineH c μ y))
  simp only [μ.tsum_prob, one_mul, zero_add, mul_sub, sub_add_cancel] at hh
  have hp := lineP_hasSum c μ y (lineH c μ) hh
  exact ⟨hp.summable, hp.tsum_eq⟩

private theorem lineInc_sq_hasSum (c : Colour) (μ : ExpTailSymmetricLaw) :
    HasSum (fun γ : W9 =>
      μ.prob γ * (lineInc (lineB c μ) (lineAction c γ 0)) ^ 2)
      (lineSigmaSq c μ) := by
  unfold lineSigmaSq
  simp only [lineH_diff_zero]
  exact (lineInc_sq_summable c μ (lineB c μ)).hasSum

theorem lineSigmaSq_const (c : Colour) (μ : ExpTailSymmetricLaw) (y : ℤ) :
    Summable (fun y' : ℤ => lineP c μ y y' * (lineH c μ y' - lineH c μ y) ^ 2) ∧
    ∑' y' : ℤ, lineP c μ y y' * (lineH c μ y' - lineH c μ y) ^ 2 = lineSigmaSq c μ := by
  have h : HasSum (fun γ : W9 =>
      μ.prob γ * (lineH c μ (lineAction c γ y) - lineH c μ y) ^ 2)
      (lineSigmaSq c μ) := by
    by_cases hy : Even y
    · simpa only [lineH_action_diff, if_pos hy] using lineInc_sq_hasSum c μ
    · simpa only [lineH_action_diff, if_neg hy, neg_sq] using lineInc_sq_hasSum c μ
  have hp := lineP_hasSum c μ y (fun z => (lineH c μ z - lineH c μ y) ^ 2) h
  exact ⟨hp.summable, hp.tsum_eq⟩

theorem lineSigmaSq_pos (c : Colour) (μ : ExpTailSymmetricLaw) :
    0 < lineSigmaSq c μ := by
  obtain ⟨γ, hγ⟩ := (line_reachable c).2
  have hs := lineInc_sq_hasSum c μ
  have h := hs.summable.le_tsum γ
    (fun δ _ => mul_nonneg (μ.pos δ).le (sq_nonneg _))
  rw [hs.tsum_eq, hγ] at h
  have he : Even (2 : ℤ) := ⟨1, by norm_num⟩
  have hp : 0 < μ.prob γ * (lineInc (lineB c μ) 2) ^ 2 := by
    rw [lineInc, if_pos he]
    have hpos := μ.pos γ
    positivity
  exact lt_of_lt_of_le hp h

theorem conductanceD_pos (c : Colour) (μ : ExpTailSymmetricLaw) :
    0 < conductanceD c μ := by
  unfold conductanceD
  linarith [lineSigmaSq_pos c μ]

theorem conductanceRatio_mem_Ioo (μ : ExpTailSymmetricLaw) :
    0 < conductanceRatio μ ∧ conductanceRatio μ < 1 := by
  have hr := conductanceD_pos .red μ
  have hb := conductanceD_pos .blue μ
  unfold conductanceRatio
  constructor
  · exact div_pos hr (by linarith)
  · rw [div_lt_one (by linarith)]
    linarith

private theorem lineEvenPart_inv (c : Colour) (γ : W9) :
    lineEvenPart (lineAction c γ⁻¹ 0) = -lineEvenPart (lineAction c γ 0) := by
  have h := (lineAction_inv_iff c γ 0 (lineAction c γ⁻¹ 0)).mp rfl
  rw [lineAction_formula c γ (lineAction c γ⁻¹ 0)] at h
  by_cases he : Even (lineAction c γ⁻¹ 0)
  · rw [if_pos he] at h
    have hn : lineAction c γ⁻¹ 0 = -lineAction c γ 0 := by omega
    have he' : Even (lineAction c γ 0) := by
      obtain ⟨k, hk⟩ := he
      exact ⟨-k, by omega⟩
    unfold lineEvenPart
    rw [if_pos he, if_pos he', hn, Int.cast_neg]
  · rw [if_neg he] at h
    have hn : lineAction c γ⁻¹ 0 = lineAction c γ 0 := by omega
    unfold lineEvenPart
    rw [← hn, if_neg he, neg_zero]

private theorem lineEvenPart_mean_zero (c : Colour) (μ : ExpTailSymmetricLaw) :
    HasSum (fun γ : W9 => μ.prob γ * lineEvenPart (lineAction c γ 0)) 0 := by
  let f : W9 → ℝ := fun γ => μ.prob γ * lineEvenPart (lineAction c γ 0)
  have hs : Summable f := by
    apply lineSmall_summable c μ lineEvenPart
    intro z
    unfold lineEvenPart
    split
    · exact le_rfl
    · simpa using abs_nonneg (z : ℝ)
  have ht : (∑' γ : W9, -f γ) = ∑' γ : W9, f γ := by
    refine Eq.trans ?_ ((Equiv.inv W9).tsum_eq f)
    apply tsum_congr
    intro γ
    change -(μ.prob γ * lineEvenPart (lineAction c γ 0)) =
      μ.prob γ⁻¹ * lineEvenPart (lineAction c γ⁻¹ 0)
    rw [μ.symm, lineEvenPart_inv, mul_neg]
  rw [tsum_neg] at ht
  have hz : (∑' γ : W9, f γ) = 0 := by linarith
  change HasSum f 0
  rw [← hz]
  exact hs.hasSum

private def cutIndex (x y : ℤ) : ℤ :=
  if Even x then y - x else x - y

private def cutCount (m z : ℤ) : ℕ :=
  if 0 ≤ z then ((z + 1 - m % 2) / 2).toNat
  else ((-z + m % 2) / 2).toNat

private def cutTerm (c : Colour) (μ : ExpTailSymmetricLaw) (z : ℤ) : ℝ :=
  lineP c μ 0 z *
    ((if 0 ≤ z then (1 : ℝ) else -1) * lineInc (lineB c μ) z)

private theorem lineP_cutIndex (c : Colour) (μ : ExpTailSymmetricLaw) (x y : ℤ) :
    lineP c μ x y = lineP c μ 0 (cutIndex x y) := by
  unfold lineP
  apply tsum_congr
  intro γ
  have h : lineAction c γ x = y ↔ lineAction c γ 0 = cutIndex x y := by
    rw [lineAction_formula c γ x]
    unfold cutIndex
    split_ifs <;> omega
  simp only [h]

private theorem cutTerm_eq (c : Colour) (μ : ExpTailSymmetricLaw)
    (x y : ℤ) (hxy : x < y) :
    lineP c μ x y * (lineH c μ y - lineH c μ x) =
      cutTerm c μ (cutIndex x y) := by
  rw [lineP_cutIndex, lineH_diff]
  unfold cutTerm cutIndex
  by_cases hx : Even x
  · simp only [if_pos hx, if_pos (show 0 ≤ y - x by omega), one_mul]
  · simp only [if_neg hx, if_neg (show ¬ 0 ≤ x - y by omega), neg_one_mul]

private abbrev LineCrossing (m : ℤ) :=
  {y : ℤ // y ≤ m} × {y' : ℤ // m < y'}

private theorem cutSlot_lt (m x y : ℤ) (hx : x ≤ m) (hy : m < y) :
    ((m - x) / 2).toNat < cutCount m (cutIndex x y) := by
  unfold cutCount cutIndex
  simp only [line_even_mod]
  split_ifs <;> omega

private def cutEncode (m : ℤ) (p : LineCrossing m) :
    Σ z : ℤ, Fin (cutCount m z) :=
  ⟨cutIndex p.1.val p.2.val,
    ⟨((m - p.1.val) / 2).toNat,
      cutSlot_lt m p.1.val p.2.val p.1.property p.2.property⟩⟩

private theorem cutSigma_ext (m : ℤ) (p q : Σ z : ℤ, Fin (cutCount m z))
    (hz : p.1 = q.1) (hi : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨z, i⟩
  rcases q with ⟨w, j⟩
  change z = w at hz
  subst w
  have hij : i = j := Fin.ext hi
  rw [hij]

set_option maxHeartbeats 800000 in
private theorem cutEncode_bijective (m : ℤ) : Function.Bijective (cutEncode m) := by
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ h
    have hz := congrArg
      (fun p : Σ z : ℤ, Fin (cutCount m z) => p.1) h
    have hi := congrArg
      (fun p : Σ z : ℤ, Fin (cutCount m z) => p.2.val) h
    change cutIndex x y = cutIndex u v at hz
    change ((m - x) / 2).toNat = ((m - u) / 2).toNat at hi
    unfold cutIndex at hz
    simp only [line_even_mod] at hz
    split_ifs at hz
    all_goals
      apply Prod.ext
      · apply Subtype.ext
        change x = u
        omega
      · apply Subtype.ext
        change y = v
        omega
  · rintro ⟨z, i⟩
    by_cases hz : 0 ≤ z
    · have hi : i.val < ((z + 1 - m % 2) / 2).toNat :=
        lt_of_lt_of_eq i.isLt (by rw [cutCount, if_pos hz])
      let x : ℤ := 2 * (m / 2 - (i.val : ℤ))
      have hx : x ≤ m := by
        dsimp [x]
        omega
      have hy : m < x + z := by
        dsimp [x]
        omega
      have he : Even x := by
        refine ⟨m / 2 - (i.val : ℤ), ?_⟩
        dsimp [x]
        omega
      refine ⟨(⟨x, hx⟩, ⟨x + z, hy⟩), ?_⟩
      apply cutSigma_ext m
      · change cutIndex x (x + z) = z
        rw [cutIndex, if_pos he]
        omega
      · change ((m - x) / 2).toNat = i.val
        dsimp [x]
        omega
    · have hi : i.val < ((-z + m % 2) / 2).toNat :=
        lt_of_lt_of_eq i.isLt (by rw [cutCount, if_neg hz])
      let x : ℤ := 2 * (m / 2 - (i.val : ℤ) + m % 2) - 1
      have hx : x ≤ m := by
        dsimp [x]
        omega
      have hy : m < x - z := by
        dsimp [x]
        omega
      have he : ¬ Even x := by
        rintro ⟨k, hk⟩
        dsimp [x] at hk
        omega
      refine ⟨(⟨x, hx⟩, ⟨x - z, hy⟩), ?_⟩
      apply cutSigma_ext m
      · change cutIndex x (x - z) = z
        rw [cutIndex, if_neg he]
        omega
      · change ((m - x) / 2).toNat = i.val
        dsimp [x]
        omega

private theorem cutCount_signed (m z : ℤ) :
    (cutCount m z : ℝ) * (if 0 ≤ z then (1 : ℝ) else -1) =
      if Even z then (z : ℝ) / 2
      else (z : ℝ) / 2 + (1 / 2 - ((m % 2 : ℤ) : ℝ)) := by
  have h : (2 : ℤ) * (cutCount m z : ℤ) * (if 0 ≤ z then 1 else -1) =
      if Even z then z else z + 1 - 2 * (m % 2) := by
    simp only [line_even_mod]
    unfold cutCount
    split_ifs <;> omega
  have hc := congrArg (fun t : ℤ => (t : ℝ)) h
  split_ifs at hc ⊢ <;> push_cast at hc <;> linarith

private theorem cutTerm_weighted (c : Colour) (μ : ExpTailSymmetricLaw) (m z : ℤ) :
    (cutCount m z : ℝ) * cutTerm c μ z =
      (1 / 2 : ℝ) * (lineP c μ 0 z * (lineInc (lineB c μ) z) ^ 2) +
      (lineB c μ + (1 / 2 - ((m % 2 : ℤ) : ℝ))) *
        (lineP c μ 0 z * lineInc (lineB c μ) z -
          lineP c μ 0 z * lineEvenPart z) := by
  calc
    _ = lineP c μ 0 z *
        (((cutCount m z : ℝ) * (if 0 ≤ z then (1 : ℝ) else -1)) *
          lineInc (lineB c μ) z) := by
      unfold cutTerm
      ring
    _ = _ := by
      rw [cutCount_signed]
      unfold lineInc lineEvenPart
      split_ifs <;> ring

private theorem cutTerm_hasSum (c : Colour) (μ : ExpTailSymmetricLaw) (m : ℤ) :
    HasSum (fun z : ℤ => (cutCount m z : ℝ) * cutTerm c μ z)
      (conductanceD c μ) := by
  have hs := lineP_hasSum c μ 0
    (fun z => (lineInc (lineB c μ) z) ^ 2) (lineInc_sq_hasSum c μ)
  have hj := lineP_hasSum c μ 0
    (lineInc (lineB c μ)) (lineInc_mean_zero c μ)
  have he := lineP_hasSum c μ 0 lineEvenPart (lineEvenPart_mean_zero c μ)
  have h := (hs.mul_left (1 / 2 : ℝ)).add
    ((hj.sub he).mul_left (lineB c μ + (1 / 2 - ((m % 2 : ℤ) : ℝ))))
  rw [sub_zero, mul_zero, add_zero] at h
  unfold conductanceD
  simpa only [cutTerm_weighted] using h

private theorem finite_fibers_hasSum (n : ℤ → ℕ) (f : ℤ → ℝ) {a : ℝ}
    (h : HasSum (fun z : ℤ => (n z : ℝ) * f z) a) :
    HasSum (fun p : Σ z : ℤ, Fin (n z) => f p.1) a := by
  have hs : Summable (fun p : Σ z : ℤ, Fin (n z) => f p.1) := by
    apply Summable.of_norm
    have hn : ∀ p : Σ z : ℤ, Fin (n z), 0 ≤ ‖f p.1‖ :=
      fun p => norm_nonneg _
    refine (summable_sigma_of_nonneg hn).mpr ⟨fun z =>
      (hasSum_fintype (fun _ : Fin (n z) => ‖f z‖)).summable, ?_⟩
    simpa [tsum_fintype, nsmul_eq_mul, norm_mul, Real.norm_eq_abs] using
      h.summable.norm
  have ht : (∑' p : Σ z : ℤ, Fin (n z), f p.1) = a := by
    rw [hs.tsum_sigma]
    simpa [tsum_fintype, nsmul_eq_mul] using h.tsum_eq
  rw [← ht]
  exact hs.hasSum

/-- Flux identity (eq. (2.3) of Lemma 2.2):
`∑_{y ≤ m < y'} P(y, y') (h(y') - h(y)) = D_c(μ) = (1/2) σ_c²` for every `m : ℤ`. -/
theorem line_flux_identity (c : Colour) (μ : ExpTailSymmetricLaw) (m : ℤ) :
    Summable (fun p : {y : ℤ // y ≤ m} × {y' : ℤ // m < y'} =>
      lineP c μ p.1.val p.2.val * (lineH c μ p.2.val - lineH c μ p.1.val)) ∧
    ∑' p : {y : ℤ // y ≤ m} × {y' : ℤ // m < y'},
      lineP c μ p.1.val p.2.val * (lineH c μ p.2.val - lineH c μ p.1.val) =
      conductanceD c μ := by
  let e : LineCrossing m ≃ (Σ z : ℤ, Fin (cutCount m z)) :=
    Equiv.ofBijective (cutEncode m) (cutEncode_bijective m)
  have hs := finite_fibers_hasSum (cutCount m) (cutTerm c μ)
    (cutTerm_hasSum c μ m)
  have he : HasSum (fun p : LineCrossing m =>
      cutTerm c μ (cutIndex p.1.val p.2.val)) (conductanceD c μ) := by
    exact e.hasSum_iff.mpr hs
  have heq : (fun p : LineCrossing m =>
      lineP c μ p.1.val p.2.val * (lineH c μ p.2.val - lineH c μ p.1.val)) =
      (fun p : LineCrossing m => cutTerm c μ (cutIndex p.1.val p.2.val)) := by
    funext p
    exact cutTerm_eq c μ _ _ (lt_of_le_of_lt p.1.property p.2.property)
  have h : HasSum (fun p : LineCrossing m =>
      lineP c μ p.1.val p.2.val * (lineH c μ p.2.val - lineH c μ p.1.val))
      (conductanceD c μ) := by
    rw [heq]
    exact he
  exact ⟨h.summable, h.tsum_eq⟩

/-- Uniqueness of `lineH` (used in Proposition 2.3): any `lineP`-harmonic function `h'`
satisfying `h'(3 - y) = 3 - h'(y)` and `h'(1 - y) = 1 - h'(y)` equals `lineH c μ`. -/
theorem lineH_unique (c : Colour) (μ : ExpTailSymmetricLaw) (h' : ℤ → ℝ)
    (h1 : ∀ y, h' (1 - y) = 1 - h' y)
    (h3 : ∀ y, h' (3 - y) = 3 - h' y)
    (hharm : ∀ y, ∑' y' : ℤ, lineP c μ y y' * h' y' = h' y) :
    h' = lineH c μ := by
  have h2 (y : ℤ) : h' (y + 2) = h' y + 2 := by
    rw [show y + 2 = 3 - (1 - y) by omega, h3, h1]
    ring
  have h10 : h' 1 = 1 - h' 0 := by
    simpa using h1 0
  have hform (z : ℤ) : h' z = lineInc (h' 0) z + h' 0 := by
    have hp := periodic_two_value (fun x => h' x - (x : ℝ)) (by
      intro x
      rw [h2]
      push_cast
      ring) z
    simp only [Int.cast_zero, Int.cast_one, h10, sub_zero] at hp
    unfold lineInc
    split_ifs at hp ⊢ <;> linarith
  have hs := (lineInc_hasSum c μ (h' 0)).add
    (μ.summable_prob.hasSum.mul_right (h' 0))
  rw [μ.tsum_prob, one_mul] at hs
  have heq : (fun γ : W9 => μ.prob γ * h' (lineAction c γ 0)) =
      (fun γ : W9 =>
        μ.prob γ * lineInc (h' 0) (lineAction c γ 0) + μ.prob γ * h' 0) := by
    funext γ
    rw [hform (lineAction c γ 0), mul_add]
  have hsum : HasSum (fun γ : W9 => μ.prob γ * h' (lineAction c γ 0))
      (lineDrift c μ - lineParityFlip c μ * (2 * h' 0) + h' 0) := by
    rw [heq]
    exact hs
  have hv := (lineP_hasSum c μ 0 h' hsum).tsum_eq
  rw [hharm 0] at hv
  have hb : h' 0 = lineB c μ := by
    unfold lineB
    have hp : 2 * lineParityFlip c μ ≠ 0 := by
      have h := lineParityFlip_pos c μ
      positivity
    apply (eq_div_iff hp).mpr
    linarith
  funext z
  have hzero : lineH c μ 0 = lineB c μ := by simp [lineH]
  have hd := lineH_diff_zero c μ z
  rw [hzero] at hd
  rw [hform z, hb]
  linarith

end LiouvilleRegularCovers
