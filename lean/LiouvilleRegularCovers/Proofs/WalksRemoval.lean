-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiouvilleRegularCovers.Defs
public import LiouvilleRegularCovers.Proofs.WalksEntropy

@[expose] public noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology

namespace LiouvilleRegularCovers

/-!
# Section 5 (Liouville Direction): Removal Lemma, Site Range Bound, and Local Models

Proves:
1. `walks_remove_element`: D'Ambrosio's removal lemma (`[DA]` Lemma 2.3) via the skeleton coupling
   and elementary Jensen-Shannon / Pinsker inequality.
2. `walks_range_bound`: `O(n^{3/4})` expected site range bound (`[DA]` Lemma 3.3) via the
   variational resolvent inequality.
3. `walks_special_invariant_aux`: 3-step descent (`Fin_0 → Fin → Γ̂ → {s_5, s_8, s_9}`) yielding
   `F (a * FreeInvolutions.gen i * b) = F (a * b)` for `i ∈ {4, 7, 8}`.
-/

/-! ### Part 1: Elementary Jensen-Shannon / Pinsker inequality -/

private lemma sum_zmod2' (f : ZMod 2 → ℝ) : ∑ b : ZMod 2, f b = f 0 + f 1 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hinv : (Real.exp (1 / 2 : ℝ))⁻¹ = Real.exp (-(1 / 2 : ℝ)) := (Real.exp_neg _).symm
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hhalf : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
    have := mul_le_mul_of_nonneg_left hhalf hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at this
    linarith
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2

private lemma js_core_aux {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x ^ 2 ≤ (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x) := by
  let g : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) - t ^ 2
  let g' : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hdg : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (g' t) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have ht2 : 1 - t ≠ 0 := by linarith [ht.2, hx1]
    have ha1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hb1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + t)⁻¹ * 1) t :=
      (Real.hasDerivAt_log ht1).comp t ha1
    have h1 : HasDerivAt (fun s => (1 + s) * Real.log (1 + s))
        (1 * Real.log (1 + t) + (1 + t) * ((1 + t)⁻¹ * 1)) t := ha1.mul hb1
    have ha2 : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have hb2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((1 - t)⁻¹ * (0 - 1)) t :=
      (Real.hasDerivAt_log ht2).comp t ha2
    have h2 : HasDerivAt (fun s => (1 - s) * Real.log (1 - s))
        ((0 - 1) * Real.log (1 - t) + (1 - t) * ((1 - t)⁻¹ * (0 - 1))) t := ha2.mul hb2
    have h3 : HasDerivAt (fun s : ℝ => s ^ 2) ((2 : ℕ) * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
    have hcomb := (h1.add h2).sub h3
    convert hcomb using 1
    dsimp only [g']
    field_simp [ht1, ht2]
    ring
  have hg'_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) x, 0 ≤ g' t := by
    intro t ht
    have hdg' : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g' (1 / (1 + s) + 1 / (1 - s) - 2) s := by
      intro s hs
      have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
      have hs2 : 1 - s ≠ 0 := by linarith [hs.2, ht.2, hx1]
      have ha : HasDerivAt (fun r : ℝ => Real.log (1 + r)) ((1 + s)⁻¹ * 1) s :=
        (Real.hasDerivAt_log hs1).comp s ((hasDerivAt_id s).const_add 1)
      have hb : HasDerivAt (fun r : ℝ => Real.log (1 - r)) ((1 - s)⁻¹ * (0 - 1)) s :=
        (Real.hasDerivAt_log hs2).comp s ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
      have hc : HasDerivAt (fun r : ℝ => 2 * r) (2 * 1) s := (hasDerivAt_id s).const_mul (2 : ℝ)
      convert (ha.sub hb).sub hc using 1
      field_simp [hs1, hs2]
      ring
    have hmono : MonotoneOn g' (Set.Icc (0 : ℝ) t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact fun s hs => (hdg' s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hdg' s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' := interior_subset hs
        rw [(hdg' s hs').deriv]
        have hs1 : 0 < 1 + s := by linarith [hs'.1]
        have hs2 : 0 < 1 - s := by linarith [hs'.2, ht.2, hx1]
        have hprod : 0 < (1 + s) * (1 - s) := mul_pos hs1 hs2
        have hrew : 1 / (1 + s) + 1 / (1 - s) - 2 = (2 * s ^ 2) / ((1 + s) * (1 - s)) := by
          field_simp [hs1.ne', hs2.ne']
          ring
        rw [hrew]
        exact div_nonneg (by positivity) hprod.le
    have h0 : g' 0 = 0 := by simp [g']
    rw [← h0]
    exact hmono (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1) ht.1
  have hmono_g : MonotoneOn g (Set.Icc (0 : ℝ) x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hdg t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hdg t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hdg t (interior_subset ht)).deriv]
      exact hg'_nonneg t (interior_subset ht)
  have hg0 : g 0 = 0 := by simp [g]
  have hgx : g 0 ≤ g x := hmono_g (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  linarith [hg0, hgx]

private lemma js_pointwise {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a - b) ^ 2 ≤ 4 * (a + b) *
      (Real.negMulLog ((a + b) / 2) - (Real.negMulLog a + Real.negMulLog b) / 2) := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    simp
  have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
  by_cases ha0 : a = 0
  · subst ha0
    have hb_pos : 0 < b := by linarith
    have hlog2 : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [half_le_log_two]
    have hjs : Real.negMulLog (b / 2) - (Real.negMulLog 0 + Real.negMulLog b) / 2 =
        (b / 2) * Real.log 2 := by
      simp only [Real.negMulLog_zero, zero_add]
      unfold Real.negMulLog
      rw [Real.log_div hb_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    rw [zero_sub, neg_sq, zero_add, hjs]
    nlinarith [sq_nonneg b]
  by_cases hb0 : b = 0
  · subst hb0
    have ha_pos : 0 < a := by linarith
    have hlog2 : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [half_le_log_two]
    have hjs : Real.negMulLog (a / 2) - (Real.negMulLog a + Real.negMulLog 0) / 2 =
        (a / 2) * Real.log 2 := by
      simp only [Real.negMulLog_zero, add_zero]
      unfold Real.negMulLog
      rw [Real.log_div ha_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    rw [sub_zero, add_zero, hjs]
    nlinarith [sq_nonneg a]
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  set m := (a + b) / 2
  have hm_pos : 0 < m := by positivity
  set x := |a - b| / (a + b)
  have hx0 : 0 ≤ x := div_nonneg (abs_nonneg _) hab_pos.le
  have hx1 : x < 1 := by
    rw [div_lt_one hab_pos, abs_lt]
    constructor <;> linarith
  have hcore := js_core_aux hx0 hx1
  have h1px : 1 + x = (a + b + |a - b|) / (a + b) := by
    dsimp only [x]; field_simp [hab_pos.ne']
  have h1mx : 1 - x = (a + b - |a - b|) / (a + b) := by
    dsimp only [x]; field_simp [hab_pos.ne']
  have hpair :
      (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x) =
        (a / m) * Real.log (a / m) + (b / m) * Real.log (b / m) := by
    rcases le_total b a with hba | hab'
    · have habs : |a - b| = a - b := abs_of_nonneg (sub_nonneg.mpr hba)
      have h1 : 1 + x = a / m := by rw [h1px, habs]; dsimp only [m]; field_simp [hab_pos.ne']; ring
      have h2 : 1 - x = b / m := by rw [h1mx, habs]; dsimp only [m]; field_simp [hab_pos.ne']; ring
      rw [h1, h2]
    · have habs : |a - b| = b - a := by rw [abs_of_nonpos (sub_nonpos.mpr hab')]; ring
      have h1 : 1 + x = b / m := by rw [h1px, habs]; dsimp only [m]; field_simp [hab_pos.ne']; ring
      have h2 : 1 - x = a / m := by rw [h1mx, habs]; dsimp only [m]; field_simp [hab_pos.ne']; ring
      rw [h1, h2, add_comm]
  rw [hpair] at hcore
  have hjs :
      Real.negMulLog m - (Real.negMulLog a + Real.negMulLog b) / 2 =
        (m / 2) * ((a / m) * Real.log (a / m) + (b / m) * Real.log (b / m)) := by
    unfold Real.negMulLog
    rw [Real.log_div ha_pos.ne' hm_pos.ne', Real.log_div hb_pos.ne' hm_pos.ne']
    have h2m : a + b = 2 * m := by dsimp only [m]; ring
    field_simp [hm_pos.ne']
    have hmulm : m * (2 * Real.log m) = (a + b) * Real.log m := by
      calc m * (2 * Real.log m) = (2 * m) * Real.log m := by ring
        _ = (a + b) * Real.log m := by rw [h2m]
    linarith [hmulm]
  change (a - b) ^ 2 ≤ 4 * (a + b) * (Real.negMulLog m - (Real.negMulLog a + Real.negMulLog b) / 2)
  rw [hjs]
  have hmul := mul_le_mul_of_nonneg_left hcore (show 0 ≤ 4 * (a + b) * (m / 2) by positivity)
  have hlhs : 4 * (a + b) * (m / 2) * x ^ 2 = (a - b) ^ 2 := by
    dsimp only [x, m]
    rw [div_pow, sq_abs]
    field_simp [hab_pos.ne']
    ring
  nlinarith [hlhs, hmul]

private lemma tv_sq_le_eight_js {α : Type*} [DecidableEq α] (S : Finset α)
    (p₀ p₁ : α → ℝ)
    (hp₀ : ∀ z ∈ S, 0 ≤ p₀ z) (hp₁ : ∀ z ∈ S, 0 ≤ p₁ z)
    (hs₀ : ∑ z ∈ S, p₀ z = 1) (hs₁ : ∑ z ∈ S, p₁ z = 1) :
    (∑ z ∈ S, |p₀ z - p₁ z|) ^ 2 ≤
      8 * ∑ z ∈ S, (Real.negMulLog ((p₀ z + p₁ z) / 2) -
        (Real.negMulLog (p₀ z) + Real.negMulLog (p₁ z)) / 2) := by
  let js : α → ℝ := fun z =>
    Real.negMulLog ((p₀ z + p₁ z) / 2) - (Real.negMulLog (p₀ z) + Real.negMulLog (p₁ z)) / 2
  have hjs_nonneg : ∀ z ∈ S, 0 ≤ js z := by
    intro z hz
    have h1 := js_pointwise (hp₀ z hz) (hp₁ z hz)
    by_cases hsum : p₀ z + p₁ z = 0
    · have h0 : p₀ z = 0 := by linarith [hp₀ z hz, hp₁ z hz]
      have h1' : p₁ z = 0 := by linarith [hp₀ z hz, hp₁ z hz]
      simp [js, h0, h1']
    · have hpos : 0 < 4 * (p₀ z + p₁ z) := by
        have := lt_of_le_of_ne (add_nonneg (hp₀ z hz) (hp₁ z hz)) (Ne.symm hsum)
        linarith
      exact nonneg_of_mul_nonneg_right ((sq_nonneg (p₀ z - p₁ z)).trans h1) hpos
  have hterm : ∀ z ∈ S, |p₀ z - p₁ z| ≤ Real.sqrt (4 * (p₀ z + p₁ z)) * Real.sqrt (js z) := by
    intro z hz
    rw [← Real.sqrt_mul (by linarith [hp₀ z hz, hp₁ z hz])]
    rw [← Real.sqrt_sq (abs_nonneg (p₀ z - p₁ z)), sq_abs]
    exact Real.sqrt_le_sqrt (js_pointwise (hp₀ z hz) (hp₁ z hz))
  have hsum_le : ∑ z ∈ S, |p₀ z - p₁ z| ≤
      ∑ z ∈ S, Real.sqrt (4 * (p₀ z + p₁ z)) * Real.sqrt (js z) :=
    Finset.sum_le_sum hterm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun z => Real.sqrt (4 * (p₀ z + p₁ z))) (fun z => Real.sqrt (js z))
  have hsq1 : ∑ z ∈ S, Real.sqrt (4 * (p₀ z + p₁ z)) ^ 2 = 8 := by
    calc ∑ z ∈ S, Real.sqrt (4 * (p₀ z + p₁ z)) ^ 2
        = ∑ z ∈ S, 4 * (p₀ z + p₁ z) :=
          Finset.sum_congr rfl fun z hz => Real.sq_sqrt (by linarith [hp₀ z hz, hp₁ z hz])
      _ = 4 * ((∑ z ∈ S, p₀ z) + ∑ z ∈ S, p₁ z) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 8 := by rw [hs₀, hs₁]; ring
  have hsq2 : ∑ z ∈ S, Real.sqrt (js z) ^ 2 = ∑ z ∈ S, js z :=
    Finset.sum_congr rfl fun z hz => Real.sq_sqrt (hjs_nonneg z hz)
  have hnn : 0 ≤ ∑ z ∈ S, |p₀ z - p₁ z| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc (∑ z ∈ S, |p₀ z - p₁ z|) ^ 2
      ≤ (∑ z ∈ S, Real.sqrt (4 * (p₀ z + p₁ z)) * Real.sqrt (js z)) ^ 2 :=
        pow_le_pow_left₀ hnn hsum_le 2
    _ ≤ (∑ z ∈ S, Real.sqrt (4 * (p₀ z + p₁ z)) ^ 2) * (∑ z ∈ S, Real.sqrt (js z) ^ 2) := hcs
    _ = 8 * ∑ z ∈ S, js z := by rw [hsq1, hsq2]

private lemma finset_entropy_le_log_card {α : Type*} [DecidableEq α] (S : Finset α)
    (p : α → ℝ) (hp : ∀ z ∈ S, 0 ≤ p z) (hsum : ∑ z ∈ S, p z = 1) :
    ∑ z ∈ S, Real.negMulLog (p z) ≤ Real.log (S.card : ℝ) := by
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero.mp hS] at hsum
    simp at hsum
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
  have hconc := Real.concaveOn_negMulLog.le_map_sum
    (t := S) (w := fun _ => (1 : ℝ) / (S.card : ℝ)) (p := p)
    (fun _ _ => by positivity)
    (by simp [hScard_pos.ne'])
    (fun z hz => hp z hz)
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum, mul_one] at hconc
  have hrew : Real.negMulLog (1 / (S.card : ℝ)) = Real.log (S.card : ℝ) / (S.card : ℝ) := by
    simp only [Real.negMulLog, one_div, Real.log_inv]
    ring
  rw [hrew] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hScard_pos.le
  field_simp [hScard_pos.ne'] at hmul
  linarith

/-! ### Part 2: Double-sum Fubini helper for nonnegative functions -/

private lemma summable_of_tsum_ofReal_ne_top' {α : Type*} {f : α → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hne : (∑' a, ENNReal.ofReal (f a)) ≠ ⊤) :
    Summable f := by
  have hnn : Summable (fun a => Real.toNNReal (f a)) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    simpa only [ENNReal.ofReal] using hne
  exact (NNReal.summable_coe.mpr hnn).congr fun a => Real.coe_toNNReal (f a) (hf0 a)

private lemma summable_prod_nonneg {α β : Type*} (f : α → β → ℝ)
    (hf0 : ∀ a b, 0 ≤ f a b)
    (hrow : ∀ a, Summable (f a))
    (hcol : Summable (fun a => ∑' b, f a b)) :
    Summable (Function.uncurry f) := by
  refine summable_of_tsum_ofReal_ne_top' (f := Function.uncurry f) (fun p => hf0 p.1 p.2) ?_
  change (∑' p : α × β, ENNReal.ofReal (f p.1 p.2)) ≠ ⊤
  rw [ENNReal.tsum_prod']
  have h1 : ∀ a, ∑' b, ENNReal.ofReal (f a b) = ENNReal.ofReal (∑' b, f a b) :=
    fun a => (ENNReal.ofReal_tsum_of_nonneg (hf0 a) (hrow a)).symm
  simp_rw [h1]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => tsum_nonneg (hf0 a)) hcol]
  exact ENNReal.ofReal_ne_top

private lemma summable_tsum_right_of_prod {α β : Type*} {f : α → β → ℝ}
    (hf0 : ∀ a b, 0 ≤ f a b) (hf : Summable (Function.uncurry f)) :
    Summable (fun b => ∑' a, f a b) := by
  have hswap : Summable (fun p : β × α => f p.2 p.1) :=
    (Equiv.prodComm β α).summable_iff.mpr hf
  apply summable_of_tsum_ofReal_ne_top' (fun b => tsum_nonneg fun a => hf0 a b)
  have h1 : ∀ b, ENNReal.ofReal (∑' a, f a b) = ∑' a, ENNReal.ofReal (f a b) := fun b =>
    ENNReal.ofReal_tsum_of_nonneg (fun a => hf0 a b) (hf.comp_injective (Prod.mk_left_injective b))
  simp_rw [h1]
  have hprod : (∑' b : β, ∑' a : α, ENNReal.ofReal (f a b)) =
      ∑' p : β × α, ENNReal.ofReal (f p.2 p.1) :=
    (ENNReal.tsum_prod' (f := fun p : β × α => ENNReal.ofReal (f p.2 p.1))).symm
  rw [hprod, ← ENNReal.ofReal_tsum_of_nonneg (fun p : β × α => hf0 p.2 p.1) hswap]
  exact ENNReal.ofReal_ne_top

private lemma summable_tsum_left_of_prod {α β : Type*} {f : α → β → ℝ}
    (hf0 : ∀ a b, 0 ≤ f a b) (hf : Summable (Function.uncurry f)) :
    Summable (fun a => ∑' b, f a b) :=
  summable_tsum_right_of_prod (f := fun b a => f a b) (fun b a => hf0 a b)
    ((Equiv.prodComm β α).summable_iff.mpr hf)

private lemma tsum_sq_le_tsum_mul_sq {α : Type*} (p f : α → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hpS : Summable p) (hp1 : ∑' a, p a = 1)
    (hf0 : ∀ a, 0 ≤ f a) (M : ℝ) (hfM : ∀ a, f a ≤ M) :
    (∑' a, p a * f a) ^ 2 ≤ ∑' a, p a * (f a) ^ 2 := by
  have hM0 : 0 ≤ M := by
    by_cases hne : Nonempty α
    · exact le_trans (hf0 (Classical.arbitrary α)) (hfM (Classical.arbitrary α))
    · haveI : IsEmpty α := not_nonempty_iff.mp hne
      simp at hp1
  have hS1 : Summable (fun a => p a * f a) :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg (hp0 a) (hf0 a))
      (fun a => mul_le_mul_of_nonneg_left (hfM a) (hp0 a)) (hpS.mul_right M)
  have hS2 : Summable (fun a => p a * (f a) ^ 2) :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg (hp0 a) (sq_nonneg _))
      (fun a => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hf0 a) (hfM a) 2) (hp0 a))
      (hpS.mul_right (M ^ 2))
  set μf := ∑' a, p a * f a
  have hnonneg : 0 ≤ ∑' a, p a * (f a - μf) ^ 2 :=
    tsum_nonneg fun a => mul_nonneg (hp0 a) (sq_nonneg _)
  have hexpand : ∀ a, p a * (f a - μf) ^ 2 =
      p a * (f a) ^ 2 - 2 * μf * (p a * f a) + μf ^ 2 * p a := fun a => by ring
  simp_rw [hexpand] at hnonneg
  have hSlin : Summable (fun a => 2 * μf * (p a * f a)) := hS1.mul_left _
  have hSconst : Summable (fun a => μf ^ 2 * p a) := hpS.mul_left _
  rw [Summable.tsum_add (hS2.sub hSlin) hSconst, Summable.tsum_sub hS2 hSlin,
    tsum_mul_left, tsum_mul_left, hp1] at hnonneg
  change 0 ≤ (∑' a, p a * (f a) ^ 2) - 2 * μf * μf + μf ^ 2 * 1 at hnonneg
  linarith

/-! ### Part 3: Total variation distance and the Removal Lemma (`[DA]` Lemma 2.3) -/

private def walkTV {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (μ : ExpTailSymmetricLaw) (u : W9) (k : ℕ) : ℝ :=
  ∑' z : G, |convPow q μ k ((q u)⁻¹ * z) - convPow q μ k z|

private lemma convPow_nonneg' {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (μ : ExpTailSymmetricLaw) (k : ℕ) (z : G) :
    0 ≤ convPow q μ k z := by
  rw [convPow_eq_tsum_probN]
  exact tsum_nonneg fun w => by split_ifs; exact probN_nonneg μ k w; exact le_rfl

private lemma convPow_summable_and_tsum' {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (μ : ExpTailSymmetricLaw) (k : ℕ) :
    Summable (convPow q μ k) ∧ ∑' z : G, convPow q μ k z = 1 := by
  induction k with
  | zero =>
    constructor
    · exact summable_of_ne_finset_zero (s := {1}) fun z hz => by
        simp [convPow, show z ≠ 1 from by simpa using hz]
    · rw [tsum_eq_single (1 : G)]
      · simp [convPow]
      · intro z hz; simp [convPow, hz]
  | succ k ih =>
    let F : W9 → G → ℝ := fun γ z => μ.prob γ * convPow q μ k (z * (q γ)⁻¹)
    have hF0 : ∀ γ z, 0 ≤ F γ z := fun γ z => mul_nonneg (μ.pos γ).le (convPow_nonneg' q μ k _)
    have hF_row : ∀ γ, Summable (F γ) ∧ ∑' z : G, F γ z = μ.prob γ := by
      intro γ
      let e : G ≃ G := Equiv.mulRight (q γ)⁻¹
      have he : Summable (fun z : G => convPow q μ k (e z)) := e.summable_iff.mpr ih.1
      refine ⟨he.mul_left _, ?_⟩
      dsimp only [F]
      rw [tsum_mul_left]
      have hts : (∑' z : G, convPow q μ k (z * (q γ)⁻¹)) = ∑' z : G, convPow q μ k z :=
        e.tsum_eq (convPow q μ k)
      rw [hts, ih.2, mul_one]
    have hF_prod : Summable (Function.uncurry F) :=
      summable_prod_nonneg F hF0 (fun γ => (hF_row γ).1)
        (by simpa only [fun γ => (hF_row γ).2] using μ.summable_prob)
    have hcol : ∀ z : G, ∑' γ : W9, F γ z = convPow q μ (k + 1) z := fun _ => rfl
    have hsum : Summable (convPow q μ (k + 1)) := by
      simpa only [hcol] using summable_tsum_right_of_prod hF0 hF_prod
    refine ⟨hsum, ?_⟩
    calc ∑' z : G, convPow q μ (k + 1) z
        = ∑' z : G, ∑' γ : W9, F γ z := rfl
      _ = ∑' γ : W9, ∑' z : G, F γ z := Summable.tsum_comm hF_prod
      _ = ∑' γ : W9, μ.prob γ := by simp_rw [(hF_row _).2]
      _ = 1 := μ.tsum_prob

private lemma walkTV_summable {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (μ : ExpTailSymmetricLaw) (u : W9) (k : ℕ) :
    Summable (fun z : G => |convPow q μ k ((q u)⁻¹ * z) - convPow q μ k z|) := by
  have h1 := (convPow_summable_and_tsum' q μ k).1
  have h2 : Summable (fun z : G => convPow q μ k ((q u)⁻¹ * z)) :=
    (Equiv.mulLeft (q u)⁻¹).summable_iff.mpr h1
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun z => by
      calc |convPow q μ k ((q u)⁻¹ * z) - convPow q μ k z|
          ≤ |convPow q μ k ((q u)⁻¹ * z)| + |convPow q μ k z| := abs_sub _ _
        _ = convPow q μ k ((q u)⁻¹ * z) + convPow q μ k z := by
          rw [abs_of_nonneg (convPow_nonneg' q μ k _), abs_of_nonneg (convPow_nonneg' q μ k _)])
    (h2.add h1)

private lemma walkTV_nonneg {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (μ : ExpTailSymmetricLaw) (u : W9) (k : ℕ) :
    0 ≤ walkTV q μ u k :=
  tsum_nonneg fun _ => abs_nonneg _

private lemma walkTV_succ_le {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (μ : ExpTailSymmetricLaw) (u : W9) (k : ℕ) :
    walkTV q μ u (k + 1) ≤ walkTV q μ u k := by
  unfold walkTV
  have hstep : ∀ z : G,
      |convPow q μ (k + 1) ((q u)⁻¹ * z) - convPow q μ (k + 1) z| ≤
        ∑' γ : W9, μ.prob γ * |convPow q μ k ((q u)⁻¹ * (z * (q γ)⁻¹)) - convPow q μ k (z * (q γ)⁻¹)| := by
    intro z
    have h1 : Summable (fun γ : W9 => μ.prob γ * convPow q μ k (((q u)⁻¹ * z) * (q γ)⁻¹)) :=
      Summable.of_nonneg_of_le (fun γ => mul_nonneg (μ.pos γ).le (convPow_nonneg' q μ k _))
        (fun γ => mul_le_of_le_one_right (μ.pos γ).le (by
          calc convPow q μ k (((q u)⁻¹ * z) * (q γ)⁻¹)
              ≤ ∑' x : G, convPow q μ k x :=
                (convPow_summable_and_tsum' q μ k).1.le_tsum _ (fun _ _ => convPow_nonneg' q μ k _)
            _ = 1 := (convPow_summable_and_tsum' q μ k).2))
        μ.summable_prob
    have h2 : Summable (fun γ : W9 => μ.prob γ * convPow q μ k (z * (q γ)⁻¹)) :=
      Summable.of_nonneg_of_le (fun γ => mul_nonneg (μ.pos γ).le (convPow_nonneg' q μ k _))
        (fun γ => mul_le_of_le_one_right (μ.pos γ).le (by
          calc convPow q μ k (z * (q γ)⁻¹)
              ≤ ∑' x : G, convPow q μ k x :=
                (convPow_summable_and_tsum' q μ k).1.le_tsum _ (fun _ _ => convPow_nonneg' q μ k _)
            _ = 1 := (convPow_summable_and_tsum' q μ k).2))
        μ.summable_prob
    change |(∑' γ, μ.prob γ * convPow q μ k (((q u)⁻¹ * z) * (q γ)⁻¹)) -
      (∑' γ, μ.prob γ * convPow q μ k (z * (q γ)⁻¹))| ≤ _
    rw [← Summable.tsum_sub h1 h2]
    have hsub : ∀ γ : W9,
        μ.prob γ * convPow q μ k (((q u)⁻¹ * z) * (q γ)⁻¹) - μ.prob γ * convPow q μ k (z * (q γ)⁻¹) =
          μ.prob γ * (convPow q μ k ((q u)⁻¹ * (z * (q γ)⁻¹)) - convPow q μ k (z * (q γ)⁻¹)) := by
      intro γ; rw [mul_assoc, ← mul_sub]
    simp_rw [hsub]
    have habs_sum : Summable (fun γ : W9 => μ.prob γ * |convPow q μ k ((q u)⁻¹ * (z * (q γ)⁻¹)) - convPow q μ k (z * (q γ)⁻¹)|) :=
      Summable.of_nonneg_of_le (fun γ => mul_nonneg (μ.pos γ).le (abs_nonneg _))
        (fun γ => mul_le_mul_of_nonneg_left (by
          have b1 : convPow q μ k ((q u)⁻¹ * (z * (q γ)⁻¹)) ≤ 1 := by
            rw [← (convPow_summable_and_tsum' q μ k).2]
            exact (convPow_summable_and_tsum' q μ k).1.le_tsum _ (fun _ _ => convPow_nonneg' q μ k _)
          have b2 : convPow q μ k (z * (q γ)⁻¹) ≤ 1 := by
            rw [← (convPow_summable_and_tsum' q μ k).2]
            exact (convPow_summable_and_tsum' q μ k).1.le_tsum _ (fun _ _ => convPow_nonneg' q μ k _)
          rw [abs_le]; constructor <;> linarith [convPow_nonneg' q μ k ((q u)⁻¹ * (z * (q γ)⁻¹)), convPow_nonneg' q μ k (z * (q γ)⁻¹)])
          (μ.pos γ).le)
        (μ.summable_prob.mul_right 2)
    have hnorm := norm_tsum_le_tsum_norm (f := fun γ : W9 =>
      μ.prob γ * (convPow q μ k ((q u)⁻¹ * (z * (q γ)⁻¹)) - convPow q μ k (z * (q γ)⁻¹)))
      (by
        refine Summable.congr habs_sum fun γ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (μ.pos γ)])
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (μ.pos _)] using hnorm
  let A : W9 → G → ℝ := fun γ z =>
    μ.prob γ * |convPow q μ k ((q u)⁻¹ * (z * (q γ)⁻¹)) - convPow q μ k (z * (q γ)⁻¹)|
  have hA0 : ∀ γ z, 0 ≤ A γ z := fun γ z => mul_nonneg (μ.pos γ).le (abs_nonneg _)
  have hA_row : ∀ γ, Summable (A γ) ∧ ∑' z : G, A γ z = μ.prob γ * walkTV q μ u k := by
    intro γ
    let e : G ≃ G := Equiv.mulRight (q γ)⁻¹
    have he := e.summable_iff.mpr (walkTV_summable q μ u k)
    refine ⟨he.mul_left _, ?_⟩
    dsimp only [A]
    rw [tsum_mul_left]
    have hts : (∑' z : G, |convPow q μ k ((q u)⁻¹ * (z * (q γ)⁻¹)) - convPow q μ k (z * (q γ)⁻¹)|) =
        ∑' z : G, |convPow q μ k ((q u)⁻¹ * z) - convPow q μ k z| :=
      e.tsum_eq (fun z : G => |convPow q μ k ((q u)⁻¹ * z) - convPow q μ k z|)
    rw [hts]; rfl
  have hA_prod : Summable (Function.uncurry A) :=
    summable_prod_nonneg A hA0 (fun γ => (hA_row γ).1)
      (by simpa only [fun γ => (hA_row γ).2] using μ.summable_prob.mul_right _)
  calc ∑' z : G, |convPow q μ (k + 1) ((q u)⁻¹ * z) - convPow q μ (k + 1) z|
      ≤ ∑' z : G, ∑' γ : W9, A γ z :=
        (walkTV_summable q μ u (k + 1)).tsum_le_tsum hstep (summable_tsum_right_of_prod hA0 hA_prod)
    _ = ∑' γ : W9, ∑' z : G, A γ z := Summable.tsum_comm hA_prod
    _ = ∑' γ : W9, μ.prob γ * walkTV q μ u k := by simp_rw [(hA_row _).2]
    _ = walkTV q μ u k := by rw [tsum_mul_right, μ.tsum_prob, one_mul]

private lemma walkTV_antitone {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (μ : ExpTailSymmetricLaw) (u : W9) {m n : ℕ} (h : m ≤ n) :
    walkTV q μ u n ≤ walkTV q μ u m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (walkTV_succ_le q μ u _).trans ih

private lemma harmonic_eq_tsum_convPow {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (μ : ExpTailSymmetricLaw)
    (F : W9 → ℝ) (C : ℝ) (hC : ∀ x, |F x| ≤ C)
    (hF : IsWalkHarmonic (MonoidHom.id W9) μ F) :
    ∀ (k : ℕ) (x : W9),
      F x = ∑' w : Fin k → W9, probN μ k w * F (x * finWalkPos w k) := by
  intro k
  induction k with
  | zero =>
    intro x
    rw [tsum_fintype, Fintype.sum_unique]
    simp [probN, finWalkPos]
  | succ k ih =>
    intro x
    have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 1)
    have h1 := hF x
    change F x = ∑' γ : W9, μ.prob γ * F (x * γ) at h1
    rw [h1]
    have hstep : ∀ γ : W9, μ.prob γ * F (x * γ) =
        ∑' v : Fin k → W9, μ.prob γ * (probN μ k v * F (x * (γ * finWalkPos v k))) := by
      intro γ
      rw [ih (x * γ), ← tsum_mul_left]
      congr 1; ext v; rw [mul_assoc]
    simp_rw [hstep]
    let e : (Fin (k + 1) → W9) ≃ W9 × (Fin k → W9) :=
      { toFun := fun w => (w 0, Fin.tail w)
        invFun := fun p => Fin.cons (α := fun _ => W9) p.1 p.2
        left_inv := fun w => Fin.cons_self_tail w
        right_inv := fun ⟨a, v⟩ => Prod.ext rfl (by ext i; simp [Fin.tail]) }
    have hsum : Summable (fun p : W9 × (Fin k → W9) =>
        μ.prob p.1 * (probN μ k p.2 * F (x * (p.1 * finWalkPos p.2 k)))) := by
      refine Summable.of_norm_bounded (g := fun p : W9 × (Fin k → W9) =>
          μ.prob p.1 * (probN μ k p.2 * C)) ?_ ?_
      · exact μ.summable_prob.mul_of_nonneg ((probN_summable μ k).mul_right C)
          (fun γ => (μ.pos γ).le) (fun v => mul_nonneg (probN_nonneg μ k v) hC0)
      · intro p
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (μ.pos p.1),
          abs_of_nonneg (probN_nonneg μ k p.2)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC _) (probN_nonneg μ k p.2))
          (μ.pos p.1).le
    rw [← hsum.tsum_prod' (fun _ => hsum.comp_injective (Prod.mk_right_injective _))]
    rw [← e.tsum_eq]
    congr 1; ext w
    have hpos : finWalkPos w (k + 1) = w 0 * finWalkPos (Fin.tail w) k := by
      clear ih hstep hsum h1 hF hC hC0 x
      suffices h : ∀ (m : ℕ) (w : Fin (m + 1) → W9), finWalkPos w (m + 1) = w 0 * finWalkPos (Fin.tail w) m from h k w
      intro m
      induction m with
      | zero =>
        intro w
        change 1 * w 0 = w 0 * 1
        simp
      | succ m ihm =>
        intro w
        rw [finWalkPos_succ_last w, finWalkPos_succ_last (Fin.tail w)]
        have htail : (fun i : Fin m => Fin.tail w i.castSucc) = Fin.tail (fun i : Fin (m + 1) => w i.castSucc) := rfl
        rw [htail, ← mul_assoc, ihm (fun i : Fin (m + 1) => w i.castSucc)]
        rfl
    change μ.prob (w 0) * (probN μ k (Fin.tail w) * F (x * (w 0 * finWalkPos (Fin.tail w) k))) =
      probN μ (k + 1) w * F (x * finWalkPos w (k + 1))
    rw [← hpos, ← mul_assoc]
    congr 1
    exact (Fin.prod_univ_succ (fun t : Fin (k + 1) => μ.prob (w t))).symm

private lemma harmonic_diff_le_walkTV {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (μ : ExpTailSymmetricLaw)
    (F : W9 → ℝ) (C : ℝ) (hC : ∀ x, |F x| ≤ C)
    (hF : IsWalkHarmonic (MonoidHom.id W9) μ F)
    (hfac : ∀ x y : W9, q x = q y → F x = F y)
    (u x : W9) (k : ℕ) :
    |F (x * u) - F x| ≤ C * walkTV q μ u k := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 1)
  classical
  let φ : G → ℝ := fun z =>
    if h : ∃ y : W9, q y = z then F (x * Classical.choose h) else 0
  have hφ : ∀ y : W9, φ (q y) = F (x * y) := by
    intro y
    have hex : ∃ y' : W9, q y' = q y := ⟨y, rfl⟩
    simp only [φ, dif_pos hex]
    apply hfac
    rw [map_mul, map_mul, Classical.choose_spec hex]
  have hφC : ∀ z : G, |φ z| ≤ C := by
    intro z
    by_cases h : ∃ y : W9, q y = z
    · simp only [φ, dif_pos h]; exact hC _
    · simp only [φ, dif_neg h, abs_zero]; exact hC0
  have hFx : ∀ y : W9, F (x * y) = ∑' z : G, convPow q μ k ((q y)⁻¹ * z) * φ z := by
    intro y
    rw [harmonic_eq_tsum_convPow q μ F C hC hF k (x * y)]
    have hrew : ∀ w : Fin k → W9,
        probN μ k w * F (x * y * finWalkPos w k) = probN μ k w * φ (q y * q (finWalkPos w k)) := by
      intro w; rw [mul_assoc, ← map_mul, hφ]
    simp_rw [hrew]
    let H : (Fin k → W9) → G → ℝ := fun w z =>
      if q y * q (finWalkPos w k) = z then probN μ k w * φ z else 0
    let Hdom : (Fin k → W9) → G → ℝ := fun w z =>
      if q y * q (finWalkPos w k) = z then probN μ k w * C else 0
    have hHdom_prod : Summable (Function.uncurry Hdom) := by
      apply summable_prod_nonneg Hdom
      · intro w z; dsimp only [Hdom]; split_ifs; exact mul_nonneg (probN_nonneg μ k w) hC0; exact le_rfl
      · intro w
        exact summable_of_ne_finset_zero (s := {q y * q (finWalkPos w k)})
          fun z hz => if_neg (by intro h; apply hz; simpa using h.symm)
      · have hts : ∀ w : Fin k → W9, ∑' z : G, Hdom w z = probN μ k w * C := by
          intro w
          rw [tsum_eq_single (q y * q (finWalkPos w k))]
          · simp [Hdom]
          · intro z hz; simp [Hdom, Ne.symm hz]
        simp_rw [hts]
        exact (probN_summable μ k).mul_right C
    have hH_prod : Summable (Function.uncurry H) := by
      refine Summable.of_norm_bounded hHdom_prod fun ⟨w, z⟩ => ?_
      dsimp only [Function.uncurry, H, Hdom]
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (probN_nonneg μ k w)]
        exact mul_le_mul_of_nonneg_left (hφC z) (probN_nonneg μ k w)
      · simp
    have hrow : ∀ w : Fin k → W9, ∑' z : G, H w z = probN μ k w * φ (q y * q (finWalkPos w k)) := by
      intro w
      rw [tsum_eq_single (q y * q (finWalkPos w k))]
      · simp [H]
      · intro z hz; simp [H, Ne.symm hz]
    have hcol : ∀ z : G, ∑' w : Fin k → W9, H w z = convPow q μ k ((q y)⁻¹ * z) * φ z := by
      intro z
      rw [convPow_eq_tsum_probN, ← tsum_mul_right]
      congr 1; ext w
      dsimp only [H]
      have hiff : q y * q (finWalkPos w k) = z ↔ q (finWalkPos w k) = (q y)⁻¹ * z := by
        constructor
        · intro h; rw [← h, inv_mul_cancel_left]
        · intro h; rw [h, mul_inv_cancel_left]
      by_cases h : q y * q (finWalkPos w k) = z
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), zero_mul]
    calc ∑' w : Fin k → W9, probN μ k w * φ (q y * q (finWalkPos w k))
        = ∑' w : Fin k → W9, ∑' z : G, H w z := by simp_rw [hrow]
      _ = ∑' z : G, ∑' w : Fin k → W9, H w z := (Summable.tsum_comm hH_prod).symm
      _ = ∑' z : G, convPow q μ k ((q y)⁻¹ * z) * φ z := by simp_rw [hcol]
  have h1 := hFx u
  have h0 := hFx 1
  simp only [mul_one, map_one, inv_one, one_mul] at h0
  rw [h1, h0]
  have hS1 : Summable (fun z : G => convPow q μ k ((q u)⁻¹ * z) * φ z) :=
    Summable.of_norm_bounded (g := fun z : G => convPow q μ k ((q u)⁻¹ * z) * C)
      (((Equiv.mulLeft (q u)⁻¹).summable_iff.mpr (convPow_summable_and_tsum' q μ k).1).mul_right C)
      (fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (convPow_nonneg' q μ k _)]
        exact mul_le_mul_of_nonneg_left (hφC z) (convPow_nonneg' q μ k _))
  have hS0 : Summable (fun z : G => convPow q μ k z * φ z) :=
    Summable.of_norm_bounded (g := fun z : G => convPow q μ k z * C)
      ((convPow_summable_and_tsum' q μ k).1.mul_right C)
      (fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (convPow_nonneg' q μ k _)]
        exact mul_le_mul_of_nonneg_left (hφC z) (convPow_nonneg' q μ k _))
  rw [← Summable.tsum_sub hS1 hS0]
  simp_rw [← sub_mul]
  have hbound : Summable (fun z : G => |(convPow q μ k ((q u)⁻¹ * z) - convPow q μ k z) * φ z|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun z => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hφC z) (abs_nonneg _))
      ((walkTV_summable q μ u k).mul_right C)
  have hnorm : |∑' z : G, (convPow q μ k ((q u)⁻¹ * z) - convPow q μ k z) * φ z| ≤
      ∑' z : G, |(convPow q μ k ((q u)⁻¹ * z) - convPow q μ k z) * φ z| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (f := fun z : G => (convPow q μ k ((q u)⁻¹ * z) - convPow q μ k z) * φ z)
      (by simpa only [Real.norm_eq_abs] using hbound)
  calc |∑' z : G, (convPow q μ k ((q u)⁻¹ * z) - convPow q μ k z) * φ z|
      ≤ ∑' z : G, |(convPow q μ k ((q u)⁻¹ * z) - convPow q μ k z) * φ z| := hnorm
    _ ≤ ∑' z : G, |convPow q μ k ((q u)⁻¹ * z) - convPow q μ k z| * C :=
        hbound.tsum_le_tsum (fun z => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hφC z) (abs_nonneg _))
          ((walkTV_summable q μ u k).mul_right C)
    _ = C * walkTV q μ u k := by rw [tsum_mul_right, mul_comm]; rfl

/-! ### Part 4: Skeleton conditional distributions and `walks_remove_element` -/

private lemma finWalkPos_append {k m : ℕ} (a : Fin k → W9) (b : Fin m → W9) :
    finWalkPos (Fin.append a b) (k + m) = finWalkPos a k * finWalkPos b m := by
  induction m with
  | zero =>
    have h0 : finWalkPos b 0 = 1 := rfl
    rw [h0, mul_one]
    have hfun : ∀ t : ℕ, t ≤ k → finWalkPos (Fin.append a b) t = finWalkPos a t := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t iht =>
        have hlt1 : t < k + 0 := by omega
        have hlt2 : t < k := by omega
        rw [finWalkPos, finWalkPos]
        simp only [dif_pos hlt1, dif_pos hlt2, iht (by omega)]
        congr 1
        exact Fin.append_left a b ⟨t, hlt2⟩
    exact hfun k le_rfl
  | succ m ih =>
    have hcast : (fun i : Fin (k + m) => Fin.append a b i.castSucc) =
        Fin.append a (fun i : Fin m => b i.castSucc) := by
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [Fin.append, Fin.addCases, Fin.castSucc_castAdd]
      · simp [Fin.append, Fin.addCases, Fin.castSucc_natAdd]
    have hlast : Fin.append a b (Fin.last (k + m)) = b (Fin.last m) := by
      have : Fin.last (k + m) = Fin.natAdd k (Fin.last m) := by ext; simp
      rw [this, Fin.append_right]
    have hstep : finWalkPos (Fin.append a b) (k + (m + 1)) =
        finWalkPos (fun i : Fin (k + m) => Fin.append a b i.castSucc) (k + m) *
          Fin.append a b (Fin.last (k + m)) :=
      finWalkPos_succ_last (fun i : Fin ((k + m) + 1) => Fin.append a b i)
    rw [hstep, finWalkPos_succ_last b, hcast, hlast, ih, mul_assoc]

private def skelCondProb {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (u : W9) {n : ℕ} (s : Fin n → Option W9)
    {k : ℕ} (hk : k ≤ n) (σ : Fin k → ZMod 2) (z : G) : ℝ :=
  (∑ τ : Fin (n - k) → ZMod 2,
    if q (finWalkPos (fun t : Fin n =>
      skelStep u (s t) (Fin.append σ τ (t.cast (by omega)))) n) = z then (1 : ℝ) else 0) / (2 : ℝ) ^ (n - k)

private def skelSupport {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (u : W9) {n : ℕ} (s : Fin n → Option W9) : Finset G :=
  Finset.univ.image (fun ε : Fin n → ZMod 2 =>
    q (finWalkPos (fun t : Fin n => skelStep u (s t) (ε t)) n))

private lemma skelCondProb_nonneg {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (u : W9) {n : ℕ} (s : Fin n → Option W9)
    {k : ℕ} (hk : k ≤ n) (σ : Fin k → ZMod 2) (z : G) :
    0 ≤ skelCondProb q u s hk σ z := by
  unfold skelCondProb
  exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)

private lemma skelCondProb_eq_zero_of_not_mem {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (u : W9) {n : ℕ} (s : Fin n → Option W9)
    {k : ℕ} (hk : k ≤ n) (σ : Fin k → ZMod 2) {z : G} (hz : z ∉ skelSupport q u s) :
    skelCondProb q u s hk σ z = 0 := by
  unfold skelCondProb
  rw [Finset.sum_eq_zero]
  · simp
  · intro τ _
    rw [if_neg]
    intro heq
    apply hz
    exact Finset.mem_image.mpr ⟨fun t => Fin.append σ τ (t.cast (by omega)), Finset.mem_univ _, heq⟩

private lemma skelCondProb_sum_support {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (u : W9) {n : ℕ} (s : Fin n → Option W9)
    {k : ℕ} (hk : k ≤ n) (σ : Fin k → ZMod 2) :
    ∑ z ∈ skelSupport q u s, skelCondProb q u s hk σ z = 1 := by
  unfold skelCondProb
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner : ∀ τ : Fin (n - k) → ZMod 2,
      (∑ z ∈ skelSupport q u s,
        if q (finWalkPos (fun t : Fin n =>
          skelStep u (s t) (Fin.append σ τ (t.cast (by omega)))) n) = z then (1 : ℝ) else 0) = 1 := by
    intro τ
    rw [Finset.sum_ite_eq]
    have hmem : q (finWalkPos (fun t : Fin n =>
        skelStep u (s t) (Fin.append σ τ (t.cast (by omega)))) n) ∈ skelSupport q u s :=
      Finset.mem_image.mpr ⟨fun t => Fin.append σ τ (t.cast (by omega)), Finset.mem_univ _, rfl⟩
    simp [hmem]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (by positivity)

private lemma skelCondProb_avg_step {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (u : W9) {n : ℕ} (s : Fin n → Option W9)
    {k : ℕ} (hk : k < n) (σ : Fin k → ZMod 2) (z : G) :
    skelCondProb q u s hk.le σ z =
      (skelCondProb q u s hk (Fin.snoc σ 0) z + skelCondProb q u s hk (Fin.snoc σ 1) z) / 2 := by
  unfold skelCondProb
  set m := n - (k + 1)
  have hnk : n - k = m + 1 := by omega
  let e : (Fin (n - k) → ZMod 2) ≃ ZMod 2 × (Fin m → ZMod 2) :=
    { toFun := fun τ => (τ ⟨0, by omega⟩, fun j => τ ⟨j.val + 1, by omega⟩)
      invFun := fun p t =>
        if ht : t.val = 0 then p.1 else p.2 ⟨t.val - 1, by omega⟩
      left_inv := fun τ => by
        ext t
        by_cases ht : t.val = 0
        · simp only [dif_pos ht]; exact congrArg τ (Fin.ext ht.symm)
        · simp only [dif_neg ht]; exact congrArg τ (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨b, τ'⟩ => by
        refine Prod.ext (by simp) (by ext j; simp) }
  have hrew : ∀ (b : ZMod 2) (τ' : Fin m → ZMod 2) (t : Fin n),
      Fin.append σ (e.symm (b, τ')) (t.cast (by omega)) =
        Fin.append (Fin.snoc σ b) τ' (t.cast (by omega)) := by
    intro b τ' t
    by_cases h1 : t.val < k
    · have hL : t.cast (by omega : n = k + (n - k)) = Fin.castAdd (n - k) ⟨t.val, h1⟩ := by ext; rfl
      have hR : t.cast (by omega : n = (k + 1) + m) = Fin.castAdd m ⟨t.val, by omega⟩ := by ext; rfl
      rw [hL, hR, Fin.append_left, Fin.append_left]
      have hcs : (⟨t.val, by omega⟩ : Fin (k + 1)) = (⟨t.val, h1⟩ : Fin k).castSucc := rfl
      rw [hcs, Fin.snoc_castSucc]
    · by_cases h2 : t.val = k
      · have hL : t.cast (by omega : n = k + (n - k)) = Fin.natAdd k ⟨0, by omega⟩ := by ext; simp [h2]
        have hR : t.cast (by omega : n = (k + 1) + m) = Fin.castAdd m (Fin.last k) := by ext; simp [h2]
        rw [hL, hR, Fin.append_right, Fin.append_left, Fin.snoc_last]
        simp [e]
      · have h3 : k + 1 ≤ t.val := by omega
        have hL : t.cast (by omega : n = k + (n - k)) = Fin.natAdd k ⟨t.val - k, by omega⟩ := by ext; simp; omega
        have hR : t.cast (by omega : n = (k + 1) + m) = Fin.natAdd (k + 1) ⟨t.val - (k + 1), by omega⟩ := by ext; simp; omega
        rw [hL, hR, Fin.append_right, Fin.append_right]
        have hne : t.val - k ≠ 0 := by omega
        simp only [e, Equiv.coe_fn_symm_mk, dif_neg hne]
        exact congrArg τ' (Fin.ext (by dsimp; omega))
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_zmod2']
  simp_rw [hrew]
  have hpow : (2 : ℝ) ^ (n - k) = (2 : ℝ) ^ m * 2 := by rw [hnk, pow_succ]
  rw [hpow]
  ring

private def skelCondH {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (u : W9) {n : ℕ} (s : Fin n → Option W9)
    {k : ℕ} (hk : k ≤ n) (σ : Fin k → ZMod 2) : ℝ :=
  ∑ z ∈ skelSupport q u s, Real.negMulLog (skelCondProb q u s hk σ z)

private def skelAvgH {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (u : W9) {n : ℕ} (s : Fin n → Option W9)
    {k : ℕ} (hk : k ≤ n) : ℝ :=
  (∑ σ : Fin k → ZMod 2, skelCondH q u s hk σ) / (2 : ℝ) ^ k

private def skelStepTV {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (u : W9) {n : ℕ} (s : Fin n → Option W9)
    {k : ℕ} (hk : k < n) (σ : Fin k → ZMod 2) : ℝ :=
  ∑ z ∈ skelSupport q u s,
    |skelCondProb q u s hk (Fin.snoc σ 0) z - skelCondProb q u s hk (Fin.snoc σ 1) z|

private lemma skelAvgH_zero_le {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (u : W9) {n : ℕ} (s : Fin n → Option W9) :
    skelAvgH q u s (Nat.zero_le n) ≤ Real.log ((skelSupport q u s).card : ℝ) := by
  unfold skelAvgH skelCondH
  rw [Fintype.sum_unique, pow_zero, div_one]
  exact finset_entropy_le_log_card _ _
    (fun z _ => skelCondProb_nonneg q u s (Nat.zero_le n) _ z)
    (skelCondProb_sum_support q u s (Nat.zero_le n) _)

private lemma skelAvgH_last_eq_zero {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (u : W9) {n : ℕ} (s : Fin n → Option W9) :
    skelAvgH q u s (le_refl n) = 0 := by
  unfold skelAvgH
  rw [Finset.sum_eq_zero, zero_div]
  intro σ _
  unfold skelCondH
  apply Finset.sum_eq_zero
  intro z _
  unfold skelCondProb
  letI : Unique (Fin (n - n) → ZMod 2) :=
    ⟨⟨fun i => Fin.elim0 (i.cast (Nat.sub_self n))⟩, fun f => by ext i; exact Fin.elim0 (i.cast (Nat.sub_self n))⟩
  rw [Fintype.sum_unique]
  have hpow0 : (2 : ℝ) ^ (n - n) = 1 := by simp
  rw [hpow0, div_one]
  split_ifs
  · exact Real.negMulLog_one
  · exact Real.negMulLog_zero

private lemma skelAvgH_step_le {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (u : W9) {n : ℕ} (s : Fin n → Option W9)
    {k : ℕ} (hk : k < n) :
    (∑ σ : Fin k → ZMod 2, (skelStepTV q u s hk σ) ^ 2) / (2 : ℝ) ^ k ≤
      8 * (skelAvgH q u s hk.le - skelAvgH q u s hk) := by
  have hterm : ∀ σ : Fin k → ZMod 2,
      (skelStepTV q u s hk σ) ^ 2 ≤
        8 * (skelCondH q u s hk.le σ -
          (skelCondH q u s hk (Fin.snoc σ 0) + skelCondH q u s hk (Fin.snoc σ 1)) / 2) := by
    intro σ
    have hjs := tv_sq_le_eight_js (skelSupport q u s)
      (skelCondProb q u s hk (Fin.snoc σ 0))
      (skelCondProb q u s hk (Fin.snoc σ 1))
      (fun z _ => skelCondProb_nonneg q u s hk _ z)
      (fun z _ => skelCondProb_nonneg q u s hk _ z)
      (skelCondProb_sum_support q u s hk _)
      (skelCondProb_sum_support q u s hk _)
    have hrhs_eq :
        ∑ z ∈ skelSupport q u s,
          (Real.negMulLog ((skelCondProb q u s hk (Fin.snoc σ 0) z + skelCondProb q u s hk (Fin.snoc σ 1) z) / 2) -
            (Real.negMulLog (skelCondProb q u s hk (Fin.snoc σ 0) z) +
             Real.negMulLog (skelCondProb q u s hk (Fin.snoc σ 1) z)) / 2) =
        skelCondH q u s hk.le σ -
          (skelCondH q u s hk (Fin.snoc σ 0) + skelCondH q u s hk (Fin.snoc σ 1)) / 2 := by
      unfold skelCondH
      rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [skelCondProb_avg_step q u s hk σ z]
    rw [hrhs_eq] at hjs
    exact hjs
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun σ _ => hterm σ
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div] at hsum
  let e : (Fin (k + 1) → ZMod 2) ≃ (Fin k → ZMod 2) × ZMod 2 :=
    { toFun := fun τ => (fun i => τ i.castSucc, τ (Fin.last k))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun τ => by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      right_inv := fun ⟨σ, b⟩ => Prod.ext (by ext i; simp [Fin.snoc_castSucc]) (by simp [Fin.snoc_last]) }
  have hsnoc_sum : ∑ σ : Fin k → ZMod 2,
      (skelCondH q u s hk (Fin.snoc σ 0) + skelCondH q u s hk (Fin.snoc σ 1)) =
      ∑ τ : Fin (k + 1) → ZMod 2, skelCondH q u s hk τ := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact (sum_zmod2' (fun b : ZMod 2 => skelCondH q u s hk (Fin.snoc σ b))).symm
  rw [hsnoc_sum] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum (show 0 ≤ (2 : ℝ) ^ k by positivity)
  calc (∑ σ : Fin k → ZMod 2, (skelStepTV q u s hk σ) ^ 2) / (2 : ℝ) ^ k
      ≤ (8 * ((∑ σ : Fin k → ZMod 2, skelCondH q u s hk.le σ) -
          (∑ τ : Fin (k + 1) → ZMod 2, skelCondH q u s hk τ) / 2)) / (2 : ℝ) ^ k := hdiv
    _ = 8 * (skelAvgH q u s hk.le - skelAvgH q u s hk) := by
        unfold skelAvgH
        rw [pow_succ]
        ring

private lemma skel_telescope_bound {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (u : W9) {n : ℕ} (s : Fin n → Option W9) :
    ∑ k : Fin n, (∑ σ : Fin k.val → ZMod 2, (skelStepTV q u s k.isLt σ) ^ 2) / (2 : ℝ) ^ k.val ≤
      8 * Real.log ((skelSupport q u s).card : ℝ) := by
  have hstep : ∀ k : Fin n,
      (∑ σ : Fin k.val → ZMod 2, (skelStepTV q u s k.isLt σ) ^ 2) / (2 : ℝ) ^ k.val ≤
        8 * (skelAvgH q u s k.isLt.le - skelAvgH q u s k.isLt) :=
    fun k => skelAvgH_step_le q u s k.isLt
  calc ∑ k : Fin n, (∑ σ : Fin k.val → ZMod 2, (skelStepTV q u s k.isLt σ) ^ 2) / (2 : ℝ) ^ k.val
      ≤ ∑ k : Fin n, 8 * (skelAvgH q u s k.isLt.le - skelAvgH q u s k.isLt) :=
        Finset.sum_le_sum fun k _ => hstep k
    _ = 8 * ∑ k : Fin n, (skelAvgH q u s k.isLt.le - skelAvgH q u s k.isLt) := by
        rw [← Finset.mul_sum]
    _ = 8 * (skelAvgH q u s (Nat.zero_le n) - skelAvgH q u s (le_refl n)) := by
        congr 1
        let f : ℕ → ℝ := fun k => if hk : k ≤ n then skelAvgH q u s hk else 0
        have hrew : ∀ k : Fin n,
            skelAvgH q u s k.isLt.le - skelAvgH q u s k.isLt = f (k : ℕ) - f ((k : ℕ) + 1) := by
          intro k
          dsimp only [f]
          rw [dif_pos k.isLt.le, dif_pos (Nat.succ_le_of_lt k.isLt)]
        simp_rw [hrew]
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => f k - f (k + 1)) n]
        have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m, (f k - f (k + 1)) = f 0 - f m := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih]; ring
        rw [htel n]
        dsimp only [f]
        rw [dif_pos (Nat.zero_le n), dif_pos (le_refl n)]
    _ = 8 * skelAvgH q u s (Nat.zero_le n) := by rw [skelAvgH_last_eq_zero, sub_zero]
    _ ≤ 8 * Real.log ((skelSupport q u s).card : ℝ) :=
        mul_le_mul_of_nonneg_left (skelAvgH_zero_le q u s) (by norm_num)

private lemma tsum_prod_ge_single_mid {α β γ : Type*} (b₀ : β) (F : (α × β) × γ → ℝ)
    (hF0 : ∀ p, 0 ≤ F p) (hFS : Summable F) :
    (∑' a : α, ∑' c : γ, F ((a, b₀), c)) ≤ ∑' p : (α × β) × γ, F p := by
  rw [hFS.tsum_prod' (fun q => hFS.comp_injective (Prod.mk_right_injective q))]
  let G : α × β → ℝ := fun q => ∑' c : γ, F (q, c)
  have hGS : Summable G :=
    summable_tsum_left_of_prod (f := fun q c => F (q, c)) (fun q c => hF0 (q, c)) hFS
  rw [hGS.tsum_prod' (fun a => hGS.comp_injective (Prod.mk_right_injective a))]
  have hrow : ∀ a : α, Summable (fun b : β => G (a, b)) :=
    fun a => hGS.comp_injective (Prod.mk_right_injective a)
  have hcol : Summable (fun a : α => ∑' b : β, G (a, b)) :=
    summable_tsum_left_of_prod (f := fun a b => G (a, b))
      (fun a b => tsum_nonneg fun c => hF0 ((a, b), c)) hGS
  exact (hGS.comp_injective (Prod.mk_left_injective b₀)).tsum_le_tsum
    (fun a => (hrow a).le_tsum b₀ (fun b _ => tsum_nonneg fun c => hF0 ((a, b), c)))
    hcol

set_option maxHeartbeats 800000 in
private lemma skel_single_coord_lower {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (μ : ExpTailSymmetricLaw) (u : W9) (hu : u ≠ 1)
    {n : ℕ} (k : Fin n) :
    (2 * min (μ.prob 1) (μ.prob u)) * (walkTV q μ u n) ^ 2 ≤
      ∑' s : Fin n → Option W9, (∏ t : Fin n, skelLaw μ u (s t)) *
        ((∑ σ : Fin k.val → ZMod 2, (skelStepTV q u s k.isLt σ) ^ 2) / (2 : ℝ) ^ k.val) := by
  have hS_skel := skelLaw_summable_and_tsum μ u hu
  set m := n - (k.val + 1)
  have hkm : k.val + 1 + m = n := by omega
  let splitEquiv : (Fin n → Option W9) ≃
      ((Fin k.val → Option W9) × Option W9) × (Fin m → Option W9) :=
    { toFun := fun s =>
        ((fun i => s ⟨i.val, by omega⟩, s k), fun j => s ⟨k.val + 1 + j.val, by omega⟩)
      invFun := fun ⟨⟨pre, mid⟩, suf⟩ t =>
        if h1 : t.val < k.val then pre ⟨t.val, h1⟩
        else if h2 : t.val = k.val then mid
        else suf ⟨t.val - (k.val + 1), by omega⟩
      left_inv := fun s => by
        funext t
        by_cases h1 : t.val < k.val
        · simp only [dif_pos h1]
        · by_cases h2 : t.val = k.val
          · simp only [dif_neg h1, dif_pos h2]; exact congrArg s (Fin.ext h2.symm)
          · simp only [dif_neg h1, dif_neg h2]; exact congrArg s (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨⟨pre, mid⟩, suf⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · ext i; simp [i.isLt]
        · simp
        · ext j
          have h1 : ¬ (k.val + 1 + j.val < k.val) := by omega
          have h2 : ¬ (k.val + 1 + j.val = k.val) := by omega
          simp [h1, h2] }
  have hprod_split : ∀ s : Fin n → Option W9,
      (∏ t : Fin n, skelLaw μ u (s t)) =
        ((∏ i : Fin k.val, skelLaw μ u ((splitEquiv s).1.1 i)) *
          skelLaw μ u (splitEquiv s).1.2) *
          (∏ j : Fin m, skelLaw μ u ((splitEquiv s).2 j)) := by
    intro s
    let eFin : Fin n ≃ (Fin k.val ⊕ Unit) ⊕ Fin m :=
      { toFun := fun t =>
          if h1 : t.val < k.val then Sum.inl (Sum.inl ⟨t.val, h1⟩)
          else if h2 : t.val = k.val then Sum.inl (Sum.inr ())
          else Sum.inr ⟨t.val - (k.val + 1), by omega⟩
        invFun := fun x => match x with
          | Sum.inl (Sum.inl i) => ⟨i.val, by omega⟩
          | Sum.inl (Sum.inr ()) => k
          | Sum.inr j => ⟨k.val + 1 + j.val, by omega⟩
        left_inv := fun t => by
          ext; by_cases h1 : t.val < k.val
          · simp [h1]
          · by_cases h2 : t.val = k.val
            · simp [h1, h2]
            · simp [h1, h2]; omega
        right_inv := fun x => by
          rcases x with (i | ⟨⟩) | j
          · simp [i.isLt]
          · simp
          · have h1 : ¬ (k.val + 1 + j.val < k.val) := by omega
            have h2 : ¬ (k.val + 1 + j.val = k.val) := by omega
            simp [h1, h2] }
    rw [← eFin.symm.prod_comp]
    simp only [Fintype.prod_sum_type, Fintype.prod_unique]
    rfl
  have htv_le : ∀ (s : Fin n → Option W9) (σ : Fin k.val → ZMod 2),
      skelStepTV q u s k.isLt σ ≤ 2 := by
    intro s σ
    calc skelStepTV q u s k.isLt σ
        ≤ ∑ z ∈ skelSupport q u s,
            (skelCondProb q u s k.isLt (Fin.snoc σ 0) z +
              skelCondProb q u s k.isLt (Fin.snoc σ 1) z) := by
          refine Finset.sum_le_sum fun z _ => ?_
          calc |skelCondProb q u s k.isLt (Fin.snoc σ 0) z - skelCondProb q u s k.isLt (Fin.snoc σ 1) z|
              ≤ |skelCondProb q u s k.isLt (Fin.snoc σ 0) z| + |skelCondProb q u s k.isLt (Fin.snoc σ 1) z| :=
                abs_sub _ _
            _ = _ := by
              rw [abs_of_nonneg (skelCondProb_nonneg q u s k.isLt _ z),
                abs_of_nonneg (skelCondProb_nonneg q u s k.isLt _ z)]
      _ = 2 := by
          rw [Finset.sum_add_distrib, skelCondProb_sum_support, skelCondProb_sum_support]
          norm_num
  have hP_pre := summable_and_tsum_prod_law (skelLaw μ u) (skelLaw_nonneg μ u) hS_skel.1 hS_skel.2 k.val
  have hP_suf := summable_and_tsum_prod_law (skelLaw μ u) (skelLaw_nonneg μ u) hS_skel.1 hS_skel.2 m
  have hP_all := summable_and_tsum_prod_law (skelLaw μ u) (skelLaw_nonneg μ u) hS_skel.1 hS_skel.2 n
  have hcond_suf : ∀ (pre : Fin k.val → Option W9) (σ : Fin k.val → ZMod 2),
      walkTV q μ u n ≤
        ∑' suf : Fin m → Option W9, (∏ j : Fin m, skelLaw μ u (suf j)) *
          skelStepTV q u (splitEquiv.symm ((pre, none), suf)) k.isLt σ := by
    intro pre σ
    set xpre := finWalkPos (fun i : Fin k.val => skelStep u (pre i) (σ i)) k.val
    have hprob_avg : ∀ (b : ZMod 2) (z : G),
        ∑' suf : Fin m → Option W9, (∏ j : Fin m, skelLaw μ u (suf j)) *
          skelCondProb q u (splitEquiv.symm ((pre, none), suf)) k.isLt (Fin.snoc σ b) z =
        convPow q μ m ((q (xpre * (if b = 0 then 1 else u)))⁻¹ * z) := by
      intro b z
      rw [convPow_eq_tsum_probN]
      have hrew_f : ∀ w : Fin m → W9,
          (if q (finWalkPos w m) = (q (xpre * (if b = 0 then 1 else u)))⁻¹ * z then probN μ m w else 0) =
            probN μ m w * (if q (xpre * (if b = 0 then 1 else u) * finWalkPos w m) = z then (1 : ℝ) else 0) := by
        intro w
        have hiff : q (finWalkPos w m) = (q (xpre * (if b = 0 then 1 else u)))⁻¹ * z ↔
            q (xpre * (if b = 0 then 1 else u) * finWalkPos w m) = z := by
          rw [map_mul q (xpre * (if b = 0 then 1 else u)) (finWalkPos w m)]
          constructor
          · intro h; rw [h, mul_inv_cancel_left]
          · intro h; rw [← h, inv_mul_cancel_left]
        by_cases h : q (finWalkPos w m) = (q (xpre * (if b = 0 then 1 else u)))⁻¹ * z
        · rw [if_pos h, if_pos (hiff.mp h), mul_one]
        · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), mul_zero]
      simp_rw [hrew_f]
      rw [skelStep_law_fin μ u hu m
        (fun w => if q (xpre * (if b = 0 then 1 else u) * finWalkPos w m) = z then (1 : ℝ) else 0)
        (fun _ => by split_ifs <;> norm_num) 1 (fun _ => by split_ifs <;> norm_num)]
      congr 1; ext suf; congr 1
      unfold skelCondProb
      congr 1; refine Finset.sum_congr rfl fun τ _ => ?_
      have hwalk_eq :
          finWalkPos (fun t : Fin n =>
            skelStep u (splitEquiv.symm ((pre, none), suf) t)
              (Fin.append (Fin.snoc σ b) τ (t.cast hkm.symm))) n =
          xpre * (if b = 0 then 1 else u) *
            finWalkPos (fun j : Fin m => skelStep u (suf j) (τ j)) m := by
        let fpre : Fin (k.val + 1) → W9 :=
          Fin.snoc (fun i : Fin k.val => skelStep u (pre i) (σ i)) (if b = 0 then 1 else u)
        let fsuf : Fin m → W9 := fun j => skelStep u (suf j) (τ j)
        have hf_eq : (fun t : Fin n =>
            skelStep u (splitEquiv.symm ((pre, none), suf) t)
              (Fin.append (Fin.snoc σ b) τ (t.cast hkm.symm))) =
            fun t : Fin n => Fin.append fpre fsuf (t.cast hkm.symm) := by
          ext t
          by_cases h1 : t.val < k.val
          · have hL : t.cast hkm.symm = Fin.castAdd m ⟨t.val, by omega⟩ := Fin.ext rfl
            rw [hL, Fin.append_left, Fin.append_left]
            simp only [splitEquiv, Equiv.coe_fn_symm_mk, dif_pos h1, fpre]
            have hcs : (⟨t.val, by omega⟩ : Fin (k.val + 1)) = (⟨t.val, h1⟩ : Fin k.val).castSucc := rfl
            rw [hcs, Fin.snoc_castSucc, Fin.snoc_castSucc]
          · by_cases h2 : t.val = k.val
            · have hL : t.cast hkm.symm = Fin.castAdd m (Fin.last k.val) := Fin.ext (by simp [h2])
              rw [hL, Fin.append_left, Fin.append_left, Fin.snoc_last]
              simp only [splitEquiv, Equiv.coe_fn_symm_mk, dif_neg h1, dif_pos h2, fpre, Fin.snoc_last, skelStep]
            · have hL : t.cast hkm.symm =
                  Fin.natAdd (k.val + 1) ⟨t.val - (k.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hL, Fin.append_right, Fin.append_right]
              simp only [splitEquiv, Equiv.coe_fn_symm_mk, dif_neg h1, dif_neg h2, fsuf]
        rw [hf_eq]
        have hcast_walk :
            finWalkPos (fun t : Fin n => Fin.append fpre fsuf (t.cast hkm.symm)) n =
              finWalkPos (Fin.append fpre fsuf) ((k.val + 1) + m) := by
          have haux : ∀ r : ℕ, r ≤ n →
              finWalkPos (fun t : Fin n => Fin.append fpre fsuf (t.cast hkm.symm)) r =
              finWalkPos (Fin.append fpre fsuf) r := by
            intro r hr
            induction r with
            | zero => rfl
            | succ r ihr =>
              have hr1 : r < n := by omega
              have hr2 : r < (k.val + 1) + m := by omega
              simp only [finWalkPos, dif_pos hr1, dif_pos hr2, ihr (by omega)]
              rfl
          exact (haux n le_rfl).trans (congrArg (finWalkPos (Fin.append fpre fsuf)) hkm.symm)
        rw [hcast_walk, finWalkPos_append]
        congr 1
        rw [finWalkPos_succ_last]
        simp only [fpre, Fin.snoc_last]
        congr 1
        have : (fun i : Fin k.val => Fin.snoc (α := fun _ => W9) (fun i : Fin k.val => skelStep u (pre i) (σ i))
            (if b = 0 then 1 else u) i.castSucc) = fun i : Fin k.val => skelStep u (pre i) (σ i) := by
          ext i; simp [Fin.snoc_castSucc]
        rw [this]
      rw [hwalk_eq]
    have htv_m : walkTV q μ u n ≤ walkTV q μ u m := walkTV_antitone q μ u (by omega)
    refine htv_m.trans ?_
    unfold walkTV
    let eshift : G ≃ G := Equiv.mulLeft (q xpre)⁻¹
    rw [← eshift.tsum_eq (fun z : G => |convPow q μ m ((q u)⁻¹ * z) - convPow q μ m z|)]
    let diffTerm : (Fin m → Option W9) → G → ℝ := fun suf z =>
      (∏ j : Fin m, skelLaw μ u (suf j)) *
        |skelCondProb q u (splitEquiv.symm ((pre, none), suf)) k.isLt (Fin.snoc σ 0) z -
         skelCondProb q u (splitEquiv.symm ((pre, none), suf)) k.isLt (Fin.snoc σ 1) z|
    have hdiff_row : ∀ suf : Fin m → Option W9,
        Summable (diffTerm suf) ∧
        ∑' z : G, diffTerm suf z =
          (∏ j : Fin m, skelLaw μ u (suf j)) *
            skelStepTV q u (splitEquiv.symm ((pre, none), suf)) k.isLt σ := by
      intro suf
      set s' := splitEquiv.symm ((pre, none), suf)
      have hzero : ∀ z ∉ skelSupport q u s', diffTerm suf z = 0 := by
        intro z hz
        dsimp only [diffTerm]
        rw [skelCondProb_eq_zero_of_not_mem q u s' k.isLt _ hz,
          skelCondProb_eq_zero_of_not_mem q u s' k.isLt _ hz, sub_self, abs_zero, mul_zero]
      refine ⟨summable_of_ne_finset_zero (s := skelSupport q u s') hzero, ?_⟩
      rw [tsum_eq_sum hzero]
      dsimp only [diffTerm, skelStepTV]
      rw [← Finset.mul_sum]
    have hdiff_prod : Summable (Function.uncurry diffTerm) := by
      apply summable_prod_nonneg diffTerm
      · intro suf z; exact mul_nonneg (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _) (abs_nonneg _)
      · intro suf; exact (hdiff_row suf).1
      · simp_rw [(hdiff_row _).2]
        exact Summable.of_nonneg_of_le
          (fun suf => mul_nonneg (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _))
          (fun suf => mul_le_mul_of_nonneg_left (htv_le _ σ)
            (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _))
          (hP_suf.1.mul_right 2)
    have hterm_z : ∀ z : G,
        |convPow q μ m ((q u)⁻¹ * ((q xpre)⁻¹ * z)) - convPow q μ m ((q xpre)⁻¹ * z)| ≤
          ∑' suf : Fin m → Option W9, diffTerm suf z := by
      intro z
      have h0 := hprob_avg 0 z
      have h1 := hprob_avg 1 z
      simp only [↓reduceIte, mul_one] at h0
      have h1ne : (1 : ZMod 2) ≠ 0 := by decide
      simp only [if_neg h1ne, map_mul, mul_inv_rev, mul_assoc] at h1
      rw [← h0, ← h1, abs_sub_comm]
      have hS0 : Summable (fun suf : Fin m → Option W9 => (∏ j : Fin m, skelLaw μ u (suf j)) *
          skelCondProb q u (splitEquiv.symm ((pre, none), suf)) k.isLt (Fin.snoc σ 0) z) :=
        Summable.of_nonneg_of_le
          (fun suf => mul_nonneg (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _) (skelCondProb_nonneg _ _ _ _ _ _))
          (fun suf => mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _) (by
            by_cases hz : z ∈ skelSupport q u (splitEquiv.symm ((pre, none), suf))
            · calc skelCondProb _ _ _ _ _ z
                  ≤ ∑ y ∈ skelSupport q u _, skelCondProb _ _ _ _ _ y :=
                    Finset.single_le_sum (fun y _ => skelCondProb_nonneg _ _ _ _ _ y) hz
                _ = 1 := skelCondProb_sum_support _ _ _ _ _
            · rw [skelCondProb_eq_zero_of_not_mem _ _ _ _ _ hz]; norm_num))
          hP_suf.1
      have hS1 : Summable (fun suf : Fin m → Option W9 => (∏ j : Fin m, skelLaw μ u (suf j)) *
          skelCondProb q u (splitEquiv.symm ((pre, none), suf)) k.isLt (Fin.snoc σ 1) z) :=
        Summable.of_nonneg_of_le
          (fun suf => mul_nonneg (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _) (skelCondProb_nonneg _ _ _ _ _ _))
          (fun suf => mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _) (by
            by_cases hz : z ∈ skelSupport q u (splitEquiv.symm ((pre, none), suf))
            · calc skelCondProb _ _ _ _ _ z
                  ≤ ∑ y ∈ skelSupport q u _, skelCondProb _ _ _ _ _ y :=
                    Finset.single_le_sum (fun y _ => skelCondProb_nonneg _ _ _ _ _ y) hz
                _ = 1 := skelCondProb_sum_support _ _ _ _ _
            · rw [skelCondProb_eq_zero_of_not_mem _ _ _ _ _ hz]; norm_num))
          hP_suf.1
      rw [← Summable.tsum_sub hS0 hS1]
      simp_rw [← mul_sub]
      have hnorm := norm_tsum_le_tsum_norm (f := fun suf : Fin m → Option W9 =>
        (∏ j : Fin m, skelLaw μ u (suf j)) *
          (skelCondProb q u (splitEquiv.symm ((pre, none), suf)) k.isLt (Fin.snoc σ 0) z -
           skelCondProb q u (splitEquiv.symm ((pre, none), suf)) k.isLt (Fin.snoc σ 1) z))
        (by
          refine Summable.congr (hdiff_prod.comp_injective (Prod.mk_left_injective z)) fun suf => ?_
          dsimp only [Function.uncurry, diffTerm]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _)]
          rfl)
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _)] using hnorm
    have hlhs_sum : Summable (fun z : G =>
        |convPow q μ m ((q u)⁻¹ * ((q xpre)⁻¹ * z)) - convPow q μ m ((q xpre)⁻¹ * z)|) :=
      eshift.summable_iff.mpr (walkTV_summable q μ u m)
    calc ∑' z : G, |convPow q μ m ((q u)⁻¹ * ((q xpre)⁻¹ * z)) - convPow q μ m ((q xpre)⁻¹ * z)|
        ≤ ∑' z : G, ∑' suf : Fin m → Option W9, diffTerm suf z :=
          hlhs_sum.tsum_le_tsum hterm_z
            (summable_tsum_right_of_prod (fun suf z => mul_nonneg (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _) (abs_nonneg _)) hdiff_prod)
      _ = ∑' suf : Fin m → Option W9, ∑' z : G, diffTerm suf z :=
            Summable.tsum_comm hdiff_prod
      _ = ∑' suf : Fin m → Option W9, (∏ j : Fin m, skelLaw μ u (suf j)) *
            skelStepTV q u (splitEquiv.symm ((pre, none), suf)) k.isLt σ := by simp_rw [(hdiff_row _).2]
  have hcond_sq : ∀ (pre : Fin k.val → Option W9) (σ : Fin k.val → ZMod 2),
      (walkTV q μ u n) ^ 2 ≤
        ∑' suf : Fin m → Option W9, (∏ j : Fin m, skelLaw μ u (suf j)) *
          (skelStepTV q u (splitEquiv.symm ((pre, none), suf)) k.isLt σ) ^ 2 := by
    intro pre σ
    calc (walkTV q μ u n) ^ 2
        ≤ (∑' suf : Fin m → Option W9, (∏ j : Fin m, skelLaw μ u (suf j)) *
            skelStepTV q u (splitEquiv.symm ((pre, none), suf)) k.isLt σ) ^ 2 :=
          pow_le_pow_left₀ (walkTV_nonneg q μ u n) (hcond_suf pre σ) 2
      _ ≤ ∑' suf : Fin m → Option W9, (∏ j : Fin m, skelLaw μ u (suf j)) *
            (skelStepTV q u (splitEquiv.symm ((pre, none), suf)) k.isLt σ) ^ 2 :=
          tsum_sq_le_tsum_mul_sq _ _
            (fun _ => Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _) hP_suf.1 hP_suf.2
            (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) 2 (fun _ => htv_le _ σ)
  have havg_pre : ∀ pre : Fin k.val → Option W9,
      (walkTV q μ u n) ^ 2 ≤
        ∑' suf : Fin m → Option W9, (∏ j : Fin m, skelLaw μ u (suf j)) *
          ((∑ σ : Fin k.val → ZMod 2,
            (skelStepTV q u (splitEquiv.symm ((pre, none), suf)) k.isLt σ) ^ 2) / (2 : ℝ) ^ k.val) := by
    intro pre
    have hsum_σ : (2 : ℝ) ^ k.val * (walkTV q μ u n) ^ 2 ≤
        ∑ σ : Fin k.val → ZMod 2, ∑' suf : Fin m → Option W9, (∏ j : Fin m, skelLaw μ u (suf j)) *
          (skelStepTV q u (splitEquiv.symm ((pre, none), suf)) k.isLt σ) ^ 2 := by
      have hcard : (∑ _σ : Fin k.val → ZMod 2, (walkTV q μ u n) ^ 2) = (2 : ℝ) ^ k.val * (walkTV q μ u n) ^ 2 := by
        simp [Fintype.card_fun, ZMod.card]
      rw [← hcard]
      exact Finset.sum_le_sum fun σ _ => hcond_sq pre σ
    have hswap : (∑ σ : Fin k.val → ZMod 2, ∑' suf : Fin m → Option W9, (∏ j : Fin m, skelLaw μ u (suf j)) *
          (skelStepTV q u (splitEquiv.symm ((pre, none), suf)) k.isLt σ) ^ 2) =
        ∑' suf : Fin m → Option W9, (∏ j : Fin m, skelLaw μ u (suf j)) *
          (∑ σ : Fin k.val → ZMod 2,
            (skelStepTV q u (splitEquiv.symm ((pre, none), suf)) k.isLt σ) ^ 2) := by
      rw [← Summable.tsum_finsetSum (fun σ _ => Summable.of_nonneg_of_le
        (fun _ => mul_nonneg (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _) (sq_nonneg _))
        (fun _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (htv_le _ σ) 2)
          (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _))
        (hP_suf.1.mul_right ((2 : ℝ) ^ 2)))]
      congr 1; ext suf; rw [← Finset.mul_sum]
    rw [hswap] at hsum_σ
    have hdiv := div_le_div_of_nonneg_right hsum_σ (show 0 ≤ (2 : ℝ) ^ k.val by positivity)
    rw [mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ k.val ≠ 0), ← tsum_div_const] at hdiv
    simpa only [mul_div_assoc] using hdiv
  let Gfun : (Fin n → Option W9) → ℝ := fun s =>
    (∑ σ : Fin k.val → ZMod 2, (skelStepTV q u s k.isLt σ) ^ 2) / (2 : ℝ) ^ k.val
  have hG0 : ∀ s, 0 ≤ Gfun s := fun s => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hG4 : ∀ s, Gfun s ≤ 4 := by
    intro s
    unfold Gfun
    rw [div_le_iff₀ (by positivity)]
    calc ∑ σ : Fin k.val → ZMod 2, (skelStepTV q u s k.isLt σ) ^ 2
        ≤ ∑ _σ : Fin k.val → ZMod 2, (4 : ℝ) := Finset.sum_le_sum fun σ _ => by
          have := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (htv_le s σ) 2
          linarith
      _ = 4 * (2 : ℝ) ^ k.val := by simp [Fintype.card_fun, ZMod.card]; ring
  have hsplit_summ : Summable (fun s : Fin n → Option W9 =>
      (∏ t : Fin n, skelLaw μ u (s t)) * Gfun s) :=
    Summable.of_nonneg_of_le (fun s => mul_nonneg (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _) (hG0 s))
      (fun s => mul_le_mul_of_nonneg_left (hG4 s) (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _))
      (hP_all.1.mul_right 4)
  let Fbig : ((Fin k.val → Option W9) × Option W9) × (Fin m → Option W9) → ℝ := fun p =>
    (∏ t : Fin n, skelLaw μ u (splitEquiv.symm p t)) * Gfun (splitEquiv.symm p)
  have hFbig0 : ∀ p, 0 ≤ Fbig p := fun p =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _) (hG0 _)
  have hFbigS : Summable Fbig := splitEquiv.symm.summable_iff.mpr hsplit_summ
  rw [← splitEquiv.symm.tsum_eq]
  change (2 * min (μ.prob 1) (μ.prob u)) * (walkTV q μ u n) ^ 2 ≤ ∑' p, Fbig p
  refine le_trans ?_ (tsum_prod_ge_single_mid none Fbig hFbig0 hFbigS)
  have hlhs_eq : (2 * min (μ.prob 1) (μ.prob u)) * (walkTV q μ u n) ^ 2 =
      ∑' pre : Fin k.val → Option W9,
        ((∏ i : Fin k.val, skelLaw μ u (pre i)) * skelLaw μ u none) * (walkTV q μ u n) ^ 2 := by
    simp_rw [mul_assoc, tsum_mul_right, hP_pre.2, one_mul]
    simp only [skelLaw]
    ring
  rw [hlhs_eq]
  have hcol_none : Summable (fun pre : Fin k.val → Option W9 => ∑' suf : Fin m → Option W9, Fbig ((pre, none), suf)) := by
    have h1 := summable_tsum_left_of_prod (f := fun q1 suf => Fbig (q1, suf)) (fun q1 suf => hFbig0 (q1, suf)) hFbigS
    exact h1.comp_injective (Prod.mk_left_injective none)
  refine ((hP_pre.1.mul_right _).mul_right _).tsum_le_tsum (fun pre => ?_) hcol_none
  have hfactor : ∀ suf : Fin m → Option W9,
      Fbig ((pre, none), suf) =
        ((∏ i : Fin k.val, skelLaw μ u (pre i)) * skelLaw μ u none) *
          ((∏ j : Fin m, skelLaw μ u (suf j)) * Gfun (splitEquiv.symm ((pre, none), suf))) := by
    intro suf
    dsimp only [Fbig]
    have hp := hprod_split (splitEquiv.symm ((pre, none), suf))
    rw [Equiv.apply_symm_apply] at hp
    rw [hp, mul_assoc]
  simp_rw [hfactor, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (havg_pre pre)
    (mul_nonneg (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _) (skelLaw_nonneg μ u none))

/-- D'Ambrosio's removal lemma (`[DA]` Lemma 2.3): if a bounded `μ`-harmonic function `F` on `W9`
factors through `q : W9 →* G` and the log-cardinality of the reachable endpoints under flipping
`1 ↔ u` has sublinear expectation under `pathMeasure μ`, then `F (x * u) = F x` for all `x`. -/
theorem walks_remove_element {G : Type} [Group G] [DecidableEq G]
    (q : W9 →* G) (μ : ExpTailSymmetricLaw)
    (F : W9 → ℝ) (C : ℝ) (hC : ∀ x, |F x| ≤ C)
    (hF : IsWalkHarmonic (MonoidHom.id W9) μ F)
    (hfac : ∀ x y : W9, q x = q y → F x = F y)
    (u : W9)
    (B : ∀ n : ℕ, (Fin n → W9) → ℝ)
    (hB0 : ∀ n w, 0 ≤ B n w)
    (hB_bdd : ∀ n, ∃ M : ℝ, ∀ w, B n w ≤ M)
    (hB_card : ∀ n (w : Fin n → W9), ∃ S : Finset G,
      (∀ v : Fin n → W9,
        (∀ t : Fin n, v t = w t ∨ (w t = 1 ∧ v t = u) ∨ (w t = u ∧ v t = 1)) →
        q (finWalkPos v n) ∈ S) ∧
      Real.log (S.card : ℝ) ≤ B n w)
    (hB_lim : Tendsto (fun n : ℕ =>
      (∫ ω, B n (fun t : Fin n => ω t.val) ∂(pathMeasure μ)) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ x : W9, F (x * u) = F x := by
  by_cases hu : u = 1
  · subst hu; intro x; simp
  set p := min (μ.prob 1) (μ.prob u)
  have hp : 0 < p := lt_min (μ.pos 1) (μ.pos u)
  have hS_skel := skelLaw_summable_and_tsum μ u hu
  have htv_bound : ∀ n : ℕ, 1 ≤ n →
      (walkTV q μ u n) ^ 2 ≤
        (4 / p) * ((∫ ω, B n (fun t : Fin n => ω t.val) ∂(pathMeasure μ)) / (n : ℝ)) := by
    intro n hn
    obtain ⟨M, hM⟩ := hB_bdd n
    have hP_all := summable_and_tsum_prod_law (skelLaw μ u) (skelLaw_nonneg μ u) hS_skel.1 hS_skel.2 n
    have hG_sum : ∀ k : Fin n, Summable (fun s : Fin n → Option W9 =>
        (∏ t : Fin n, skelLaw μ u (s t)) *
          ((∑ σ : Fin k.val → ZMod 2, (skelStepTV q u s k.isLt σ) ^ 2) / (2 : ℝ) ^ k.val)) := by
      intro k
      refine Summable.of_nonneg_of_le
        (fun s => mul_nonneg (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _)
          (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
        (fun s => mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _))
        (hP_all.1.mul_right 4)
      rw [div_le_iff₀ (by positivity)]
      calc ∑ σ : Fin k.val → ZMod 2, (skelStepTV q u s k.isLt σ) ^ 2
          ≤ ∑ _σ : Fin k.val → ZMod 2, (4 : ℝ) := Finset.sum_le_sum fun σ _ => by
            have htv2 : skelStepTV q u s k.isLt σ ≤ 2 := by
              calc skelStepTV q u s k.isLt σ
                  ≤ ∑ z ∈ skelSupport q u s,
                      (skelCondProb q u s k.isLt (Fin.snoc σ 0) z +
                        skelCondProb q u s k.isLt (Fin.snoc σ 1) z) :=
                    Finset.sum_le_sum fun z _ => by
                      calc |skelCondProb q u s k.isLt (Fin.snoc σ 0) z - skelCondProb q u s k.isLt (Fin.snoc σ 1) z|
                          ≤ |skelCondProb q u s k.isLt (Fin.snoc σ 0) z| + |skelCondProb q u s k.isLt (Fin.snoc σ 1) z| :=
                            abs_sub _ _
                        _ = _ := by
                          rw [abs_of_nonneg (skelCondProb_nonneg _ _ _ _ _ _),
                            abs_of_nonneg (skelCondProb_nonneg _ _ _ _ _ _)]
                _ = 2 := by rw [Finset.sum_add_distrib, skelCondProb_sum_support, skelCondProb_sum_support]; norm_num
            have := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) htv2 2
            linarith
        _ = 4 * (2 : ℝ) ^ k.val := by simp [Fintype.card_fun, ZMod.card]; ring
    have hlog_le_avg : ∀ s : Fin n → Option W9,
        Real.log ((skelSupport q u s).card : ℝ) ≤
          (∑ ε : Fin n → ZMod 2, B n (fun t => skelStep u (s t) (ε t))) / (2 : ℝ) ^ n := by
      intro s
      have hpoint : ∀ ε : Fin n → ZMod 2,
          Real.log ((skelSupport q u s).card : ℝ) ≤ B n (fun t => skelStep u (s t) (ε t)) := by
        intro ε
        let w : Fin n → W9 := fun t => skelStep u (s t) (ε t)
        obtain ⟨S, hS_mem, hS_log⟩ := hB_card n w
        have hsub : skelSupport q u s ⊆ S := by
          intro z hz
          obtain ⟨ε', _, rfl⟩ := Finset.mem_image.mp hz
          apply hS_mem
          intro t
          cases hst : s t with
          | some γ => left; simp [w, hst, skelStep]
          | none =>
            rcases zmod2_eq_zero_or_one (ε t) with h0 | h1 <;>
            rcases zmod2_eq_zero_or_one (ε' t) with h0' | h1'
            · left; simp [w, hst, h0, h0', skelStep]
            · right; left; simp [w, hst, h0, h1', skelStep]
            · right; right; simp [w, hst, h1, h0', skelStep]
            · left; simp [w, hst, h1, h1', skelStep]
        have hcard_pos : (0 : ℝ) < ((skelSupport q u s).card : ℝ) := by
          refine Nat.cast_pos.mpr (Finset.card_pos.mpr ?_)
          exact ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
        have hcard_le : ((skelSupport q u s).card : ℝ) ≤ (S.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        exact (Real.log_le_log hcard_pos hcard_le).trans hS_log
      rw [le_div_iff₀ (by positivity)]
      calc Real.log ((skelSupport q u s).card : ℝ) * (2 : ℝ) ^ n
          = ∑ _ε : Fin n → ZMod 2, Real.log ((skelSupport q u s).card : ℝ) := by
            simp [Fintype.card_fun, ZMod.card, mul_comm]
        _ ≤ ∑ ε : Fin n → ZMod 2, B n (fun t => skelStep u (s t) (ε t)) :=
            Finset.sum_le_sum fun ε _ => hpoint ε
    have hM0 : 0 ≤ M := le_trans (hB0 n (fun _ => 1)) (hM (fun _ => 1))
    have hB_skel_sum : Summable (fun s : Fin n → Option W9 =>
        (∏ t : Fin n, skelLaw μ u (s t)) *
          ((∑ ε : Fin n → ZMod 2, B n (fun t => skelStep u (s t) (ε t))) / (2 : ℝ) ^ n)) :=
      Summable.of_nonneg_of_le
        (fun s => mul_nonneg (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _)
          (div_nonneg (Finset.sum_nonneg fun _ _ => hB0 n _) (by positivity)))
        (fun s => mul_le_mul_of_nonneg_left (by
          rw [div_le_iff₀ (by positivity)]
          calc ∑ ε : Fin n → ZMod 2, B n (fun t => skelStep u (s t) (ε t))
              ≤ ∑ _ε : Fin n → ZMod 2, M := Finset.sum_le_sum fun _ _ => hM _
            _ = M * (2 : ℝ) ^ n := by simp [Fintype.card_fun, ZMod.card, mul_comm])
          (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _))
        (hP_all.1.mul_right M)
    have hchain : (n : ℝ) * ((2 * p) * (walkTV q μ u n) ^ 2) ≤
        8 * ∫ ω, B n (fun t : Fin n => ω t.val) ∂(pathMeasure μ) := by
      calc (n : ℝ) * ((2 * p) * (walkTV q μ u n) ^ 2)
          = ∑ _k : Fin n, (2 * p) * (walkTV q μ u n) ^ 2 := by simp
        _ ≤ ∑ k : Fin n, ∑' s : Fin n → Option W9, (∏ t : Fin n, skelLaw μ u (s t)) *
              ((∑ σ : Fin k.val → ZMod 2, (skelStepTV q u s k.isLt σ) ^ 2) / (2 : ℝ) ^ k.val) :=
            Finset.sum_le_sum fun k _ => skel_single_coord_lower q μ u hu k
        _ = ∑' s : Fin n → Option W9, (∏ t : Fin n, skelLaw μ u (s t)) *
              (∑ k : Fin n, (∑ σ : Fin k.val → ZMod 2, (skelStepTV q u s k.isLt σ) ^ 2) / (2 : ℝ) ^ k.val) := by
            rw [← Summable.tsum_finsetSum (fun k _ => hG_sum k)]
            congr 1; ext s; rw [← Finset.mul_sum]
        _ ≤ ∑' s : Fin n → Option W9, (∏ t : Fin n, skelLaw μ u (s t)) *
              (8 * ((∑ ε : Fin n → ZMod 2, B n (fun t => skelStep u (s t) (ε t))) / (2 : ℝ) ^ n)) := by
            have hsumL : Summable (fun s : Fin n → Option W9 => (∏ t : Fin n, skelLaw μ u (s t)) *
                (∑ k : Fin n, (∑ σ : Fin k.val → ZMod 2, (skelStepTV q u s k.isLt σ) ^ 2) / (2 : ℝ) ^ k.val)) := by
              have := summable_sum (s := Finset.univ) (fun k _ => hG_sum k)
              refine Summable.congr this fun s => ?_
              rw [← Finset.mul_sum]
            have hsumR : Summable (fun s : Fin n → Option W9 => (∏ t : Fin n, skelLaw μ u (s t)) *
                (8 * ((∑ ε : Fin n → ZMod 2, B n (fun t => skelStep u (s t) (ε t))) / (2 : ℝ) ^ n))) := by
              refine Summable.congr (hB_skel_sum.mul_left 8) fun s => ?_; ring
            exact hsumL.tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left
              ((skel_telescope_bound q u s).trans (mul_le_mul_of_nonneg_left (hlog_le_avg s) (by norm_num)))
              (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _)) hsumR
        _ = 8 * ∑' s : Fin n → Option W9, (∏ t : Fin n, skelLaw μ u (s t)) *
              ((∑ ε : Fin n → ZMod 2, B n (fun t => skelStep u (s t) (ε t))) / (2 : ℝ) ^ n) := by
            rw [← tsum_mul_left]; congr 1; ext s; ring
        _ = 8 * ∑' w : Fin n → W9, probN μ n w * B n w := by
            rw [skelStep_law_fin μ u hu n (B n) (hB0 n) M hM]
        _ = 8 * ∫ ω, B n (fun t : Fin n => ω t.val) ∂(pathMeasure μ) := by
            rw [pathMeasure_integral_fin (B n) (hB0 n) M hM]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2pn : 0 < (n : ℝ) * (2 * p) := by positivity
    have hdiv := div_le_div_of_nonneg_right hchain h2pn.le
    have hlhs : (n : ℝ) * (2 * p * (walkTV q μ u n) ^ 2) / ((n : ℝ) * (2 * p)) = (walkTV q μ u n) ^ 2 := by
      field_simp [hn_pos.ne', hp.ne']
    have hrhs : 8 * (∫ ω, B n (fun t : Fin n => ω t.val) ∂(pathMeasure μ)) / ((n : ℝ) * (2 * p)) =
        (4 / p) * ((∫ ω, B n (fun t : Fin n => ω t.val) ∂(pathMeasure μ)) / (n : ℝ)) := by
      field_simp [hn_pos.ne', hp.ne']; ring
    linarith
  have hsq_lim : Tendsto (fun n : ℕ => (walkTV q μ u n) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => sq_nonneg _)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn => htv_bound n hn⟩) ?_
    simpa only [mul_zero] using hB_lim.const_mul (4 / p)
  have htv_lim : Tendsto (walkTV q μ u) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    simp only [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n => Real.sqrt_sq (walkTV_nonneg q μ u n)
  intro x
  have hC_lim : Tendsto (fun n : ℕ => C * walkTV q μ u n) atTop (𝓝 0) := by
    simpa only [mul_zero] using htv_lim.const_mul C
  have hle0 : |F (x * u) - F x| ≤ 0 :=
    ge_of_tendsto hC_lim (Eventually.of_forall fun n => harmonic_diff_le_walkTV q μ F C hC hF hfac u x n)
  have heq0 : |F (x * u) - F x| = 0 := le_antisymm hle0 (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp heq0)

end LiouvilleRegularCovers
