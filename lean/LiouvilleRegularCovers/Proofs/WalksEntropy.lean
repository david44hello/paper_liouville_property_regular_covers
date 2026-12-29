-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiouvilleRegularCovers.Defs
public import LiouvilleRegularCovers.Proofs.ElementaryAmenable
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Probability.ProductMeasure

@[expose] public noncomputable section

open scoped BigOperators Classical ENNReal
open MeasureTheory Filter Topology

namespace LiouvilleRegularCovers

/-! ## Direct proof of `walksMarked_entropy` (Section 5) -/

def finWalkPos {n : ℕ} (w : Fin n → W9) : ℕ → W9
  | 0 => 1
  | t + 1 => if h : t < n then finWalkPos w t * w ⟨t, h⟩ else finWalkPos w t

lemma finWalkPos_eq_groupWalkPos {n : ℕ} (ω : ℕ → W9) :
    ∀ t : ℕ, t ≤ n → finWalkPos (fun i : Fin n => ω i.val) t = groupWalkPos ω t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have hlt : t < n := Nat.lt_of_succ_le ht
    simp only [finWalkPos, dif_pos hlt, groupWalkPos]
    rw [ih (Nat.le_of_lt hlt)]

lemma finWalkPos_castSucc {n : ℕ} (w : Fin (n + 1) → W9) :
    ∀ t : ℕ, t ≤ n → finWalkPos w t = finWalkPos (fun i : Fin n => w i.castSucc) t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have hlt : t < n := Nat.lt_of_succ_le ht
    have hlt' : t < n + 1 := Nat.lt_succ_of_lt hlt
    simp only [finWalkPos, dif_pos hlt, dif_pos hlt']
    rw [ih (Nat.le_of_lt hlt)]
    rfl

lemma finWalkPos_succ_last {n : ℕ} (w : Fin (n + 1) → W9) :
    finWalkPos w (n + 1) = finWalkPos (fun i : Fin n => w i.castSucc) n * w (Fin.last n) := by
  simp only [finWalkPos, dif_pos (Nat.lt_succ_self n)]
  rw [finWalkPos_castSucc w n le_rfl]
  rfl

private lemma finWalkPos_congr_lt {n : ℕ} {w₁ w₂ : Fin n → W9} :
    ∀ t : ℕ, (∀ i : Fin n, i.val < t → w₁ i = w₂ i) → finWalkPos w₁ t = finWalkPos w₂ t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    simp only [finWalkPos]
    split_ifs with ht
    · rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h ⟨t, ht⟩ (Nat.lt_succ_self t)]
    · exact ih (fun i hi => h i (Nat.lt_succ_of_lt hi))

def probN (μ : ExpTailSymmetricLaw) (n : ℕ) (w : Fin n → W9) : ℝ :=
  ∏ t : Fin n, μ.prob (w t)

lemma probN_nonneg (μ : ExpTailSymmetricLaw) (n : ℕ) (w : Fin n → W9) :
    0 ≤ probN μ n w :=
  Finset.prod_nonneg fun t _ => (μ.pos (w t)).le

private lemma probN_le_one (μ : ExpTailSymmetricLaw) (n : ℕ) (w : Fin n → W9) :
    probN μ n w ≤ 1 := by
  have h1 : ∀ t : Fin n, 0 ≤ μ.prob (w t) ∧ μ.prob (w t) ≤ 1 := fun t => by
    refine ⟨(μ.pos (w t)).le, ?_⟩
    have hle : μ.prob (w t) ≤ ∑' γ : W9, μ.prob γ :=
      μ.summable_prob.le_tsum (w t) (fun γ _ => (μ.pos γ).le)
    rwa [μ.tsum_prob] at hle
  have hprod : ∀ s : Finset (Fin n), 0 ≤ (∏ t ∈ s, μ.prob (w t)) ∧ (∏ t ∈ s, μ.prob (w t)) ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact ⟨mul_nonneg (h1 a).1 ih.1, mul_le_one₀ (h1 a).2 ih.1 ih.2⟩
  exact (hprod Finset.univ).2

private def finConsEquiv (α : Type*) (n : ℕ) : (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun w := (w 0, Fin.tail w)
  invFun p := Fin.cons (α := fun _ => α) p.1 p.2
  left_inv w := Fin.cons_self_tail w
  right_inv p := by ext <;> simp

private lemma fiber_tsum_nonneg {α β : Type*} [DecidableEq β] (f : α → β) (g : α → ℝ)
    (hg0 : ∀ a, 0 ≤ g a) (hgS : Summable g) :
    Summable (fun b : β => ∑' a : α, if f a = b then g a else 0) ∧
      (∑' b : β, ∑' a : α, if f a = b then g a else 0) = ∑' a : α, g a := by
  have hsig : Summable (fun p : (b : β) × {a : α // f a = b} => g p.2.val) :=
    (Equiv.sigmaFiberEquiv f).summable_iff.mpr hgS
  have hfib : ∀ b : β, (∑' a : α, if f a = b then g a else 0) =
      ∑' a : {a : α // f a = b}, g a.val := by
    intro b
    have heq : (fun a : α => if f a = b then g a else 0) =
        Function.extend (Subtype.val : {a : α // f a = b} → α) (fun a => g a.val) 0 := by
      ext a
      by_cases h : f a = b
      · rw [if_pos h]
        exact (Subtype.val_injective.extend_apply (fun x : {a : α // f a = b} => g x.val) 0 ⟨a, h⟩).symm
      · rw [if_neg h]
        symm
        refine Function.extend_apply' _ _ _ ?_
        rintro ⟨x, rfl⟩
        exact h x.property
    rw [heq, tsum_extend_zero Subtype.val_injective]
  have hsum_b : Summable (fun b : β => ∑' a : {a : α // f a = b}, g a.val) := by
    refine summable_of_sum_le (fun b => tsum_nonneg fun a => hg0 a.val) (c := ∑' a : α, g a) fun s => ?_
    have hstep : ∀ b : β, (∑' a : {a : α // f a = b}, g a.val) =
        ∑' p : (b' : β) × {a : α // f a = b'}, if p.1 = b then g p.2.val else 0 := by
      intro b
      have hcomp : (fun p : (b' : β) × {a : α // f a = b'} => if p.1 = b then g p.2.val else 0) =
          Function.extend (fun a : {a : α // f a = b} => (⟨b, a⟩ : (b' : β) × {a : α // f a = b'}))
            (fun a => g a.val) 0 := by
        ext ⟨b', a'⟩
        by_cases hb : b' = b
        · subst hb
          rw [if_pos rfl]
          have hinj : Function.Injective (fun a : {a : α // f a = b'} =>
              (⟨b', a⟩ : (b'' : β) × {a : α // f a = b''})) :=
            fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
          exact (hinj.extend_apply (fun a : {a : α // f a = b'} => g a.val) 0 a').symm
        · rw [if_neg hb]
          symm
          refine Function.extend_apply' _ _ _ ?_
          rintro ⟨a, ha⟩
          exact hb (congrArg Sigma.fst ha).symm
      rw [hcomp, tsum_extend_zero sigma_mk_injective]
    simp_rw [hstep]
    rw [← Summable.tsum_finsetSum (s := s)
      (f := fun b (p : (b' : β) × {a : α // f a = b'}) => if p.1 = b then g p.2.val else 0)]
    · have hpt : ∀ p : (b' : β) × {a : α // f a = b'},
          (∑ b ∈ s, if p.1 = b then g p.2.val else 0) ≤ g p.2.val := by
        intro p
        by_cases hp : p.1 ∈ s
        · rw [Finset.sum_eq_single p.1]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd hp h
        · rw [Finset.sum_eq_zero]
          · exact hg0 _
          · intro b hb; simp [show p.1 ≠ b from fun h => hp (h ▸ hb)]
      have hSfin : Summable (fun p : (b' : β) × {a : α // f a = b'} => ∑ b ∈ s, if p.1 = b then g p.2.val else 0) :=
        Summable.of_nonneg_of_le (fun p => Finset.sum_nonneg fun b _ => by split_ifs; exact hg0 _; exact le_rfl)
          hpt hsig
      calc (∑' p : (b' : β) × {a : α // f a = b'}, ∑ b ∈ s, if p.1 = b then g p.2.val else 0)
          ≤ ∑' p : (b' : β) × {a : α // f a = b'}, g p.2.val := hSfin.tsum_le_tsum hpt hsig
        _ = ∑' a : α, g a := (Equiv.sigmaFiberEquiv f).tsum_eq g
    · intro b _
      exact Summable.of_nonneg_of_le (fun p => by split_ifs; exact hg0 _; exact le_rfl)
        (fun p => by split_ifs; exact le_rfl; exact hg0 _) hsig
  simp_rw [hfib]
  refine ⟨hsum_b, ?_⟩
  rw [← hsig.tsum_sigma' (fun b => hsig.comp_injective sigma_mk_injective)]
  exact (Equiv.sigmaFiberEquiv f).tsum_eq g

lemma summable_and_tsum_prod_law {α : Type*} (q : α → ℝ)
    (hq0 : ∀ a, 0 ≤ q a) (hqS : Summable q) (hq1 : ∑' a, q a = 1) :
    ∀ n : ℕ, Summable (fun w : Fin n → α => ∏ t : Fin n, q (w t)) ∧
      (∑' w : Fin n → α, ∏ t : Fin n, q (w t)) = 1 := by
  intro n
  induction n with
  | zero =>
    constructor
    · exact (hasSum_fintype _).summable
    · simp
  | succ n ih =>
    let e := finConsEquiv α n
    have hcomp : ∀ w : Fin (n + 1) → α,
        (∏ t : Fin (n + 1), q (w t)) = q (e w).1 * ∏ t : Fin n, q ((e w).2 t) :=
      fun w => Fin.prod_univ_succ (fun t => q (w t))
    simp_rw [hcomp]
    have hprod : Summable (fun p : α × (Fin n → α) => q p.1 * ∏ t : Fin n, q (p.2 t)) :=
      Summable.mul_of_nonneg hqS ih.1 hq0 (fun _ => Finset.prod_nonneg fun _ _ => hq0 _)
    refine ⟨e.summable_iff.mpr hprod, ?_⟩
    rw [e.tsum_eq (fun p : α × (Fin n → α) => q p.1 * ∏ t : Fin n, q (p.2 t))]
    rw [← tsum_mul_tsum_of_summable_norm hqS.norm ih.1.norm, hq1, ih.2, mul_one]

lemma probN_summable (μ : ExpTailSymmetricLaw) (n : ℕ) :
    Summable (probN μ n) :=
  (summable_and_tsum_prod_law μ.prob (fun γ => (μ.pos γ).le) μ.summable_prob μ.tsum_prob n).1

lemma probN_tsum (μ : ExpTailSymmetricLaw) (n : ℕ) :
    ∑' w : Fin n → W9, probN μ n w = 1 :=
  (summable_and_tsum_prod_law μ.prob (fun γ => (μ.pos γ).le) μ.summable_prob μ.tsum_prob n).2

lemma convPow_eq_tsum_probN {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (π : W9 →* Γ) (μ : ExpTailSymmetricLaw) :
    ∀ (n : ℕ) (x : Γ),
      convPow π μ n x =
        ∑' w : Fin n → W9, if π (finWalkPos w n) = x then probN μ n w else 0 := by
  intro n
  induction n with
  | zero =>
    intro x
    rw [tsum_fintype, Fintype.sum_unique]
    simp only [convPow, finWalkPos, map_one, probN, Finset.univ_eq_empty, Finset.prod_empty]
    by_cases hx : x = 1
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  | succ n ih =>
    intro x
    simp only [convPow]
    let e : (Fin (n + 1) → W9) ≃ (Fin n → W9) × W9 :=
      { toFun := fun w => (fun i => w i.castSucc, w (Fin.last n))
        invFun := fun p => Fin.snoc (α := fun _ => W9) p.1 p.2
        left_inv := fun w => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        right_inv := fun ⟨v, γ⟩ => by
          ext i <;> simp }
    have hrew : ∀ w : Fin (n + 1) → W9,
        (if π (finWalkPos w (n + 1)) = x then probN μ (n + 1) w else 0) =
          μ.prob (e w).2 * (if π (finWalkPos (e w).1 n) = x * (π (e w).2)⁻¹ then probN μ n (e w).1 else 0) := by
      intro w
      change (if π (finWalkPos w (n + 1)) = x then probN μ (n + 1) w else 0) =
        μ.prob (w (Fin.last n)) * (if π (finWalkPos (fun i => w i.castSucc) n) = x * (π (w (Fin.last n)))⁻¹
          then probN μ n (fun i => w i.castSucc) else 0)
      simp only [probN, Fin.prod_univ_castSucc, finWalkPos_succ_last, map_mul]
      by_cases h : π (finWalkPos (fun i => w i.castSucc) n) * π (w (Fin.last n)) = x
      · have h' : π (finWalkPos (fun i => w i.castSucc) n) = x * (π (w (Fin.last n)))⁻¹ :=
          eq_mul_inv_of_mul_eq h
        rw [if_pos h, if_pos h', mul_comm]
      · have h' : ¬ π (finWalkPos (fun i => w i.castSucc) n) = x * (π (w (Fin.last n)))⁻¹ := by
          intro heq; apply h; rw [heq, inv_mul_cancel_right]
        rw [if_neg h, if_neg h', mul_zero]
    simp_rw [hrew]
    rw [e.tsum_eq (fun p : (Fin n → W9) × W9 =>
      μ.prob p.2 * (if π (finWalkPos p.1 n) = x * (π p.2)⁻¹ then probN μ n p.1 else 0))]
    let F : (Fin n → W9) → W9 → ℝ := fun v γ =>
      μ.prob γ * (if π (finWalkPos v n) = x * (π γ)⁻¹ then probN μ n v else 0)
    have hsum_prod : Summable (Function.uncurry F) := by
      refine Summable.of_nonneg_of_le (fun p => mul_nonneg (μ.pos p.2).le (by split_ifs; exact probN_nonneg μ n p.1; exact le_rfl))
        (fun p => ?_)
        ((probN_summable μ n).mul_of_nonneg μ.summable_prob (probN_nonneg μ n) (fun γ => (μ.pos γ).le))
      change μ.prob p.2 * _ ≤ probN μ n p.1 * μ.prob p.2
      rw [mul_comm (probN μ n p.1)]
      exact mul_le_mul_of_nonneg_left (by split_ifs; exact le_rfl; exact probN_nonneg μ n p.1) (μ.pos p.2).le
    change (∑' γ : W9, μ.prob γ * convPow π μ n (x * (π γ)⁻¹)) = ∑' p, Function.uncurry F p
    rw [hsum_prod.tsum_prod' (fun _ => hsum_prod.comp_injective (Prod.mk_right_injective _))]
    dsimp only [Function.uncurry]
    rw [← Summable.tsum_comm hsum_prod]
    congr 1; ext γ
    dsimp only [F]
    rw [tsum_mul_left, ih (x * (π γ)⁻¹)]

private lemma isProbabilityMeasure_toMeasure (μ : ExpTailSymmetricLaw) :
    IsProbabilityMeasure μ.toMeasure := by
  constructor
  rw [ExpTailSymmetricLaw.toMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (μ.pos i).le) μ.summable_prob,
    μ.tsum_prob, ENNReal.ofReal_one]

private lemma ennreal_tsum_prod_fin {α : Type*} :
    ∀ {n : ℕ} (f : Fin n → α → ℝ≥0∞),
      (∑' w : Fin n → α, ∏ t : Fin n, f t (w t)) = ∏ t : Fin n, ∑' a : α, f t a := by
  intro n
  induction n with
  | zero =>
    intro f
    simp
  | succ n ih =>
    intro f
    let e := finConsEquiv α n
    have hcomp : ∀ w : Fin (n + 1) → α,
        (∏ t : Fin (n + 1), f t (w t)) = f 0 (e w).1 * ∏ t : Fin n, f t.succ ((e w).2 t) :=
      fun w => Fin.prod_univ_succ (fun t => f t (w t))
    simp_rw [hcomp]
    rw [e.tsum_eq (fun p : α × (Fin n → α) => f 0 p.1 * ∏ t : Fin n, f t.succ (p.2 t))]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ih (fun t => f t.succ), ENNReal.tsum_mul_right, Fin.prod_univ_succ]

lemma pathMeasure_integral_fin {μ : ExpTailSymmetricLaw} {n : ℕ}
    (F : (Fin n → W9) → ℝ) (hF0 : ∀ w, 0 ≤ F w) (M : ℝ) (hFM : ∀ w, F w ≤ M) :
    ∫ ω, F (fun t : Fin n => ω t.val) ∂(pathMeasure μ) =
      ∑' w : Fin n → W9, probN μ n w * F w := by
  letI : IsProbabilityMeasure μ.toMeasure := isProbabilityMeasure_toMeasure μ
  let proj : (ℕ → W9) → (Fin n → W9) := fun ω t => ω t.val
  have hproj_meas : Measurable proj := by fun_prop
  have hmap : Measure.map proj (pathMeasure μ) = Measure.pi (fun _ : Fin n => μ.toMeasure) := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hs)]
    have hpre : proj ⁻¹' Set.univ.pi s =
        (Finset.range n : Set ℕ).pi (fun k => if hk : k < n then s ⟨k, hk⟩ else Set.univ) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Finset.mem_coe,
        Finset.mem_range, proj]
      constructor
      · intro h k hk
        rw [dif_pos hk]
        exact h ⟨k, hk⟩
      · intro h ⟨k, hk⟩
        have := h k hk
        rwa [dif_pos hk] at this
    rw [hpre, pathMeasure, Measure.infinitePi_pi]
    · trans ∏ k ∈ Finset.range n, μ.toMeasure (if hk : k < n then s ⟨k, hk⟩ else Set.univ)
      · rfl
      · rw [← Fin.prod_univ_eq_prod_range (fun k : ℕ => μ.toMeasure (if hk : k < n then s ⟨k, hk⟩ else Set.univ))]
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [dif_pos t.isLt]
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [dif_pos hk]
      exact hs ⟨k, hk⟩
  have hpi_sum : Measure.pi (fun _ : Fin n => μ.toMeasure) =
      Measure.sum (fun w : Fin n → W9 => ENNReal.ofReal (probN μ n w) • Measure.dirac w) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.sum_apply _ (MeasurableSet.univ_pi hs)]
    simp only [Measure.smul_apply, Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), smul_eq_mul]
    have hprod_apply : ∀ t : Fin n, μ.toMeasure (s t) =
        ∑' γ : W9, if γ ∈ s t then ENNReal.ofReal (μ.prob γ) else 0 := by
      intro t
      rw [ExpTailSymmetricLaw.toMeasure, Measure.sum_apply _ (hs t)]
      congr 1; ext γ
      simp only [Measure.smul_apply, Measure.dirac_apply' _ (hs t), smul_eq_mul]
      by_cases hγ : γ ∈ s t
      · rw [Set.indicator_of_mem hγ, Pi.one_apply, mul_one, if_pos hγ]
      · rw [Set.indicator_of_notMem hγ, mul_zero, if_neg hγ]
    simp_rw [hprod_apply]
    have hENN : ∀ w : Fin n → W9,
        ENNReal.ofReal (probN μ n w) * (Set.univ.pi s).indicator 1 w =
          ∏ t : Fin n, if w t ∈ s t then ENNReal.ofReal (μ.prob (w t)) else 0 := by
      intro w
      by_cases hw : w ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hw, Pi.one_apply, mul_one, probN,
            ENNReal.ofReal_prod_of_nonneg (fun t _ => (μ.pos (w t)).le)]
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [if_pos (hw t (Set.mem_univ t))]
      · rw [Set.indicator_of_notMem hw, mul_zero]
        simp only [Set.mem_univ_pi, not_forall] at hw
        obtain ⟨t₀, ht₀⟩ := hw
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ t₀) (if_neg ht₀)
    simp_rw [hENN]
    exact ennreal_tsum_prod_fin (fun t γ => if γ ∈ s t then ENNReal.ofReal (μ.prob γ) else 0)
  have hF_meas : AEStronglyMeasurable F (Measure.map proj (pathMeasure μ)) :=
    (Measurable.of_discrete (f := F)).aestronglyMeasurable
  rw [← integral_map hproj_meas.aemeasurable hF_meas, hmap, hpi_sum]
  have hint_sum : Integrable F (Measure.sum (fun w : Fin n → W9 => ENNReal.ofReal (probN μ n w) • Measure.dirac w)) := by
    refine integrable_sum_measure ?_ ?_
    · intro w
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    · have hM0 : 0 ≤ M := le_trans (hF0 (fun _ => 1)) (hFM (fun _ => 1))
      have heq_int : (fun w : Fin n → W9 => ∫ x, ‖F x‖ ∂(ENNReal.ofReal (probN μ n w) • Measure.dirac w)) =
          fun w => probN μ n w * F w := by
        ext w
        rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (probN_nonneg μ n w),
            smul_eq_mul, Real.norm_of_nonneg (hF0 w)]
      rw [heq_int]
      exact Summable.of_nonneg_of_le (fun w => mul_nonneg (probN_nonneg μ n w) (hF0 w))
        (fun w => mul_le_mul_of_nonneg_left (hFM w) (probN_nonneg μ n w))
        ((probN_summable μ n).mul_right M)
  rw [integral_sum_measure hint_sum]
  congr 1; ext w
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (probN_nonneg μ n w), smul_eq_mul]

/-! ### Entropy inequalities: subadditivity, finite entropy of `probN`, and infinite Jensen -/

private lemma negMulLog_le_one_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) :
    Real.negMulLog x ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    have hlog : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
    rw [Real.log_inv] at hlog
    have hmul : -(x * Real.log x) ≤ x * (x⁻¹ - 1) := by nlinarith
    have hxinv : x * (x⁻¹ - 1) = 1 - x := by field_simp [hxpos.ne']
    rw [Real.negMulLog]
    linarith

private lemma negMulLog_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  by_cases hb0 : b = 0
  · subst hb0; simp
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  simp only [Real.negMulLog]
  have h1 : Real.log a ≤ Real.log (a + b) := Real.log_le_log ha' (by linarith)
  have h2 : Real.log b ≤ Real.log (a + b) := Real.log_le_log hb' (by linarith)
  nlinarith

private lemma negMulLog_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.negMulLog (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.negMulLog (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (negMulLog_add_le ha0 hs0).trans
      (add_le_add le_rfl (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma negMulLog_tsum_le {ι : Type*} (f : ι → ℝ)
    (hf0 : ∀ i, 0 ≤ f i) (hfS : Summable f) (hNML : Summable (fun i => Real.negMulLog (f i))) :
    Real.negMulLog (∑' i, f i) ≤ ∑' i, Real.negMulLog (f i) := by
  have h1 : Tendsto (fun s : Finset ι => Real.negMulLog (∑ i ∈ s, f i)) atTop
      (𝓝 (Real.negMulLog (∑' i, f i))) :=
    (Real.continuous_negMulLog.tendsto _).comp hfS.hasSum
  have h2 : Tendsto (fun s : Finset ι => ∑ i ∈ s, Real.negMulLog (f i)) atTop
      (𝓝 (∑' i, Real.negMulLog (f i))) := hNML.hasSum
  exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun s => negMulLog_sum_le s f fun i _ => hf0 i)

private lemma summable_negMulLog_prob (μ : ExpTailSymmetricLaw) :
    Summable (fun γ : W9 => Real.negMulLog (μ.prob γ)) := by
  have h := pushforwardLaw_summable_negMulLog (MonoidHom.id W9) μ
  have heq : pushforwardLaw (MonoidHom.id W9) μ = μ.prob := by
    ext γ
    unfold pushforwardLaw
    simp only [MonoidHom.id_apply]
    rw [tsum_eq_single γ]
    · simp
    · intro x hx; simp [hx]
  rwa [heq] at h

private lemma summable_negMulLog_probN (μ : ExpTailSymmetricLaw) :
    ∀ n : ℕ, Summable (fun w : Fin n → W9 => Real.negMulLog (probN μ n w)) := by
  intro n
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    let e := finConsEquiv W9 n
    have hcomp : ∀ w : Fin (n + 1) → W9,
        Real.negMulLog (probN μ (n + 1) w) =
          μ.prob (e w).1 * Real.negMulLog (probN μ n (e w).2) +
            Real.negMulLog (μ.prob (e w).1) * probN μ n (e w).2 := by
      intro w
      change Real.negMulLog (∏ t : Fin (n + 1), μ.prob (w t)) =
        μ.prob (w 0) * Real.negMulLog (probN μ n (Fin.tail w)) +
          Real.negMulLog (μ.prob (w 0)) * probN μ n (Fin.tail w)
      rw [Fin.prod_univ_succ]
      change Real.negMulLog (μ.prob (w 0) * probN μ n (Fin.tail w)) = _
      rw [Real.negMulLog_mul]
      ring
    simp_rw [hcomp]
    refine e.summable_iff (f := fun p : W9 × (Fin n → W9) =>
      μ.prob p.1 * Real.negMulLog (probN μ n p.2) + Real.negMulLog (μ.prob p.1) * probN μ n p.2) |>.mpr ?_
    have h1 : Summable (fun p : W9 × (Fin n → W9) => μ.prob p.1 * Real.negMulLog (probN μ n p.2)) :=
      Summable.mul_of_nonneg μ.summable_prob ih (fun γ => (μ.pos γ).le)
        (fun v => Real.negMulLog_nonneg (probN_nonneg μ n v) (probN_le_one μ n v))
    have h2 : Summable (fun p : W9 × (Fin n → W9) => Real.negMulLog (μ.prob p.1) * probN μ n p.2) :=
      Summable.mul_of_nonneg (summable_negMulLog_prob μ) (probN_summable μ n)
        (fun γ => Real.negMulLog_nonneg (μ.pos γ).le
          (by have := μ.summable_prob.le_tsum γ (fun x _ => (μ.pos x).le); rwa [μ.tsum_prob] at this))
        (probN_nonneg μ n)
    exact h1.add h2

private lemma shannonEntropy_pushforward_le {α β : Type*} [DecidableEq β]
    (q : α → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hqS : Summable q)
    (hq1 : ∑' a, q a = 1) (hqH : Summable (fun a => Real.negMulLog (q a)))
    (f : α → β) :
    let pf : β → ℝ := fun b => ∑' a : α, if f a = b then q a else 0
    Summable (fun b => Real.negMulLog (pf b)) ∧ shannonEntropy pf ≤ shannonEntropy q := by
  intro pf
  have hq1_le : ∀ a, q a ≤ 1 := fun a => by
    rw [← hq1]; exact hqS.le_tsum a fun x _ => hq0 x
  have hfib_sum : ∀ b : β, Summable (fun a : α => if f a = b then q a else 0) :=
    fun b => Summable.of_nonneg_of_le (fun a => by split_ifs; exact hq0 a; exact le_rfl)
      (fun a => by split_ifs; exact le_rfl; exact hq0 a) hqS
  have hpf0 : ∀ b, 0 ≤ pf b := fun b => tsum_nonneg fun a => by split_ifs; exact hq0 a; exact le_rfl
  have hpf1 : ∀ b, pf b ≤ 1 := fun b => by
    rw [← hq1]
    exact (hfib_sum b).tsum_le_tsum (fun a => by split_ifs; exact le_rfl; exact hq0 a) hqS
  have hfib_H : ∀ b : β, Summable (fun a : α => if f a = b then Real.negMulLog (q a) else 0) :=
    fun b => Summable.of_nonneg_of_le
      (fun a => by split_ifs; exact Real.negMulLog_nonneg (hq0 a) (hq1_le a); exact le_rfl)
      (fun a => by split_ifs; exact le_rfl; exact Real.negMulLog_nonneg (hq0 a) (hq1_le a))
      hqH
  have hpoint : ∀ b : β, Real.negMulLog (pf b) ≤ ∑' a : α, if f a = b then Real.negMulLog (q a) else 0 := by
    intro b
    have hrew : (fun a : α => Real.negMulLog (if f a = b then q a else 0)) =
        (fun a : α => if f a = b then Real.negMulLog (q a) else 0) := by
      ext a; split_ifs <;> simp
    have hle := negMulLog_tsum_le (fun a => if f a = b then q a else 0)
      (fun a => by split_ifs; exact hq0 a; exact le_rfl)
      (hfib_sum b) (by rw [hrew]; exact hfib_H b)
    rwa [hrew] at hle
  have hsum_outer := fiber_tsum_nonneg f (fun a => Real.negMulLog (q a))
    (fun a => Real.negMulLog_nonneg (hq0 a) (hq1_le a)) hqH
  have hpfH : Summable (fun b => Real.negMulLog (pf b)) :=
    Summable.of_nonneg_of_le (fun b => Real.negMulLog_nonneg (hpf0 b) (hpf1 b)) hpoint hsum_outer.1
  refine ⟨hpfH, ?_⟩
  unfold shannonEntropy
  calc ∑' b : β, Real.negMulLog (pf b)
      ≤ ∑' b : β, ∑' a : α, if f a = b then Real.negMulLog (q a) else 0 := hpfH.tsum_le_tsum hpoint hsum_outer.1
    _ = ∑' a : α, Real.negMulLog (q a) := hsum_outer.2

private lemma negMulLog_jensen_tsum {α : Type*} (w : α → ℝ) (x : α → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hwS : Summable w) (hw1 : ∑' a, w a = 1)
    (hx0 : ∀ a, 0 ≤ x a) (hx1 : ∀ a, x a ≤ 1) :
    ∑' a, w a * Real.negMulLog (x a) ≤ Real.negMulLog (∑' a, w a * x a) := by
  have hwxS : Summable (fun a => w a * x a) :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg (hw0 a) (hx0 a))
      (fun a => by simpa using mul_le_mul_of_nonneg_left (hx1 a) (hw0 a)) hwS
  have hwNML : Summable (fun a => w a * Real.negMulLog (x a)) :=
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg (hw0 a) (Real.negMulLog_nonneg (hx0 a) (hx1 a)))
      (fun a => by simpa using mul_le_mul_of_nonneg_left (negMulLog_le_one_of_nonneg (hx0 a)) (hw0 a)) hwS
  have hfin : ∀ s : Finset α,
      ∑ a ∈ s, w a * Real.negMulLog (x a) ≤ Real.negMulLog (∑ a ∈ s, w a * x a) := by
    intro s
    set Z := ∑ a ∈ s, w a
    have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun a _ => hw0 a
    have hZ1 : Z ≤ 1 := by
      rw [← hw1]
      exact hwS.sum_le_tsum s (fun a _ => hw0 a)
    by_cases hZpos : Z = 0
    · have hwa : ∀ a ∈ s, w a = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hw0 a)).mp hZpos
      have h1 : ∑ a ∈ s, w a * Real.negMulLog (x a) = 0 :=
        Finset.sum_eq_zero fun a ha => by rw [hwa a ha, zero_mul]
      have h2 : ∑ a ∈ s, w a * x a = 0 :=
        Finset.sum_eq_zero fun a ha => by rw [hwa a ha, zero_mul]
      rw [h1, h2, Real.negMulLog_zero]
    · have hZgt : 0 < Z := lt_of_le_of_ne hZ0 (Ne.symm hZpos)
      have hj := Real.concaveOn_negMulLog.le_map_sum (t := s) (w := fun a => w a / Z) (p := x)
        (fun a _ => div_nonneg (hw0 a) hZgt.le)
        (by rw [← Finset.sum_div, div_self hZgt.ne'])
        (fun a _ => hx0 a)
      simp only [smul_eq_mul] at hj
      have hj' : (∑ a ∈ s, w a * Real.negMulLog (x a)) / Z ≤
          Real.negMulLog ((∑ a ∈ s, w a * x a) / Z) := by
        have hL : (∑ a ∈ s, w a * Real.negMulLog (x a)) / Z = ∑ a ∈ s, w a / Z * Real.negMulLog (x a) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
        have hR : (∑ a ∈ s, w a * x a) / Z = ∑ a ∈ s, w a / Z * x a := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [hL, hR]; exact hj
      have hmul := (div_le_iff₀ hZgt).mp hj'
      have hy0 : 0 ≤ ∑ a ∈ s, w a * x a := Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (hx0 a)
      have hZlog : Real.log Z ≤ 0 := Real.log_nonpos hZgt.le hZ1
      have hrel : Real.negMulLog ((∑ a ∈ s, w a * x a) / Z) * Z ≤
          Real.negMulLog (∑ a ∈ s, w a * x a) := by
        generalize hy_def : (∑ a ∈ s, w a * x a) = y at hy0 ⊢
        by_cases hy : y = 0
        · subst hy; simp
        · have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy)
          simp only [Real.negMulLog]
          rw [Real.log_div hypos.ne' hZgt.ne']
          have halg : -(y / Z) * (Real.log y - Real.log Z) * Z = -y * Real.log y + y * Real.log Z := by
            field_simp [hZgt.ne']
            ring
          rw [halg]
          nlinarith
      exact hmul.trans hrel
  have h1 : Tendsto (fun s : Finset α => ∑ a ∈ s, w a * Real.negMulLog (x a)) atTop
      (𝓝 (∑' a, w a * Real.negMulLog (x a))) := hwNML.hasSum
  have h2 : Tendsto (fun s : Finset α => Real.negMulLog (∑ a ∈ s, w a * x a)) atTop
      (𝓝 (Real.negMulLog (∑' a, w a * x a))) :=
    (Real.continuous_negMulLog.tendsto _).comp hwxS.hasSum
  exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall hfin)

/-! ### Linear algebra: causal rank-increase telescoping & ZMod 2 uniform image entropy -/

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  match c with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; rfl

private lemma finiteDimensional_iSup_span {ι V : Type*} [Finite ι] [AddCommGroup V] [Module (ZMod 2) V]
    (v : ι → V) :
    FiniteDimensional (ZMod 2) ↥(⨆ i : ι, Submodule.span (ZMod 2) ({v i} : Set V)) := by
  have heq : (⨆ i : ι, Submodule.span (ZMod 2) ({v i} : Set V)) =
      Submodule.span (ZMod 2) (Set.range v) := by
    apply le_antisymm
    · refine iSup_le fun i => Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.mem_iSup_of_mem i (Submodule.subset_span (Set.mem_singleton _))
  rw [heq]
  exact FiniteDimensional.span_of_finite (ZMod 2) (Set.finite_range v)

private lemma finrank_sup_span_singleton {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (U : Submodule (ZMod 2) V) [FiniteDimensional (ZMod 2) ↥U] (v : V) :
    Module.finrank (ZMod 2) ↥(U ⊔ Submodule.span (ZMod 2) ({v} : Set V)) =
      Module.finrank (ZMod 2) ↥U + if v ∈ U then 0 else 1 := by
  by_cases hv : v ∈ U
  · rw [if_pos hv, add_zero]
    have hle : Submodule.span (ZMod 2) ({v} : Set V) ≤ U :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
    rw [sup_eq_left.mpr hle]
  · rw [if_neg hv]
    have hv0 : v ≠ 0 := fun h => hv (h ▸ U.zero_mem)
    have hinf : U ⊓ Submodule.span (ZMod 2) ({v} : Set V) = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hxU, hxS⟩
      have hxS' : x ∈ Submodule.span (ZMod 2) ({v} : Set V) := hxS
      rw [Submodule.mem_span_singleton] at hxS'
      obtain ⟨c, rfl⟩ := hxS'
      rcases zmod2_cases c with rfl | rfl
      · simp [Submodule.mem_bot]
      · simp only [one_smul] at hxU
        exact absurd hxU hv
    have hdimS : Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) ({v} : Set V)) = 1 :=
      finrank_span_singleton hv0
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod 2) ({v} : Set V))
    rw [hinf, finrank_bot, add_zero, hdimS] at hadd
    exact hadd

private lemma iSup_fin_succ {α : Type*} [CompleteLattice α] {n : ℕ} (f : Fin (n + 1) → α) :
    (⨆ t : Fin (n + 1), f t) = (⨆ t : Fin n, f t.castSucc) ⊔ f (Fin.last n) := by
  apply le_antisymm
  · refine iSup_le fun t => ?_
    refine Fin.lastCases le_sup_right (fun j => le_trans (le_iSup (fun i : Fin n => f i.castSucc) j) le_sup_left) t
  · refine sup_le (iSup_le fun j => le_iSup f j.castSucc) (le_iSup f (Fin.last n))

private lemma finrank_iSup_fin_eq_sum_novel {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] :
    ∀ {n : ℕ} (v : Fin n → V),
      Module.finrank (ZMod 2) ↥(⨆ t : Fin n, Submodule.span (ZMod 2) ({v t} : Set V)) =
        ∑ t : Fin n,
          if v t ∈ (⨆ r : {r : Fin n // r < t}, Submodule.span (ZMod 2) ({v r.val} : Set V))
          then 0 else 1 := by
  intro n
  induction n with
  | zero =>
    intro v
    simp
  | succ n ih =>
    intro v
    let U : Submodule (ZMod 2) V :=
      ⨆ r : Fin n, Submodule.span (ZMod 2) ({v r.castSucc} : Set V)
    have : FiniteDimensional (ZMod 2) ↥U := finiteDimensional_iSup_span (fun r : Fin n => v r.castSucc)
    have hsup : (⨆ t : Fin (n + 1), Submodule.span (ZMod 2) ({v t} : Set V)) =
        U ⊔ Submodule.span (ZMod 2) ({v (Fin.last n)} : Set V) :=
      iSup_fin_succ (fun t : Fin (n + 1) => Submodule.span (ZMod 2) ({v t} : Set V))
    rw [hsup, finrank_sup_span_singleton U (v (Fin.last n)), Fin.sum_univ_castSucc, ih (fun i => v i.castSucc)]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      have heq : (⨆ r : {r : Fin n // r < t}, Submodule.span (ZMod 2) ({v r.val.castSucc} : Set V)) =
          (⨆ r : {r : Fin (n + 1) // r < t.castSucc}, Submodule.span (ZMod 2) ({v r.val} : Set V)) := by
        apply le_antisymm
        · refine iSup_le fun ⟨r, hr⟩ =>
            le_iSup_of_le ⟨r.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hr⟩ le_rfl
        · refine iSup_le fun ⟨r, hr⟩ =>
            le_iSup_of_le ⟨⟨r.val, lt_trans hr t.isLt⟩, hr⟩ le_rfl
      rw [heq]
    · have heqLast : U = ⨆ r : {r : Fin (n + 1) // r < Fin.last n},
          Submodule.span (ZMod 2) ({v r.val} : Set V) := by
        apply le_antisymm
        · refine iSup_le fun r => le_iSup_of_le ⟨r.castSucc, Fin.castSucc_lt_last r⟩ le_rfl
        · refine iSup_le fun ⟨r, hr⟩ => le_iSup_of_le ⟨r.val, hr⟩ le_rfl
      rw [heqLast]

private lemma finrank_marked_ge_sum_novel {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] :
    ∀ {n : ℕ} (v : Fin n → V) (P : Fin n → Prop),
      (∑ t : Fin n,
        if P t ∧ v t ∉ (⨆ r : {r : Fin n // r < t}, Submodule.span (ZMod 2) ({v r.val} : Set V))
        then 1 else 0) ≤
      Module.finrank (ZMod 2) ↥(⨆ t : {t : Fin n // P t}, Submodule.span (ZMod 2) ({v t.val} : Set V)) := by
  intro n
  induction n with
  | zero =>
    intro v P
    simp
  | succ n ih =>
    intro v P
    set Wprev : Submodule (ZMod 2) V :=
      ⨆ t : {t : Fin n // P t.castSucc}, Submodule.span (ZMod 2) ({v t.val.castSucc} : Set V)
    set Uprev : Submodule (ZMod 2) V :=
      ⨆ r : Fin n, Submodule.span (ZMod 2) ({v r.castSucc} : Set V)
    have hWU : Wprev ≤ Uprev :=
      iSup_le fun t => le_iSup_of_le t.val le_rfl
    have : FiniteDimensional (ZMod 2) ↥Wprev :=
      finiteDimensional_iSup_span (fun t : {t : Fin n // P t.castSucc} => v t.val.castSucc)
    have hih := ih (fun i => v i.castSucc) (fun i => P i.castSucc)
    have hsum_prev :
        (∑ t : Fin n,
          if P t.castSucc ∧
              v t.castSucc ∉ ⨆ r : {r : Fin (n + 1) // r < t.castSucc},
                Submodule.span (ZMod 2) ({v r.val} : Set V)
          then 1 else 0) =
        ∑ t : Fin n,
          if P t.castSucc ∧
              v t.castSucc ∉ ⨆ r : {r : Fin n // r < t},
                Submodule.span (ZMod 2) ({v r.val.castSucc} : Set V)
          then 1 else 0 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have heq : (⨆ r : {r : Fin n // r < t}, Submodule.span (ZMod 2) ({v r.val.castSucc} : Set V)) =
          (⨆ r : {r : Fin (n + 1) // r < t.castSucc}, Submodule.span (ZMod 2) ({v r.val} : Set V)) := by
        apply le_antisymm
        · refine iSup_le fun ⟨r, hr⟩ =>
            le_iSup_of_le ⟨r.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hr⟩ le_rfl
        · refine iSup_le fun ⟨r, hr⟩ =>
            le_iSup_of_le ⟨⟨r.val, lt_trans hr t.isLt⟩, hr⟩ le_rfl
      rw [heq]
    have hlast_eq : (⨆ r : {r : Fin (n + 1) // r < Fin.last n},
        Submodule.span (ZMod 2) ({v r.val} : Set V)) = Uprev := by
      apply le_antisymm
      · refine iSup_le fun ⟨r, hr⟩ => le_iSup_of_le ⟨r.val, hr⟩ le_rfl
      · refine iSup_le fun r => le_iSup_of_le ⟨r.castSucc, Fin.castSucc_lt_last r⟩ le_rfl
    rw [Fin.sum_univ_castSucc, hsum_prev, hlast_eq]
    by_cases hPlast : P (Fin.last n)
    · have hWfull : (⨆ t : {t : Fin (n + 1) // P t}, Submodule.span (ZMod 2) ({v t.val} : Set V)) =
          Wprev ⊔ Submodule.span (ZMod 2) ({v (Fin.last n)} : Set V) := by
        apply le_antisymm
        · refine iSup_le fun ⟨t, ht⟩ => ?_
          refine Fin.lastCases (fun _ => le_sup_right) (fun j hj => ?_) t ht
          exact le_trans (le_iSup_of_le ⟨j, hj⟩ le_rfl) le_sup_left
        · refine sup_le ?_ ?_
          · exact iSup_le fun ⟨j, hj⟩ => le_iSup_of_le ⟨j.castSucc, hj⟩ le_rfl
          · exact le_iSup_of_le ⟨Fin.last n, hPlast⟩ le_rfl
      rw [hWfull, finrank_sup_span_singleton Wprev (v (Fin.last n))]
      by_cases hv : v (Fin.last n) ∈ Uprev
      · rw [if_neg (fun h => h.2 hv), add_zero]
        exact le_trans hih (Nat.le_add_right _ _)
      · have hvW : v (Fin.last n) ∉ Wprev := fun h => hv (hWU h)
        rw [if_pos ⟨hPlast, hv⟩, if_neg hvW]
        exact Nat.add_le_add_right hih 1
    · have hWfull : (⨆ t : {t : Fin (n + 1) // P t}, Submodule.span (ZMod 2) ({v t.val} : Set V)) =
          Wprev := by
        apply le_antisymm
        · refine iSup_le fun ⟨t, ht⟩ => ?_
          refine Fin.lastCases (fun h => absurd h hPlast) (fun j hj => ?_) t ht
          exact le_iSup_of_le ⟨j, hj⟩ le_rfl
        · exact iSup_le fun ⟨j, hj⟩ => le_iSup_of_le ⟨j.castSucc, hj⟩ le_rfl
      rw [hWfull, if_neg (fun h => hPlast h.1), add_zero]
      exact hih

private lemma affine_uniform_entropy {n : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] V) (c : V) :
    let q : V → ℝ := fun v =>
      ((Finset.univ.filter fun ε : Fin n → ZMod 2 => c + L ε = v).card : ℝ) / (2 : ℝ) ^ n
    shannonEntropy q = (Module.finrank (ZMod 2) ↥(LinearMap.range L) : ℝ) * Real.log 2 := by
  intro q
  haveI : FiniteDimensional (ZMod 2) ↥(LinearMap.range L) := inferInstance
  haveI : Finite ↥(LinearMap.range L) := Module.finite_of_finite (ZMod 2)
  haveI : Finite ↥(LinearMap.ker L) := Module.finite_of_finite (ZMod 2)
  letI : Fintype ↥(LinearMap.range L) := Fintype.ofFinite _
  letI : Fintype ↥(LinearMap.ker L) := Fintype.ofFinite _
  set r := Module.finrank (ZMod 2) ↥(LinearMap.range L)
  have hcard_range : (Fintype.card ↥(LinearMap.range L) : ℝ) = (2 : ℝ) ^ r := by
    have h1 : Fintype.card ↥(LinearMap.range L) = (Fintype.card (ZMod 2)) ^ r :=
      Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(LinearMap.range L))
    rw [h1, ZMod.card 2]; norm_cast
  have hcard_dom : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
    simp [ZMod.card 2]
  have hfiber : ∀ w : LinearMap.range L,
      (Finset.univ.filter fun ε : Fin n → ZMod 2 => c + L ε = c + w.val).card =
        Fintype.card ↥(LinearMap.ker L) := by
    intro ⟨w, ε₀, hε₀⟩
    have hbij : (Finset.univ.filter fun ε : Fin n → ZMod 2 => c + L ε = c + w) =
        Finset.image (fun k : ↥(LinearMap.ker L) => ε₀ + k.val) Finset.univ := by
      ext ε
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, add_left_cancel_iff]
      constructor
      · intro hL
        refine ⟨⟨ε - ε₀, ?_⟩, add_sub_cancel ε₀ ε⟩
        rw [LinearMap.mem_ker, map_sub, hL, hε₀, sub_self]
      · rintro ⟨⟨k, hk⟩, rfl⟩
        rw [map_add, LinearMap.mem_ker.mp hk, add_zero, hε₀]
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro k₁ k₂ hk
      exact Subtype.ext (add_left_cancel hk)
  have hcard_mul : (Fintype.card ↥(LinearMap.ker L) : ℝ) * (Fintype.card ↥(LinearMap.range L) : ℝ) =
      (2 : ℝ) ^ n := by
    have hnat : Fintype.card ↥(LinearMap.ker L) * Fintype.card ↥(LinearMap.range L) =
        Fintype.card (Fin n → ZMod 2) := by
      have hrk := LinearMap.finrank_range_add_finrank_ker L
      have hker := Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(LinearMap.ker L))
      have hrng := Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(LinearMap.range L))
      have hdom := Module.card_eq_pow_finrank (K := ZMod 2) (V := (Fin n → ZMod 2))
      rw [hker, hrng, ← pow_add, add_comm, hrk, ← hdom]
    rw [← Nat.cast_mul, hnat, hcard_dom]
    norm_cast
  have hq_val : ∀ v : V, q v =
      if v ∈ (fun w : LinearMap.range L => c + w.val) '' Set.univ
      then ((2 : ℝ) ^ r)⁻¹ else 0 := by
    intro v
    by_cases hv : v ∈ (fun w : LinearMap.range L => c + w.val) '' Set.univ
    · rw [if_pos hv]
      obtain ⟨w, _, rfl⟩ := hv
      simp only [q, hfiber w]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hrpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      rw [div_eq_iff h2pos.ne', ← hcard_mul, hcard_range]
      field_simp [hrpos.ne']
    · rw [if_neg hv]
      simp only [q]
      have hemp : (Finset.univ.filter fun ε : Fin n → ZMod 2 => c + L ε = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ε _ hε
        exact hv ⟨⟨L ε, ε, rfl⟩, Set.mem_univ _, hε⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
  unfold shannonEntropy
  rw [tsum_eq_sum (s := Finset.image (fun w : LinearMap.range L => c + w.val) Finset.univ)]
  · rw [Finset.sum_image (fun w₁ _ w₂ _ h => Subtype.ext (add_left_cancel h))]
    have hterm : ∀ w : LinearMap.range L,
        Real.negMulLog (q (c + w.val)) = ((2 : ℝ) ^ r)⁻¹ * ((r : ℝ) * Real.log 2) := by
      intro w
      rw [hq_val (c + w.val), if_pos ⟨w, Set.mem_univ _, rfl⟩]
      simp only [Real.negMulLog, Real.log_inv, Real.log_pow]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_range]
    have hrpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    field_simp [hrpos.ne']
  · intro v hv
    have hnv : v ∉ (fun w : LinearMap.range L => c + w.val) '' Set.univ := by
      rintro ⟨w, _, rfl⟩
      exact hv (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩)
    rw [hq_val v, if_neg hnv, Real.negMulLog_zero]

/-! ### Option and ZMod 2 helpers -/

private lemma sum_zmod2 (f : ZMod 2 → ℝ) : ∑ ε : ZMod 2, f ε = f 0 + f 1 := by
  have h1 : (0 : ZMod 2) ≠ 1 := by decide
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
    ext x
    rcases zmod2_cases x with rfl | rfl <;> simp
  rw [huniv, Finset.sum_pair h1]

private lemma summable_option_iff {α : Type*} (f : Option α → ℝ) :
    Summable f ↔ Summable (fun a : α => f (some a)) := by
  rw [← Finset.summable_compl_iff ({none} : Finset (Option α))]
  let e : α ≃ {x : Option α // x ∉ ({none} : Finset (Option α))} :=
    { toFun := fun a => ⟨some a, by simp⟩
      invFun := fun x => match h : x.val with
        | some a => a
        | none => absurd (by simp [h]) x.property
      left_inv := fun a => rfl
      right_inv := fun x => by
        rcases x with ⟨x, hx⟩
        cases x with
        | none => exact absurd (by simp) hx
        | some a => rfl }
  exact (e.summable_iff (f := fun x : {x : Option α // x ∉ ({none} : Finset (Option α))} => f x.val)).symm

private lemma tsum_option_eq {α : Type*} (f : Option α → ℝ) (hf : Summable f) :
    (∑' x : Option α, f x) = f none + ∑' a : α, f (some a) := by
  rw [hf.tsum_eq_add_tsum_ite none]
  congr 1
  have heq : (fun x : Option α => if x = none then 0 else f x) =
      Function.extend Option.some (fun a : α => f (some a)) 0 := by
    ext x
    cases x with
    | none =>
      rw [if_pos rfl]
      symm
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨a, ha⟩
      exact Option.some_ne_none a ha
    | some a =>
      rw [if_neg (Option.some_ne_none a)]
      exact (Option.some_injective α |>.extend_apply (fun a => f (some a)) 0 a).symm
  rw [heq, tsum_extend_zero (Option.some_injective α)]

/-! ### Skeleton coupling helpers -/

def skelLaw (μ : ExpTailSymmetricLaw) (u : W9) : Option W9 → ℝ
  | none => 2 * min (μ.prob 1) (μ.prob u)
  | some γ =>
      let p := min (μ.prob 1) (μ.prob u)
      if γ = 1 then μ.prob 1 - p else if γ = u then μ.prob u - p else μ.prob γ

def skelStep (u : W9) : Option W9 → ZMod 2 → W9
  | some γ, _ => γ
  | none, ε => if ε = 0 then 1 else u

lemma skelLaw_nonneg (μ : ExpTailSymmetricLaw) (u : W9) (s : Option W9) :
    0 ≤ skelLaw μ u s := by
  cases s with
  | none =>
    change 0 ≤ 2 * min (μ.prob 1) (μ.prob u)
    linarith [lt_min (μ.pos 1) (μ.pos u)]
  | some γ =>
    simp only [skelLaw]
    split_ifs
    · linarith [min_le_left (μ.prob 1) (μ.prob u)]
    · linarith [min_le_right (μ.prob 1) (μ.prob u)]
    · exact (μ.pos γ).le

private lemma skelLaw_some_diff (μ : ExpTailSymmetricLaw) (u : W9) (hu : u ≠ 1) (γ : W9) :
    skelLaw μ u (some γ) =
      μ.prob γ - (if γ = 1 then min (μ.prob 1) (μ.prob u) else 0) -
        (if γ = u then min (μ.prob 1) (μ.prob u) else 0) := by
  simp only [skelLaw]
  by_cases h1 : γ = 1
  · subst h1; simp [Ne.symm hu]
  · by_cases h2 : γ = u
    · subst h2; simp [h1]
    · simp [h1, h2]

lemma skelLaw_summable_and_tsum (μ : ExpTailSymmetricLaw) (u : W9) (hu : u ≠ 1) :
    Summable (skelLaw μ u) ∧ ∑' s : Option W9, skelLaw μ u s = 1 := by
  set p := min (μ.prob 1) (μ.prob u)
  have hS_some : Summable (fun γ : W9 => skelLaw μ u (some γ)) :=
    Summable.of_nonneg_of_le (fun γ => skelLaw_nonneg μ u (some γ))
      (fun γ => by rw [skelLaw_some_diff μ u hu γ]; split_ifs <;> linarith [lt_min (μ.pos 1) (μ.pos u)])
      μ.summable_prob
  have hS : Summable (skelLaw μ u) := (summable_option_iff _).mpr hS_some
  refine ⟨hS, ?_⟩
  rw [tsum_option_eq _ hS]
  have h1 : Summable (fun γ : W9 => if γ = 1 then p else 0) :=
    summable_of_ne_finset_zero (s := {1}) fun γ hγ => if_neg (by simpa using hγ)
  have h2 : Summable (fun γ : W9 => if γ = u then p else 0) :=
    summable_of_ne_finset_zero (s := {u}) fun γ hγ => if_neg (by simpa using hγ)
  have hts1 : (∑' γ : W9, if γ = 1 then p else 0) = p := by
    rw [tsum_eq_single (1 : W9)]
    · simp
    · intro x hx; simp [hx]
  have hts2 : (∑' γ : W9, if γ = u then p else 0) = p := by
    rw [tsum_eq_single u]
    · simp
    · intro x hx; simp [hx]
  have hsome_tsum : (∑' γ : W9, skelLaw μ u (some γ)) = 1 - 2 * p := by
    simp_rw [skelLaw_some_diff μ u hu]
    rw [Summable.tsum_sub (μ.summable_prob.sub h1) h2, Summable.tsum_sub μ.summable_prob h1,
        μ.tsum_prob, hts1, hts2]
    ring
  rw [hsome_tsum]
  change 2 * p + (1 - 2 * p) = 1
  ring

private lemma skelStep_law_one (μ : ExpTailSymmetricLaw) (u : W9) (hu : u ≠ 1)
    (g : W9 → ℝ) (hg0 : ∀ γ, 0 ≤ g γ) (M : ℝ) (hgM : ∀ γ, g γ ≤ M) :
    ∑' γ : W9, μ.prob γ * g γ =
      ∑' s : Option W9, skelLaw μ u s * ((1 / 2 : ℝ) * ∑ ε : ZMod 2, g (skelStep u s ε)) := by
  set p := min (μ.prob 1) (μ.prob u)
  have hS_skel := (skelLaw_summable_and_tsum μ u hu).1
  have hS1 : Summable (fun γ : W9 => μ.prob γ * g γ) :=
    Summable.of_nonneg_of_le (fun γ => mul_nonneg (μ.pos γ).le (hg0 γ))
      (fun γ => mul_le_mul_of_nonneg_left (hgM γ) (μ.pos γ).le) (μ.summable_prob.mul_right M)
  have hS2 : Summable (fun s : Option W9 => skelLaw μ u s * ((1 / 2 : ℝ) * ∑ ε : ZMod 2, g (skelStep u s ε))) := by
    refine Summable.of_nonneg_of_le
      (fun s => mul_nonneg (skelLaw_nonneg μ u s) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => hg0 _)))
      (fun s => mul_le_mul_of_nonneg_left ?_ (skelLaw_nonneg μ u s))
      (hS_skel.mul_right M)
    rw [sum_zmod2]
    linarith [hgM (skelStep u s 0), hgM (skelStep u s 1)]
  rw [tsum_option_eq _ hS2]
  have hnone : skelLaw μ u none * ((1 / 2 : ℝ) * ∑ ε : ZMod 2, g (skelStep u none ε)) = p * g 1 + p * g u := by
    rw [sum_zmod2]
    have h0 : skelStep u none 0 = 1 := rfl
    have h1 : skelStep u none 1 = u := by simp [skelStep]
    rw [h0, h1]
    change (2 * p) * ((1 / 2 : ℝ) * (g 1 + g u)) = p * g 1 + p * g u
    ring
  have hsome : ∀ γ : W9, skelLaw μ u (some γ) * ((1 / 2 : ℝ) * ∑ ε : ZMod 2, g (skelStep u (some γ) ε)) =
      skelLaw μ u (some γ) * g γ := by
    intro γ
    rw [sum_zmod2]
    simp only [skelStep]
    ring
  simp_rw [hnone, hsome]
  have h1 : Summable (fun γ : W9 => if γ = 1 then p * g 1 else 0) :=
    summable_of_ne_finset_zero (s := {1}) fun γ hγ => if_neg (by simpa using hγ)
  have h2 : Summable (fun γ : W9 => if γ = u then p * g u else 0) :=
    summable_of_ne_finset_zero (s := {u}) fun γ hγ => if_neg (by simpa using hγ)
  have hts1 : (∑' γ : W9, if γ = 1 then p * g 1 else 0) = p * g 1 := by
    rw [tsum_eq_single (1 : W9)]; · simp
    · intro x hx; simp [hx]
  have hts2 : (∑' γ : W9, if γ = u then p * g u else 0) = p * g u := by
    rw [tsum_eq_single u]; · simp
    · intro x hx; simp [hx]
  have hdecomp : ∀ γ : W9, skelLaw μ u (some γ) * g γ =
      (μ.prob γ * g γ - if γ = 1 then p * g 1 else 0) - if γ = u then p * g u else 0 := by
    intro γ
    rw [skelLaw_some_diff μ u hu γ]
    by_cases h1' : γ = 1
    · subst h1'; simp [Ne.symm hu]; ring
    · by_cases h2' : γ = u
      · subst h2'; simp [h1']; ring
      · simp [h1', h2']
  simp_rw [hdecomp]
  rw [Summable.tsum_sub (hS1.sub h1) h2, Summable.tsum_sub hS1 h1, hts1, hts2]
  ring

lemma skelStep_law_fin (μ : ExpTailSymmetricLaw) (u : W9) (hu : u ≠ 1) :
    ∀ (k : ℕ) (f : (Fin k → W9) → ℝ) (hf0 : ∀ w, 0 ≤ f w) (M : ℝ) (hfM : ∀ w, f w ≤ M),
      ∑' w : Fin k → W9, probN μ k w * f w =
        ∑' s : Fin k → Option W9, (∏ t : Fin k, skelLaw μ u (s t)) *
          ((∑ ε : Fin k → ZMod 2, f (fun t => skelStep u (s t) (ε t))) / (2 : ℝ) ^ k) := by
  have hS_skel := skelLaw_summable_and_tsum μ u hu
  intro k
  induction k with
  | zero =>
    intro f _ _ _
    rw [tsum_fintype, tsum_fintype, Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique]
    simp [probN]
    congr 1; ext t; exact Fin.elim0 t
  | succ k ih =>
    intro f hf0 M hfM
    have hM0 : 0 ≤ M := le_trans (hf0 (fun _ => 1)) (hfM (fun _ => 1))
    let eW := finConsEquiv W9 k
    let eS := finConsEquiv (Option W9) k
    let eE := finConsEquiv (ZMod 2) k
    have hrewL : ∀ w : Fin (k + 1) → W9,
        probN μ (k + 1) w * f w =
          μ.prob (eW w).1 * (probN μ k (eW w).2 * f (Fin.cons (α := fun _ => W9) (eW w).1 (eW w).2)) := by
      intro w
      change (∏ t : Fin (k + 1), μ.prob (w t)) * f w =
        μ.prob (w 0) * (probN μ k (Fin.tail w) * f (Fin.cons (α := fun _ => W9) (w 0) (Fin.tail w)))
      rw [Fin.prod_univ_succ, Fin.cons_self_tail, mul_assoc]; rfl
    simp_rw [hrewL]
    rw [eW.tsum_eq (fun q : W9 × (Fin k → W9) =>
      μ.prob q.1 * (probN μ k q.2 * f (Fin.cons (α := fun _ => W9) q.1 q.2)))]
    have hsumL : Summable (fun q : W9 × (Fin k → W9) =>
        μ.prob q.1 * (probN μ k q.2 * f (Fin.cons (α := fun _ => W9) q.1 q.2))) := by
      refine Summable.of_nonneg_of_le
        (fun q => mul_nonneg (μ.pos q.1).le (mul_nonneg (probN_nonneg μ k q.2) (hf0 _)))
        (fun q => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hfM _) (probN_nonneg μ k q.2)) (μ.pos q.1).le)
        (μ.summable_prob.mul_of_nonneg ((probN_summable μ k).mul_right M)
          (fun γ => (μ.pos γ).le) (fun v => mul_nonneg (probN_nonneg μ k v) hM0))
    rw [hsumL.tsum_prod' (fun _ => hsumL.comp_injective (Prod.mk_right_injective _))]
    simp_rw [tsum_mul_left]
    have hinner_bd : ∀ γ : W9,
        0 ≤ (∑' v : Fin k → W9, probN μ k v * f (Fin.cons (α := fun _ => W9) γ v)) ∧
        (∑' v : Fin k → W9, probN μ k v * f (Fin.cons (α := fun _ => W9) γ v)) ≤ M := by
      intro γ
      refine ⟨tsum_nonneg fun v => mul_nonneg (probN_nonneg μ k v) (hf0 _), ?_⟩
      calc ∑' v : Fin k → W9, probN μ k v * f (Fin.cons (α := fun _ => W9) γ v)
          ≤ ∑' v : Fin k → W9, probN μ k v * M :=
            Summable.tsum_le_tsum (fun v => mul_le_mul_of_nonneg_left (hfM _) (probN_nonneg μ k v))
              (Summable.of_nonneg_of_le (fun v => mul_nonneg (probN_nonneg μ k v) (hf0 _))
                (fun v => mul_le_mul_of_nonneg_left (hfM _) (probN_nonneg μ k v)) ((probN_summable μ k).mul_right M))
              ((probN_summable μ k).mul_right M)
        _ = M := by rw [tsum_mul_right, probN_tsum, one_mul]
    rw [skelStep_law_one μ u hu (fun γ => ∑' v : Fin k → W9, probN μ k v * f (Fin.cons (α := fun _ => W9) γ v))
      (fun γ => (hinner_bd γ).1) M (fun γ => (hinner_bd γ).2)]
    have hstep_ih : ∀ s₀ : Option W9,
        skelLaw μ u s₀ * ((1 / 2 : ℝ) * ∑ ε₀ : ZMod 2, ∑' v : Fin k → W9, probN μ k v * f (Fin.cons (α := fun _ => W9) (skelStep u s₀ ε₀) v)) =
        ∑' s' : Fin k → Option W9, skelLaw μ u s₀ * (∏ t : Fin k, skelLaw μ u (s' t)) *
          ((∑ ε : Fin (k + 1) → ZMod 2, f (fun t => skelStep u (Fin.cons (α := fun _ => Option W9) s₀ s' t) (ε t))) / (2 : ℝ) ^ (k + 1)) := by
      intro s₀
      have hih_each : ∀ ε₀ : ZMod 2,
          (∑' v : Fin k → W9, probN μ k v * f (Fin.cons (α := fun _ => W9) (skelStep u s₀ ε₀) v)) =
          ∑' s' : Fin k → Option W9, (∏ t : Fin k, skelLaw μ u (s' t)) *
            ((∑ ε' : Fin k → ZMod 2, f (Fin.cons (α := fun _ => W9) (skelStep u s₀ ε₀) (fun t => skelStep u (s' t) (ε' t)))) / (2 : ℝ) ^ k) :=
        fun ε₀ => ih (fun v => f (Fin.cons (α := fun _ => W9) (skelStep u s₀ ε₀) v)) (fun _ => hf0 _) M (fun _ => hfM _)
      simp_rw [hih_each]
      have hS_each : ∀ ε₀ : ZMod 2, Summable (fun s' : Fin k → Option W9 =>
          (∏ t : Fin k, skelLaw μ u (s' t)) *
            ((∑ ε' : Fin k → ZMod 2, f (Fin.cons (α := fun _ => W9) (skelStep u s₀ ε₀) (fun t => skelStep u (s' t) (ε' t)))) / (2 : ℝ) ^ k)) := by
        intro ε₀
        refine Summable.of_nonneg_of_le
          (fun s' => mul_nonneg (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _)
            (div_nonneg (Finset.sum_nonneg fun _ _ => hf0 _) (by positivity)))
          (fun s' => mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _))
          ((summable_and_tsum_prod_law (skelLaw μ u) (skelLaw_nonneg μ u) hS_skel.1 hS_skel.2 k).1.mul_right M)
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
        calc ∑ ε' : Fin k → ZMod 2, f (Fin.cons (α := fun _ => W9) (skelStep u s₀ ε₀) (fun t => skelStep u (s' t) (ε' t)))
            ≤ ∑ _ε' : Fin k → ZMod 2, M := Finset.sum_le_sum fun _ _ => hfM _
          _ = M * (2 : ℝ) ^ k := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card 2,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
              ring
      rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun ε₀ _ => hS_each ε₀), ← tsum_mul_left, ← tsum_mul_left]
      congr 1; ext s'
      have hsum_split : (∑ ε : Fin (k + 1) → ZMod 2, f (fun t => skelStep u (Fin.cons (α := fun _ => Option W9) s₀ s' t) (ε t))) =
          ∑ ε₀ : ZMod 2, ∑ ε' : Fin k → ZMod 2,
            f (Fin.cons (α := fun _ => W9) (skelStep u s₀ ε₀) (fun t => skelStep u (s' t) (ε' t))) := by
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv eE _ _ fun ε => ?_
        congr 1; ext t
        refine Fin.cases ?_ (fun i => ?_) t
        · simp [eE, finConsEquiv, Fin.cons_zero]
        · simp [eE, finConsEquiv, Fin.cons_succ, Fin.tail]
      rw [hsum_split, ← Finset.mul_sum, ← Finset.sum_div]
      have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      rw [hpow]; ring
    simp_rw [hstep_ih]
    have hrewR : ∀ s : Fin (k + 1) → Option W9,
        (∏ t : Fin (k + 1), skelLaw μ u (s t)) *
          ((∑ ε : Fin (k + 1) → ZMod 2, f (fun t => skelStep u (s t) (ε t))) / (2 : ℝ) ^ (k + 1)) =
        skelLaw μ u (eS s).1 * (∏ t : Fin k, skelLaw μ u ((eS s).2 t)) *
          ((∑ ε : Fin (k + 1) → ZMod 2, f (fun t => skelStep u (Fin.cons (α := fun _ => Option W9) (eS s).1 (eS s).2 t) (ε t))) / (2 : ℝ) ^ (k + 1)) := by
      intro s
      have h1 : (∏ t : Fin (k + 1), skelLaw μ u (s t)) = skelLaw μ u (s 0) * ∏ t : Fin k, skelLaw μ u (Fin.tail s t) :=
        Fin.prod_univ_succ (fun t => skelLaw μ u (s t))
      have h2 : Fin.cons (α := fun _ => Option W9) (s 0) (Fin.tail s) = s := Fin.cons_self_tail s
      change (∏ t : Fin (k + 1), skelLaw μ u (s t)) * _ =
        skelLaw μ u (s 0) * (∏ t : Fin k, skelLaw μ u (Fin.tail s t)) *
          ((∑ ε : Fin (k + 1) → ZMod 2, f (fun t => skelStep u (Fin.cons (α := fun _ => Option W9) (s 0) (Fin.tail s) t) (ε t))) / (2 : ℝ) ^ (k + 1))
      rw [h1, h2]
    simp_rw [hrewR]
    rw [eS.tsum_eq (fun q : Option W9 × (Fin k → Option W9) =>
      skelLaw μ u q.1 * (∏ t : Fin k, skelLaw μ u (q.2 t)) *
        ((∑ ε : Fin (k + 1) → ZMod 2, f (fun t => skelStep u (Fin.cons (α := fun _ => Option W9) q.1 q.2 t) (ε t))) / (2 : ℝ) ^ (k + 1)))]
    have hsumR : Summable (fun q : Option W9 × (Fin k → Option W9) =>
        skelLaw μ u q.1 * (∏ t : Fin k, skelLaw μ u (q.2 t)) *
          ((∑ ε : Fin (k + 1) → ZMod 2, f (fun t => skelStep u (Fin.cons (α := fun _ => Option W9) q.1 q.2 t) (ε t))) / (2 : ℝ) ^ (k + 1))) := by
      have havg : ∀ q : Option W9 × (Fin k → Option W9),
          (∑ ε : Fin (k + 1) → ZMod 2, f (fun t => skelStep u (Fin.cons (α := fun _ => Option W9) q.1 q.2 t) (ε t))) / (2 : ℝ) ^ (k + 1) ≤ M := by
        intro q
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1))]
        calc ∑ ε : Fin (k + 1) → ZMod 2, f (fun t => skelStep u (Fin.cons (α := fun _ => Option W9) q.1 q.2 t) (ε t))
            ≤ ∑ _ε : Fin (k + 1) → ZMod 2, M := Finset.sum_le_sum fun _ _ => hfM _
          _ = M * (2 : ℝ) ^ (k + 1) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card 2,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
              ring
      refine Summable.of_nonneg_of_le
        (fun q => mul_nonneg (mul_nonneg (skelLaw_nonneg μ u q.1) (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _))
          (div_nonneg (Finset.sum_nonneg fun _ _ => hf0 _) (by positivity)))
        (fun q => by
          calc skelLaw μ u q.1 * (∏ t : Fin k, skelLaw μ u (q.2 t)) * _
              ≤ skelLaw μ u q.1 * (∏ t : Fin k, skelLaw μ u (q.2 t)) * M :=
                mul_le_mul_of_nonneg_left (havg q) (mul_nonneg (skelLaw_nonneg μ u q.1) (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _))
            _ = skelLaw μ u q.1 * ((∏ t : Fin k, skelLaw μ u (q.2 t)) * M) := by ring)
        (hS_skel.1.mul_of_nonneg ((summable_and_tsum_prod_law (skelLaw μ u) (skelLaw_nonneg μ u) hS_skel.1 hS_skel.2 k).1.mul_right M)
          (skelLaw_nonneg μ u) (fun s' => mul_nonneg (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _) hM0))
    rw [hsumR.tsum_prod' (fun _ => hsumR.comp_injective (Prod.mk_right_injective _))]

/-! ### Main theorem `walksMarked_entropy` -/

set_option maxHeartbeats 600000 in
theorem walksMarked_entropy
    {Γ : Type} [Group Γ] [DecidableEq Γ] [Countable Γ]
    (π : W9 →* Γ) (μ : ExpTailSymmetricLaw)
    {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (ρ : W9 →* (V ≃ₗ[ZMod 2] V)) (b : W9 → V)
    (hb : ∀ x y : W9, b (x * y) = b x + ρ x (b y))
    (hker : ∀ x : W9, π x = 1 → b x = 0)
    (u : W9) (hu : ρ u = 1) (hbu : b u ≠ 0)
    (n : ℕ) :
    (min (μ.prob 1) (μ.prob u) * Real.log 2) *
      (∫ ω, (Module.finrank (ZMod 2)
        ↥(⨆ t : Fin n,
          (Submodule.span (ZMod 2) ({b u} : Set V)).map
            (ρ (groupWalkPos ω t.val)).toLinearMap) : ℝ) ∂(pathMeasure μ)) ≤
      shannonEntropy (convPow π μ n) := by
  have hb1 : b 1 = 0 := by
    have h := hb 1 1
    simp only [mul_one, map_one] at h
    change b 1 = b 1 + b 1 at h
    have h0 : b 1 + 0 = b 1 + b 1 := by rwa [add_zero]
    exact (add_left_cancel h0).symm
  have hu_ne : u ≠ 1 := fun h => hbu (h ▸ hb1)
  set p := min (μ.prob 1) (μ.prob u)
  have hp_pos : 0 < p := lt_min (μ.pos 1) (μ.pos u)
  have hS_skel := skelLaw_summable_and_tsum μ u hu_ne
  let skelN : (Fin n → Option W9) → ℝ := fun s => ∏ t : Fin n, skelLaw μ u (s t)
  have hskelN0 : ∀ s, 0 ≤ skelN s := fun s => Finset.prod_nonneg fun t _ => skelLaw_nonneg μ u (s t)
  have hskelNS : Summable skelN :=
    (summable_and_tsum_prod_law (skelLaw μ u) (skelLaw_nonneg μ u) hS_skel.1 hS_skel.2 n).1
  have hskelN1 : ∑' s, skelN s = 1 :=
    (summable_and_tsum_prod_law (skelLaw μ u) (skelLaw_nonneg μ u) hS_skel.1 hS_skel.2 n).2
  -- Step 1: Data processing from convPow π μ n to the law of b(X_n)
  let bLaw : V → ℝ := fun v =>
    ∑' w : Fin n → W9, if b (finWalkPos w n) = v then probN μ n w else 0
  have hb_factor : ∀ x y : W9, π x = π y → b x = b y := by
    intro x y hxy
    have h1 : π (x⁻¹ * y) = 1 := by rw [map_mul, map_inv, hxy, inv_mul_cancel]
    have h0 : b (x⁻¹ * y) = 0 := hker _ h1
    have hy : y = x * (x⁻¹ * y) := by group
    rw [hy, hb, h0, map_zero, add_zero]
  have hbLaw_le_convPow : shannonEntropy bLaw ≤ shannonEntropy (convPow π μ n) := by
    let f : Γ → V := fun g =>
      if hg : ∃ x : W9, π x = g then b hg.choose else 0
    have hf_eq : ∀ x : W9, f (π x) = b x := by
      intro x
      have hx : ∃ y : W9, π y = π x := ⟨x, rfl⟩
      simp only [f, dif_pos hx]
      exact hb_factor hx.choose x hx.choose_spec
    have hconv_pf := shannonEntropy_pushforward_le (probN μ n) (probN_nonneg μ n)
      (probN_summable μ n) (probN_tsum μ n) (summable_negMulLog_probN μ n)
      (fun w : Fin n → W9 => π (finWalkPos w n))
    have hconv_eq : (fun g : Γ => ∑' w : Fin n → W9, if π (finWalkPos w n) = g then probN μ n w else 0) =
        convPow π μ n := by
      ext g; exact (convPow_eq_tsum_probN π μ n g).symm
    rw [hconv_eq] at hconv_pf
    have hconv0 : ∀ g, 0 ≤ convPow π μ n g := fun g => by
      rw [convPow_eq_tsum_probN]
      exact tsum_nonneg fun w => by split_ifs; exact probN_nonneg μ n w; exact le_rfl
    have hconvS_fib := fiber_tsum_nonneg (fun w : Fin n → W9 => π (finWalkPos w n))
      (probN μ n) (probN_nonneg μ n) (probN_summable μ n)
    rw [hconv_eq, probN_tsum] at hconvS_fib
    have hb_pf := shannonEntropy_pushforward_le (convPow π μ n) hconv0 hconvS_fib.1 hconvS_fib.2 hconv_pf.1 f
    have hb_eq : (fun v : V => ∑' g : Γ, if f g = v then convPow π μ n g else 0) = bLaw := by
      ext v
      have hfib_v := fiber_tsum_nonneg (fun w : Fin n → W9 => π (finWalkPos w n))
        (fun w => if f (π (finWalkPos w n)) = v then probN μ n w else 0)
        (fun w => by split_ifs; exact probN_nonneg μ n w; exact le_rfl)
        (Summable.of_nonneg_of_le (fun w => by split_ifs; exact probN_nonneg μ n w; exact le_rfl)
          (fun w => by split_ifs; exact le_rfl; exact probN_nonneg μ n w) (probN_summable μ n))
      have h1 : (∑' g : Γ, if f g = v then convPow π μ n g else (0 : ℝ)) =
          ∑' g : Γ, ∑' w : Fin n → W9,
            if π (finWalkPos w n) = g then
              (if f (π (finWalkPos w n)) = v then probN μ n w else 0)
            else 0 := by
        congr 1; ext g
        by_cases hgv : f g = v
        · rw [if_pos hgv, convPow_eq_tsum_probN]
          congr 1; ext w
          by_cases hw : π (finWalkPos w n) = g
          · rw [if_pos hw, if_pos hw, hw, if_pos hgv]
          · rw [if_neg hw, if_neg hw]
        · rw [if_neg hgv]
          have hz : (fun w : Fin n → W9 =>
              if π (finWalkPos w n) = g then
                (if f (π (finWalkPos w n)) = v then probN μ n w else 0)
              else 0) = fun _ => (0 : ℝ) := by
            ext w
            by_cases hw : π (finWalkPos w n) = g
            · rw [if_pos hw, hw, if_neg hgv]
            · rw [if_neg hw]
          rw [hz, tsum_zero]
      rw [h1, hfib_v.2]
      unfold bLaw
      congr 1; ext w; rw [hf_eq]
    rw [hb_eq] at hb_pf
    exact hb_pf.2
  -- Step 2: Express b(finWalkPos (skelStep u s ε) n) as affine function of ε
  have hrho_step : ∀ (s : Option W9) (ε : ZMod 2), ρ (skelStep u s ε) = ρ (skelStep u s 0) := by
    rintro (_ | γ) ε
    · simp only [skelStep]
      split_ifs
      · rfl
      · simp [hu]
    · rfl
  let skelPos : (Fin n → Option W9) → ℕ → W9 :=
    fun s t => finWalkPos (fun i => skelStep u (s i) 0) t
  have hrho_pos : ∀ (s : Fin n → Option W9) (ε : Fin n → ZMod 2) (t : ℕ),
      ρ (finWalkPos (fun i => skelStep u (s i) (ε i)) t) = ρ (skelPos s t) := by
    intro s ε t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [skelPos, finWalkPos]
      split_ifs with ht
      · rw [map_mul, map_mul, ih, hrho_step]
      · exact ih
  have hb_finWalkPos : ∀ {k : ℕ} (w : Fin k → W9),
      b (finWalkPos w k) = ∑ t : Fin k, ρ (finWalkPos w t.val) (b (w t)) := by
    intro k
    induction k with
    | zero => intro w; simp [finWalkPos, hb1]
    | succ k ih =>
      intro w
      rw [finWalkPos_succ_last, hb, Fin.sum_univ_castSucc, ih (fun i => w i.castSucc)]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [← finWalkPos_castSucc w t.val (le_of_lt t.isLt)]
        rfl
      · rw [← finWalkPos_castSucc w k le_rfl]
        rfl
  let vec : (Fin n → Option W9) → Fin n → V :=
    fun s t => ρ (skelPos s t.val) (b u)
  let baseConst : (Fin n → Option W9) → V :=
    fun s => ∑ t : Fin n, if s t = none then 0 else ρ (skelPos s t.val) (b (skelStep u (s t) 0))
  let linMap : (Fin n → Option W9) → ((Fin n → ZMod 2) →ₗ[ZMod 2] V) := fun s =>
    { toFun := fun ε => ∑ t : Fin n, if s t = none then (ε t) • vec s t else 0
      map_add' := fun ε₁ ε₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs
        · simp [add_smul]
        · simp
      map_smul' := fun a ε => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs
        · simp [smul_smul]
        · simp }
  have hb_affine : ∀ (s : Fin n → Option W9) (ε : Fin n → ZMod 2),
      b (finWalkPos (fun i => skelStep u (s i) (ε i)) n) = baseConst s + linMap s ε := by
    intro s ε
    rw [hb_finWalkPos]
    simp only [baseConst, linMap, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hrho_pos s ε t.val]
    cases hs : s t with
    | none =>
      simp only [if_pos rfl, zero_add]
      rcases zmod2_cases (ε t) with hε | hε
      · rw [hε]; simp [skelStep, hb1]
      · rw [hε]; simp [skelStep, vec]
    | some γ =>
      simp only [Option.some_ne_none, ↓reduceIte, add_zero, skelStep]
  have hrange_eq : ∀ s : Fin n → Option W9,
      LinearMap.range (linMap s) =
        ⨆ t : {t : Fin n // s t = none}, Submodule.span (ZMod 2) ({vec s t.val} : Set V) := by
    intro s
    apply le_antisymm
    · rintro v ⟨ε, rfl⟩
      simp only [linMap, LinearMap.coe_mk, AddHom.coe_mk]
      refine Submodule.sum_mem _ fun t _ => ?_
      by_cases ht : s t = none
      · rw [if_pos ht]
        exact Submodule.mem_iSup_of_mem ⟨t, ht⟩
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
      · rw [if_neg ht]; exact Submodule.zero_mem _
    · refine iSup_le fun ⟨t, ht⟩ => ?_
      rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨Pi.single t 1, ?_⟩
      simp only [linMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single t]
      · simp [ht]
      · intro r _ hrt
        split_ifs
        · simp [Pi.single_eq_of_ne hrt]
        · rfl
      · intro h; exact absurd (Finset.mem_univ t) h
  let condLaw : (Fin n → Option W9) → V → ℝ := fun s v =>
    ((Finset.univ.filter fun ε : Fin n → ZMod 2 => baseConst s + linMap s ε = v).card : ℝ) / (2 : ℝ) ^ n
  have hcond_eq : ∀ (s : Fin n → Option W9) (v : V),
      condLaw s v =
        (∑ ε : Fin n → ZMod 2, if b (finWalkPos (fun i => skelStep u (s i) (ε i)) n) = v then (1 : ℝ) else 0) / (2 : ℝ) ^ n := by
    intro s v
    simp only [condLaw, hb_affine, Finset.sum_boole]
  have hbLaw_mix : ∀ v : V, bLaw v = ∑' s, skelN s * condLaw s v := by
    intro v
    have h := skelStep_law_fin μ u hu_ne n (fun w => if b (finWalkPos w n) = v then (1 : ℝ) else 0)
      (fun w => by split_ifs <;> norm_num) 1 (fun w => by split_ifs <;> norm_num)
    simp only [mul_ite, mul_one, mul_zero] at h
    unfold bLaw
    rw [h]
    congr 1; ext s
    rw [hcond_eq]
  -- Step 3: Jensen inequality + swap sums over v and s
  have hcond0 : ∀ s v, 0 ≤ condLaw s v := fun s v => by positivity
  have hcond1 : ∀ s v, condLaw s v ≤ 1 := fun s v => by
    rw [div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
    have hle : (Finset.univ.filter fun ε : Fin n → ZMod 2 => baseConst s + linMap s ε = v).card ≤
        Fintype.card (Fin n → ZMod 2) := Finset.card_le_univ _
    have hc : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by
      simp [ZMod.card 2]
    rw [← hc]; exact_mod_cast hle
  have hcond_ent : ∀ s : Fin n → Option W9,
      shannonEntropy (condLaw s) =
        (Module.finrank (ZMod 2) ↥(⨆ t : {t : Fin n // s t = none}, Submodule.span (ZMod 2) ({vec s t.val} : Set V)) : ℝ) *
          Real.log 2 := by
    intro s
    rw [← hrange_eq s]
    exact affine_uniform_entropy (linMap s) (baseConst s)
  have hcond_fin_supp : ∀ s : Fin n → Option W9,
      (Function.support (fun v => Real.negMulLog (condLaw s v))).Finite := by
    intro s
    refine (Set.finite_range (fun ε : Fin n → ZMod 2 => baseConst s + linMap s ε)).subset ?_
    intro v hv
    by_contra hnv
    apply hv
    have hemp : (Finset.univ.filter fun ε : Fin n → ZMod 2 => baseConst s + linMap s ε = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ε _ hε; exact hnv ⟨ε, hε⟩
    simp [condLaw, hemp]
  have hfinrank_le_n : ∀ s : Fin n → Option W9,
      Module.finrank (ZMod 2) ↥(⨆ t : {t : Fin n // s t = none}, Submodule.span (ZMod 2) ({vec s t.val} : Set V)) ≤ n := by
    intro s
    rw [← hrange_eq s]
    calc Module.finrank (ZMod 2) ↥(LinearMap.range (linMap s))
        ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) := LinearMap.finrank_range_le (linMap s)
      _ = n := by simp
  have hcond_ent_bd : ∀ s, 0 ≤ shannonEntropy (condLaw s) ∧ shannonEntropy (condLaw s) ≤ (n : ℝ) * Real.log 2 := by
    intro s
    rw [hcond_ent s]
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)),
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hfinrank_le_n s)) (Real.log_nonneg (by norm_num))⟩
  let G : (Fin n → Option W9) → V → ℝ := fun s v => skelN s * Real.negMulLog (condLaw s v)
  have hcond_summable : ∀ s : Fin n → Option W9, Summable (fun v : V => G s v) := by
    intro s
    refine (summable_of_ne_finset_zero (s := (hcond_fin_supp s).toFinset) fun v hv => ?_).mul_left (skelN s)
    by_contra hne
    exact hv ((hcond_fin_supp s).mem_toFinset.mpr hne)
  have hsum_sv : Summable (Function.uncurry G) := by
    refine (summable_prod_of_nonneg (f := Function.uncurry G)
      (fun q => mul_nonneg (hskelN0 q.1) (Real.negMulLog_nonneg (hcond0 q.1 q.2) (hcond1 q.1 q.2)))).mpr ?_
    refine ⟨fun s => hcond_summable s, ?_⟩
    have heq : (fun s => ∑' v, Function.uncurry G (s, v)) = (fun s => skelN s * shannonEntropy (condLaw s)) := by
      ext s; dsimp only [Function.uncurry, G]; rw [tsum_mul_left]; rfl
    rw [heq]
    exact Summable.of_nonneg_of_le (fun s => mul_nonneg (hskelN0 s) (hcond_ent_bd s).1)
      (fun s => mul_le_mul_of_nonneg_left (hcond_ent_bd s).2 (hskelN0 s))
      (hskelNS.mul_right ((n : ℝ) * Real.log 2))
  have hbLaw_summable_H : Summable (fun v => Real.negMulLog (bLaw v)) :=
    (shannonEntropy_pushforward_le (probN μ n) (probN_nonneg μ n) (probN_summable μ n) (probN_tsum μ n)
      (summable_negMulLog_probN μ n) (fun w => b (finWalkPos w n))).1
  have hcond_le_bLaw : (∑' s, skelN s * shannonEntropy (condLaw s)) ≤ shannonEntropy bLaw := by
    have hjens : ∀ v : V, (∑' s, G s v) ≤ Real.negMulLog (bLaw v) := fun v => by
      rw [hbLaw_mix v]
      exact negMulLog_jensen_tsum skelN (fun s => condLaw s v) hskelN0 hskelNS hskelN1
        (fun s => hcond0 s v) (fun s => hcond1 s v)
    have hsum_v : Summable (fun v : V => ∑' s, G s v) :=
      Summable.of_nonneg_of_le
        (fun v => tsum_nonneg fun s => mul_nonneg (hskelN0 s) (Real.negMulLog_nonneg (hcond0 s v) (hcond1 s v)))
        hjens hbLaw_summable_H
    calc ∑' s, skelN s * shannonEntropy (condLaw s)
        = ∑' s, ∑' v, G s v := by
          congr 1; ext s; dsimp only [G]; rw [tsum_mul_left]; rfl
      _ = ∑' v, ∑' s, G s v := (Summable.tsum_comm (f := G) hsum_sv).symm
      _ ≤ ∑' v, Real.negMulLog (bLaw v) := hsum_v.tsum_le_tsum hjens hbLaw_summable_H
  -- Step 4: Causal independence lower bound
  let novel : (Fin n → Option W9) → Fin n → Prop := fun s t =>
    vec s t ∉ ⨆ r : {r : Fin n // r < t}, Submodule.span (ZMod 2) ({vec s r.val} : Set V)
  have hnovel_indep : ∀ t : Fin n,
      (∑' s : Fin n → Option W9, skelN s * (if s t = none ∧ novel s t then (1 : ℝ) else 0)) =
        (2 * p) * (∑' s : Fin n → Option W9, skelN s * (if novel s t then (1 : ℝ) else 0)) := by
    intro t
    have hnovel_congr : ∀ s₁ s₂ : Fin n → Option W9,
        (∀ i : Fin n, i ≠ t → s₁ i = s₂ i) → (novel s₁ t ↔ novel s₂ t) := by
      intro s₁ s₂ hne
      have hvec_eq : ∀ r : Fin n, r.val ≤ t.val → vec s₁ r = vec s₂ r := by
        intro r hr
        simp only [vec, skelPos]
        congr 2
        refine finWalkPos_congr_lt r.val fun i hi => ?_
        have hit : i ≠ t := fun h => by subst h; omega
        rw [hne i hit]
      have heq_t : vec s₁ t = vec s₂ t := hvec_eq t le_rfl
      have heq_sup : (⨆ r : {r : Fin n // r < t}, Submodule.span (ZMod 2) ({vec s₁ r.val} : Set V)) =
          (⨆ r : {r : Fin n // r < t}, Submodule.span (ZMod 2) ({vec s₂ r.val} : Set V)) := by
        congr 1; ext ⟨r, hr⟩
        rw [hvec_eq r (le_of_lt hr)]
      simp only [novel, heq_t, heq_sup]
    let e := Equiv.piSplitAt t (fun _ : Fin n => Option W9)
    let restProb : ({i : Fin n // i ≠ t} → Option W9) → ℝ :=
      fun r => ∏ i : {i : Fin n // i ≠ t}, skelLaw μ u (r i)
    have hprod_split : ∀ s : Fin n → Option W9,
        skelN s = skelLaw μ u (s t) * restProb (fun i => s i.val) := by
      intro s
      simp only [skelN, restProb]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
      congr 1
      refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩)
        (fun _ _ => rfl)
    let restNovel : ({i : Fin n // i ≠ t} → Option W9) → Prop :=
      fun r => novel (e.symm (none, r)) t
    have hnovel_eq : ∀ s : Fin n → Option W9, novel s t ↔ restNovel (fun i => s i.val) := by
      intro s
      refine hnovel_congr s (e.symm (none, fun i => s i.val)) fun i hi => ?_
      have h1 : (e (e.symm (none, fun j : {j : Fin n // j ≠ t} => s j.val))).2 ⟨i, hi⟩ = s i :=
        congrArg (fun p => p.2 ⟨i, hi⟩) (e.apply_symm_apply (none, fun j : {j : Fin n // j ≠ t} => s j.val))
      exact h1.symm
    have hrew1 : ∀ s : Fin n → Option W9,
        skelN s * (if s t = none ∧ novel s t then (1 : ℝ) else 0) =
          (if (e s).1 = none then skelLaw μ u none else 0) * (restProb (e s).2 * (if restNovel (e s).2 then (1 : ℝ) else 0)) := by
      intro s
      have he1 : (e s).1 = s t := rfl
      have he2 : (e s).2 = fun i => s i.val := rfl
      rw [he1, he2, hprod_split s]
      by_cases h1 : s t = none
      · by_cases h2 : restNovel (fun i => s i.val)
        · have h2' : novel s t := (hnovel_eq s).mpr h2
          simp [h1, h2, h2']
        · have h2' : ¬ novel s t := fun h => h2 ((hnovel_eq s).mp h)
          simp [h1, h2, h2']
      · simp [h1]
    have hrew2 : ∀ s : Fin n → Option W9,
        skelN s * (if novel s t then (1 : ℝ) else 0) =
          skelLaw μ u (e s).1 * (restProb (e s).2 * (if restNovel (e s).2 then (1 : ℝ) else 0)) := by
      intro s
      have he1 : (e s).1 = s t := rfl
      have he2 : (e s).2 = fun i => s i.val := rfl
      rw [he1, he2, hprod_split s]
      by_cases h2 : restNovel (fun i => s i.val)
      · have h2' : novel s t := (hnovel_eq s).mpr h2
        simp [h2, h2']
      · have h2' : ¬ novel s t := fun h => h2 ((hnovel_eq s).mp h)
        simp [h2, h2']
    simp_rw [hrew1, hrew2]
    rw [e.tsum_eq (fun q : Option W9 × ({i : Fin n // i ≠ t} → Option W9) =>
          (if q.1 = none then skelLaw μ u none else 0) * (restProb q.2 * (if restNovel q.2 then (1 : ℝ) else 0))),
        e.tsum_eq (fun q : Option W9 × ({i : Fin n // i ≠ t} → Option W9) =>
          skelLaw μ u q.1 * (restProb q.2 * (if restNovel q.2 then (1 : ℝ) else 0)))]
    have hrest_sum : Summable restProb := by
      have hfull : Summable (fun q : Option W9 × ({i : Fin n // i ≠ t} → Option W9) => skelLaw μ u q.1 * restProb q.2) := by
        refine e.summable_iff.mp ?_
        exact hskelNS.congr fun s => hprod_split s
      have hnone_pos : 0 < skelLaw μ u none := by change 0 < 2 * p; linarith
      have hslice : Summable (fun r => skelLaw μ u none * restProb r) :=
        hfull.comp_injective (Prod.mk_right_injective none)
      have hmul := hslice.mul_left (skelLaw μ u none)⁻¹
      exact hmul.congr fun r => by field_simp [hnone_pos.ne']
    have hrest_ind : Summable (fun r => restProb r * (if restNovel r then (1 : ℝ) else 0)) :=
      Summable.of_nonneg_of_le
        (fun r => mul_nonneg (Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _) (by split_ifs <;> norm_num))
        (fun r => by
          by_cases h : restNovel r
          · rw [if_pos h, mul_one]
          · rw [if_neg h, mul_zero]; exact Finset.prod_nonneg fun _ _ => skelLaw_nonneg μ u _) hrest_sum
    have hS_none : Summable (fun a : Option W9 => if a = none then skelLaw μ u none else 0) :=
      summable_of_ne_finset_zero (s := {none}) fun a ha => if_neg (by simpa using ha)
    rw [← tsum_mul_tsum_of_summable_norm hS_none.norm hrest_ind.norm,
        ← tsum_mul_tsum_of_summable_norm hS_skel.1.norm hrest_ind.norm]
    have hts_none : (∑' a : Option W9, if a = none then skelLaw μ u none else 0) = 2 * p := by
      rw [tsum_eq_single none]; · rfl
      · intro a ha; simp [ha]
    rw [hts_none, hS_skel.2, one_mul]
  -- Combine Step 4 over all t : Fin n
  let fullSpanW : (Fin n → W9) → ℝ := fun w =>
    (Module.finrank (ZMod 2)
      ↥(⨆ t : Fin n,
        (Submodule.span (ZMod 2) ({b u} : Set V)).map
          (ρ (finWalkPos w t.val)).toLinearMap) : ℝ)
  have hfullSpan_eq : ∀ s : Fin n → Option W9, ∀ ε : Fin n → ZMod 2,
      fullSpanW (fun i => skelStep u (s i) (ε i)) =
        (∑ t : Fin n, if novel s t then (1 : ℝ) else 0) := by
    intro s ε
    have hmap_span : ∀ t : Fin n,
        (Submodule.span (ZMod 2) ({b u} : Set V)).map
          (ρ (finWalkPos (fun i => skelStep u (s i) (ε i)) t.val)).toLinearMap =
        Submodule.span (ZMod 2) ({vec s t} : Set V) := by
      intro t
      rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap,
          hrho_pos s ε t.val]
    have hsub : (⨆ t : Fin n, (Submodule.span (ZMod 2) ({b u} : Set V)).map
          (ρ (finWalkPos (fun i => skelStep u (s i) (ε i)) t.val)).toLinearMap) =
        ⨆ t : Fin n, Submodule.span (ZMod 2) ({vec s t} : Set V) := by
      congr 1; funext t; exact hmap_span t
    dsimp only [fullSpanW]
    rw [hsub, finrank_iSup_fin_eq_sum_novel (vec s)]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [novel]
    by_cases h : vec s t ∈ ⨆ r : {r : Fin n // r < t}, Submodule.span (ZMod 2) ({vec s r.val} : Set V) <;>
      simp [h]
  have hfullSpan_bd : ∀ w : Fin n → W9, 0 ≤ fullSpanW w ∧ fullSpanW w ≤ (n : ℝ) := by
    intro w
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hmap : ∀ t : Fin n,
        (Submodule.span (ZMod 2) ({b u} : Set V)).map
          (ρ (finWalkPos w t.val)).toLinearMap =
        Submodule.span (ZMod 2) ({ρ (finWalkPos w t.val) (b u)} : Set V) := by
      intro t; rw [Submodule.map_span, Set.image_singleton]; rfl
    have hsub : (⨆ t : Fin n, (Submodule.span (ZMod 2) ({b u} : Set V)).map
          (ρ (finWalkPos w t.val)).toLinearMap) =
        ⨆ t : Fin n, Submodule.span (ZMod 2) ({ρ (finWalkPos w t.val) (b u)} : Set V) := by
      congr 1; funext t; exact hmap t
    dsimp only [fullSpanW]
    rw [hsub, finrank_iSup_fin_eq_sum_novel (fun t : Fin n => ρ (finWalkPos w t.val) (b u))]
    have hle : (∑ t : Fin n,
        if ρ (finWalkPos w t.val) (b u) ∈
            ⨆ r : {r : Fin n // r < t}, Submodule.span (ZMod 2) ({ρ (finWalkPos w r.val.val) (b u)} : Set V)
        then 0 else 1) ≤ ∑ _t : Fin n, 1 :=
      Finset.sum_le_sum fun t _ => by split_ifs <;> omega
    simpa using (Nat.cast_le (α := ℝ)).mpr hle
  have hLHS_eq : (∫ ω, (Module.finrank (ZMod 2)
      ↥(⨆ t : Fin n,
        (Submodule.span (ZMod 2) ({b u} : Set V)).map
          (ρ (groupWalkPos ω t.val)).toLinearMap) : ℝ) ∂(pathMeasure μ)) =
      ∑' s : Fin n → Option W9, skelN s * (∑ t : Fin n, if novel s t then (1 : ℝ) else 0) := by
    have hrew_int : (fun ω : ℕ → W9 => (Module.finrank (ZMod 2)
        ↥(⨆ t : Fin n,
          (Submodule.span (ZMod 2) ({b u} : Set V)).map
            (ρ (groupWalkPos ω t.val)).toLinearMap) : ℝ)) =
        fun ω => fullSpanW (fun i : Fin n => ω i.val) := by
      funext ω
      dsimp only [fullSpanW]
      have hsub : (⨆ t : Fin n, (Submodule.span (ZMod 2) ({b u} : Set V)).map
            (ρ (groupWalkPos ω t.val)).toLinearMap) =
          ⨆ t : Fin n, (Submodule.span (ZMod 2) ({b u} : Set V)).map
            (ρ (finWalkPos (fun i : Fin n => ω i.val) t.val)).toLinearMap := by
        congr 1; funext t
        rw [finWalkPos_eq_groupWalkPos ω t.val (le_of_lt t.isLt)]
      rw [hsub]
    rw [hrew_int, pathMeasure_integral_fin fullSpanW (fun w => (hfullSpan_bd w).1) n (fun w => (hfullSpan_bd w).2)]
    rw [skelStep_law_fin μ u hu_ne n fullSpanW (fun w => (hfullSpan_bd w).1) n (fun w => (hfullSpan_bd w).2)]
    dsimp only [skelN]
    congr 1; ext s
    simp_rw [hfullSpan_eq s]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card 2,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    field_simp [h2pos.ne']
  -- Final chain of inequalities
  have hS_nov : ∀ t : Fin n, Summable (fun s => skelN s * (if novel s t then (1 : ℝ) else 0)) :=
    fun t => Summable.of_nonneg_of_le (fun s => mul_nonneg (hskelN0 s) (by split_ifs <;> norm_num))
      (fun s => by
        by_cases h : novel s t
        · rw [if_pos h, mul_one]
        · rw [if_neg h, mul_zero]; exact hskelN0 s) hskelNS
  have hS_mark : ∀ t : Fin n, Summable (fun s => skelN s * (if s t = none ∧ novel s t then (1 : ℝ) else 0)) :=
    fun t => Summable.of_nonneg_of_le (fun s => mul_nonneg (hskelN0 s) (by split_ifs <;> norm_num))
      (fun s => by
        by_cases h : s t = none ∧ novel s t
        · rw [if_pos h, mul_one]
        · rw [if_neg h, mul_zero]; exact hskelN0 s) hskelNS
  have hS_W : Summable (fun s => skelN s *
      (Module.finrank (ZMod 2) ↥(⨆ t : {t : Fin n // s t = none}, Submodule.span (ZMod 2) ({vec s t.val} : Set V)) : ℝ)) :=
    Summable.of_nonneg_of_le (fun s => mul_nonneg (hskelN0 s) (Nat.cast_nonneg _))
      (fun s => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hfinrank_le_n s)) (hskelN0 s))
      (hskelNS.mul_right (n : ℝ))
  have hrank_chain :
      p * (∑' s, skelN s * (∑ t : Fin n, if novel s t then (1 : ℝ) else 0)) ≤
        ∑' s, skelN s *
          (Module.finrank (ZMod 2) ↥(⨆ t : {t : Fin n // s t = none}, Submodule.span (ZMod 2) ({vec s t.val} : Set V)) : ℝ) := by
    have h1 : p * (∑' s, skelN s * (∑ t : Fin n, if novel s t then (1 : ℝ) else 0)) ≤
        (2 * p) * (∑' s, skelN s * (∑ t : Fin n, if novel s t then (1 : ℝ) else 0)) := by
      refine mul_le_mul_of_nonneg_right (by linarith) ?_
      exact tsum_nonneg fun s => mul_nonneg (hskelN0 s) (Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num)
    refine h1.trans ?_
    have h2 : (2 * p) * (∑' s, skelN s * (∑ t : Fin n, if novel s t then (1 : ℝ) else 0)) =
        ∑' s, skelN s * (∑ t : Fin n, if s t = none ∧ novel s t then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Summable.tsum_finsetSum (s := Finset.univ) (fun t _ => hS_nov t),
          Summable.tsum_finsetSum (s := Finset.univ) (fun t _ => hS_mark t), Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => (hnovel_indep t).symm
    rw [h2]
    refine Summable.tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left ?_ (hskelN0 s))
      (Summable.of_nonneg_of_le (fun s => mul_nonneg (hskelN0 s) (Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num))
        (fun s => mul_le_mul_of_nonneg_left (by
          calc ∑ t : Fin n, (if s t = none ∧ novel s t then (1 : ℝ) else 0)
              ≤ ∑ _t : Fin n, (1 : ℝ) := Finset.sum_le_sum fun t _ => by split_ifs <;> norm_num
            _ = (n : ℝ) := by simp) (hskelN0 s)) (hskelNS.mul_right (n : ℝ)))
      hS_W
    have hnat : (∑ t : Fin n, if s t = none ∧ novel s t then (1 : ℕ) else 0) ≤
        Module.finrank (ZMod 2) ↥(⨆ t : {t : Fin n // s t = none}, Submodule.span (ZMod 2) ({vec s t.val} : Set V)) := by
      refine le_trans ?_ (finrank_marked_ge_sum_novel (vec s) (fun t => s t = none))
      refine Finset.sum_le_sum fun t _ => ?_
      by_cases h : s t = none ∧ novel s t <;> simp [novel, h]
    have hcast : (∑ t : Fin n, if s t = none ∧ novel s t then (1 : ℝ) else 0) =
        ((∑ t : Fin n, if s t = none ∧ novel s t then (1 : ℕ) else 0 : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    rw [hcast]
    exact Nat.cast_le.mpr hnat
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc (p * Real.log 2) *
        (∫ ω, (Module.finrank (ZMod 2)
          ↥(⨆ t : Fin n,
            (Submodule.span (ZMod 2) ({b u} : Set V)).map
              (ρ (groupWalkPos ω t.val)).toLinearMap) : ℝ) ∂(pathMeasure μ))
      = Real.log 2 * (p * (∑' s, skelN s * (∑ t : Fin n, if novel s t then (1 : ℝ) else 0))) := by
        rw [hLHS_eq]; ring
    _ ≤ Real.log 2 * (∑' s, skelN s *
          (Module.finrank (ZMod 2) ↥(⨆ t : {t : Fin n // s t = none}, Submodule.span (ZMod 2) ({vec s t.val} : Set V)) : ℝ)) :=
        mul_le_mul_of_nonneg_left hrank_chain hlog2
    _ = ∑' s, skelN s * shannonEntropy (condLaw s) := by
        rw [← tsum_mul_left]
        congr 1; ext s
        rw [hcond_ent s]; ring
    _ ≤ shannonEntropy bLaw := hcond_le_bLaw
    _ ≤ shannonEntropy (convPow π μ n) := hbLaw_le_convPow

end LiouvilleRegularCovers
