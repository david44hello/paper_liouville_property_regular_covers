-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiouvilleRegularCovers.Defs
public import LiouvilleRegularCovers.Proofs.LineConductance

@[expose] public noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology

namespace LiouvilleRegularCovers

/-!
# Non-Vacuous Concrete Witnesses

Verifies that every core structure and definition in `Defs.lean` is inhabited by
genuine, non-trivial mathematical objects:
1. `W9` is non-abelian with exact word lengths.
2. `witnessLaw`: an explicit symmetric full-support exponential-tail probability law `μ₀ ∈ ℳ`.
3. `witnessComb` & `witnessLabelledComb`: a sparse, `m`-separated labelled comb with teeth of
   both colours and nonzero root vector `v ∈ D₀`.
4. `witnessCoverResolventSystem`: a concrete `CoverResolventSystem` on `(W9, Measure.count)`.
-/

/-- `W9` is non-abelian: `s₁ s₂ ≠ s₂ s₁`, and `|s₁ s₂| = 2`. -/
theorem witness_W9_nonabelian :
    FreeInvolutions.gen (0 : Fin 9) * FreeInvolutions.gen (1 : Fin 9) ≠
    FreeInvolutions.gen (1 : Fin 9) * FreeInvolutions.gen (0 : Fin 9) ∧
    (FreeInvolutions.gen (0 : Fin 9) * FreeInvolutions.gen (1 : Fin 9)).wordLength = 2 := by
  constructor
  · intro h
    have hw := congrArg FreeInvolutions.word h
    simp [HMul.hMul, Mul.mul, FreeInvolutions.gen, reduceAppend, reduceCons] at hw
  · rfl

/-- Unnormalized geometric weight `w(γ) = (1/18)^|γ|` on `W9`. -/
def geomWeight (r : ℝ) (γ : W9) : ℝ :=
  r ^ γ.wordLength

theorem geomWeight_pos {r : ℝ} (hr : 0 < r) (γ : W9) : 0 < geomWeight r γ :=
  pow_pos hr _

theorem geomWeight_symm (r : ℝ) (γ : W9) : geomWeight r γ⁻¹ = geomWeight r γ := by
  simp [geomWeight, FreeInvolutions.wordLength, Inv.inv]

/-- Words of exact length `k` in `W9` inject into `Fin k → Fin 9`, so there are at most `9^k`. -/
theorem card_wordLength_le (k : ℕ) :
    ∃ s : Finset W9, (∀ γ : W9, γ.wordLength = k ↔ γ ∈ s) ∧ s.card ≤ 9 ^ k := by
  classical
  let embed : {γ : W9 // γ.wordLength = k} → (Fin k → Fin 9) :=
    fun γ i => γ.val.word[i.val]'(by have := γ.property; unfold FreeInvolutions.wordLength at this; omega)
  have hinj : Function.Injective embed := by
    intro a b hab
    apply Subtype.ext
    apply FreeInvolutions.ext
    apply List.ext_getElem (a.property.trans b.property.symm)
    intro i hi1 hi2
    have h := congrFun hab ⟨i, by have := a.property; unfold FreeInvolutions.wordLength at this; omega⟩
    simpa [embed] using h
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

theorem summable_geomWeight {r : ℝ} (hr0 : 0 ≤ r) (hr : 9 * r < 1) :
    Summable (geomWeight r) := by
  classical
  have hgeom : Summable (fun k : ℕ => (9 * r) ^ k) :=
    summable_geometric_of_lt_one (by positivity) hr
  refine summable_of_sum_le (c := ∑' k : ℕ, (9 * r) ^ k) (fun γ => pow_nonneg hr0 _) ?_
  intro F
  let K := F.sup FreeInvolutions.wordLength + 1
  have hle : ∑ γ ∈ F, geomWeight r γ ≤ ∑ k ∈ Finset.range K, (9 * r) ^ k := by
    have hpart : ∑ γ ∈ F, geomWeight r γ =
        ∑ k ∈ Finset.range K, ∑ γ ∈ F.filter (fun g => g.wordLength = k), geomWeight r γ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := FreeInvolutions.wordLength)]
      intro γ hγ
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := FreeInvolutions.wordLength) hγ))
    rw [hpart]
    refine Finset.sum_le_sum (fun k _ => ?_)
    obtain ⟨S, hS, hScard⟩ := card_wordLength_le k
    have hsub : F.filter (fun g => g.wordLength = k) ⊆ S := by
      intro γ hγ
      exact (hS γ).mp (Finset.mem_filter.mp hγ).2
    calc ∑ γ ∈ F.filter (fun g => g.wordLength = k), geomWeight r γ
        = ∑ _γ ∈ F.filter (fun g => g.wordLength = k), r ^ k := by
          refine Finset.sum_congr rfl (fun γ hγ => ?_)
          simp [geomWeight, (Finset.mem_filter.mp hγ).2]
      _ = ((F.filter (fun g => g.wordLength = k)).card : ℝ) * r ^ k := by simp
      _ ≤ (S.card : ℝ) * r ^ k := by
          gcongr
      _ ≤ ((9 ^ k : ℕ) : ℝ) * r ^ k := by
          gcongr
      _ = (9 * r) ^ k := by push_cast; rw [mul_pow]
  exact hle.trans (hgeom.sum_le_tsum (Finset.range K) (fun k _ => pow_nonneg (by positivity) k))

/-- Normalization constant `Z = ∑' γ : W9, (1/18)^|γ| > 0`. -/
def witnessZ : ℝ := ∑' γ : W9, geomWeight (1 / 18 : ℝ) γ

theorem witnessZ_pos : 0 < witnessZ := by
  have hs : Summable (geomWeight (1 / 18 : ℝ)) := summable_geomWeight (by norm_num) (by norm_num)
  have h1 : geomWeight (1 / 18 : ℝ) 1 ≤ witnessZ :=
    hs.le_tsum 1 (fun γ _ => pow_nonneg (by norm_num) _)
  have hpos : (0 : ℝ) < geomWeight (1 / 18 : ℝ) 1 := by simp [geomWeight, FreeInvolutions.wordLength]
  linarith

/-- Concrete non-vacuous witness `μ₀ ∈ ℳ`: geometric decay `(1/18)^|γ| / Z`. -/
def witnessLaw : ExpTailSymmetricLaw where
  prob γ := geomWeight (1 / 18 : ℝ) γ / witnessZ
  pos γ := div_pos (geomWeight_pos (by norm_num) γ) witnessZ_pos
  summable_prob := (summable_geomWeight (by norm_num) (by norm_num)).div_const witnessZ
  tsum_prob := by
    rw [tsum_div_const]
    exact div_self (ne_of_gt witnessZ_pos)
  symm γ := by simp [geomWeight_symm]
  exp_moment := by
    refine ⟨Real.log (3 / 2 : ℝ), Real.log_pos (by norm_num), ?_⟩
    have hmul : (fun γ : W9 => Real.exp (Real.log (3 / 2 : ℝ) * (γ.wordLength : ℝ)) *
        (geomWeight (1 / 18 : ℝ) γ / witnessZ)) =
        fun γ : W9 => geomWeight (1 / 12 : ℝ) γ / witnessZ := by
      ext γ
      have hexp : Real.exp (Real.log (3 / 2 : ℝ) * (γ.wordLength : ℝ)) = (3 / 2 : ℝ) ^ γ.wordLength := by
        rw [mul_comm, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
      rw [hexp, geomWeight, geomWeight, mul_div_assoc', ← mul_pow]
      norm_num
    rw [hmul]
    exact (summable_geomWeight (by norm_num) (by norm_num)).div_const witnessZ

/-- Concrete sparse `m`-separated comb with teeth of both colours (`a_j = (j+m+2)^2`, `l_j = j+m+4`). -/
def witnessComb (m : ℕ) : Comb ℕ where
  len j := j + m + 4
  len_ge_three j := by omega
  attach j := ((j + m + 2 : ℕ) : ℤ) ^ 2
  attach_pos j := by
    have h1 : (1 : ℤ) ≤ ((j + m + 2 : ℕ) : ℤ) := by omega
    nlinarith
  attach_inj := by
    intro j₁ j₂ h
    have h1 : ((j₁ + m + 2 : ℕ) : ℤ) ≥ 0 := by omega
    have h2 : ((j₂ + m + 2 : ℕ) : ℤ) ≥ 0 := by omega
    have heq : ((j₁ + m + 2 : ℕ) : ℤ) = ((j₂ + m + 2 : ℕ) : ℤ) := by nlinarith
    omega
  colour j := if Even j then .red else .blue

theorem witnessComb_has_both_colours (m : ℕ) :
    (∃ j, (witnessComb m).colour j = .red) ∧ (∃ j, (witnessComb m).colour j = .blue) :=
  ⟨⟨0, by simp [witnessComb]⟩, ⟨1, by simp [witnessComb]⟩⟩

theorem witnessComb_isMSeparated (m : ℕ) : (witnessComb m).IsMSeparated m := by
  refine ⟨fun j => by simp [witnessComb]; omega, ?_, ?_⟩
  · intro j
    simp only [witnessComb]
    have h1 : (m : ℤ) + 2 ≤ ((j + m + 2 : ℕ) : ℤ) := by omega
    nlinarith
  · intro j₁ j₂ hne
    simp only [witnessComb]
    have hlt : j₁ < j₂ ∨ j₂ < j₁ := lt_or_gt_of_ne hne
    rcases hlt with h | h
    · have h1 : ((j₁ + m + 2 : ℕ) : ℤ) + 1 ≤ ((j₂ + m + 2 : ℕ) : ℤ) := by omega
      have h2 : (m : ℤ) + 2 ≤ ((j₁ + m + 2 : ℕ) : ℤ) := by omega
      have hdiff : ((j₂ + m + 2 : ℕ) : ℤ) ^ 2 - ((j₁ + m + 2 : ℕ) : ℤ) ^ 2 > (m : ℤ) := by nlinarith
      rw [abs_of_neg (by linarith)]
      linarith
    · have h1 : ((j₂ + m + 2 : ℕ) : ℤ) + 1 ≤ ((j₁ + m + 2 : ℕ) : ℤ) := by omega
      have h2 : (m : ℤ) + 2 ≤ ((j₂ + m + 2 : ℕ) : ℤ) := by omega
      have hdiff : ((j₁ + m + 2 : ℕ) : ℤ) ^ 2 - ((j₂ + m + 2 : ℕ) : ℤ) ^ 2 > (m : ℤ) := by nlinarith
      rw [abs_of_pos (by linarith)]
      linarith

/-- Concrete non-vacuous `LabelledComb ℕ` with `dim 0 = 1`, nonzero `v ∈ D₀`, and trivial labels. -/
def witnessLabelledComb (m : ℕ) : LabelledComb ℕ where
  comb := witnessComb m
  dim i := if i = 0 then 1 else 0
  rootVec := DirectSum.of (fun i : ℕ => Fin (if i = 0 then 1 else 0) → ZMod 2) 0 (fun _ => 1)
  rootVec_ne_zero := by
    intro h
    have h0 := congrArg (fun x => x 0 ⟨0, by simp⟩) h
    simp at h0
  rootVec_mem_D0 := by
    intro h hi
    have hne : h ≠ 0 := by omega
    exact DirectSum.of_eq_of_ne (β := fun i : ℕ => Fin (if i = 0 then 1 else 0) → ZMod 2) 0 h (fun _ => 1) hne
  label _ := LinearEquiv.refl (ZMod 2) _
  label_invol _ _ := rfl
  label_preserves_Dgt _ _ _ hx := hx
  labelStage _ := 0
  label_preserves_W _ _ hx := hx
  label_id_Dgt _ _ _ := rfl

theorem wordLength_inv {n : ℕ} (γ : FreeInvolutions n) : γ⁻¹.wordLength = γ.wordLength := by
  simp [FreeInvolutions.wordLength, Inv.inv]

theorem wordLength_reduceCons_le {n : ℕ} (a : Fin n) (l : List (Fin n)) :
    (reduceCons a l).length ≤ l.length + 1 := by
  cases l with
  | nil => simp [reduceCons]
  | cons b t =>
    simp only [reduceCons]
    split_ifs
    · simp; omega
    · simp

theorem wordLength_reduceAppend_le {n : ℕ} (u v : List (Fin n)) :
    (reduceAppend u v).length ≤ u.length + v.length := by
  induction u with
  | nil => simp [reduceAppend]
  | cons a t ih =>
    simp only [reduceAppend, List.length_cons]
    have h1 := wordLength_reduceCons_le a (reduceAppend t v)
    omega

theorem wordLength_mul_le {n : ℕ} (u v : FreeInvolutions n) :
    (u * v).wordLength ≤ u.wordLength + v.wordLength :=
  wordLength_reduceAppend_le u.word v.word

/-- Concrete non-vacuous witness for `CoverResolventSystem`: `X = W9` with counting measure,
fundamental domain `P = {1}`, word-metric `distX x y = |x⁻¹ y|`, and `u x y = witnessLaw.prob (x⁻¹ y)`. -/
def witnessCoverResolventSystem : CoverResolventSystem where
  X := W9
  mX := inferInstance
  ν := Measure.count
  sigmaFinite := inferInstance
  act γ x := γ * x
  act_one x := one_mul x
  act_mul γ δ x := mul_assoc γ δ x
  act_measurable _ := measurable_of_countable _
  act_measurePreserving γ := by
    refine ⟨measurable_of_countable _, ?_⟩
    ext s hs
    rw [Measure.map_apply (measurable_of_countable _) hs,
      Measure.count_apply hs, Measure.count_apply (measurable_of_countable _ hs)]
    have hpre : (fun x : W9 => γ * x) ⁻¹' s = (Equiv.mulLeft γ).symm '' s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Equiv.mulLeft_symm_apply]
      exact ⟨fun hx => ⟨γ * x, hx, by group⟩, fun ⟨y, hy, hxy⟩ => by rw [← hxy]; simpa using hy⟩
    rw [hpre, (Equiv.mulLeft γ).symm.injective.encard_image]
  P := {1}
  P_measurable := measurableSet_singleton 1
  volP := 1
  volP_pos := zero_lt_one
  volP_eq := by simp
  cell x := x
  cell_measurable := measurable_id
  cell_eq γ x hx := by
    rw [Set.mem_singleton_iff.mp hx, mul_one]
  ae_cover := by
    filter_upwards with x
    simp
  distX x y := ((x⁻¹ * y).wordLength : ℝ)
  distX_measurable := measurable_of_countable _
  distX_nonneg x y := Nat.cast_nonneg _
  distX_symm x y := by
    have h : (y⁻¹ * x) = (x⁻¹ * y)⁻¹ := by group
    rw [h, wordLength_inv]
  distX_triangle x y z := by
    have h : x⁻¹ * z = (x⁻¹ * y) * (y⁻¹ * z) := by group
    rw [h]
    exact_mod_cast wordLength_mul_le (x⁻¹ * y) (y⁻¹ * z)
  distX_inv γ x y := by
    have h : (γ * x)⁻¹ * (γ * y) = x⁻¹ * y := by group
    rw [h]
  diamP := 0
  P_bdd x hx y hy := by
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
    simp [FreeInvolutions.wordLength]
  qi_C1 := 1
  qi_C2 := 0
  qi_C1_pos := zero_lt_one
  qi_lower γ x hx := by
    rw [Set.mem_singleton_iff.mp hx]
    simp
  u x y := witnessLaw.prob (x⁻¹ * y)
  u_pos x y := witnessLaw.pos _
  u_symm x y := by
    have h : y⁻¹ * x = (x⁻¹ * y)⁻¹ := by group
    rw [h, witnessLaw.symm]
  u_inv γ x y := by
    have h : (γ * x)⁻¹ * (γ * y) = x⁻¹ * y := by group
    rw [h]
  u_measurable := measurable_of_countable _
  u_markov x := by
    have hsum : Summable (fun y : W9 => witnessLaw.prob (x⁻¹ * y)) :=
      witnessLaw.summable_prob.comp_injective (mul_right_injective x⁻¹)
    have hnorm : Summable (fun y : W9 => ‖witnessLaw.prob (x⁻¹ * y)‖) := by
      simpa only [Real.norm_of_nonneg (le_of_lt (witnessLaw.pos _))] using hsum
    have hint : Integrable (fun y : W9 => witnessLaw.prob (x⁻¹ * y)) Measure.count :=
      integrable_count_iff.mpr hnorm
    refine ⟨hint, ?_⟩
    rw [integral_countable hint]
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    let e : W9 ≃ W9 := Equiv.mulLeft x⁻¹
    rw [show (fun y : W9 => witnessLaw.prob (x⁻¹ * y)) = (fun y : W9 => witnessLaw.prob (e y)) from rfl]
    rw [e.tsum_eq (fun γ => witnessLaw.prob γ)]
    exact witnessLaw.tsum_prob
  eps := min (1 / 2 : ℝ) (witnessLaw.prob 1 / 2)
  eps_pos := lt_min (by norm_num) (half_pos (witnessLaw.pos 1))
  eps_lt_one := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  u_lower_P x hx y hy := by
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, inv_one, one_mul, div_one]
    calc min (1 / 2 : ℝ) (witnessLaw.prob 1 / 2)
        ≤ witnessLaw.prob 1 / 2 := min_le_right _ _
      _ < witnessLaw.prob 1 := half_lt_self (witnessLaw.pos 1)
  u_exp_moment := by
    obtain ⟨a, ha, hsum⟩ := witnessLaw.exp_moment
    refine ⟨a, ha, ∑' γ : W9, Real.exp (a * (γ.wordLength : ℝ)) * witnessLaw.prob γ, fun x => ?_⟩
    have hsum_x : Summable (fun y : W9 => witnessLaw.prob (x⁻¹ * y) * Real.exp (a * ((x⁻¹ * y).wordLength : ℝ))) := by
      have hcomm : (fun γ : W9 => witnessLaw.prob γ * Real.exp (a * (γ.wordLength : ℝ))) =
          fun γ : W9 => Real.exp (a * (γ.wordLength : ℝ)) * witnessLaw.prob γ := by
        ext γ; ring
      rw [← hcomm] at hsum
      exact hsum.comp_injective (mul_right_injective x⁻¹)
    have hnorm_x : Summable (fun y : W9 => ‖witnessLaw.prob (x⁻¹ * y) * Real.exp (a * ((x⁻¹ * y).wordLength : ℝ))‖) := by
      refine hsum_x.congr (fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (witnessLaw.pos _)) (le_of_lt (Real.exp_pos _)))]
    have hint_x : Integrable (fun y : W9 => witnessLaw.prob (x⁻¹ * y) * Real.exp (a * ((x⁻¹ * y).wordLength : ℝ))) Measure.count :=
      integrable_count_iff.mpr hnorm_x
    refine ⟨hint_x, ?_⟩
    rw [integral_countable hint_x]
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    let e : W9 ≃ W9 := Equiv.mulLeft x⁻¹
    have heq : (∑' y : W9, witnessLaw.prob (x⁻¹ * y) * Real.exp (a * ((x⁻¹ * y).wordLength : ℝ))) =
        ∑' γ : W9, Real.exp (a * (γ.wordLength : ℝ)) * witnessLaw.prob γ := by
      rw [← e.tsum_eq (fun γ => Real.exp (a * (γ.wordLength : ℝ)) * witnessLaw.prob γ)]
      congr 1; ext y; exact mul_comm _ _
    exact le_of_eq heq

private theorem lineH_one_sub_witness (c : Colour) (μ : ExpTailSymmetricLaw) (y : ℤ) :
    lineH c μ (1 - y) = 1 - lineH c μ y := by
  unfold lineH
  have hpow : (-1 : ℝ) ^ (1 - y) = -((-1 : ℝ) ^ y) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, zpow_neg]
    have hsq : (-1 : ℝ) ^ y * (-1 : ℝ) ^ y = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), show y + y = 2 * y by ring, zpow_mul]
      norm_num
    rw [inv_eq_of_mul_eq_one_right hsq]; ring
  rw [hpow]; push_cast; ring

private theorem lineH_three_sub_witness (c : Colour) (μ : ExpTailSymmetricLaw) (y : ℤ) :
    lineH c μ (3 - y) = 3 - lineH c μ y := by
  have h1 := lineH_one_sub_witness c μ y
  unfold lineH at h1 ⊢
  have hpow : (-1 : ℝ) ^ (3 - y) = (-1 : ℝ) ^ (1 - y) := by
    rw [show (3 : ℤ) - y = (1 - y) + 2 * 1 by ring, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
    norm_num
  rw [hpow]; push_cast at h1 ⊢; linarith

private theorem affineAction_gen_witness (c : Colour) (i : Fin 9) (t : ℝ) :
    affineAction c (FreeInvolutions.gen i) t = affineGenFun c i t := by
  change (List.map (affineGenPerm c) [i]).prod t = affineGenFun c i t
  simp [affineGenPerm]

private theorem lineAction_gen_witness (c : Colour) (i : Fin 9) (y : ℤ) :
    lineAction c (FreeInvolutions.gen i) y = lineGenFun c i y := by
  change (List.map (lineGenPerm c) [i]).prod y = lineGenFun c i y
  simp [lineGenPerm]

theorem lineH_equiv_witness (c : Colour) (μ : ExpTailSymmetricLaw) (γ x : W9) :
    lineH c μ (lineAction c (γ * x)⁻¹ 1) = affineAction c γ (lineH c μ (lineAction c x⁻¹ 1)) := by
  have hword : ∀ (l : List (Fin 9)) (hl : IsReduced l) (x : W9),
      lineH c μ (lineAction c (⟨l, hl⟩ * x)⁻¹ 1) =
        affineAction c ⟨l, hl⟩ (lineH c μ (lineAction c x⁻¹ 1)) := by
    intro l
    induction l with
    | nil =>
      intro hl x
      have h1 : (⟨[], hl⟩ : W9) = 1 := rfl
      rw [h1, one_mul, map_one]; rfl
    | cons a t ih =>
      intro hl x
      have ht : IsReduced t := isReduced_tail hl
      have hdecomp : (⟨a :: t, hl⟩ : W9) = FreeInvolutions.gen a * ⟨t, ht⟩ := by
        apply FreeInvolutions.ext
        change a :: t = reduceCons a t
        cases t with
        | nil => rfl
        | cons b r => simp [reduceCons, hl.1]
      rw [hdecomp, mul_assoc, map_mul, Equiv.Perm.coe_mul, Function.comp_apply, ← ih ht x]
      set y := ⟨t, ht⟩ * x
      have hinv : (FreeInvolutions.gen a * y)⁻¹ = y⁻¹ * FreeInvolutions.gen a := by
        have hsq : FreeInvolutions.gen a * FreeInvolutions.gen a = (1 : W9) := by
          apply FreeInvolutions.ext
          change reduceCons a [a] = []
          simp [reduceCons]
        have hginv : (FreeInvolutions.gen a)⁻¹ = FreeInvolutions.gen a :=
          inv_eq_of_mul_eq_one_right hsq
        rw [mul_inv_rev, hginv]
      rw [hinv, affineAction_gen_witness]
      unfold lineAction
      rw [map_mul, Equiv.Perm.coe_mul, Function.comp_apply]
      change lineH c μ (lineAction c y⁻¹ (lineAction c (FreeInvolutions.gen a) 1)) = _
      rw [lineAction_gen_witness]
      cases c <;> fin_cases a <;>
        simp only [lineGenFun, affineGenFun, swapOddEven, swapEvenOdd,
          OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, Nat.reduceEqDiff, ↓reduceIte] <;>
        first
        | rfl
        | (have h2 : (if Even (1 : ℤ) then (1 : ℤ) - 1 else 1 + 1) = 3 - 1 := by
              have : ¬ Even (1 : ℤ) := by decide
              simp [this]
           rw [h2, lineAction_three_sub, lineH_three_sub_witness]; rfl)
        | (have h0 : (if Even (1 : ℤ) then (1 : ℤ) + 1 else 1 - 1) = 1 - 1 := by
              have : ¬ Even (1 : ℤ) := by decide
              simp [this]
           rw [h0, lineAction_one_sub, lineH_one_sub_witness]; rfl)
  exact hword γ.word γ.reduced x

theorem witness_green_variance (c : Colour) :
    (1 / (1 : ℝ)) * ∫ x in ({1} : Set W9),
      (∫ y : W9, witnessLaw.prob (x⁻¹ * y) *
        (lineH c witnessLaw (lineAction c y⁻¹ 1) - lineH c witnessLaw (lineAction c x⁻¹ 1)) ^ 2 ∂Measure.count)
      ∂Measure.count = 2 * conductanceD c witnessLaw / 1 := by
  rw [Measure.restrict_singleton, Measure.count_singleton, one_smul, integral_dirac]
  simp only [div_one, one_mul, inv_one]
  have h1 : lineAction c (1 : W9) 1 = 1 := rfl
  rw [h1]
  have hreidx : ∀ y : W9,
      witnessLaw.prob y * (lineH c witnessLaw (lineAction c y⁻¹ 1) - lineH c witnessLaw 1) ^ 2 =
      witnessLaw.prob y⁻¹ * (lineH c witnessLaw (lineAction c y⁻¹ 1) - lineH c witnessLaw 1) ^ 2 := by
    intro y; rw [witnessLaw.symm]
  have hsum_sig : Summable (fun γ : W9 =>
      witnessLaw.prob γ * (lineH c witnessLaw (lineAction c γ 1) - lineH c witnessLaw 1) ^ 2) := by
    obtain ⟨a, ha, hexp⟩ := witnessLaw.exp_moment
    refine Summable.of_nonneg_of_le (fun γ => mul_nonneg (le_of_lt (witnessLaw.pos γ)) (sq_nonneg _))
      (fun γ => ?_) (hexp.mul_left (((1 + 2 * |lineB c witnessLaw|) ^ 2) * (2 / a ^ 2)))
    have hdist : |(lineAction c γ 1 : ℝ) - 1| ≤ (γ.wordLength : ℝ) := by
      have := lineAction_dist_le c γ 1
      have hR : ((|lineAction c γ 1 - 1| : ℤ) : ℝ) ≤ ((γ.wordLength : ℤ) : ℝ) := by exact_mod_cast this
      simpa [Int.cast_abs, Int.cast_sub] using hR
    have hdiff : |lineH c witnessLaw (lineAction c γ 1) - lineH c witnessLaw 1| ≤
        (1 + 2 * |lineB c witnessLaw|) * (γ.wordLength : ℝ) := by
      by_cases h : lineAction c γ 1 = 1
      · rw [h, sub_self, abs_zero]; positivity
      · have hge1 : (1 : ℝ) ≤ |(lineAction c γ 1 : ℝ) - 1| := by
          have hZ : (1 : ℤ) ≤ |lineAction c γ 1 - 1| := by
            by_cases hlt : 1 < lineAction c γ 1
            · rw [abs_of_pos (by omega)]; omega
            · rw [abs_of_neg (by omega)]; omega
          have hR : ((1 : ℤ) : ℝ) ≤ ((|lineAction c γ 1 - 1| : ℤ) : ℝ) := by exact_mod_cast hZ
          simpa [Int.cast_abs, Int.cast_sub] using hR
        unfold lineH
        simp only [Int.cast_one]
        have hp : |(-1 : ℝ) ^ (lineAction c γ 1) - (-1 : ℝ) ^ (1 : ℤ)| ≤ 2 := by
          calc _ ≤ |(-1 : ℝ) ^ (lineAction c γ 1)| + |(-1 : ℝ) ^ (1 : ℤ)| := abs_sub _ _
            _ = 2 := by simp [abs_zpow]; norm_num
        have habs : |(lineAction c γ 1 : ℝ) + lineB c witnessLaw * (-1 : ℝ) ^ (lineAction c γ 1) -
            ((1 : ℝ) + lineB c witnessLaw * (-1 : ℝ) ^ (1 : ℤ))| ≤
            |(lineAction c γ 1 : ℝ) - 1| + |lineB c witnessLaw| * 2 := by
          have heq : (lineAction c γ 1 : ℝ) + lineB c witnessLaw * (-1 : ℝ) ^ (lineAction c γ 1) -
              ((1 : ℝ) + lineB c witnessLaw * (-1 : ℝ) ^ (1 : ℤ)) =
              ((lineAction c γ 1 : ℝ) - 1) + lineB c witnessLaw * ((-1 : ℝ) ^ (lineAction c γ 1) - (-1 : ℝ) ^ (1 : ℤ)) := by ring
          rw [heq]
          calc _ ≤ |(lineAction c γ 1 : ℝ) - 1| + |lineB c witnessLaw * ((-1 : ℝ) ^ (lineAction c γ 1) - (-1 : ℝ) ^ (1 : ℤ))| := abs_add_le _ _
            _ = |(lineAction c γ 1 : ℝ) - 1| + |lineB c witnessLaw| * |(-1 : ℝ) ^ (lineAction c γ 1) - (-1 : ℝ) ^ (1 : ℤ)| := by rw [abs_mul]
            _ ≤ |(lineAction c γ 1 : ℝ) - 1| + |lineB c witnessLaw| * 2 := by
                exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
        have : |(lineAction c γ 1 : ℝ) - 1| + |lineB c witnessLaw| * 2 ≤
            (1 + 2 * |lineB c witnessLaw|) * |(lineAction c γ 1 : ℝ) - 1| := by nlinarith [abs_nonneg (lineB c witnessLaw)]
        exact le_trans habs (le_trans this (mul_le_mul_of_nonneg_left hdist (by positivity)))
    have hsq : (lineH c witnessLaw (lineAction c γ 1) - lineH c witnessLaw 1) ^ 2 ≤
        (1 + 2 * |lineB c witnessLaw|) ^ 2 * (γ.wordLength : ℝ) ^ 2 := by
      rw [← sq_abs (lineH c witnessLaw (lineAction c γ 1) - lineH c witnessLaw 1), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    have hquad : (γ.wordLength : ℝ) ^ 2 ≤ (2 / a ^ 2) * Real.exp (a * (γ.wordLength : ℝ)) := by
      have hx : 0 ≤ a * (γ.wordLength : ℝ) := mul_nonneg (le_of_lt ha) (Nat.cast_nonneg _)
      have hpow := Real.sum_le_exp_of_nonneg hx 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one, div_one, zero_add] at hpow
      have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
      rw [div_mul_eq_mul_div, le_div_iff₀ ha2]
      nlinarith
    have hp : 0 ≤ witnessLaw.prob γ := le_of_lt (witnessLaw.pos γ)
    have hC : 0 ≤ (1 + 2 * |lineB c witnessLaw|) ^ 2 := sq_nonneg _
    calc witnessLaw.prob γ * (lineH c witnessLaw (lineAction c γ 1) - lineH c witnessLaw 1) ^ 2
        ≤ witnessLaw.prob γ * ((1 + 2 * |lineB c witnessLaw|) ^ 2 * (γ.wordLength : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hp
      _ ≤ witnessLaw.prob γ * ((1 + 2 * |lineB c witnessLaw|) ^ 2 * ((2 / a ^ 2) * Real.exp (a * (γ.wordLength : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquad hC) hp
      _ = (1 + 2 * |lineB c witnessLaw|) ^ 2 * (2 / a ^ 2) * (Real.exp (a * (γ.wordLength : ℝ)) * witnessLaw.prob γ) := by ring
  have hnorm : Summable (fun y : W9 =>
      ‖witnessLaw.prob y * (lineH c witnessLaw (lineAction c y⁻¹ 1) - lineH c witnessLaw 1) ^ 2‖) := by
    have heq : (fun y : W9 =>
        ‖witnessLaw.prob y * (lineH c witnessLaw (lineAction c y⁻¹ 1) - lineH c witnessLaw 1) ^ 2‖) =
        fun y => witnessLaw.prob y⁻¹ * (lineH c witnessLaw (lineAction c y⁻¹ 1) - lineH c witnessLaw 1) ^ 2 := by
      ext y
      rw [hreidx y, Real.norm_of_nonneg (mul_nonneg (le_of_lt (witnessLaw.pos _)) (sq_nonneg _))]
    rw [heq]
    exact ((Equiv.inv W9).summable_iff).mpr hsum_sig
  have hint : Integrable (fun y : W9 =>
      witnessLaw.prob y * (lineH c witnessLaw (lineAction c y⁻¹ 1) - lineH c witnessLaw 1) ^ 2) Measure.count :=
    integrable_count_iff.mpr hnorm
  rw [integral_countable hint]
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  simp_rw [hreidx]
  change ∑' x : W9, witnessLaw.prob ((Equiv.inv W9) x) *
    (lineH c witnessLaw (lineAction c ((Equiv.inv W9) x) 1) - lineH c witnessLaw 1) ^ 2 = _
  rw [(Equiv.inv W9).tsum_eq (fun γ =>
    witnessLaw.prob γ * (lineH c witnessLaw (lineAction c γ 1) - lineH c witnessLaw 1) ^ 2)]
  let p : W9 → ℤ := fun γ => lineAction c γ 1
  let ef : (Σ y' : ℤ, {γ : W9 // p γ = y'}) ≃ W9 := Equiv.sigmaFiberEquiv p
  have hsig : Summable (fun q : Σ y' : ℤ, {γ : W9 // p γ = y'} =>
      witnessLaw.prob q.2.1 * (lineH c witnessLaw (p q.2.1) - lineH c witnessLaw 1) ^ 2) :=
    (ef.summable_iff).mpr hsum_sig
  rw [← ef.tsum_eq (fun γ => witnessLaw.prob γ * (lineH c witnessLaw (p γ) - lineH c witnessLaw 1) ^ 2)]
  change ∑' q : Σ y' : ℤ, {γ : W9 // p γ = y'},
    witnessLaw.prob q.2.1 * (lineH c witnessLaw (p q.2.1) - lineH c witnessLaw 1) ^ 2 = _
  rw [hsig.tsum_sigma' (fun b => hsig.comp_injective sigma_mk_injective)]
  have hfib : ∀ y' : ℤ, (∑' γ : {γ : W9 // p γ = y'},
      witnessLaw.prob γ.1 * (lineH c witnessLaw (p γ.1) - lineH c witnessLaw 1) ^ 2) =
      lineP c witnessLaw 1 y' * (lineH c witnessLaw y' - lineH c witnessLaw 1) ^ 2 := by
    intro y'
    unfold lineP
    rw [← tsum_mul_right]
    have h1' : (∑' γ : {γ : W9 // p γ = y'},
        witnessLaw.prob γ.1 * (lineH c witnessLaw (p γ.1) - lineH c witnessLaw 1) ^ 2) =
        ∑' γ : {γ : W9 // p γ = y'},
        witnessLaw.prob γ.1 * (lineH c witnessLaw y' - lineH c witnessLaw 1) ^ 2 := by
      congr 1; ext ⟨γ, hγ⟩; simp [hγ]
    rw [h1']
    change (∑' γ : ↑{γ : W9 | p γ = y'},
      witnessLaw.prob γ.1 * (lineH c witnessLaw y' - lineH c witnessLaw 1) ^ 2) = _
    rw [tsum_subtype ({γ : W9 | p γ = y'})
      (fun γ => witnessLaw.prob γ * (lineH c witnessLaw y' - lineH c witnessLaw 1) ^ 2)]
    congr 1; ext γ
    simp only [Set.indicator, Set.mem_ofPred_eq, p]
    split_ifs <;> simp
  simp_rw [hfib]
  rw [(lineSigmaSq_const c witnessLaw 1).2]
  unfold conductanceD
  ring

/-- Concrete non-vacuous witness for `DirichletMinimizerData witnessCoverResolventSystem c`,
showing that `CoverResolventSystem` and `DirichletMinimizerData` are simultaneously inhabited
on a concrete non-trivial `W9`-equivariant system (with `H(x) = lineH c witnessLaw (x⁻¹ • 1)`
and `energy = conductanceD c witnessLaw > 0`). -/
def witnessDirichletMinimizerData (c : Colour) :
    DirichletMinimizerData witnessCoverResolventSystem c where
  H x := lineH c witnessLaw (lineAction c x⁻¹ 1)
  H_measurable := by
    change Measurable (fun x : W9 => lineH c witnessLaw (lineAction c x⁻¹ 1))
    exact measurable_of_countable _
  H_equiv γ x := lineH_equiv_witness c witnessLaw γ x
  H_bdd_cell := ⟨0, fun x hx y hy => by
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]; simp⟩
  H_harmonic := by
    intro (x : W9)
    change Integrable (fun y : W9 => witnessLaw.prob (x⁻¹ * y) * lineH c witnessLaw (lineAction c y⁻¹ 1)) Measure.count ∧
      ∫ y : W9, witnessLaw.prob (x⁻¹ * y) * lineH c witnessLaw (lineAction c y⁻¹ 1) ∂Measure.count =
        lineH c witnessLaw (lineAction c x⁻¹ 1)
    have hreidx : ∀ y : W9, witnessLaw.prob (x⁻¹ * y) * lineH c witnessLaw (lineAction c y⁻¹ 1) =
        witnessLaw.prob (x⁻¹ * y)⁻¹ * lineH c witnessLaw (lineAction c (x⁻¹ * y)⁻¹ (lineAction c x⁻¹ 1)) := by
      intro y
      have hsym : witnessLaw.prob (x⁻¹ * y) = witnessLaw.prob (x⁻¹ * y)⁻¹ := (witnessLaw.symm _).symm
      have hact : lineAction c y⁻¹ 1 = lineAction c (x⁻¹ * y)⁻¹ (lineAction c x⁻¹ 1) := by
        have hmul : (x⁻¹ * y)⁻¹ * x⁻¹ = y⁻¹ := by group
        rw [← hmul]; unfold lineAction; rw [map_mul]; rfl
      rw [hsym, hact]
    let e : W9 ≃ W9 := (Equiv.mulLeft x⁻¹).trans (Equiv.inv W9)
    have he_apply : ∀ y : W9, e y = (x⁻¹ * y)⁻¹ := fun _ => rfl
    have hsum_γ : Summable (fun γ : W9 => ‖witnessLaw.prob γ * lineH c witnessLaw (lineAction c γ (lineAction c x⁻¹ 1))‖) := by
      set z := lineAction c x⁻¹ 1
      obtain ⟨a, ha, hexp⟩ := witnessLaw.exp_moment
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun γ => ?_)
        ((witnessLaw.summable_prob.mul_left (|(z : ℝ)| + |lineB c witnessLaw|)).add
          (hexp.mul_left (1 / a)))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (witnessLaw.pos γ)]
      have hdist : |(lineAction c γ z : ℝ) - (z : ℝ)| ≤ (γ.wordLength : ℝ) := by
        have := lineAction_dist_le c γ z
        have hR : ((|lineAction c γ z - z| : ℤ) : ℝ) ≤ ((γ.wordLength : ℤ) : ℝ) := by exact_mod_cast this
        simpa [Int.cast_abs, Int.cast_sub] using hR
      have hH : |lineH c witnessLaw (lineAction c γ z)| ≤ |(z : ℝ)| + |lineB c witnessLaw| + (γ.wordLength : ℝ) := by
        unfold lineH
        have h1 : |(lineAction c γ z : ℝ) + lineB c witnessLaw * (-1 : ℝ) ^ (lineAction c γ z)| ≤
            |(lineAction c γ z : ℝ)| + |lineB c witnessLaw| := by
          calc _ ≤ |(lineAction c γ z : ℝ)| + |lineB c witnessLaw * (-1 : ℝ) ^ (lineAction c γ z)| := abs_add_le _ _
            _ = |(lineAction c γ z : ℝ)| + |lineB c witnessLaw| := by simp [abs_mul, abs_zpow]
        have h2 : |(lineAction c γ z : ℝ)| ≤ |(z : ℝ)| + |(lineAction c γ z : ℝ) - (z : ℝ)| := by
          have := abs_add_le (z : ℝ) ((lineAction c γ z : ℝ) - (z : ℝ))
          simpa using this
        linarith
      have hlin : (γ.wordLength : ℝ) ≤ (1 / a) * Real.exp (a * (γ.wordLength : ℝ)) := by
        have h1 : a * (γ.wordLength : ℝ) + 1 ≤ Real.exp (a * (γ.wordLength : ℝ)) := Real.add_one_le_exp _
        rw [one_div_mul_eq_div, le_div_iff₀ ha]
        linarith
      have hp : 0 ≤ witnessLaw.prob γ := le_of_lt (witnessLaw.pos γ)
      nlinarith
    have hnorm : Summable (fun y : W9 => ‖witnessLaw.prob (x⁻¹ * y) * lineH c witnessLaw (lineAction c y⁻¹ 1)‖) := by
      have heq : (fun y : W9 => ‖witnessLaw.prob (x⁻¹ * y) * lineH c witnessLaw (lineAction c y⁻¹ 1)‖) =
          fun y => ‖witnessLaw.prob (e y) * lineH c witnessLaw (lineAction c (e y) (lineAction c x⁻¹ 1))‖ := by
        ext y; rw [he_apply y, hreidx y]
      rw [heq]
      exact (e.summable_iff).mpr hsum_γ
    have hint : Integrable (fun y : W9 => witnessLaw.prob (x⁻¹ * y) * lineH c witnessLaw (lineAction c y⁻¹ 1)) Measure.count :=
      integrable_count_iff.mpr hnorm
    refine ⟨hint, ?_⟩
    rw [integral_countable hint]
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    have htsum_e : (∑' y : W9, witnessLaw.prob (x⁻¹ * y) * lineH c witnessLaw (lineAction c y⁻¹ 1)) =
        ∑' γ : W9, witnessLaw.prob γ * lineH c witnessLaw (lineAction c γ (lineAction c x⁻¹ 1)) := by
      have heq : (fun y : W9 => witnessLaw.prob (x⁻¹ * y) * lineH c witnessLaw (lineAction c y⁻¹ 1)) =
          fun y => witnessLaw.prob (e y) * lineH c witnessLaw (lineAction c (e y) (lineAction c x⁻¹ 1)) := by
        ext y; rw [he_apply y, hreidx y]
      rw [heq]
      exact e.tsum_eq (fun γ => witnessLaw.prob γ * lineH c witnessLaw (lineAction c γ (lineAction c x⁻¹ 1)))
    rw [htsum_e]
    set z := lineAction c x⁻¹ 1
    let p : W9 → ℤ := fun γ => lineAction c γ z
    let ef : (Σ y' : ℤ, {γ : W9 // p γ = y'}) ≃ W9 := Equiv.sigmaFiberEquiv p
    have hsig : Summable (fun q : Σ y' : ℤ, {γ : W9 // p γ = y'} =>
        witnessLaw.prob q.2.1 * lineH c witnessLaw (p q.2.1)) := ((ef.summable_iff).mpr hsum_γ).of_norm
    rw [← ef.tsum_eq (fun γ => witnessLaw.prob γ * lineH c witnessLaw (p γ))]
    change ∑' q : Σ y' : ℤ, {γ : W9 // p γ = y'}, witnessLaw.prob q.2.1 * lineH c witnessLaw (p q.2.1) = _
    rw [hsig.tsum_sigma' (fun b => hsig.comp_injective sigma_mk_injective)]
    have hfib : ∀ y' : ℤ, (∑' γ : {γ : W9 // p γ = y'}, witnessLaw.prob γ.1 * lineH c witnessLaw (p γ.1)) =
        lineP c witnessLaw z y' * lineH c witnessLaw y' := by
      intro y'
      unfold lineP
      rw [← tsum_mul_right]
      have h1 : (∑' γ : {γ : W9 // p γ = y'}, witnessLaw.prob γ.1 * lineH c witnessLaw (p γ.1)) =
          ∑' γ : {γ : W9 // p γ = y'}, witnessLaw.prob γ.1 * lineH c witnessLaw y' := by
        congr 1; ext ⟨γ, hγ⟩; simp [hγ]
      rw [h1]
      change (∑' γ : ↑{γ : W9 | p γ = y'}, witnessLaw.prob γ.1 * lineH c witnessLaw y') = _
      rw [tsum_subtype ({γ : W9 | p γ = y'}) (fun γ => witnessLaw.prob γ * lineH c witnessLaw y')]
      congr 1; ext γ
      simp only [Set.indicator, Set.mem_ofPred_eq, p]
      split_ifs <;> simp
    simp_rw [hfib]
    exact (lineH_harmonic c witnessLaw z).2
  energy := conductanceD c witnessLaw
  energy_pos := conductanceD_pos c witnessLaw
  green_variance := witness_green_variance c

end LiouvilleRegularCovers
