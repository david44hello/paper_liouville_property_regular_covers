-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiouvilleRegularCovers.Defs
public import LiouvilleRegularCovers.Proofs.LineConductance
public import LiouvilleRegularCovers.Proofs.ElementaryAmenable

@[expose] public noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology

namespace LiouvilleRegularCovers

/-!
# Section 2: Renewal Discretization (Prop 2.1), Conductance = Energy Ratio (Prop 2.3),
and Connected-Sum Metric Stretching (Lemma 2.4)
-/

namespace Renewal

private def tile (S : CoverResolventSystem) (γ : W9) : Set S.X :=
  S.act γ '' S.P

private def covered (S : CoverResolventSystem) (x : S.X) : Prop :=
  S.act (S.cell x)⁻¹ x ∈ S.P

private lemma cancel_act (S : CoverResolventSystem) (γ : W9) (x : S.X) :
    S.act γ⁻¹ (S.act γ x) = x := by
  rw [← S.act_mul, inv_mul_cancel, S.act_one]

private lemma act_cancel (S : CoverResolventSystem) (γ : W9) (x : S.X) :
    S.act γ (S.act γ⁻¹ x) = x := by
  rw [← S.act_mul, mul_inv_cancel, S.act_one]

private lemma mem_tile (S : CoverResolventSystem) (γ : W9) (x : S.X) :
    x ∈ tile S γ ↔ S.act γ⁻¹ x ∈ S.P := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [cancel_act]
  · intro h
    exact ⟨S.act γ⁻¹ x, h, act_cancel S γ x⟩

private lemma tile_preimage (S : CoverResolventSystem) (γ : W9) :
    tile S γ = S.act γ⁻¹ ⁻¹' S.P := by
  ext x
  exact mem_tile S γ x

private lemma tile_one (S : CoverResolventSystem) :
    tile S 1 = S.P := by
  ext x
  rw [mem_tile, inv_one, S.act_one]

private lemma tile_meas (S : CoverResolventSystem) (γ : W9) :
    MeasurableSet (tile S γ) := by
  rw [tile_preimage]
  exact S.P_measurable.preimage (S.act_measurable _)

private lemma tile_measure (S : CoverResolventSystem) (γ : W9) :
    S.ν (tile S γ) = ENNReal.ofReal S.volP := by
  rw [tile_preimage, ← Measure.map_apply (S.act_measurable _) S.P_measurable,
    (S.act_measurePreserving _).map_eq, S.volP_eq]

private lemma tile_measure_pos (S : CoverResolventSystem) (γ : W9) :
    0 < S.ν (tile S γ) := by
  rw [tile_measure]
  exact ENNReal.ofReal_pos.mpr S.volP_pos

private lemma tile_finite (S : CoverResolventSystem) (γ : W9) :
    IsFiniteMeasure (S.ν.restrict (tile S γ)) := by
  constructor
  rw [Measure.restrict_apply_univ, tile_measure]
  exact ENNReal.ofReal_lt_top

private lemma base_finite (S : CoverResolventSystem) :
    IsFiniteMeasure (S.ν.restrict S.P) := by
  simpa only [tile_one] using tile_finite S 1

private lemma tile_const (S : CoverResolventSystem) (γ : W9) (c : ℝ) :
    (∫ _ in tile S γ, c ∂S.ν) = S.volP * c := by
  rw [integral_const]
  simp [Measure.real, tile_measure, ENNReal.toReal_ofReal S.volP_pos.le,
    smul_eq_mul]

private lemma base_const (S : CoverResolventSystem) (c : ℝ) :
    (∫ _ in S.P, c ∂S.ν) = S.volP * c := by
  simpa only [tile_one] using tile_const S 1 c

private lemma cell_of_mem (S : CoverResolventSystem) (γ : W9) {x : S.X}
    (h : x ∈ tile S γ) : S.cell x = γ := by
  obtain ⟨y, hy, rfl⟩ := h
  exact S.cell_eq γ y hy

private lemma covered_of_mem (S : CoverResolventSystem) (γ : W9) {x : S.X}
    (h : x ∈ tile S γ) : covered S x := by
  unfold covered
  rw [cell_of_mem S γ h]
  exact (mem_tile S γ x).mp h

private lemma covered_base (S : CoverResolventSystem) {x : S.X}
    (h : x ∈ S.P) : covered S x :=
  covered_of_mem S 1 (by rwa [tile_one])

private lemma ae_covered (S : CoverResolventSystem) :
    ∀ᵐ x ∂S.ν, covered S x :=
  S.ae_cover

private lemma mem_own (S : CoverResolventSystem) {x : S.X}
    (hx : covered S x) : x ∈ tile S (S.cell x) :=
  (mem_tile S (S.cell x) x).mpr hx

private lemma mem_tile_iff (S : CoverResolventSystem) (γ : W9) {x : S.X}
    (hx : covered S x) : x ∈ tile S γ ↔ S.cell x = γ := by
  refine ⟨cell_of_mem S γ, ?_⟩
  intro h
  rw [← h]
  exact mem_own S hx

private lemma cell_act (S : CoverResolventSystem) (γ : W9) {x : S.X}
    (hx : covered S x) : S.cell (S.act γ x) = γ * S.cell x := by
  apply cell_of_mem S
  refine ⟨S.act (S.cell x)⁻¹ x, hx, ?_⟩
  rw [S.act_mul, act_cancel]

private def k (S : CoverResolventSystem) (x y : S.X) : ℝ :=
  (1 - S.eps)⁻¹ *
    (S.u x y - if S.cell x = S.cell y then S.eps / S.volP else 0)

private lemma remain_pos (S : CoverResolventSystem) : 0 < 1 - S.eps :=
  sub_pos.mpr S.eps_lt_one

private lemma k_meas (S : CoverResolventSystem) :
    Measurable (Function.uncurry (k S)) := by
  have h : Measurable (fun p : W9 × W9 =>
      if p.1 = p.2 then S.eps / S.volP else (0 : ℝ)) :=
    measurable_of_countable _
  have hc : Measurable (fun p : S.X × S.X => (S.cell p.1, S.cell p.2)) :=
    (S.cell_measurable.comp measurable_fst).prodMk
      (S.cell_measurable.comp measurable_snd)
  exact measurable_const.mul (S.u_measurable.sub (h.comp hc))

private lemma k_meas_right (S : CoverResolventSystem) (x : S.X) :
    Measurable (k S x) :=
  (k_meas S).comp (measurable_const.prodMk measurable_id)

private lemma k_symm (S : CoverResolventSystem) (x y : S.X) :
    k S x y = k S y x := by
  unfold k
  rw [S.u_symm x y]
  by_cases h : S.cell x = S.cell y
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

private lemma k_inv (S : CoverResolventSystem) (γ : W9) {x y : S.X}
    (hx : covered S x) (hy : covered S y) :
    k S (S.act γ x) (S.act γ y) = k S x y := by
  unfold k
  rw [S.u_inv, cell_act S γ hx, cell_act S γ hy]
  simp only [mul_right_inj]

private lemma k_pos (S : CoverResolventSystem) {x y : S.X}
    (hx : covered S x) (hy : covered S y) : 0 < k S x y := by
  unfold k
  apply mul_pos (inv_pos.mpr (remain_pos S))
  by_cases h : S.cell x = S.cell y
  · rw [if_pos h]
    apply sub_pos.mpr
    have hy' : S.act (S.cell x)⁻¹ y ∈ S.P := by
      rw [h]
      exact hy
    have hl := S.u_lower_P _ hx _ hy'
    rw [S.u_inv] at hl
    exact hl
  · rw [if_neg h, sub_zero]
    exact S.u_pos x y

private lemma k_le (S : CoverResolventSystem) (x y : S.X) :
    k S x y ≤ (1 - S.eps)⁻¹ * S.u x y := by
  unfold k
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (remain_pos S)).le
  apply sub_le_self
  split
  · exact div_nonneg S.eps_pos.le S.volP_pos.le
  · exact le_rfl

private def Nice (S : CoverResolventSystem) (f : S.X → ℝ) : Prop :=
  Measurable f ∧ ∀ᵐ x ∂S.ν, 0 ≤ f x ∧ f x ≤ 1

private def K (S : CoverResolventSystem) (f : S.X → ℝ) (x : S.X) : ℝ :=
  ∫ y, k S x y * f y ∂S.ν

private lemma integrable_mul_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {w f : α → ℝ}
    (hw : Integrable w μ) (hf : Measurable f)
    (hb : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable (fun x => w x * f x) μ := by
  apply hw.mono (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [hb] with x hx
  change ‖w x * f x‖ ≤ ‖w x‖
  rw [norm_mul, Real.norm_eq_abs (f x), abs_of_nonneg hx.1]
  exact mul_le_of_le_one_right (norm_nonneg _) hx.2

private lemma nice_integrable_on (S : CoverResolventSystem) {f : S.X → ℝ}
    (hf : Nice S f) (γ : W9) :
    IntegrableOn f (tile S γ) S.ν := by
  letI := tile_finite S γ
  have h := integrable_mul_bound
    (integrable_const (μ := S.ν.restrict (tile S γ)) (1 : ℝ))
    hf.1 (ae_restrict_of_ae hf.2)
  simp only [one_mul] at h
  exact h

private lemma nice_integrable_base (S : CoverResolventSystem) {f : S.X → ℝ}
    (hf : Nice S f) : IntegrableOn f S.P S.ν := by
  simpa only [tile_one] using nice_integrable_on S hf 1

private lemma row_formula (S : CoverResolventSystem) {f : S.X → ℝ}
    (hf : Nice S f) (x : S.X) :
    Integrable (fun y => k S x y * f y) S.ν ∧
      K S f x = nonRenewalOp S f x := by
  have hu := integrable_mul_bound (S.u_markov x).1 hf.1 hf.2
  have hi : Integrable ((tile S (S.cell x)).indicator f) S.ν :=
    (integrable_indicator_iff (tile_meas S (S.cell x))).mpr
      (nice_integrable_on S hf (S.cell x))
  have he : (fun y => k S x y * f y) =ᵐ[S.ν]
      (fun y => (1 - S.eps)⁻¹ *
        (S.u x y * f y -
          S.eps / S.volP * (tile S (S.cell x)).indicator f y)) := by
    filter_upwards [ae_covered S] with y hy
    by_cases h : S.cell x = S.cell y
    · have hm := (mem_tile_iff S (S.cell x) hy).mpr h.symm
      rw [k, if_pos h, Set.indicator_of_mem hm]
      ring
    · have hm : y ∉ tile S (S.cell x) := by
        intro hm
        exact h (cell_of_mem S _ hm).symm
      rw [k, if_neg h, Set.indicator_of_notMem hm]
      ring
  constructor
  · exact ((hu.sub (hi.const_mul (S.eps / S.volP))).const_mul
      (1 - S.eps)⁻¹).congr he.symm
  · unfold K
    rw [integral_congr_ae he, integral_const_mul,
      integral_sub hu (hi.const_mul _), integral_const_mul,
      integral_indicator (tile_meas S (S.cell x))]
    unfold nonRenewalOp resolventOp cellAvgOp tile
    ring

private lemma row_one (S : CoverResolventSystem) (x : S.X) :
    Integrable (k S x) S.ν ∧ (∫ y, k S x y ∂S.ν) = 1 := by
  have hf : Nice S (fun _ => (1 : ℝ)) :=
    ⟨measurable_const, ae_of_all _ fun _ => ⟨zero_le_one, le_rfl⟩⟩
  have h := row_formula S hf x
  have ha : cellAvgOp S (fun _ => (1 : ℝ)) x = 1 := by
    change (1 / S.volP) * (∫ _ in tile S (S.cell x), (1 : ℝ) ∂S.ν) = 1
    rw [tile_const, mul_one, one_div, inv_mul_cancel₀ S.volP_pos.ne']
  have hu : resolventOp S (fun _ => (1 : ℝ)) x = 1 := by
    simpa only [resolventOp, mul_one] using (S.u_markov x).2
  have hn : nonRenewalOp S (fun _ => (1 : ℝ)) x = 1 := by
    unfold nonRenewalOp
    rw [hu, ha, mul_one, inv_mul_cancel₀ (remain_pos S).ne']
  rw [hn] at h
  simpa only [K, mul_one] using h

private lemma K_nice (S : CoverResolventSystem) {f : S.X → ℝ}
    (hf : Nice S f) : Nice S (K S f) := by
  constructor
  · have hu : Measurable (Function.uncurry
        (fun x y => ENNReal.ofReal (S.u x y * f y))) :=
      (S.u_measurable.mul (hf.1.comp measurable_snd)).ennreal_ofReal
    have hl : Measurable
        (fun x => ∫⁻ y, ENNReal.ofReal (S.u x y * f y) ∂S.ν) := by
      first
      | exact hu.lintegral_prod_right
      | exact hu.lintegral_prod_right'
    have hr : Measurable (resolventOp S f) := by
      have he : resolventOp S f = fun x =>
          (∫⁻ y, ENNReal.ofReal (S.u x y * f y) ∂S.ν).toReal := by
        funext x
        have hi := integrable_mul_bound (S.u_markov x).1 hf.1 hf.2
        have hn : ∀ᵐ y ∂S.ν, 0 ≤ S.u x y * f y := by
          filter_upwards [hf.2] with y hy
          exact mul_nonneg (S.u_pos x y).le hy.1
        unfold resolventOp
        rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
          ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)]
      rw [he]
      exact hl.ennreal_toReal
    have hav : Measurable (fun γ : W9 =>
        (1 / S.volP) * ∫ y in tile S γ, f y ∂S.ν) :=
      measurable_of_countable _
    have hc : Measurable (cellAvgOp S f) :=
      hav.comp S.cell_measurable
    have he : K S f = nonRenewalOp S f :=
      funext fun x => (row_formula S hf x).2
    rw [he]
    exact measurable_const.mul (hr.sub (measurable_const.mul hc))
  · filter_upwards [ae_covered S] with x hx
    constructor
    · apply integral_nonneg_of_ae
      filter_upwards [ae_covered S, hf.2] with y hy hfy
      exact mul_nonneg (k_pos S hx hy).le hfy.1
    · unfold K
      calc
        _ ≤ ∫ y, k S x y ∂S.ν := by
          apply integral_mono_ae (row_formula S hf x).1 (row_one S x).1
          filter_upwards [ae_covered S, hf.2] with y hy hfy
          exact mul_le_of_le_one_right (k_pos S hx hy).le hfy.2
        _ = 1 := (row_one S x).2

private def F (S : CoverResolventSystem) (n : ℕ) (γ : W9) : S.X → ℝ :=
  (nonRenewalOp S)^[n] ((tile S γ).indicator (fun _ => (1 : ℝ)))

private lemma F_zero (S : CoverResolventSystem) (γ : W9) :
    F S 0 γ = (tile S γ).indicator (fun _ => (1 : ℝ)) :=
  rfl

private lemma F_nice (S : CoverResolventSystem) (n : ℕ) (γ : W9) :
    Nice S (F S n γ) := by
  induction n with
  | zero =>
    rw [F_zero]
    refine ⟨measurable_const.indicator (tile_meas S γ), ae_of_all _ ?_⟩
    intro x
    by_cases h : x ∈ tile S γ <;> simp [Set.indicator, h]
  | succ n ih =>
    have he : F S (n + 1) γ = K S (F S n γ) := by
      funext x
      unfold F
      rw [Function.iterate_succ_apply']
      exact (row_formula S ih x).2.symm
    rw [he]
    exact K_nice S ih

private lemma F_succ (S : CoverResolventSystem) (n : ℕ) (γ : W9) :
    F S (n + 1) γ = K S (F S n γ) := by
  funext x
  unfold F
  rw [Function.iterate_succ_apply']
  exact (row_formula S (F_nice S n γ) x).2.symm

private lemma F_nonneg (S : CoverResolventSystem) (n : ℕ) (γ : W9)
    {x : S.X} (hx : covered S x) : 0 ≤ F S n γ x := by
  cases n with
  | zero =>
    rw [F_zero]
    by_cases h : x ∈ tile S γ <;> simp [Set.indicator, h]
  | succ n =>
    rw [F_succ]
    apply integral_nonneg_of_ae
    filter_upwards [ae_covered S, (F_nice S n γ).2] with y hy hfy
    exact mul_nonneg (k_pos S hx hy).le hfy.1

private def mass (S : CoverResolventSystem) (n : ℕ) (γ : W9) : ℝ :=
  ∫ x in S.P, F S n γ x ∂S.ν

private lemma mass_nonneg (S : CoverResolventSystem) (n : ℕ) (γ : W9) :
    0 ≤ mass S n γ := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae (F_nice S n γ).2] with x hx
  exact hx.1

private lemma F_one_pos (S : CoverResolventSystem) (γ : W9)
    {x : S.X} (hx : covered S x) : 0 < F S 1 γ x := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, F_succ]
  unfold K
  have hi := (row_formula S (F_nice S 0 γ) x).1
  have hn : ∀ᵐ y ∂S.ν, 0 ≤ k S x y * F S 0 γ y := by
    filter_upwards [ae_covered S] with y hy
    exact mul_nonneg (k_pos S hx hy).le (F_nonneg S 0 γ hy)
  apply (integral_pos_iff_support_of_nonneg_ae hn hi).mpr
  apply lt_of_lt_of_le (tile_measure_pos S γ)
  apply measure_mono
  intro y hy
  change k S x y * F S 0 γ y ≠ 0
  rw [F_zero, Set.indicator_of_mem hy, mul_one]
  exact (k_pos S hx (covered_of_mem S γ hy)).ne'

private lemma mass_one_pos (S : CoverResolventSystem) (γ : W9) :
    0 < mass S 1 γ := by
  have hi := nice_integrable_base S (F_nice S 1 γ)
  have hn : ∀ᵐ x ∂S.ν.restrict S.P, 0 ≤ F S 1 γ x :=
    ae_restrict_of_ae ((F_nice S 1 γ).2.mono fun _ h => h.1)
  apply (integral_pos_iff_support_of_nonneg_ae hn hi).mpr
  have hp : 0 < S.ν.restrict S.P S.P := by
    rw [Measure.restrict_apply S.P_measurable, Set.inter_self, S.volP_eq]
    exact ENNReal.ofReal_pos.mpr S.volP_pos
  apply lt_of_lt_of_le hp
  apply measure_mono
  intro x hx
  exact (F_one_pos S γ (covered_base S hx)).ne'

private lemma finite_integral {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (w : α → ℝ) (f : ι → α → ℝ) (a : ι → ℝ)
    (hi : ∀ i, Integrable (fun x => w x * f i x) μ) (t : Finset ι) :
    Integrable (fun x => w x * (∑ i ∈ t, a i * f i x)) μ ∧
    (∫ x, w x * (∑ i ∈ t, a i * f i x) ∂μ) =
      ∑ i ∈ t, a i * (∫ x, w x * f i x ∂μ) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hit ih =>
    have he : (fun x => w x * (∑ j ∈ insert i t, a j * f j x)) =
        (fun x => a i * (w x * f i x) + w x * (∑ j ∈ t, a j * f j x)) := by
      funext x
      rw [Finset.sum_insert hit]
      ring
    rw [he, Finset.sum_insert hit]
    refine ⟨((hi i).const_mul _).add ih.1, ?_⟩
    rw [integral_add ((hi i).const_mul _) ih.1, integral_const_mul, ih.2]

private lemma integrate_partition {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (w : α → ℝ) (hw : Integrable w μ)
    (f : W9 → α → ℝ)
    (hi : ∀ γ, Integrable (fun x => w x * f γ x) μ)
    (hp : ∀ᵐ x ∂μ, (∀ γ, 0 ≤ f γ x) ∧ HasSum (fun γ => f γ x) 1) :
    HasSum (fun γ => ∫ x, w x * f γ x ∂μ) (∫ x, w x ∂μ) := by
  classical
  let G : Finset W9 → α → ℝ := fun t x => w x * ∑ γ ∈ t, f γ x
  have hG (t : Finset W9) :
      Integrable (G t) μ ∧
      (∫ x, G t x ∂μ) = ∑ γ ∈ t, ∫ x, w x * f γ x ∂μ := by
    simpa only [G, one_mul] using
      finite_integral w f (fun _ => (1 : ℝ)) hi t
  have hb : ∀ᶠ t in (atTop : Filter (Finset W9)),
      ∀ᵐ x ∂μ, ‖G t x‖ ≤ ‖w x‖ := by
    refine Eventually.of_forall fun t => ?_
    filter_upwards [hp] with x hx
    have h0 : 0 ≤ ∑ γ ∈ t, f γ x :=
      Finset.sum_nonneg fun γ _ => hx.1 γ
    have h1 : ∑ γ ∈ t, f γ x ≤ 1 := by
      rw [← hx.2.tsum_eq]
      exact hx.2.summable.sum_le_tsum t (fun γ _ => hx.1 γ)
    unfold G
    rw [norm_mul, Real.norm_eq_abs (∑ γ ∈ t, f γ x), abs_of_nonneg h0]
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  have hl : ∀ᵐ x ∂μ, Tendsto (fun t => G t x) atTop (𝓝 (w x)) := by
    filter_upwards [hp] with x hx
    have ht : Tendsto (fun t : Finset W9 => ∑ γ ∈ t, f γ x) atTop (𝓝 1) :=
      hx.2
    simpa only [G, mul_one] using ht.const_mul (w x)
  have ht : Tendsto (fun t => ∫ x, G t x ∂μ) atTop (𝓝 (∫ x, w x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun x => ‖w x‖)
      (Eventually.of_forall fun t => (hG t).1.aestronglyMeasurable)
      hb hw.norm hl
  change Tendsto (fun t : Finset W9 =>
    ∑ γ ∈ t, ∫ x, w x * f γ x ∂μ) atTop (𝓝 (∫ x, w x ∂μ))
  simpa only [(hG _).2] using ht

private lemma F_partition (S : CoverResolventSystem) (n : ℕ) :
    ∀ᵐ x ∂S.ν, (∀ γ, 0 ≤ F S n γ x) ∧ HasSum (fun γ => F S n γ x) 1 := by
  induction n with
  | zero =>
    filter_upwards [ae_covered S] with x hx
    refine ⟨fun γ => F_nonneg S 0 γ hx, ?_⟩
    have hs : HasSum (fun γ => F S 0 γ x) (F S 0 (S.cell x) x) := by
      apply hasSum_single (S.cell x)
      intro γ hγ
      have hm : x ∉ tile S γ := by
        intro hm
        exact hγ (cell_of_mem S γ hm).symm
      rw [F_zero, Set.indicator_of_notMem hm]
    have he : F S 0 (S.cell x) x = 1 := by
      rw [F_zero, Set.indicator_of_mem (mem_own S hx)]
    rwa [he] at hs
  | succ n ih =>
    filter_upwards [ae_covered S] with x hx
    refine ⟨fun γ => F_nonneg S (n + 1) γ hx, ?_⟩
    have hs := integrate_partition (k S x) (row_one S x).1 (F S n)
      (fun γ => (row_formula S (F_nice S n γ) x).1) ih
    rw [(row_one S x).2] at hs
    simpa only [F_succ, K] using hs

private lemma mass_sum (S : CoverResolventSystem) (n : ℕ) :
    HasSum (mass S n) S.volP := by
  letI := base_finite S
  have hi (γ : W9) :
      Integrable (fun x => (1 : ℝ) * F S n γ x) (S.ν.restrict S.P) := by
    simp only [one_mul]
    exact nice_integrable_base S (F_nice S n γ)
  have hs := integrate_partition (μ := S.ν.restrict S.P) (fun _ => (1 : ℝ))
    (integrable_const _) (F S n) hi (ae_restrict_of_ae (F_partition S n))
  simp only [one_mul, base_const, mul_one] at hs
  change HasSum (fun γ => ∫ x in S.P, F S n γ x ∂S.ν) S.volP
  exact hs

private def pairing (S : CoverResolventSystem) (f g : S.X → ℝ) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal (f x * g x) ∂S.ν

private lemma pairing_comm (S : CoverResolventSystem) (f g : S.X → ℝ) :
    pairing S f g = pairing S g f := by
  unfold pairing
  apply lintegral_congr_ae
  exact ae_of_all _ fun x =>
    congrArg ENNReal.ofReal (mul_comm (f x) (g x))

private lemma pairing_step (S : CoverResolventSystem) {f g : S.X → ℝ}
    (hf : Nice S f) (hg : Nice S g) :
    pairing S f (K S g) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x * (k S x y * g y)) ∂S.ν ∂S.ν := by
  unfold pairing K
  apply lintegral_congr_ae
  filter_upwards [ae_covered S, hf.2] with x hx hfx
  rw [← integral_const_mul]
  apply ofReal_integral_eq_lintegral_ofReal
    ((row_formula S hg x).1.const_mul (f x))
  filter_upwards [ae_covered S, hg.2] with y hy hgy
  exact mul_nonneg hfx.1 (mul_nonneg (k_pos S hx hy).le hgy.1)

private lemma pairing_dual (S : CoverResolventSystem) {f g : S.X → ℝ}
    (hf : Nice S f) (hg : Nice S g) :
    pairing S f (K S g) = pairing S (K S f) g := by
  rw [pairing_step S hf hg, pairing_comm S (K S f) g, pairing_step S hg hf]
  have hm : Measurable (Function.uncurry
      (fun x y => ENNReal.ofReal (f x * (k S x y * g y)))) :=
    ((hf.1.comp measurable_fst).mul
      ((k_meas S).mul (hg.1.comp measurable_snd))).ennreal_ofReal
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr_ae
  refine ae_of_all _ fun y => ?_
  apply lintegral_congr_ae
  refine ae_of_all _ fun x => ?_
  change ENNReal.ofReal (f x * (k S x y * g y)) =
    ENNReal.ofReal (g y * (k S y x * f x))
  apply congrArg ENNReal.ofReal
  rw [k_symm S x y]
  ring

private lemma pairing_iter (S : CoverResolventSystem) (γ : W9) (n m : ℕ) :
    pairing S (F S m 1) (F S n γ) =
      pairing S (F S (m + n) 1) (F S 0 γ) := by
  induction n generalizing m with
  | zero => rw [Nat.add_zero]
  | succ n ih =>
    calc
      _ = pairing S (F S m 1) (K S (F S n γ)) := by rw [F_succ S n γ]
      _ = pairing S (K S (F S m 1)) (F S n γ) :=
        pairing_dual S (F_nice S m 1) (F_nice S n γ)
      _ = pairing S (F S (m + 1) 1) (F S n γ) := by rw [F_succ S m 1]
      _ = pairing S (F S (m + 1 + n) 1) (F S 0 γ) := ih (m + 1)
      _ = _ := by rw [Nat.add_right_comm, Nat.add_assoc]

private lemma pairing_zero (S : CoverResolventSystem) (γ : W9)
    {f : S.X → ℝ} (hf : Nice S f) :
    pairing S (F S 0 γ) f =
      ENNReal.ofReal (∫ x in tile S γ, f x ∂S.ν) := by
  have he : (fun x => F S 0 γ x * f x) = (tile S γ).indicator f := by
    funext x
    rw [F_zero]
    by_cases h : x ∈ tile S γ <;> simp [Set.indicator, h]
  have hi : Integrable ((tile S γ).indicator f) S.ν :=
    (integrable_indicator_iff (tile_meas S γ)).mpr (nice_integrable_on S hf γ)
  have hn : ∀ᵐ x ∂S.ν, 0 ≤ (tile S γ).indicator f x := by
    filter_upwards [hf.2] with x hx
    by_cases h : x ∈ tile S γ
    · rw [Set.indicator_of_mem h]
      exact hx.1
    · rw [Set.indicator_of_notMem h]
  have hi' : Integrable (fun x => F S 0 γ x * f x) S.ν := by
    rwa [he]
  have hn' : ∀ᵐ x ∂S.ν, 0 ≤ F S 0 γ x * f x := by
    filter_upwards [hf.2, ae_covered S] with x hx hc
    exact mul_nonneg (F_nonneg S 0 γ hc) hx.1
  unfold pairing
  rw [← ofReal_integral_eq_lintegral_ofReal hi' hn', he,
    integral_indicator (tile_meas S γ)]

private lemma pull_integral (S : CoverResolventSystem) (γ : W9)
    {f : S.X → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂S.ν) = ∫ x, f (S.act γ x) ∂S.ν := by
  have h := integral_map (μ := S.ν) (S.act_measurable γ).aemeasurable
    (hf.aestronglyMeasurable (μ := S.ν.map (S.act γ)))
  rw [(S.act_measurePreserving γ).map_eq] at h
  exact h

private lemma pull_tile (S : CoverResolventSystem) (γ : W9)
    {f : S.X → ℝ} (hf : Measurable f) :
    (∫ x in tile S γ, f x ∂S.ν) = ∫ x in S.P, f (S.act γ x) ∂S.ν := by
  rw [← integral_indicator (tile_meas S γ),
    pull_integral S γ (hf.indicator (tile_meas S γ)),
    ← integral_indicator S.P_measurable]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change (tile S γ).indicator f (S.act γ x) =
    S.P.indicator (fun y => f (S.act γ y)) x
  have hm : S.act γ x ∈ tile S γ ↔ x ∈ S.P := by
    rw [mem_tile, cancel_act]
  by_cases h : x ∈ S.P
  · rw [Set.indicator_of_mem (hm.mpr h), Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem (mt hm.mp h), Set.indicator_of_notMem h]

private lemma F_translate (S : CoverResolventSystem) (γ : W9) (n : ℕ)
    {x : S.X} (hx : covered S x) :
    F S n 1 (S.act γ x) = F S n γ⁻¹ x := by
  induction n generalizing x with
  | zero =>
    rw [F_zero, F_zero, tile_one]
    have hm : x ∈ tile S γ⁻¹ ↔ S.act γ x ∈ S.P := by
      rw [mem_tile, inv_inv]
    by_cases h : S.act γ x ∈ S.P
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hm.mpr h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hm.mp h)]
  | succ n ih =>
    rw [F_succ S n 1, F_succ S n γ⁻¹]
    unfold K
    rw [pull_integral S γ
      (f := fun y => k S (S.act γ x) y * F S n 1 y)
      ((k_meas_right S (S.act γ x)).mul (F_nice S n 1).1)]
    apply integral_congr_ae
    filter_upwards [ae_covered S] with y hy
    change k S (S.act γ x) (S.act γ y) * F S n 1 (S.act γ y) =
      k S x y * F S n γ⁻¹ y
    rw [k_inv S γ hx hy, ih hy]

private lemma mass_symm (S : CoverResolventSystem) (n : ℕ) (γ : W9) :
    mass S n γ⁻¹ = mass S n γ := by
  have h := pairing_iter S γ n 0
  rw [Nat.zero_add, pairing_zero S 1 (F_nice S n γ), tile_one,
    pairing_comm S (F S n 1) (F S 0 γ),
    pairing_zero S γ (F_nice S n 1),
    pull_tile S γ (F_nice S n 1).1] at h
  have he : (∫ x in S.P, F S n 1 (S.act γ x) ∂S.ν) = mass S n γ⁻¹ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (ae_covered S)] with x hx
    exact F_translate S γ n hx
  rw [he] at h
  change ENNReal.ofReal (mass S n γ) = ENNReal.ofReal (mass S n γ⁻¹) at h
  have ht := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (mass_nonneg S n γ),
    ENNReal.toReal_ofReal (mass_nonneg S n γ⁻¹)] at ht
  exact ht.symm

private def coeff (S : CoverResolventSystem) (n : ℕ) : ℝ :=
  S.eps * (1 - S.eps) ^ n * (1 / S.volP)

private lemma coeff_pos (S : CoverResolventSystem) (n : ℕ) :
    0 < coeff S n :=
  mul_pos (mul_pos S.eps_pos (pow_pos (remain_pos S) n))
    (one_div_pos.mpr S.volP_pos)

private lemma coeff_sum (S : CoverResolventSystem) :
    HasSum (fun n => coeff S n * S.volP) 1 := by
  have h := (hasSum_geometric_of_lt_one (remain_pos S).le
    (sub_lt_self (1 : ℝ) S.eps_pos)).mul_left S.eps
  have he : S.eps * (1 - (1 - S.eps))⁻¹ = 1 := by
    rw [sub_sub_cancel, mul_inv_cancel₀ S.eps_pos.ne']
  rw [he] at h
  have hc (n : ℕ) : coeff S n * S.volP = S.eps * (1 - S.eps) ^ n := by
    unfold coeff
    rw [mul_assoc, one_div, inv_mul_cancel₀ S.volP_pos.ne', mul_one]
  simp only [hc]
  exact h

private lemma mix_series (a : ℕ → W9 → ℝ)
    (ha : ∀ n γ, 0 ≤ a n γ)
    (hr : ∀ n, Summable (a n))
    (ht : Summable (fun n => ∑' γ, a n γ)) :
    (∀ γ, Summable (fun n => a n γ)) ∧
    HasSum (fun γ => ∑' n, a n γ) (∑' n, ∑' γ, a n γ) := by
  have hp : Summable (Function.uncurry a) := by
    apply (summable_prod_of_nonneg (fun p : ℕ × W9 => ha p.1 p.2)).mpr
    exact ⟨hr, ht⟩
  have hs : Summable (fun p : W9 × ℕ => a p.2 p.1) := by
    exact (Equiv.prodComm W9 ℕ).summable_iff.mpr hp
  have hc := (summable_prod_of_nonneg
    (fun p : W9 × ℕ => ha p.2 p.1)).mp hs
  refine ⟨hc.1, ?_⟩
  have he : (∑' γ, ∑' n, a n γ) = ∑' n, ∑' γ, a n γ := by
    exact hs.tsum_prod.symm.trans
      (((Equiv.prodComm W9 ℕ).tsum_eq (Function.uncurry a)).trans hp.tsum_prod)
  rw [← he]
  exact hc.2.hasSum

private lemma probability (S : CoverResolventSystem) :
    (∀ γ, Summable (fun n => coeff S n * mass S n γ)) ∧
    HasSum (renewalLawProb S) 1 := by
  let a : ℕ → W9 → ℝ := fun n γ => coeff S n * mass S n γ
  have ha (n : ℕ) (γ : W9) : 0 ≤ a n γ :=
    mul_nonneg (coeff_pos S n).le (mass_nonneg S n γ)
  have hr (n : ℕ) : HasSum (a n) (coeff S n * S.volP) :=
    (mass_sum S n).mul_left (coeff S n)
  have ht : HasSum (fun n => ∑' γ, a n γ) 1 := by
    simp only [(hr _).tsum_eq]
    exact coeff_sum S
  have h := mix_series a ha (fun n => (hr n).summable) ht.summable
  rw [ht.tsum_eq] at h
  exact h

private lemma exp_interpolate (p t : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Real.exp (p * t) ≤ 1 + p * Real.exp t := by
  have tangent (x y : ℝ) : (x - y + 1) * Real.exp y ≤ Real.exp x := by
    apply (le_div_iff₀ (Real.exp_pos y)).mp
    rw [← Real.exp_sub]
    exact Real.add_one_le_exp _
  have h0 := mul_le_mul_of_nonneg_left (tangent 0 (p * t)) (sub_nonneg.mpr hp')
  have h1 := mul_le_mul_of_nonneg_left (tangent t (p * t)) hp
  rw [Real.exp_zero] at h0
  linarith only [h0, h1, hp]

private lemma choose_tilt (S : CoverResolventSystem) :
    ∃ b : ℝ, 0 < b ∧ ∃ r : ℝ, 0 < r ∧ (1 - S.eps) * r < 1 ∧
      ∀ x, covered S x →
        ∃ H : S.X → ℝ, Integrable H S.ν ∧ (∫ y, H y ∂S.ν) ≤ r ∧
          ∀ᵐ y ∂S.ν, k S x y * Real.exp (b * S.distX x y) ≤ H y := by
  obtain ⟨b₀, hb₀, M, hM⟩ := S.u_exp_moment
  let p := min 1 (S.eps / (2 * (|M| + 1)))
  have hd : 0 < 2 * (|M| + 1) :=
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one)
  have hp : 0 < p := lt_min zero_lt_one (div_pos S.eps_pos hd)
  have hp1 : p ≤ 1 := min_le_left _ _
  have hpM : p * |M| < S.eps := by
    have h : p * (2 * (|M| + 1)) ≤ S.eps :=
      (le_div_iff₀ hd).mp (min_le_right _ _)
    have h' : 0 ≤ p * |M| := mul_nonneg hp.le (abs_nonneg M)
    linarith only [h, h', hp]
  let c := (1 - S.eps)⁻¹ * p
  have hc : 0 < c := mul_pos (inv_pos.mpr (remain_pos S)) hp
  let r := 1 + c * |M|
  have hr : 0 < r :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc.le (abs_nonneg M))
  have hrc : (1 - S.eps) * r < 1 := by
    have he : (1 - S.eps) * c = p := by
      unfold c
      rw [← mul_assoc, mul_inv_cancel₀ (remain_pos S).ne', one_mul]
    unfold r
    rw [mul_add, mul_one, ← mul_assoc, he]
    linarith only [hpM]
  refine ⟨p * b₀, mul_pos hp hb₀, r, hr, hrc, ?_⟩
  intro x hx
  let H : S.X → ℝ := fun y =>
    k S x y + c * (S.u x y * Real.exp (b₀ * S.distX x y))
  refine ⟨H, (row_one S x).1.add ((hM x).1.const_mul c), ?_, ?_⟩
  · unfold H
    rw [integral_add (row_one S x).1 ((hM x).1.const_mul c),
      integral_const_mul, (row_one S x).2]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left ((hM x).2.trans (le_abs_self M)) hc.le) _
  · filter_upwards [ae_covered S] with y hy
    have hk := (k_pos S hx hy).le
    have he := exp_interpolate p (b₀ * S.distX x y) hp.le hp1
    rw [mul_assoc p b₀]
    calc
      _ ≤ k S x y * (1 + p * Real.exp (b₀ * S.distX x y)) :=
        mul_le_mul_of_nonneg_left he hk
      _ = k S x y + k S x y * (p * Real.exp (b₀ * S.distX x y)) := by ring
      _ ≤ k S x y + ((1 - S.eps)⁻¹ * S.u x y) *
          (p * Real.exp (b₀ * S.distX x y)) := by
        exact add_le_add_right
          (mul_le_mul_of_nonneg_right (k_le S x y)
            (mul_nonneg hp.le (Real.exp_pos _).le)) _
      _ = H y := by
        unfold H c
        ring

private def weight (S : CoverResolventSystem) (b : ℝ) (γ : W9) : ℝ :=
  Real.exp (b * S.qi_C1 * (γ.wordLength : ℝ))

private lemma weight_pos (S : CoverResolventSystem) (b : ℝ) (γ : W9) :
    0 < weight S b γ :=
  Real.exp_pos _

private lemma weight_initial (S : CoverResolventSystem) {b : ℝ} (hb : 0 < b)
    {z x : S.X} (hz : z ∈ S.P) (hx : covered S x) (t : Finset W9) :
    (∑ γ ∈ t, weight S b γ * F S 0 γ x) ≤
      Real.exp (b * (S.qi_C2 + S.diamP)) * Real.exp (b * S.distX z x) := by
  classical
  have hzero (γ : W9) (hγ : γ ≠ S.cell x) :
      weight S b γ * F S 0 γ x = 0 := by
    have hm : x ∉ tile S γ := fun h => hγ (cell_of_mem S γ h).symm
    rw [F_zero, Set.indicator_of_notMem hm, mul_zero]
  have hbound : weight S b (S.cell x) ≤
      Real.exp (b * (S.qi_C2 + S.diamP)) * Real.exp (b * S.distX z x) := by
    let y := S.act (S.cell x)⁻¹ x
    have hy : y ∈ S.P := hx
    have hq := S.qi_lower (S.cell x) y hy
    have he : S.act (S.cell x) y = x := act_cancel S _ _
    rw [he] at hq
    have hd := S.distX_triangle y z x
    have hp := S.P_bdd y hy z hz
    have hdist : S.qi_C1 * ((S.cell x).wordLength : ℝ) ≤
        S.qi_C2 + S.diamP + S.distX z x := by
      linarith only [hq, hd, hp]
    unfold weight
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left hdist hb.le
  by_cases ht : S.cell x ∈ t
  · rw [Finset.sum_eq_single_of_mem (S.cell x) ht
      (fun γ _ hγ => hzero γ hγ)]
    rw [F_zero, Set.indicator_of_mem (mem_own S hx), mul_one]
    exact hbound
  · rw [Finset.sum_eq_zero (fun γ hγ => hzero γ (fun h => ht (h ▸ hγ)))]
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

private lemma weight_iter (S : CoverResolventSystem) {b r : ℝ}
    (hb : 0 < b) (hr : 0 < r)
    (hstep : ∀ x, covered S x →
      ∃ H : S.X → ℝ, Integrable H S.ν ∧ (∫ y, H y ∂S.ν) ≤ r ∧
        ∀ᵐ y ∂S.ν, k S x y * Real.exp (b * S.distX x y) ≤ H y)
    (z : S.X) (hz : z ∈ S.P) (t : Finset W9) (n : ℕ)
    (x : S.X) (hx : covered S x) :
    (∑ γ ∈ t, weight S b γ * F S n γ x) ≤
      r ^ n * Real.exp (b * (S.qi_C2 + S.diamP)) *
        Real.exp (b * S.distX z x) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, one_mul]
    exact weight_initial S hb hz hx t
  | succ n ih =>
    obtain ⟨H, hHi, hHr, hH⟩ := hstep x hx
    let C := r ^ n * Real.exp (b * (S.qi_C2 + S.diamP))
    have hC : 0 ≤ C := mul_nonneg (pow_nonneg hr.le _) (Real.exp_pos _).le
    let D := C * Real.exp (b * S.distX z x)
    have hD : 0 ≤ D := mul_nonneg hC (Real.exp_pos _).le
    have hfin := finite_integral (μ := S.ν) (k S x) (F S n) (weight S b)
      (fun γ => (row_formula S (F_nice S n γ) x).1) t
    have hcomp : ∀ᵐ y ∂S.ν,
        k S x y * (∑ γ ∈ t, weight S b γ * F S n γ y) ≤ D * H y := by
      filter_upwards [ae_covered S, hH] with y hy hHy
      have hxy := (k_pos S hx hy).le
      have hd : Real.exp (b * S.distX z y) ≤
          Real.exp (b * S.distX z x) * Real.exp (b * S.distX x y) := by
        rw [← Real.exp_add, ← mul_add]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (S.distX_triangle z x y) hb.le)
      calc
        _ ≤ k S x y * (C * Real.exp (b * S.distX z y)) :=
          mul_le_mul_of_nonneg_left (ih y hy) hxy
        _ ≤ k S x y * (C * (Real.exp (b * S.distX z x) *
            Real.exp (b * S.distX x y))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hC) hxy
        _ = D * (k S x y * Real.exp (b * S.distX x y)) := by
          unfold D
          ring
        _ ≤ D * H y := mul_le_mul_of_nonneg_left hHy hD
    calc
      _ = ∫ y, k S x y * (∑ γ ∈ t, weight S b γ * F S n γ y) ∂S.ν := by
        rw [hfin.2]
        simp only [F_succ, K]
      _ ≤ ∫ y, D * H y ∂S.ν :=
        integral_mono_ae hfin.1 (hHi.const_mul D) hcomp
      _ = D * (∫ y, H y ∂S.ν) := integral_const_mul _ _
      _ ≤ D * r := mul_le_mul_of_nonneg_left hHr hD
      _ = _ := by
        unfold D C
        rw [pow_succ]
        ring

private lemma weighted_mass_bound (S : CoverResolventSystem) {b r : ℝ}
    (hb : 0 < b) (hr : 0 < r)
    (hstep : ∀ x, covered S x →
      ∃ H : S.X → ℝ, Integrable H S.ν ∧ (∫ y, H y ∂S.ν) ≤ r ∧
        ∀ᵐ y ∂S.ν, k S x y * Real.exp (b * S.distX x y) ≤ H y)
    (n : ℕ) (t : Finset W9) :
    (∑ γ ∈ t, weight S b γ * mass S n γ) ≤
      S.volP * (r ^ n * Real.exp (b * (S.qi_C2 + S.diamP)) *
        Real.exp (b * S.diamP)) := by
  letI := base_finite S
  let B := r ^ n * Real.exp (b * (S.qi_C2 + S.diamP)) * Real.exp (b * S.diamP)
  have hi (γ : W9) :
      Integrable (fun x => (1 : ℝ) * F S n γ x) (S.ν.restrict S.P) := by
    simp only [one_mul]
    exact nice_integrable_base S (F_nice S n γ)
  have hfin := finite_integral (μ := S.ν.restrict S.P) (fun _ => (1 : ℝ))
    (F S n) (weight S b) hi t
  simp only [one_mul] at hfin
  have hc : ∀ᵐ x ∂S.ν.restrict S.P,
      (∑ γ ∈ t, weight S b γ * F S n γ x) ≤ B := by
    filter_upwards [ae_restrict_mem S.P_measurable] with x hx
    apply (weight_iter S hb hr hstep x hx t n x (covered_base S hx)).trans
    apply mul_le_mul_of_nonneg_left
    · exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (S.P_bdd x hx x hx) hb.le)
    · exact mul_nonneg (pow_nonneg hr.le _) (Real.exp_pos _).le
  unfold mass
  rw [← hfin.2]
  exact (integral_mono_ae hfin.1 (integrable_const B) hc).trans_eq
    (base_const S B)

private lemma exponential_moment (S : CoverResolventSystem) :
    ∃ a : ℝ, 0 < a ∧ Summable
      (fun γ : W9 => Real.exp (a * (γ.wordLength : ℝ)) * renewalLawProb S γ) := by
  obtain ⟨b, hb, r, hr, hq, hstep⟩ := choose_tilt S
  refine ⟨b * S.qi_C1, mul_pos hb S.qi_C1_pos, ?_⟩
  let a : ℕ → W9 → ℝ := fun n γ =>
    weight S b γ * (coeff S n * mass S n γ)
  let B : ℕ → ℝ := fun n =>
    coeff S n * (S.volP * (r ^ n * Real.exp (b * (S.qi_C2 + S.diamP)) *
      Real.exp (b * S.diamP)))
  have ha (n : ℕ) (γ : W9) : 0 ≤ a n γ :=
    mul_nonneg (weight_pos S b γ).le
      (mul_nonneg (coeff_pos S n).le (mass_nonneg S n γ))
  have hbnd (n : ℕ) (t : Finset W9) : (∑ γ ∈ t, a n γ) ≤ B n := by
    calc
      _ = coeff S n * (∑ γ ∈ t, weight S b γ * mass S n γ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro γ _
        unfold a
        ring
      _ ≤ B n := mul_le_mul_of_nonneg_left
        (weighted_mass_bound S hb hr hstep n t) (coeff_pos S n).le
  have hs (n : ℕ) : Summable (a n) :=
    summable_of_sum_le (ha n) (hbnd n)
  have hB : Summable B := by
    let L := S.eps * (1 / S.volP) * S.volP *
      Real.exp (b * (S.qi_C2 + S.diamP)) * Real.exp (b * S.diamP)
    have he : B = fun n : ℕ => L * ((1 - S.eps) * r) ^ n := by
      funext n
      unfold B L coeff
      rw [mul_pow]
      ring
    rw [he]
    exact (summable_geometric_of_lt_one
      (mul_nonneg (remain_pos S).le hr.le) hq).mul_left L
  have htot : Summable (fun n => ∑' γ, a n γ) := by
    apply Summable.of_nonneg_of_le (fun n => tsum_nonneg (ha n)) _ hB
    intro n
    exact le_of_tendsto (hs n).hasSum (Eventually.of_forall (hbnd n))
  have hm := (mix_series a ha hs htot).2.summable
  have he : (fun γ => ∑' n, a n γ) =
      (fun γ : W9 => Real.exp (b * S.qi_C1 * (γ.wordLength : ℝ)) *
        renewalLawProb S γ) := by
    funext γ
    unfold a
    rw [tsum_mul_left]
    rfl
  rwa [he] at hm

end Renewal

/-- Proposition 2.1 (part 1): the renewal discretization `μ_g` belongs to `ℳ`. -/
theorem renewalLaw_is_expTailSymmetric (S : CoverResolventSystem) :
    (∀ γ, 0 < renewalLawProb S γ) ∧
    Summable (renewalLawProb S) ∧
    (∑' γ, renewalLawProb S γ = 1) ∧
    (∀ γ, renewalLawProb S γ⁻¹ = renewalLawProb S γ) ∧
    (∃ a : ℝ, 0 < a ∧ Summable (fun γ : W9 => Real.exp (a * (γ.wordLength : ℝ)) * renewalLawProb S γ)) := by
  obtain ⟨hs, hp⟩ := Renewal.probability S
  refine ⟨?_, hp.summable, hp.tsum_eq, ?_, Renewal.exponential_moment S⟩
  · intro γ
    have hpos : 0 < Renewal.coeff S 1 * Renewal.mass S 1 γ :=
      mul_pos (Renewal.coeff_pos S 1) (Renewal.mass_one_pos S γ)
    exact hpos.trans_le ((hs γ).le_tsum 1 fun n _ =>
      mul_nonneg (Renewal.coeff_pos S n).le (Renewal.mass_nonneg S n γ))
  · intro γ
    change (∑' n, Renewal.coeff S n * Renewal.mass S n γ⁻¹) =
      ∑' n, Renewal.coeff S n * Renewal.mass S n γ
    apply tsum_congr
    intro n
    rw [Renewal.mass_symm S n γ]

/-- The renewal law `μ_g ∈ ℳ` associated to a `CoverResolventSystem`. -/
def renewalLaw (S : CoverResolventSystem) : ExpTailSymmetricLaw where
  prob := renewalLawProb S
  pos := (renewalLaw_is_expTailSymmetric S).1
  summable_prob := (renewalLaw_is_expTailSymmetric S).2.1
  tsum_prob := (renewalLaw_is_expTailSymmetric S).2.2.1
  symm := (renewalLaw_is_expTailSymmetric S).2.2.2.1
  exp_moment := (renewalLaw_is_expTailSymmetric S).2.2.2.2

namespace DiscreteProof

variable (S : CoverResolventSystem)

private def BoundedM (f : S.X → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ᵐ x ∂S.ν, |f x| ≤ C

private def eval (p f : S.X → ℝ) : ℝ :=
  ∫ y, p y * f y ∂S.ν

private def Markov (p : S.X → ℝ) : Prop :=
  Measurable p ∧ (∀ y, 0 ≤ p y) ∧ (∫ y, p y ∂S.ν) = 1

private def tile (a : W9) : S.X → ℝ :=
  Set.indicator (S.act a '' S.P) (fun _ => (1 : ℝ))

private def density (a : W9) (y : S.X) : ℝ :=
  (1 / S.volP) * tile S a y

private def kernel (x y : S.X) : ℝ :=
  (1 - S.eps)⁻¹ * (S.u x y - S.eps * density S (S.cell x) y)

private theorem q_pos : 0 < 1 - S.eps :=
  sub_pos.mpr S.eps_lt_one

private theorem q_lt : 1 - S.eps < 1 :=
  sub_lt_self _ S.eps_pos

private theorem bounded_const (c : ℝ) :
    BoundedM S (fun _ => c) :=
  ⟨measurable_const, |c|, Eventually.of_forall fun _ => le_rfl⟩

private theorem bounded_sub {f g : S.X → ℝ}
    (hf : BoundedM S f) (hg : BoundedM S g) :
    BoundedM S (fun x => f x - g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨hf.1.sub hg.1, C + D, ?_⟩
  filter_upwards [hC, hD] with x hx hy
  exact (abs_sub _ _).trans (add_le_add hx hy)

private theorem bounded_mul (c : ℝ) {f : S.X → ℝ}
    (hf : BoundedM S f) :
    BoundedM S (fun x => c * f x) := by
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨measurable_const.mul hf.1, |c| * C, ?_⟩
  filter_upwards [hC] with x hx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

private theorem markov_integrable {p : S.X → ℝ} (hp : Markov S p) :
    Integrable p S.ν := by
  by_contra h
  have h' := hp.2.2
  rw [integral_undef h] at h'
  exact zero_ne_one h'

private theorem weighted_integrable {p f : S.X → ℝ}
    (hp : Integrable p S.ν) (hf : BoundedM S f) :
    Integrable (fun y => p y * f y) S.ν := by
  obtain ⟨C, hC⟩ := hf.2
  refine (hp.norm.mul_const C).mono'
    (hp.aestronglyMeasurable.mul hf.1.aestronglyMeasurable) ?_
  filter_upwards [hC] with y hy
  simp only [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

private theorem eval_const {p : S.X → ℝ} (hp : Markov S p) (c : ℝ) :
    eval S p (fun _ => c) = c := by
  unfold eval
  rw [integral_mul_const, hp.2.2, one_mul]

private theorem eval_congr (p : S.X → ℝ) {f g : S.X → ℝ}
    (h : f =ᵐ[S.ν] g) : eval S p f = eval S p g := by
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy]

private theorem eval_mul (p : S.X → ℝ) (c : ℝ) (f : S.X → ℝ) :
    eval S p (fun y => c * f y) = c * eval S p f := by
  unfold eval
  have he : (fun y => p y * (c * f y)) = fun y => c * (p y * f y) := by
    funext y
    exact mul_left_comm _ _ _
  rw [he, integral_const_mul]

private theorem eval_sub {p f g : S.X → ℝ}
    (hp : Markov S p) (hf : BoundedM S f) (hg : BoundedM S g) :
    eval S p (fun y => f y - g y) = eval S p f - eval S p g := by
  unfold eval
  simp only [mul_sub]
  exact integral_sub
    (weighted_integrable S (markov_integrable S hp) hf)
    (weighted_integrable S (markov_integrable S hp) hg)

private theorem eval_bound {p f : S.X → ℝ} {C : ℝ}
    (hp : Markov S p) (hf : BoundedM S f)
    (hC : ∀ᵐ y ∂S.ν, |f y| ≤ C) :
    |eval S p f| ≤ C := by
  have hi := markov_integrable S hp
  have hif := weighted_integrable S hi hf
  unfold eval
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y, ‖p y * f y‖ ∂S.ν := norm_integral_le_integral_norm _
    _ ≤ ∫ y, p y * C ∂S.ν := by
      apply integral_mono_ae hif.norm (hi.mul_const C)
      filter_upwards [hC] with y hy
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp.2.1 y)]
      exact mul_le_mul_of_nonneg_left hy (hp.2.1 y)
    _ = C := by rw [integral_mul_const, hp.2.2, one_mul]

private theorem eval_lower {p f : S.X → ℝ} {c : ℝ}
    (hp : Markov S p) (hf : BoundedM S f)
    (hc : ∀ᵐ y ∂S.ν, c ≤ f y) :
    c ≤ eval S p f := by
  have hi := markov_integrable S hp
  calc
    c = ∫ y, p y * c ∂S.ν := (eval_const S hp c).symm
    _ ≤ eval S p f := by
      apply integral_mono_ae (hi.mul_const c) (weighted_integrable S hi hf)
      filter_upwards [hc] with y hy
      exact mul_le_mul_of_nonneg_left hy (hp.2.1 y)

private theorem act_cancel (a : W9) (x : S.X) :
    S.act a⁻¹ (S.act a x) = x := by
  rw [← S.act_mul, inv_mul_cancel, S.act_one]

private theorem act_cancel' (a : W9) (x : S.X) :
    S.act a (S.act a⁻¹ x) = x := by
  rw [← S.act_mul, mul_inv_cancel, S.act_one]

private theorem act_injective (a : W9) : Function.Injective (S.act a) :=
  Function.LeftInverse.injective (act_cancel S a)

private theorem ae_act (a : W9) {P : S.X → Prop}
    (h : ∀ᵐ x ∂S.ν, P x) :
    ∀ᵐ x ∂S.ν, P (S.act a x) :=
  (S.act_measurePreserving a).quasiMeasurePreserving.ae h

private theorem bounded_act (a : W9) {f : S.X → ℝ}
    (hf : BoundedM S f) :
    BoundedM S (fun x => f (S.act a x)) := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨hf.1.comp (S.act_measurable a), C, ae_act S a hC⟩

private theorem integral_act (a : W9) {f : S.X → ℝ} (hf : Measurable f) :
    (∫ y, f (S.act a y) ∂S.ν) = ∫ y, f y ∂S.ν := by
  calc
    _ = ∫ y, f y ∂(S.ν.map (S.act a)) :=
      (integral_map (S.act_measurable a).aemeasurable
        hf.aestronglyMeasurable).symm
    _ = _ := by rw [(S.act_measurePreserving a).map_eq]

private theorem eval_act (a : W9) {p q f : S.X → ℝ}
    (hp : Measurable p) (hf : Measurable f)
    (h : ∀ y, p (S.act a y) = q y) :
    eval S p f = eval S q (fun y => f (S.act a y)) := by
  unfold eval
  rw [← integral_act S a (f := fun y => p y * f y) (hp.mul hf)]
  simp only [h]

private theorem image_iff (a : W9) (x : S.X) :
    x ∈ S.act a '' S.P ↔ S.act a⁻¹ x ∈ S.P := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [act_cancel]
  · intro hx
    exact ⟨S.act a⁻¹ x, hx, act_cancel' S a x⟩

private theorem image_measurable (a : W9) :
    MeasurableSet (S.act a '' S.P) := by
  have he : S.act a '' S.P = (S.act a⁻¹) ⁻¹' S.P := by
    ext x
    exact image_iff S a x
  rw [he]
  exact S.P_measurable.preimage (S.act_measurable a⁻¹)

private theorem image_act (a b : W9) (y : S.X) :
    S.act a y ∈ S.act (a * b) '' S.P ↔ y ∈ S.act b '' S.P := by
  constructor
  · rintro ⟨z, hz, he⟩
    rw [S.act_mul] at he
    exact ⟨z, hz, act_injective S a he⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, S.act_mul a b z⟩

private theorem cell_act (a : W9) (x : S.X)
    (hx : S.act (S.cell x)⁻¹ x ∈ S.P) :
    S.cell (S.act a x) = a * S.cell x := by
  have h := S.cell_eq (a * S.cell x) _ hx
  rwa [S.act_mul, act_cancel'] at h

private theorem image_cell (x : S.X)
    (hx : S.act (S.cell x)⁻¹ x ∈ S.P) (a : W9) :
    x ∈ S.act a '' S.P ↔ S.cell x = a := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact S.cell_eq a y hy
  · intro h
    rw [← h]
    exact ⟨_, hx, act_cancel' S (S.cell x) x⟩

private theorem tile_measurable (a : W9) : Measurable (tile S a) :=
  measurable_const.indicator (image_measurable S a)

private theorem tile_bound (a : W9) (y : S.X) : |tile S a y| ≤ 1 := by
  by_cases h : y ∈ S.act a '' S.P
  · simp [tile, h]
  · simp [tile, h]

private theorem density_measurable (a : W9) : Measurable (density S a) :=
  measurable_const.mul (tile_measurable S a)

private theorem density_act (a b : W9) (y : S.X) :
    density S (a * b) (S.act a y) = density S b y := by
  by_cases h : y ∈ S.act b '' S.P
  · have h' := (image_act S a b y).2 h
    simp [density, tile, h, h']
  · have h' := mt (image_act S a b y).1 h
    simp [density, tile, h, h']

private theorem density_markov (a : W9) : Markov S (density S a) := by
  refine ⟨density_measurable S a, ?_, ?_⟩
  · intro y
    apply mul_nonneg (div_nonneg zero_le_one S.volP_pos.le)
    by_cases h : y ∈ S.act a '' S.P <;> simp [tile, h]
  · rw [← integral_act S a (density_measurable S a)]
    have he : (fun y => density S a (S.act a y)) =
        fun y => (1 / S.volP) * S.P.indicator (fun _ => (1 : ℝ)) y := by
      funext y
      have hm : S.act a y ∈ S.act a '' S.P ↔ y ∈ S.P := by
        rw [image_iff, act_cancel]
      by_cases h : y ∈ S.P
      · simp [density, tile, h, hm.mpr h]
      · simp [density, tile, h, mt hm.mp h]
    rw [he, integral_const_mul, integral_indicator S.P_measurable,
      setIntegral_const, smul_eq_mul, Measure.real, S.volP_eq,
      ENNReal.toReal_ofReal S.volP_pos.le, mul_one, one_div,
      inv_mul_cancel₀ S.volP_pos.ne']

private theorem density_eval (a : W9) (f : S.X → ℝ) :
    eval S (density S a) f =
      (1 / S.volP) * ∫ y in S.act a '' S.P, f y ∂S.ν := by
  have he : (fun y => density S a y * f y) =
      fun y => (1 / S.volP) * (S.act a '' S.P).indicator f y := by
    funext y
    by_cases h : y ∈ S.act a '' S.P <;> simp [density, tile, h]
  unfold eval
  rw [he, integral_const_mul, integral_indicator (image_measurable S a)]

private theorem density_eval_act (a b : W9) {f : S.X → ℝ}
    (hf : Measurable f) :
    eval S (density S (a * b)) f =
      eval S (density S b) (fun y => f (S.act a y)) :=
  eval_act S a (density_measurable S (a * b)) hf (density_act S a b)

private theorem u_measurable (x : S.X) : Measurable (S.u x) :=
  S.u_measurable.comp (measurable_const.prodMk measurable_id)

private theorem u_markov (x : S.X) : Markov S (S.u x) :=
  ⟨u_measurable S x, fun y => (S.u_pos x y).le, (S.u_markov x).2⟩

private theorem measurable_integral_part {g : S.X × S.X → ℝ}
    (hg : Measurable g) :
    Measurable (fun x =>
      (∫⁻ y, ENNReal.ofReal (g (x, y)) ∂S.ν).toReal) := by
  apply Measurable.ennreal_toReal
  first
  | exact hg.ennreal_ofReal.lintegral_prod_right'
  | exact hg.ennreal_ofReal.lintegral_prod_right
  | exact hg.ennreal_ofReal.lintegral_prod_right' S.ν
  | exact hg.ennreal_ofReal.lintegral_prod_right S.ν

private theorem resolvent_measurable {f : S.X → ℝ} (hf : BoundedM S f) :
    Measurable (resolventOp S f) := by
  have hm : Measurable (fun z : S.X × S.X => S.u z.1 z.2 * f z.2) :=
    S.u_measurable.mul (hf.1.comp measurable_snd)
  have he : resolventOp S f = fun x =>
      (∫⁻ y, ENNReal.ofReal (S.u x y * f y) ∂S.ν).toReal -
      (∫⁻ y, ENNReal.ofReal (-(S.u x y * f y)) ∂S.ν).toReal := by
    funext x
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (weighted_integrable S (S.u_markov x).1 hf)
  rw [he]
  exact (measurable_integral_part S hm).sub
    (measurable_integral_part S hm.neg)

private theorem resolvent_act (a : W9) {f : S.X → ℝ} (hf : Measurable f)
    (x : S.X) :
    resolventOp S f (S.act a x) =
      resolventOp S (fun y => f (S.act a y)) x :=
  eval_act S a (u_measurable S (S.act a x)) hf (S.u_inv a x)

private theorem kernel_measurable (x : S.X) : Measurable (kernel S x) :=
  measurable_const.mul ((u_measurable S x).sub
    (measurable_const.mul (density_measurable S (S.cell x))))

private theorem kernel_markov (x : S.X)
    (hx : S.act (S.cell x)⁻¹ x ∈ S.P) :
    Markov S (kernel S x) := by
  refine ⟨kernel_measurable S x, ?_, ?_⟩
  · intro y
    apply mul_nonneg (inv_nonneg.mpr (q_pos S).le)
    apply sub_nonneg.mpr
    by_cases hy : y ∈ S.act (S.cell x) '' S.P
    · have h := S.u_lower_P _ hx _ ((image_iff S (S.cell x) y).mp hy)
      have he := S.u_inv (S.cell x) (S.act (S.cell x)⁻¹ x)
        (S.act (S.cell x)⁻¹ y)
      rw [act_cancel', act_cancel'] at he
      rw [← he] at h
      simpa [density, tile, hy, div_eq_mul_inv] using h.le
    · simpa [density, tile, hy] using (S.u_pos x y).le
  · have hd := density_markov S (S.cell x)
    unfold kernel
    rw [integral_const_mul,
      integral_sub (S.u_markov x).1
        ((markov_integrable S hd).const_mul S.eps),
      integral_const_mul, (S.u_markov x).2, hd.2.2, mul_one,
      inv_mul_cancel₀ (q_pos S).ne']

private theorem kernel_act (a : W9) (x : S.X)
    (hx : S.act (S.cell x)⁻¹ x ∈ S.P) (y : S.X) :
    kernel S (S.act a x) (S.act a y) = kernel S x y := by
  unfold kernel
  rw [S.u_inv, cell_act S a x hx, density_act]

private theorem kernel_eval {f : S.X → ℝ} (hf : BoundedM S f) (x : S.X) :
    nonRenewalOp S f x = eval S (kernel S x) f := by
  have hi := weighted_integrable S (S.u_markov x).1 hf
  have hd := weighted_integrable S
    (markov_integrable S (density_markov S (S.cell x))) hf
  have he : (fun y => kernel S x y * f y) =
      fun y => (1 - S.eps)⁻¹ *
        (S.u x y * f y - S.eps * (density S (S.cell x) y * f y)) := by
    funext y
    unfold kernel
    ring
  have ha : cellAvgOp S f x = eval S (density S (S.cell x)) f :=
    (density_eval S (S.cell x) f).symm
  unfold nonRenewalOp
  rw [ha]
  unfold eval resolventOp
  rw [he, integral_const_mul, integral_sub hi (hd.const_mul S.eps),
    integral_const_mul]

private theorem split_eval {f : S.X → ℝ} (hf : BoundedM S f) (x : S.X) :
    resolventOp S f x =
      S.eps * eval S (density S (S.cell x)) f +
      (1 - S.eps) * eval S (kernel S x) f := by
  rw [← kernel_eval S hf, density_eval]
  change resolventOp S f x =
    S.eps * cellAvgOp S f x + (1 - S.eps) * nonRenewalOp S f x
  unfold nonRenewalOp
  rw [← mul_assoc (1 - S.eps), mul_inv_cancel₀ (q_pos S).ne', one_mul]
  ring

private theorem nonrenewal_measurable {f : S.X → ℝ} (hf : BoundedM S f) :
    Measurable (nonRenewalOp S f) := by
  have ha : Measurable (cellAvgOp S f) := by
    let A : W9 → ℝ := fun a =>
      (1 / S.volP) * ∫ y in S.act a '' S.P, f y ∂S.ν
    have hm : Measurable A := by apply measurable_of_countable
    exact hm.comp S.cell_measurable
  exact measurable_const.mul
    ((resolvent_measurable S hf).sub (measurable_const.mul ha))

private def power (f : S.X → ℝ) (n : ℕ) : S.X → ℝ :=
  (nonRenewalOp S)^[n] f

private theorem power_succ (f : S.X → ℝ) (n : ℕ) :
    power S f (n + 1) = nonRenewalOp S (power S f n) :=
  Function.iterate_succ_apply' _ _ _

private theorem power_bound {f : S.X → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ᵐ x ∂S.ν, |f x| ≤ C) (n : ℕ) :
    Measurable (power S f n) ∧ ∀ᵐ x ∂S.ν, |power S f n x| ≤ C := by
  induction n with
  | zero => exact ⟨hf, hC⟩
  | succ n ih =>
    rw [power_succ]
    have hb : BoundedM S (power S f n) := ⟨ih.1, C, ih.2⟩
    refine ⟨nonrenewal_measurable S hb, ?_⟩
    filter_upwards [S.ae_cover] with x hx
    rw [kernel_eval S hb]
    exact eval_bound S (kernel_markov S x hx) hb ih.2

private def weight (n : ℕ) : ℝ :=
  S.eps * (1 - S.eps) ^ n

private theorem weight_nonneg (n : ℕ) : 0 ≤ weight S n :=
  mul_nonneg S.eps_pos.le (pow_nonneg (q_pos S).le n)

private theorem weight_sum : HasSum (weight S) 1 := by
  have h := (hasSum_geometric_of_lt_one (q_pos S).le (q_lt S)).mul_left S.eps
  rw [sub_sub_cancel, mul_inv_cancel₀ S.eps_pos.ne'] at h
  exact h

private theorem weighted_summable {a : ℕ → ℝ} {C : ℝ}
    (ha : ∀ n, |a n| ≤ C) :
    Summable (fun n => weight S n * a n) := by
  apply Summable.of_norm_bounded ((weight_sum S).summable.mul_right C)
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg S n)]
  exact mul_le_mul_of_nonneg_left (ha n) (weight_nonneg S n)

private theorem weighted_partial_bound {a : ℕ → ℝ} {C : ℝ}
    (ha : ∀ n, |a n| ≤ C) (t : Finset ℕ) :
    |∑ n ∈ t, weight S n * a n| ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (ha 0)
  have hs : ∑ n ∈ t, weight S n ≤ 1 := by
    rw [← (weight_sum S).tsum_eq]
    exact (weight_sum S).summable.sum_le_tsum t
      (fun n _ => weight_nonneg S n)
  calc
    _ ≤ ∑ n ∈ t, |weight S n * a n| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ t, weight S n * C := by
      apply Finset.sum_le_sum
      intro n _
      rw [abs_mul, abs_of_nonneg (weight_nonneg S n)]
      exact mul_le_mul_of_nonneg_left (ha n) (weight_nonneg S n)
    _ = (∑ n ∈ t, weight S n) * C := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * C := mul_le_mul_of_nonneg_right hs hC
    _ = C := one_mul _

private def partialSum (g : ℕ → S.X → ℝ) (t : Finset ℕ) (x : S.X) : ℝ :=
  ∑ n ∈ t, weight S n * g n x

private def series (g : ℕ → S.X → ℝ) (C : ℝ) : S.X → ℝ :=
  {x | ∀ n, |g n x| ≤ C}.indicator
    (fun x => ∑' n : ℕ, weight S n * g n x)

private theorem partial_measurable {g : ℕ → S.X → ℝ}
    (hg : ∀ n, Measurable (g n)) (t : Finset ℕ) :
    Measurable (partialSum S g t) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have he : partialSum S g ∅ = fun _ => (0 : ℝ) := by
      funext x
      simp [partialSum]
    rw [he]
    exact measurable_const
  | @insert i t hi ih =>
    have he : partialSum S g (insert i t) =
        fun x => weight S i * g i x + partialSum S g t x := by
      funext x
      simp only [partialSum, Finset.sum_insert hi]
    rw [he]
    exact (measurable_const.mul (hg i)).add ih

private theorem series_bound {g : ℕ → S.X → ℝ} {C : ℝ}
    (hg : ∀ n, Measurable (g n) ∧ ∀ᵐ x ∂S.ν, |g n x| ≤ C) :
    BoundedM S (series S g C) := by
  let A := {x | ∀ n, |g n x| ≤ C}
  have hm : MeasurableSet A := by
    unfold A
    rw [Set.setOf_forall]
    have hm' (n : ℕ) : Measurable (fun x => |g n x|) := by
      simp only [← Real.norm_eq_abs]
      exact (hg n).1.norm
    exact MeasurableSet.iInter fun n =>
      measurableSet_le (hm' n) measurable_const
  have ha : ∀ᵐ x ∂S.ν, ∀ n, |g n x| ≤ C :=
    ae_all_iff.mpr fun n => (hg n).2
  refine ⟨?_, C, ?_⟩
  · have hp (n : ℕ) : Measurable (A.indicator
        (partialSum S g (Finset.range n))) :=
      (partial_measurable S (fun i => (hg i).1) _).indicator hm
    apply measurable_of_tendsto_metrizable hp
    apply tendsto_pi_nhds.mpr
    intro x
    by_cases hx : x ∈ A
    · have hs := weighted_summable S (a := fun n => g n x) hx
      simpa only [series, A, Set.indicator_of_mem hx, partialSum] using
        hs.hasSum.tendsto_sum_nat
    · simp only [series, A, Set.indicator_of_notMem hx]
      exact tendsto_const_nhds
  · filter_upwards [ha] with x hx
    rw [series, Set.indicator_of_mem hx]
    have hs := weighted_summable S (a := fun n => g n x) hx
    exact le_of_tendsto hs.hasSum.tendsto_sum_nat.abs
      (Eventually.of_forall fun n =>
        weighted_partial_bound S (a := fun i => g i x) hx (Finset.range n))

private theorem partial_integral {p : S.X → ℝ} {g : ℕ → S.X → ℝ} {C : ℝ}
    (hp : Markov S p)
    (hg : ∀ n, Measurable (g n) ∧ ∀ᵐ x ∂S.ν, |g n x| ≤ C)
    (t : Finset ℕ) :
    eval S p (partialSum S g t) =
      ∑ n ∈ t, weight S n * eval S p (g n) := by
  classical
  have ha : ∀ᵐ x ∂S.ν, ∀ n, |g n x| ≤ C :=
    ae_all_iff.mpr fun n => (hg n).2
  have hb (s : Finset ℕ) : BoundedM S (partialSum S g s) := by
    refine ⟨partial_measurable S (fun n => (hg n).1) s, C, ?_⟩
    filter_upwards [ha] with x hx
    exact weighted_partial_bound S (a := fun n => g n x) hx s
  induction t using Finset.induction_on with
  | empty => simp [eval, partialSum]
  | @insert i t hi ih =>
    have hgi : BoundedM S (g i) := ⟨(hg i).1, C, (hg i).2⟩
    have hi₁ := weighted_integrable S (markov_integrable S hp)
      (bounded_mul S (weight S i) hgi)
    have hi₂ := weighted_integrable S (markov_integrable S hp) (hb t)
    have he : partialSum S g (insert i t) =
        fun x => weight S i * g i x + partialSum S g t x := by
      funext x
      simp only [partialSum, Finset.sum_insert hi]
    rw [he, Finset.sum_insert hi, ← ih, ← eval_mul S p (weight S i) (g i)]
    unfold eval
    simp only [mul_add]
    exact integral_add hi₁ hi₂

private theorem eval_series {p : S.X → ℝ} {g : ℕ → S.X → ℝ} {C : ℝ}
    (hp : Markov S p)
    (hg : ∀ n, Measurable (g n) ∧ ∀ᵐ x ∂S.ν, |g n x| ≤ C) :
    eval S p (series S g C) =
      ∑' n : ℕ, weight S n * eval S p (g n) := by
  have ha : ∀ᵐ x ∂S.ν, ∀ n, |g n x| ≤ C :=
    ae_all_iff.mpr fun n => (hg n).2
  have hlim : Tendsto
      (fun n : ℕ => eval S p (partialSum S g (Finset.range n)))
      atTop (𝓝 (eval S p (series S g C))) := by
    unfold eval
    refine tendsto_integral_of_dominated_convergence (fun x => p x * C)
      (fun n => (hp.1.mul
        (partial_measurable S (fun i => (hg i).1) (Finset.range n))).aestronglyMeasurable)
      ((markov_integrable S hp).mul_const C) ?_ ?_
    · intro n
      filter_upwards [ha] with x hx
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hp.2.1 x)]
      exact mul_le_mul_of_nonneg_left
        (weighted_partial_bound S (a := fun i => g i x) hx (Finset.range n))
        (hp.2.1 x)
    · filter_upwards [ha] with x hx
      rw [series, Set.indicator_of_mem hx]
      exact tendsto_const_nhds.mul
        (weighted_summable S (a := fun i => g i x) hx).hasSum.tendsto_sum_nat
  have hs : Summable (fun n => weight S n * eval S p (g n)) := by
    apply weighted_summable S (C := C)
    intro n
    exact eval_bound S hp ⟨(hg n).1, C, (hg n).2⟩ (hg n).2
  simp only [partial_integral S hp hg] at hlim
  exact tendsto_nhds_unique hlim hs.hasSum.tendsto_sum_nat

private def Solution (F : W9 → ℝ) (f : S.X → ℝ) : Prop :=
  BoundedM S f ∧
    ∀ᵐ x ∂S.ν, f x =
      S.eps * F (S.cell x) + (1 - S.eps) * eval S (kernel S x) f

private theorem solution_series {F : W9 → ℝ} {f : S.X → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ᵐ x ∂S.ν, |f x| ≤ C)
    (hF : ∀ᵐ x ∂S.ν, f x = F (S.cell x)) :
    Solution S F (series S (power S f) C) := by
  have hg := power_bound S hf hC
  have ha : ∀ᵐ x ∂S.ν, ∀ n, |power S f n x| ≤ C :=
    ae_all_iff.mpr fun n => (hg n).2
  refine ⟨series_bound S hg, ?_⟩
  filter_upwards [S.ae_cover, ha, hF] with x hx hax hFx
  rw [eval_series S (kernel_markov S x hx) hg]
  rw [series, Set.indicator_of_mem hax]
  have hs := weighted_summable S (a := fun n => power S f n x) hax
  rw [hs.tsum_eq_zero_add]
  have hz : weight S 0 * power S f 0 x = S.eps * F (S.cell x) := by
    change S.eps * (1 - S.eps) ^ 0 * f x = _
    rw [pow_zero, mul_one, hFx]
  rw [hz]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have hb : BoundedM S (power S f n) := ⟨(hg n).1, C, (hg n).2⟩
  rw [power_succ, kernel_eval S hb]
  unfold weight
  rw [pow_succ]
  ring

private theorem solution_exists (F : W9 → ℝ) {C : ℝ}
    (hC : ∀ a, |F a| ≤ C) :
    ∃ f : S.X → ℝ, Solution S F f := by
  have hm : Measurable F := by apply measurable_of_countable
  exact ⟨series S (power S (fun x => F (S.cell x))) C,
    solution_series S (hm.comp S.cell_measurable)
      (Eventually.of_forall fun x => hC (S.cell x))
      (Eventually.of_forall fun _ => rfl)⟩

private theorem solution_const (c : ℝ) :
    Solution S (fun _ => c) (fun _ => c) := by
  refine ⟨bounded_const S c, ?_⟩
  filter_upwards [S.ae_cover] with x hx
  rw [eval_const S (kernel_markov S x hx)]
  ring

private theorem solution_sub {F G : W9 → ℝ} {f g : S.X → ℝ}
    (hf : Solution S F f) (hg : Solution S G g) :
    Solution S (fun a => F a - G a) (fun x => f x - g x) := by
  refine ⟨bounded_sub S hf.1 hg.1, ?_⟩
  filter_upwards [S.ae_cover, hf.2, hg.2] with x hx hfx hgx
  rw [eval_sub S (kernel_markov S x hx) hf.1 hg.1, hfx, hgx]
  ring

private theorem solution_mul (c : ℝ) {F : W9 → ℝ} {f : S.X → ℝ}
    (hf : Solution S F f) :
    Solution S (fun a => c * F a) (fun x => c * f x) := by
  refine ⟨bounded_mul S c hf.1, ?_⟩
  filter_upwards [hf.2] with x hx
  rw [eval_mul, hx]
  ring

private theorem solution_act (a : W9) {F : W9 → ℝ} {f : S.X → ℝ}
    (hf : Solution S F f) :
    Solution S (fun b => F (a * b)) (fun x => f (S.act a x)) := by
  refine ⟨bounded_act S a hf.1, ?_⟩
  filter_upwards [S.ae_cover, ae_act S a hf.2] with x hx hfx
  rw [hfx, cell_act S a x hx,
    eval_act S a (kernel_measurable S (S.act a x)) hf.1.1 (kernel_act S a x hx)]

private theorem solution_nonneg {F : W9 → ℝ} {f : S.X → ℝ}
    (hf : Solution S F f) (hF : ∀ a, 0 ≤ F a) :
    ∀ᵐ x ∂S.ν, 0 ≤ f x := by
  obtain ⟨C, hC⟩ := hf.1.2
  have hl (n : ℕ) : ∀ᵐ x ∂S.ν, (1 - S.eps) ^ n * (-C) ≤ f x := by
    induction n with
    | zero =>
      filter_upwards [hC] with x hx
      rw [pow_zero, one_mul]
      exact (abs_le.mp hx).1
    | succ n ih =>
      filter_upwards [S.ae_cover, hf.2] with x hx he
      have h := eval_lower S (kernel_markov S x hx) hf.1 ih
      rw [he, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left h (q_pos S).le).trans
        (le_add_of_nonneg_left (mul_nonneg S.eps_pos.le (hF (S.cell x))))
  have ht : Tendsto (fun n : ℕ => (1 - S.eps) ^ n * (-C))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (q_pos S).le (q_lt S)).mul_const (-C)
  filter_upwards [ae_all_iff.mpr hl] with x hx
  exact le_of_tendsto ht (Eventually.of_forall hx)

private theorem solution_unique {F : W9 → ℝ} {f g : S.X → ℝ}
    (hf : Solution S F f) (hg : Solution S F g) :
    f =ᵐ[S.ν] g := by
  have h₁ := solution_nonneg S (solution_sub S hf hg)
    (fun a => sub_nonneg.mpr le_rfl)
  have h₂ := solution_nonneg S (solution_sub S hg hf)
    (fun a => sub_nonneg.mpr le_rfl)
  filter_upwards [h₁, h₂] with x hx hy
  exact le_antisymm (sub_nonneg.mp hy) (sub_nonneg.mp hx)

private theorem solution_single (a : W9) (c : ℝ) :
    ∃ f : S.X → ℝ,
      Solution S (fun b => if b = a then c else 0) f ∧
      eval S (density S 1) f = (renewalLaw S).prob a * c := by
  let g := series S (power S (tile S a)) 1
  have hb : ∀ᵐ x ∂S.ν, |tile S a x| ≤ 1 :=
    Eventually.of_forall (tile_bound S a)
  have hg : Solution S (fun b => if b = a then 1 else 0) g := by
    apply solution_series S (tile_measurable S a) hb
    filter_upwards [S.ae_cover] with x hx
    by_cases h : S.cell x = a
    · have hm := (image_cell S x hx a).mpr h
      simp [tile, hm, h]
    · have hm := mt (image_cell S x hx a).mp h
      simp [tile, hm, h]
  have he : eval S (density S 1) g = (renewalLaw S).prob a := by
    unfold g
    rw [eval_series S (density_markov S 1)
      (power_bound S (tile_measurable S a) hb)]
    change _ = renewalLawProb S a
    unfold renewalLawProb
    apply tsum_congr
    intro n
    rw [density_eval]
    have hid : S.act 1 = id := funext S.act_one
    rw [hid, Set.image_id]
    change weight S n * ((1 / S.volP) *
      ∫ x in S.P, power S (tile S a) n x ∂S.ν) =
      weight S n * (1 / S.volP) *
      ∫ x in S.P, power S (tile S a) n x ∂S.ν
    exact (mul_assoc _ _ _).symm
  refine ⟨fun x => c * g x, ?_, ?_⟩
  · have h := solution_mul S c hg
    have heq :
        (fun b : W9 => c * (if b = a then (1 : ℝ) else 0)) =
        (fun b : W9 => if b = a then c else 0) := by
      funext b
      by_cases hb' : b = a <;> simp [hb']
    rw [heq] at h
    exact h
  · rw [eval_mul, he, mul_comm]

private theorem solution_finite_lower (t : Finset W9)
    {F : W9 → ℝ} {f : S.X → ℝ}
    (hf : Solution S F f) (hF : ∀ a, 0 ≤ F a) :
    ∑ a ∈ t, (renewalLaw S).prob a * F a ≤ eval S (density S 1) f := by
  classical
  induction t using Finset.induction_on generalizing F f with
  | empty =>
    rw [Finset.sum_empty]
    exact eval_lower S (density_markov S 1) hf.1 (solution_nonneg S hf hF)
  | @insert a t ha ih =>
    obtain ⟨g, hg, he⟩ := solution_single S a (F a)
    let G : W9 → ℝ := fun b => if b = a then F a else 0
    have hG : ∀ b, 0 ≤ F b - G b := by
      intro b
      by_cases h : b = a
      · subst b
        simp [G]
      · simpa [G, h] using hF b
    have hl := ih (solution_sub S hf hg) hG
    rw [eval_sub S (density_markov S 1) hf.1 hg.1, he] at hl
    have hs : (∑ b ∈ t, (renewalLaw S).prob b * (F b - G b)) =
        ∑ b ∈ t, (renewalLaw S).prob b * F b := by
      apply Finset.sum_congr rfl
      intro b hb
      have hne : b ≠ a := by
        intro h
        subst b
        exact ha hb
      simp [G, hne]
    change (∑ b ∈ t, (renewalLaw S).prob b * (F b - G b)) ≤ _ at hl
    rw [hs] at hl
    rw [Finset.sum_insert ha, add_comm]
    exact le_sub_iff_add_le.mp hl

private theorem solution_compare {F G : W9 → ℝ} {f g : S.X → ℝ}
    {a b : ℝ} (hf : Solution S F f) (hg : Solution S G g)
    (hFG : ∀ x, G x ≤ F x)
    (ha : HasSum (fun x => (renewalLaw S).prob x * F x) a)
    (hb : HasSum (fun x => (renewalLaw S).prob x * G x) b) :
    a - b ≤ eval S (density S 1) f - eval S (density S 1) g := by
  have hs : HasSum (fun x => (renewalLaw S).prob x * (F x - G x)) (a - b) := by
    simp only [mul_sub]
    exact ha.sub hb
  rw [← eval_sub S (density_markov S 1) hf.1 hg.1]
  change Tendsto
    (fun t : Finset W9 => ∑ x ∈ t, (renewalLaw S).prob x * (F x - G x))
    atTop (𝓝 (a - b)) at hs
  exact le_of_tendsto hs (Eventually.of_forall fun t =>
    solution_finite_lower S t (solution_sub S hf hg)
      (fun x => sub_nonneg.mpr (hFG x)))

private theorem solution_average_one {F : W9 → ℝ} {f : S.X → ℝ}
    {C : ℝ} (hf : Solution S F f) (hC : ∀ a, |F a| ≤ C) :
    eval S (density S 1) f = ∑' a : W9, (renewalLaw S).prob a * F a := by
  let μ := renewalLaw S
  have hμ : HasSum μ.prob 1 := by
    have h := μ.summable_prob.hasSum
    rwa [μ.tsum_prob] at h
  have hs : Summable (fun a => μ.prob a * F a) := by
    apply Summable.of_norm_bounded (μ.summable_prob.mul_right C)
    intro a
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (μ.pos a).le]
    exact mul_le_mul_of_nonneg_left (hC a) (μ.pos a).le
  have hconst (c : ℝ) : HasSum (fun a => μ.prob a * c) c := by
    simpa only [one_mul] using hμ.mul_right c
  have h₁ := solution_compare S (solution_const S C) hf
    (fun a => (abs_le.mp (hC a)).2) (hconst C) hs.hasSum
  have h₂ := solution_compare S hf (solution_const S (-C))
    (fun a => (abs_le.mp (hC a)).1) hs.hasSum (hconst (-C))
  rw [eval_const S (density_markov S 1)] at h₁ h₂
  exact le_antisymm (sub_le_sub_iff_left C |>.mp h₁)
    (sub_le_sub_iff_right (-C) |>.mp h₂)

private theorem solution_average {F : W9 → ℝ} {f : S.X → ℝ}
    {C : ℝ} (hf : Solution S F f) (hC : ∀ a, |F a| ≤ C) (a : W9) :
    eval S (density S a) f =
      ∑' b : W9, (renewalLaw S).prob b * F (a * b) := by
  have h := density_eval_act S a 1 hf.1.1
  rw [mul_one] at h
  rw [h]
  exact solution_average_one S (solution_act S a hf) (fun b => hC (a * b))

private theorem solution_harmonic {F : W9 → ℝ} {f : S.X → ℝ}
    (hf : Solution S F f)
    (ha : ∀ a, eval S (density S a) f = F a) :
    resolventOp S f =ᵐ[S.ν] f := by
  filter_upwards [hf.2] with x hx
  rw [split_eval S hf.1, ha]
  exact hx.symm

private theorem harmonic_solution {F : W9 → ℝ} {f : S.X → ℝ}
    (hf : BoundedM S f)
    (hh : ∀ x, resolventOp S f x = f x)
    (ha : ∀ a, eval S (density S a) f = F a) :
    Solution S F f := by
  refine ⟨hf, Eventually.of_forall fun x => ?_⟩
  exact (hh x).symm.trans (by rw [split_eval S hf, ha])

private theorem resolvent_congr {f g : S.X → ℝ}
    (h : f =ᵐ[S.ν] g) (x : S.X) :
    resolventOp S f x = resolventOp S g x :=
  eval_congr S (S.u x) h

private theorem resolvent_const (c : ℝ) (x : S.X) :
    resolventOp S (fun _ => c) x = c :=
  eval_const S (u_markov S x) c

private theorem quotient_kernel (R : Subgroup W9) [R.Normal] (a : W9) :
    (QuotientGroup.mk' R) a = 1 ↔ a ∈ R := by
  change a ∈ (QuotientGroup.mk' R).ker ↔ a ∈ R
  rw [QuotientGroup.ker_mk']

private theorem descend_average (R : Subgroup W9) [R.Normal]
    {f : S.X → ℝ} (hf : Measurable f)
    (hr : ∀ r ∈ R, ∀ x, f (S.act r x) = f x) :
    ∃ F : (W9 ⧸ R) → ℝ,
      ∀ a, eval S (density S a) f = F ((QuotientGroup.mk' R) a) := by
  let π := QuotientGroup.mk' R
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective R
  let rep : (W9 ⧸ R) → W9 := fun z => Classical.choose (hπ z)
  have hrep (z : W9 ⧸ R) : π (rep z) = z :=
    Classical.choose_spec (hπ z)
  refine ⟨fun z => eval S (density S (rep z)) f, ?_⟩
  intro a
  let b := rep (π a)
  have hb : π b = π a := hrep (π a)
  have hm : a * b⁻¹ ∈ R := by
    apply (quotient_kernel R _).mp
    change π (a * b⁻¹) = 1
    rw [map_mul, map_inv, hb, mul_inv_cancel]
  have he := density_eval_act S (a * b⁻¹) b hf
  rw [inv_mul_cancel_right] at he
  have hfun : (fun y => f (S.act (a * b⁻¹) y)) = f :=
    funext (hr _ hm)
  rw [hfun] at he
  exact he

private theorem cover_to_walk (R : Subgroup W9) [R.Normal]
    (hL : ∀ f : S.X → ℝ,
      Measurable f →
      (∀ r ∈ R, ∀ x, f (S.act r x) = f x) →
      (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      (∀ x, ∫ y, S.u x y * f y ∂S.ν = f x) →
      ∀ x y, f x = f y) :
    IsWalkLiouville (QuotientGroup.mk' R) (renewalLaw S) := by
  let π := QuotientGroup.mk' R
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective R
  intro F hB hH
  obtain ⟨C, hC⟩ := hB
  let G : W9 → ℝ := fun a => F (π a)
  have hG (a : W9) : |G a| ≤ C := hC (π a)
  obtain ⟨f, hf⟩ := solution_exists S G hG
  have ha (a : W9) : eval S (density S a) f = G a := by
    rw [solution_average S hf hG]
    change (∑' b : W9, (renewalLaw S).prob b * F (π (a * b))) = F (π a)
    simp only [map_mul]
    exact (hH (π a)).symm
  have he := solution_harmonic S hf ha
  have hr (r : W9) (hrR : r ∈ R) :
      (fun x => f (S.act r x)) =ᵐ[S.ν] f := by
    have hπr : π r = 1 := (quotient_kernel R r).mpr hrR
    have hGr : (fun b => G (r * b)) = G := by
      funext b
      unfold G
      rw [map_mul, hπr, one_mul]
    have hs := solution_act S r hf
    rw [hGr] at hs
    exact solution_unique S hs hf
  let u := resolventOp S f
  have hum : Measurable u := resolvent_measurable S hf.1
  have hur (r : W9) (hrR : r ∈ R) (x : S.X) :
      u (S.act r x) = u x := by
    unfold u
    rw [resolvent_act S r hf.1.1]
    exact resolvent_congr S (hr r hrR) x
  have hub : ∃ D : ℝ, ∀ x, |u x| ≤ D := by
    obtain ⟨D, hD⟩ := hf.1.2
    exact ⟨D, fun x => eval_bound S (u_markov S x) hf.1 hD⟩
  have huh (x : S.X) : (∫ y, S.u x y * u y ∂S.ν) = u x :=
    resolvent_congr S he x
  have huc := hL u hum hur hub huh
  have hne : S.ν S.P ≠ 0 := by
    rw [S.volP_eq]
    exact (ENNReal.ofReal_pos.mpr S.volP_pos).ne'
  have hP : S.P.Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro hp
    apply hne
    rw [hp, measure_empty]
  obtain ⟨x₀, _⟩ := hP
  have hfc : f =ᵐ[S.ν] (fun _ => u x₀) := by
    filter_upwards [he] with x hx
    exact hx.symm.trans (huc x x₀)
  have hGc (a : W9) : G a = u x₀ := by
    rw [← ha a, eval_congr S (density S a) hfc,
      eval_const S (density_markov S a)]
  intro x y
  obtain ⟨a, rfl⟩ := hπ x
  obtain ⟨b, rfl⟩ := hπ y
  exact (hGc a).trans (hGc b).symm

private theorem walk_to_cover (R : Subgroup W9) [R.Normal]
    (hL : IsWalkLiouville (QuotientGroup.mk' R) (renewalLaw S)) :
    ∀ f : S.X → ℝ,
      Measurable f →
      (∀ r ∈ R, ∀ x, f (S.act r x) = f x) →
      (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      (∀ x, ∫ y, S.u x y * f y ∂S.ν = f x) →
      ∀ x y, f x = f y := by
  let π := QuotientGroup.mk' R
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective R
  intro f hm hr hb hh
  obtain ⟨C, hC⟩ := hb
  have hb' : BoundedM S f :=
    ⟨hm, C, Eventually.of_forall hC⟩
  obtain ⟨F, ha⟩ := descend_average S R hm hr
  let G : W9 → ℝ := fun a => F (π a)
  have hG (a : W9) : |G a| ≤ C := by
    change |F ((QuotientGroup.mk' R) a)| ≤ C
    rw [← ha a]
    exact eval_bound S (density_markov S a) hb' (Eventually.of_forall hC)
  have hf : Solution S G f := harmonic_solution S hb' hh ha
  have hFb : ∃ D : ℝ, ∀ x, |F x| ≤ D := by
    refine ⟨C, ?_⟩
    intro x
    obtain ⟨a, rfl⟩ := hπ x
    exact hG a
  have hFh : IsWalkHarmonic π (renewalLaw S) F := by
    intro x
    obtain ⟨a, rfl⟩ := hπ x
    calc
      F (π a) = eval S (density S a) f := (ha a).symm
      _ = ∑' b : W9, (renewalLaw S).prob b * G (a * b) :=
        solution_average S hf hG a
      _ = ∑' b : W9, (renewalLaw S).prob b * F (π a * π b) := by
        simp only [G, map_mul]
  have hFc := hL F hFb hFh
  have hGc : G = fun _ => F 1 := by
    funext a
    exact hFc (π a) 1
  rw [hGc] at hf
  have he := solution_unique S hf (solution_const S (F 1))
  have hc (x : S.X) : f x = F 1 := by
    calc
      f x = resolventOp S f x := (hh x).symm
      _ = resolventOp S (fun _ => F 1) x := resolvent_congr S he x
      _ = F 1 := resolvent_const S (F 1) x
  intro x y
  exact (hc x).trans (hc y).symm

end DiscreteProof

/-- Proposition 2.1 (`prop:discrete`): for any normal subgroup `R ⊴ W9` with quotient
`Γ = W9 ⧸ R`, the cover `(M_W / R, U)` is `U`-Liouville iff `(Γ, μ_g)` is walk-Liouville. -/
theorem prop_discrete (S : CoverResolventSystem) (R : Subgroup W9) [R.Normal] :
    (∀ f : S.X → ℝ,
      Measurable f →
      (∀ r ∈ R, ∀ x, f (S.act r x) = f x) →
      (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      (∀ x, ∫ y, S.u x y * f y ∂S.ν = f x) →
      ∀ x y, f x = f y) ↔
    IsWalkLiouville (QuotientGroup.mk' R) (renewalLaw S) := by
  exact ⟨DiscreteProof.cover_to_walk S R, DiscreteProof.walk_to_cover S R⟩

private theorem bc_hasSum_congr {ι : Type} {f g : ι → ℝ} {a b : ℝ}
    (h : HasSum f a) (he : ∀ i, f i = g i) (ha : a = b) :
    HasSum g b := by
  rw [← funext he, ← ha]
  exact h

private theorem bc_gen_cases (c : Colour) (i : Fin 9) :
    (affineGenFun c i = (fun x => 3 - x) ∧ lineGenFun c i = swapOddEven) ∨
    (affineGenFun c i = (fun x => 1 - x) ∧ lineGenFun c i = swapEvenOdd) ∨
    (affineGenFun c i = id ∧ lineGenFun c i = id) := by
  cases c <;> fin_cases i <;>
    first
    | exact Or.inl ⟨funext (fun _ => rfl), funext (fun _ => rfl)⟩
    | exact Or.inr (Or.inl ⟨funext (fun _ => rfl), funext (fun _ => rfl)⟩)
    | exact Or.inr (Or.inr ⟨funext (fun _ => rfl), funext (fun _ => rfl)⟩)

private theorem bc_affine_form (c : Colour) (γ : W9) :
    ∃ s b : ℝ, s ^ 2 = 1 ∧ |b| ≤ 3 * (γ.wordLength : ℝ) ∧
      ∀ x : ℝ, affineAction c γ x = s * x + b := by
  suffices h : ∀ l : List (Fin 9),
      ∃ s b : ℝ, s ^ 2 = 1 ∧ |b| ≤ 3 * (l.length : ℝ) ∧
        ∀ x : ℝ, (l.map (affineGenPerm c)).prod x = s * x + b by
    exact h γ.word
  intro l
  induction l with
  | nil =>
      refine ⟨1, 0, by norm_num, by simp, ?_⟩
      intro x
      simp
  | cons i l ih =>
      obtain ⟨s, b, hs, hb, h⟩ := ih
      have hstep (x : ℝ) :
          ((i :: l).map (affineGenPerm c)).prod x =
            affineGenFun c i (s * x + b) := by
        simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, h]
        rfl
      rcases bc_gen_cases c i with ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩
      · refine ⟨-s, 3 - b, by simpa using hs, ?_, ?_⟩
        · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          have ht := abs_sub (3 : ℝ) b
          norm_num at ht
          linarith
        · intro x
          rw [hstep, hi]
          ring
      · refine ⟨-s, 1 - b, by simpa using hs, ?_, ?_⟩
        · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          have ht := abs_sub (1 : ℝ) b
          norm_num at ht
          linarith
        · intro x
          rw [hstep, hi]
          ring
      · refine ⟨s, b, hs, ?_, ?_⟩
        · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
        · intro x
          rw [hstep, hi]
          rfl

private theorem bc_affine_sq (c : Colour) (γ : W9) (x y : ℝ) :
    (affineAction c γ x - affineAction c γ y) ^ 2 = (x - y) ^ 2 := by
  obtain ⟨s, b, hs, _, h⟩ := bc_affine_form c γ
  rw [h, h, show s * x + b - (s * y + b) = s * (x - y) by ring,
    mul_pow, hs, one_mul]

private def bc_line (m : ℝ) (z : ℤ) : ℝ :=
  (z : ℝ) + if Odd z then -(1 - m) else 1 - m

private theorem bc_line_one_sub (m : ℝ) (z : ℤ) :
    bc_line m (1 - z) = 1 - bc_line m z := by
  have hp : Odd (1 - z) ↔ ¬ Odd z := by
    simp only [Int.odd_iff]
    omega
  simp only [bc_line, hp, Int.cast_sub, Int.cast_one]
  by_cases h : Odd z <;> simp [h] <;> ring

private theorem bc_line_three_sub (m : ℝ) (z : ℤ) :
    bc_line m (3 - z) = 3 - bc_line m z := by
  have hp : Odd (3 - z) ↔ ¬ Odd z := by
    simp only [Int.odd_iff]
    omega
  simp only [bc_line, hp, Int.cast_sub, Int.cast_ofNat]
  by_cases h : Odd z <;> simp [h] <;> ring

private theorem bc_factor (c : Colour) (m : ℝ) (γ : W9) :
    affineAction c γ m = bc_line m (lineAction c γ⁻¹ 1) := by
  suffices h : ∀ (l : List (Fin 9)) (hl : IsReduced l),
      affineAction c (⟨l, hl⟩ : W9) m =
        bc_line m (lineAction c (⟨l, hl⟩ : W9)⁻¹ 1) by
    exact h γ.word γ.reduced
  intro l
  induction l with
  | nil =>
      intro hl
      change m = bc_line m 1
      norm_num [bc_line, Int.odd_iff]
      <;> ring
  | cons i l ih =>
      intro hl
      let δ : W9 := ⟨l, isReduced_tail hl⟩
      have ha :
          affineAction c (⟨i :: l, hl⟩ : W9) m =
            affineGenFun c i (affineAction c δ m) := by
        change ((i :: l).map (affineGenPerm c)).prod m =
          affineGenFun c i ((l.map (affineGenPerm c)).prod m)
        rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
        rfl
      have hl' :
          lineAction c (⟨i :: l, hl⟩ : W9)⁻¹ 1 =
            lineAction c δ⁻¹ (lineGenFun c i 1) := by
        change ((i :: l).reverse.map (lineGenPerm c)).prod (1 : ℤ) =
          (l.reverse.map (lineGenPerm c)).prod (lineGenFun c i 1)
        rw [List.reverse_cons, List.map_append, List.prod_append]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, Equiv.Perm.mul_apply]
        rfl
      have hind : affineAction c δ m = bc_line m (lineAction c δ⁻¹ 1) :=
        ih (isReduced_tail hl)
      rw [ha, hl', hind]
      rcases bc_gen_cases c i with ⟨ha', hl''⟩ | ⟨ha', hl''⟩ | ⟨ha', hl''⟩
      · rw [ha', hl'', show swapOddEven 1 = 3 - 1 by
          norm_num [swapOddEven, Int.even_iff]]
        rw [lineAction_three_sub, bc_line_three_sub]
      · rw [ha', hl'', show swapEvenOdd 1 = 1 - 1 by
          norm_num [swapEvenOdd, Int.even_iff]]
        rw [lineAction_one_sub, bc_line_one_sub]
      · rw [ha', hl'']
        rfl

private theorem bc_displacement (c : Colour) (m : ℝ) (γ : W9) :
    affineAction c γ⁻¹ m - m =
      -(lineAction c γ 0 : ℝ) +
        (if Odd (lineAction c γ 0) then (1 : ℝ) else 0) * (2 * (1 - m)) := by
  rw [bc_factor, inv_inv]
  have h := lineAction_one_sub c γ 0
  rw [sub_zero] at h
  rw [h, bc_line_one_sub]
  unfold bc_line
  split <;> ring

private theorem bc_phase (z : ℤ) :
    (-1 : ℝ) ^ z = if Odd z then -1 else 1 := by
  by_cases h : Odd z
  · rw [if_pos h]
    obtain ⟨k, hk⟩ := h
    rw [hk, show 2 * k + 1 = k + k + 1 by ring,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    rw [← mul_zpow, show (-1 : ℝ) * -1 = 1 by norm_num]
    simp
  · rw [if_neg h]
    have he : Even z := by
      simp only [Int.even_iff, Int.odd_iff] at *
      omega
    obtain ⟨k, hk⟩ := he
    rw [hk, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    rw [← mul_zpow, show (-1 : ℝ) * -1 = 1 by norm_num]
    simp

private theorem bc_flip_summable (c : Colour) (μ : ExpTailSymmetricLaw) :
    Summable (fun γ : W9 =>
      if Odd (lineAction c γ 0) then μ.prob γ else 0) := by
  apply Summable.of_nonneg_of_le _ _ μ.summable_prob
  · intro γ
    split
    · exact (μ.pos γ).le
    · exact le_rfl
  · intro γ
    split
    · exact le_rfl
    · exact (μ.pos γ).le

private theorem bc_identify_line (c : Colour) (μ : ExpTailSymmetricLaw)
    (m v : ℝ)
    (hmean : HasSum (fun γ : W9 =>
      μ.prob γ * (affineAction c γ m - m)) 0)
    (hvar : HasSum (fun γ : W9 =>
      μ.prob γ * (affineAction c γ m - m) ^ 2) v) :
    lineSigmaSq c μ = v := by
  have hm : HasSum (fun γ : W9 =>
      μ.prob γ * (affineAction c γ⁻¹ m - m)) 0 := by
    have h := (Equiv.inv W9).hasSum_iff.mpr hmean
    exact bc_hasSum_congr h (fun γ => by
      change μ.prob γ⁻¹ * (affineAction c γ⁻¹ m - m) = _
      rw [μ.symm]) rfl
  have hf : HasSum (fun γ : W9 =>
      if Odd (lineAction c γ 0) then μ.prob γ else 0)
      (lineParityFlip c μ) :=
    (bc_flip_summable c μ).hasSum
  have hd : HasSum (fun γ : W9 => μ.prob γ * (lineAction c γ 0 : ℝ))
      (lineParityFlip c μ * (2 * (1 - m))) := by
    refine bc_hasSum_congr ((hf.mul_right (2 * (1 - m))).sub hm) ?_ ?_
    · intro γ
      rw [bc_displacement]
      by_cases h : Odd (lineAction c γ 0)
      · simp only [if_pos h]
        ring
      · simp only [if_neg h]
        ring
    · ring
  have hb : lineB c μ = 1 - m := by
    unfold lineB
    have hd' : lineDrift c μ = lineParityFlip c μ * (2 * (1 - m)) :=
      hd.tsum_eq
    rw [hd']
    have hp := lineParityFlip_pos c μ
    field_simp
    <;> ring
  have hi := (Equiv.inv W9).hasSum_iff.mpr hvar
  have hs : HasSum (fun γ : W9 =>
      μ.prob γ * (lineH c μ (lineAction c γ 0) - lineH c μ 0) ^ 2) v := by
    refine bc_hasSum_congr hi ?_ rfl
    intro γ
    change μ.prob γ⁻¹ * (affineAction c γ⁻¹ m - m) ^ 2 = _
    rw [μ.symm, bc_displacement]
    simp only [lineH, hb, bc_phase, Int.cast_zero]
    have h0 : ¬ Odd (0 : ℤ) := by simp [Int.odd_iff]
    rw [if_neg h0]
    by_cases h : Odd (lineAction c γ 0)
    · simp only [if_pos h]
      ring
    · simp only [if_neg h]
      ring
  exact hs.tsum_eq

private theorem bc_moments_to_sigma (c : Colour) (μ : ExpTailSymmetricLaw)
    (m v : ℝ)
    (hm : ∀ t : ℝ, HasSum (fun γ : W9 =>
      μ.prob γ * (affineAction c γ m - t) ^ 2) ((m - t) ^ 2 + v)) :
    lineSigmaSq c μ = v := by
  have hv : HasSum (fun γ : W9 =>
      μ.prob γ * (affineAction c γ m - m) ^ 2) v := by
    simpa using hm m
  have hp : HasSum μ.prob 1 := μ.tsum_prob ▸ μ.summable_prob.hasSum
  have hmean : HasSum (fun γ : W9 =>
      μ.prob γ * (affineAction c γ m - m)) 0 := by
    refine bc_hasSum_congr (((hv.add hp).sub (hm (m + 1))).mul_right (1 / 2)) ?_ ?_
    · intro γ
      ring
    · ring
  exact bc_identify_line c μ m v hmean hv

private theorem bc_growth_summable (μ : ExpTailSymmetricLaw) (C : ℝ)
    (hC : 0 ≤ C) :
    Summable (fun γ : W9 => μ.prob γ * (C + 3 * (γ.wordLength : ℝ)) ^ 2) := by
  obtain ⟨a, ha, hs⟩ := μ.exp_moment
  have hdom := hs.mul_left ((C + 6 / a) ^ 2)
  refine Summable.of_nonneg_of_le ?_ ?_ hdom
  · intro γ
    exact mul_nonneg (μ.pos γ).le (sq_nonneg _)
  · intro γ
    let x : ℝ := γ.wordLength
    have hx : 0 ≤ x := Nat.cast_nonneg _
    have he := Real.add_one_le_exp (a * x / 2)
    have hc : 0 ≤ C + 6 / a := by positivity
    have hlin : C + 3 * x ≤ (C + 6 / a) * Real.exp (a * x / 2) := by
      calc
        C + 3 * x ≤ (C + 6 / a) * (a * x / 2 + 1) := by
          have hn : 0 ≤ C * (a * x / 2) := by positivity
          have hp : 0 < 6 / a := by positivity
          have hid : (C + 6 / a) * (a * x / 2 + 1) =
              C + 3 * x + C * (a * x / 2) + 6 / a := by
            field_simp
            <;> ring
          rw [hid]
          linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left he hc
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ C + 3 * x) hlin 2
    have heq : Real.exp (a * x / 2) ^ 2 = Real.exp (a * x) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [mul_pow, heq] at hsq
    change μ.prob γ * (C + 3 * x) ^ 2 ≤
      (C + 6 / a) ^ 2 * (Real.exp (a * x) * μ.prob γ)
    calc
      _ ≤ μ.prob γ * ((C + 6 / a) ^ 2 * Real.exp (a * x)) :=
        mul_le_mul_of_nonneg_left hsq (μ.pos γ).le
      _ = _ := by ring

private def bc_tile (S : CoverResolventSystem) (g : W9) : Set S.X :=
  S.act g '' S.P

private theorem bc_act_inv (S : CoverResolventSystem) (g : W9) (x : S.X) :
    S.act g⁻¹ (S.act g x) = x := by
  rw [← S.act_mul, inv_mul_cancel, S.act_one]

private theorem bc_act_inv' (S : CoverResolventSystem) (g : W9) (x : S.X) :
    S.act g (S.act g⁻¹ x) = x := by
  rw [← S.act_mul, mul_inv_cancel, S.act_one]

private theorem bc_mem_tile (S : CoverResolventSystem) (g : W9) (x : S.X) :
    x ∈ bc_tile S g ↔ S.act g⁻¹ x ∈ S.P := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [bc_act_inv]
  · intro h
    exact ⟨S.act g⁻¹ x, h, bc_act_inv' S g x⟩

private theorem bc_tile_meas (S : CoverResolventSystem) (g : W9) :
    MeasurableSet (bc_tile S g) := by
  have he : bc_tile S g = S.act g⁻¹ ⁻¹' S.P := by
    ext x
    exact bc_mem_tile S g x
  rw [he]
  exact S.P_measurable.preimage (S.act_measurable _)

private theorem bc_tile_cell (S : CoverResolventSystem) {g : W9} {x : S.X}
    (hx : x ∈ bc_tile S g) : S.cell x = g := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact S.cell_eq g y hy

private theorem bc_tile_one (S : CoverResolventSystem) :
    bc_tile S 1 = S.P := by
  ext x
  rw [bc_mem_tile, inv_one, S.act_one]

private theorem bc_tile_act (S : CoverResolventSystem) (g d : W9) (x : S.X) :
    S.act g x ∈ bc_tile S (g * d) ↔ x ∈ bc_tile S d := by
  rw [bc_mem_tile, bc_mem_tile, mul_inv_rev, S.act_mul, bc_act_inv]

private def bc_good (S : CoverResolventSystem) : Set S.X :=
  ⋃ g : W9, bc_tile S g

private theorem bc_good_meas (S : CoverResolventSystem) :
    MeasurableSet (bc_good S) :=
  MeasurableSet.iUnion (bc_tile_meas S)

private theorem bc_good_ae (S : CoverResolventSystem) :
    ∀ᵐ x ∂S.ν, x ∈ bc_good S := by
  filter_upwards [S.ae_cover] with x hx
  exact Set.mem_iUnion.mpr ⟨S.cell x, (bc_mem_tile _ _ _).mpr hx⟩

private theorem bc_good_tile (S : CoverResolventSystem) {x : S.X}
    (hx : x ∈ bc_good S) : x ∈ bc_tile S (S.cell x) := by
  obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hx
  rwa [bc_tile_cell S hg]

private theorem bc_good_act (S : CoverResolventSystem) (g : W9) (x : S.X) :
    S.act g x ∈ bc_good S ↔ x ∈ bc_good S := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp h
    refine Set.mem_iUnion.mpr ⟨g⁻¹ * d, (bc_tile_act S g _ x).mp ?_⟩
    rwa [mul_inv_cancel_left]
  · intro h
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨g * d, (bc_tile_act S g d x).mpr hd⟩

private theorem bc_cell_act (S : CoverResolventSystem) (g : W9) {x : S.X}
    (hx : x ∈ bc_good S) : S.cell (S.act g x) = g * S.cell x :=
  bc_tile_cell S ((bc_tile_act S g (S.cell x) x).mpr (bc_good_tile S hx))

private theorem bc_tile_vol (S : CoverResolventSystem) (g : W9) :
    S.ν (bc_tile S g) = ENNReal.ofReal S.volP := by
  have he : bc_tile S g = S.act g⁻¹ ⁻¹' S.P := by
    ext x
    exact bc_mem_tile S g x
  rw [he, (S.act_measurePreserving g⁻¹).measure_preimage
    S.P_measurable.nullMeasurableSet, S.volP_eq]

private theorem bc_finite_P (S : CoverResolventSystem) :
    IsFiniteMeasure (S.ν.restrict S.P) := by
  constructor
  rw [Measure.restrict_apply_univ, S.volP_eq]
  exact ENNReal.ofReal_lt_top

private theorem bc_finite_tile (S : CoverResolventSystem) (g : W9) :
    IsFiniteMeasure (S.ν.restrict (bc_tile S g)) := by
  constructor
  rw [Measure.restrict_apply_univ, bc_tile_vol]
  exact ENNReal.ofReal_lt_top

private theorem bc_P_const (S : CoverResolventSystem) (a : ℝ) :
    (∫ _ in S.P, a ∂S.ν) = S.volP * a := by
  rw [setIntegral_const, Measure.real, S.volP_eq,
    ENNReal.toReal_ofReal S.volP_pos.le, smul_eq_mul]

private theorem bc_map_P (S : CoverResolventSystem) (g : W9) :
    Measure.map (S.act g) (S.ν.restrict S.P) =
      S.ν.restrict (bc_tile S g) := by
  ext A hA
  rw [Measure.map_apply (S.act_measurable g) hA,
    Measure.restrict_apply ((S.act_measurable g) hA), Measure.restrict_apply hA]
  have he : S.act g ⁻¹' A ∩ S.P = S.act g ⁻¹' (A ∩ bc_tile S g) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, bc_mem_tile, bc_act_inv]
  rw [he]
  exact (S.act_measurePreserving g).measure_preimage
    (hA.inter (bc_tile_meas S g)).nullMeasurableSet

private theorem bc_tile_integral (S : CoverResolventSystem) (g : W9)
    (f : S.X → ℝ) (hf : Measurable f) :
    (∫ x in bc_tile S g, f x ∂S.ν) =
      ∫ x in S.P, f (S.act g x) ∂S.ν := by
  rw [← bc_map_P S g]
  exact integral_map (S.act_measurable g).aemeasurable hf.aestronglyMeasurable

private theorem bc_tile_integrable (S : CoverResolventSystem) (g : W9)
    (f : S.X → ℝ) (hf : Measurable f) :
    IntegrableOn f (bc_tile S g) S.ν ↔
      Integrable (fun x => f (S.act g x)) (S.ν.restrict S.P) := by
  unfold IntegrableOn
  rw [← bc_map_P S g]
  exact integrable_map_measure hf.aestronglyMeasurable
    (S.act_measurable g).aemeasurable

private theorem bc_act_integral (S : CoverResolventSystem) (g : W9)
    (f : S.X → ℝ) (hf : Measurable f) :
    (∫ x, f (S.act g x) ∂S.ν) = ∫ x, f x ∂S.ν := by
  have h := integral_map (S.act_measurable g).aemeasurable
    (hf.aestronglyMeasurable (μ := Measure.map (S.act g) S.ν))
  rw [(S.act_measurePreserving g).map_eq] at h
  exact h.symm

private theorem bc_series_lintegral {X ι : Type} [MeasurableSpace X] [Countable ι]
    {ν : Measure X} (f : ι → X → ℝ) (F : X → ℝ)
    (hi : ∀ i, Integrable (f i) ν)
    (hn : ∀ i x, 0 ≤ f i x)
    (hs : ∀ᵐ x ∂ν, HasSum (fun i => f i x) (F x)) :
    (∫⁻ x, ENNReal.ofReal (F x) ∂ν) =
      ∑' i, ENNReal.ofReal (∫ x, f i x ∂ν) := by
  calc
    _ = ∫⁻ x, ∑' i, ENNReal.ofReal (f i x) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hs] with x hx
      rw [← hx.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
        (fun i => hn i x) hx.summable]
    _ = ∑' i, ∫⁻ x, ENNReal.ofReal (f i x) ∂ν := by
      exact lintegral_tsum (fun i => (hi i).aemeasurable.ennreal_ofReal)
    _ = _ := by
      apply tsum_congr
      intro i
      exact (ofReal_integral_eq_lintegral_ofReal (hi i)
        (Filter.Eventually.of_forall (hn i))).symm

private theorem bc_exchange_sum {X ι : Type} [MeasurableSpace X] [Countable ι]
    {ν : Measure X} (f : ι → X → ℝ) (F : X → ℝ)
    (hi : ∀ i, Integrable (f i) ν)
    (hn : ∀ i x, 0 ≤ f i x)
    (hs : ∀ᵐ x ∂ν, HasSum (fun i => f i x) (F x))
    (hF : Integrable F ν) :
    HasSum (fun i => ∫ x, f i x ∂ν) (∫ x, F x ∂ν) := by
  have hnn : ∀ᵐ x ∂ν, 0 ≤ F x := by
    filter_upwards [hs] with x hx
    rw [← hx.tsum_eq]
    exact tsum_nonneg (fun i => hn i x)
  have hni (i : ι) : 0 ≤ ∫ x, f i x ∂ν :=
    integral_nonneg (hn i)
  have he : ENNReal.ofReal (∫ x, F x ∂ν) =
      ∑' i, ENNReal.ofReal (∫ x, f i x ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hF hnn]
    exact bc_series_lintegral f F hi hn hs
  have ht : (∑' i, ENNReal.ofReal (∫ x, f i x ∂ν)) ≠ ⊤ := by
    rw [← he]
    exact ENNReal.ofReal_lt_top.ne
  have hsum : Summable (fun i => ∫ x, f i x ∂ν) := by
    apply (ENNReal.summable_toReal ht).congr
    intro i
    exact ENNReal.toReal_ofReal (hni i)
  rw [← ENNReal.ofReal_tsum_of_nonneg hni hsum] at he
  have hv := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn),
    ENNReal.toReal_ofReal (tsum_nonneg hni)] at hv
  exact bc_hasSum_congr hsum.hasSum (fun _ => rfl) hv.symm

private theorem bc_integral_series {X ι : Type} [MeasurableSpace X] [Countable ι]
    {ν : Measure X} (f : ι → X → ℝ) (F : X → ℝ) (a : ℝ)
    (hi : ∀ i, Integrable (f i) ν)
    (hn : ∀ i x, 0 ≤ f i x)
    (hF : Measurable F)
    (hs : ∀ᵐ x ∂ν, HasSum (fun i => f i x) (F x))
    (ha : HasSum (fun i => ∫ x, f i x ∂ν) a) :
    Integrable F ν ∧ (∫ x, F x ∂ν) = a := by
  have hnn : ∀ᵐ x ∂ν, 0 ≤ F x := by
    filter_upwards [hs] with x hx
    rw [← hx.tsum_eq]
    exact tsum_nonneg (fun i => hn i x)
  have he : (∫⁻ x, ENNReal.ofReal (F x) ∂ν) = ENNReal.ofReal a := by
    rw [bc_series_lintegral f F hi hn hs,
      ← ENNReal.ofReal_tsum_of_nonneg
        (fun i => integral_nonneg (hn i)) ha.summable, ha.tsum_eq]
  have hfi : Integrable F ν := by
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖F x‖ₑ ∂ν) < ⊤
    have he' : (∫⁻ x, ‖F x‖ₑ ∂ν) = ∫⁻ x, ENNReal.ofReal (F x) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hnn] with x hx
      have ht : ‖F x‖ₑ ≠ ⊤ := by simp
      rw [← ENNReal.ofReal_toReal ht]
      change ENNReal.ofReal ‖F x‖ = ENNReal.ofReal (F x)
      rw [Real.norm_eq_abs, abs_of_nonneg hx]
    rw [he', he]
    exact ENNReal.ofReal_lt_top
  exact ⟨hfi, (bc_exchange_sum f F hi hn hs hfi).unique ha⟩

private theorem bc_fold (S : CoverResolventSystem) (f : S.X → ℝ)
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hi : ∀ g, Integrable (fun x => f (S.act g x)) (S.ν.restrict S.P))
    {a : ℝ}
    (hs : HasSum (fun g : W9 => ∫ x in S.P, f (S.act g x) ∂S.ν) a) :
    Integrable f S.ν ∧ (∫ x, f x ∂S.ν) = a := by
  classical
  let u : W9 → S.X → ℝ := fun g => (bc_tile S g).indicator f
  have hui (g : W9) : Integrable (u g) S.ν := by
    exact (integrable_indicator_iff (bc_tile_meas S g)).mpr
      ((bc_tile_integrable S g f hf).mpr (hi g))
  have hun (g : W9) (x : S.X) : 0 ≤ u g x := by
    unfold u
    by_cases h : x ∈ bc_tile S g
    · simpa [h] using hn x
    · simp [h]
  have hus : ∀ᵐ x ∂S.ν, HasSum (fun g => u g x) (f x) := by
    filter_upwards [bc_good_ae S] with x hx
    have hu : (fun g => u g x) =
        fun g => if g = S.cell x then f x else 0 := by
      funext g
      by_cases h : g = S.cell x
      · subst g
        simp [u, bc_good_tile S hx]
      · have h' : x ∉ bc_tile S g := fun hg => h (bc_tile_cell S hg).symm
        simp [u, h, h']
    rw [hu]
    simpa [eq_comm] using (hasSum_ite_eq (S.cell x) (f x))
  refine bc_integral_series u f a hui hun hf hus ?_
  refine bc_hasSum_congr hs ?_ rfl
  intro g
  unfold u
  rw [integral_indicator (bc_tile_meas S g), bc_tile_integral S g f hf]

open Classical in
private def bc_k (S : CoverResolventSystem) (x y : S.X) : ℝ :=
  if x ∈ bc_good S then
    S.u x y - (bc_tile S (S.cell x)).indicator (fun _ => S.eps / S.volP) y
  else 0

private theorem bc_k_meas (S : CoverResolventSystem) :
    Measurable (Function.uncurry (bc_k S)) := by
  classical
  have hm : MeasurableSet {p : S.X × S.X |
      p.2 ∈ bc_good S ∧ S.cell p.2 = S.cell p.1} := by
    exact ((bc_good_meas S).preimage measurable_snd).inter
      (measurableSet_eq_fun (S.cell_measurable.comp measurable_snd)
        (S.cell_measurable.comp measurable_fst))
  have he : Function.uncurry (bc_k S) =
      fun p : S.X × S.X =>
        if p.1 ∈ bc_good S then
          S.u p.1 p.2 -
            (if p.2 ∈ bc_good S ∧ S.cell p.2 = S.cell p.1
              then S.eps / S.volP else 0)
        else 0 := by
    funext p
    have ht : p.2 ∈ bc_tile S (S.cell p.1) ↔
        p.2 ∈ bc_good S ∧ S.cell p.2 = S.cell p.1 := by
      constructor
      · intro h
        exact ⟨Set.mem_iUnion.mpr ⟨_, h⟩, bc_tile_cell S h⟩
      · rintro ⟨h, he'⟩
        rw [← he']
        exact bc_good_tile S h
    by_cases hy : p.2 ∈ bc_tile S (S.cell p.1)
    · simp only [Function.uncurry, bc_k, Set.indicator_of_mem hy,
        if_pos (ht.mp hy)]
    · simp only [Function.uncurry, bc_k, Set.indicator_of_notMem hy,
        if_neg (mt ht.mpr hy)]
  rw [he]
  exact Measurable.ite ((bc_good_meas S).preimage measurable_fst)
    (S.u_measurable.sub (Measurable.ite hm measurable_const measurable_const))
    measurable_const

private theorem bc_k_nonneg (S : CoverResolventSystem) (x y : S.X) :
    0 ≤ bc_k S x y := by
  classical
  unfold bc_k
  split
  next hx =>
    by_cases hy : y ∈ bc_tile S (S.cell x)
    · rw [Set.indicator_of_mem hy]
      obtain ⟨a, ha, hax⟩ := bc_good_tile S hx
      obtain ⟨b, hb, hby⟩ := hy
      have hu := S.u_lower_P a ha b hb
      have he : S.u x y = S.u a b := by
        calc
          S.u x y = S.u (S.act (S.cell x) a) (S.act (S.cell x) b) := by
            rw [hax, hby]
          _ = _ := S.u_inv _ _ _
      rw [he]
      exact sub_nonneg.mpr hu.le
    · rw [Set.indicator_of_notMem hy, sub_zero]
      exact (S.u_pos x y).le
  next => exact le_rfl

private theorem bc_k_le (S : CoverResolventSystem) (x y : S.X) :
    bc_k S x y ≤ S.u x y := by
  classical
  unfold bc_k
  split
  · apply sub_le_self
    by_cases h : y ∈ bc_tile S (S.cell x)
    · rw [Set.indicator_of_mem h]
      exact div_nonneg S.eps_pos.le S.volP_pos.le
    · simp [h]
  · exact (S.u_pos x y).le

private theorem bc_k_integrable (S : CoverResolventSystem) (x : S.X) :
    Integrable (bc_k S x) S.ν := by
  have hm : Measurable (bc_k S x) :=
    (bc_k_meas S).comp
      ((measurable_const : Measurable (fun _ : S.X => x)).prodMk measurable_id)
  apply (S.u_markov x).1.mono' hm.aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (bc_k_nonneg S x y)]
  exact bc_k_le S x y

private theorem bc_k_inv (S : CoverResolventSystem) (g : W9) (x y : S.X) :
    bc_k S (S.act g x) (S.act g y) = bc_k S x y := by
  classical
  by_cases hx : x ∈ bc_good S
  · have hx' := (bc_good_act S g x).mpr hx
    simp only [bc_k, if_pos hx, if_pos hx', S.u_inv,
      bc_cell_act S g hx, Set.indicator, bc_tile_act]
  · have hx' : S.act g x ∉ bc_good S := mt (bc_good_act S g x).mp hx
    simp [bc_k, hx, hx']

private def bc_step (S : CoverResolventSystem) (f : S.X → ℝ) (x : S.X) : ℝ :=
  ∫ y, bc_k S x y * f y ∂S.ν

private theorem bc_integral_meas (S : CoverResolventSystem) (f : S.X → S.X → ℝ)
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => ∫ y, f x y ∂S.ν) := by
  classical
  let N := fun x => ∫⁻ y, ENNReal.ofReal ‖f x y‖ ∂S.ν
  let P := fun x => ∫⁻ y, ENNReal.ofReal (‖f x y‖ + f x y) ∂S.ν
  have hN : Measurable N :=
    Measurable.lintegral_prod_right
      (f := fun x y => ENNReal.ofReal ‖f x y‖) hf.norm.ennreal_ofReal
  have hP : Measurable P :=
    Measurable.lintegral_prod_right
      (f := fun x y => ENNReal.ofReal (‖f x y‖ + f x y))
      (hf.norm.add hf).ennreal_ofReal
  have hint (x : S.X) : Integrable (f x) S.ν ↔ N x < ⊤ := by
    have hm : Measurable (f x) :=
      hf.comp ((measurable_const : Measurable (fun _ : S.X => x)).prodMk
        measurable_id)
    have he : N x = ∫⁻ y, ‖f x y‖ₑ ∂S.ν := by
      unfold N
      apply lintegral_congr_ae
      filter_upwards with y
      exact ENNReal.ofReal_toReal (by simp : ‖f x y‖ₑ ≠ ⊤)
    rw [he]
    exact ⟨fun h => h.2, fun h => ⟨hm.aestronglyMeasurable, h⟩⟩
  have he : (fun x => ∫ y, f x y ∂S.ν) =
      fun x => if N x < ⊤ then (P x).toReal - (N x).toReal else 0 := by
    funext x
    by_cases hi : Integrable (f x) S.ν
    · rw [if_pos ((hint x).mp hi)]
      have hn : ∀ᵐ y ∂S.ν, 0 ≤ ‖f x y‖ :=
        Filter.Eventually.of_forall (fun y => norm_nonneg _)
      have hp : ∀ᵐ y ∂S.ν, 0 ≤ ‖f x y‖ + f x y := by
        filter_upwards with y
        rw [Real.norm_eq_abs]
        linarith [neg_le_abs (f x y)]
      have hi' : Integrable (fun y => ‖f x y‖ + f x y) S.ν :=
        hi.norm.add hi
      unfold P N
      rw [← ofReal_integral_eq_lintegral_ofReal hi' hp,
        ← ofReal_integral_eq_lintegral_ofReal hi.norm hn,
        ENNReal.toReal_ofReal (integral_nonneg_of_ae hp),
        ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),
        integral_add hi.norm hi]
      ring
    · rw [if_neg (mt (hint x).mpr hi), integral_undef hi]
  rw [he]
  exact Measurable.ite (measurableSet_lt hN measurable_const)
    (hP.ennreal_toReal.sub hN.ennreal_toReal) measurable_const

private theorem bc_step_meas (S : CoverResolventSystem) (f : S.X → ℝ)
    (hf : Measurable f) : Measurable (bc_step S f) := by
  have h : Measurable (Function.uncurry (fun x y => bc_k S x y * f y)) :=
    (bc_k_meas S).mul (hf.comp measurable_snd)
  exact bc_integral_meas S _ h

private theorem bc_kernel_mul_integrable (S : CoverResolventSystem)
    (k f : S.X → ℝ) (hk : Integrable k S.ν) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ k x) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Integrable (fun y => k y * f y) S.ν := by
  apply (hk.mul_const C).mono' (hk.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with x
  change ‖k x * f x‖ ≤ k x * C
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn x)]
  exact mul_le_mul_of_nonneg_left (hb x) (hn x)

private theorem bc_step_integrable (S : CoverResolventSystem) (f : S.X → ℝ)
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (x : S.X) :
    Integrable (fun y => bc_k S x y * f y) S.ν :=
  bc_kernel_mul_integrable S _ _ (bc_k_integrable S x) hf (bc_k_nonneg S x) hb

private theorem bc_bounded_tile (S : CoverResolventSystem) (g : W9)
    (f : S.X → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    IntegrableOn f (bc_tile S g) S.ν := by
  letI := bc_finite_tile S g
  apply (integrable_const C).mono' hf.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact hb x

private theorem bc_step_eq (S : CoverResolventSystem) (f : S.X → ℝ)
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    {x : S.X} (hx : x ∈ bc_good S) :
    bc_step S f x = resolventOp S f x - S.eps * cellAvgOp S f x := by
  classical
  let A := bc_tile S (S.cell x)
  have hu := bc_kernel_mul_integrable S _ _ (S.u_markov x).1 hf
    (fun y => (S.u_pos x y).le) hb
  have hi : Integrable (A.indicator (fun y => (S.eps / S.volP) * f y)) S.ν := by
    apply (integrable_indicator_iff (bc_tile_meas S _)).mpr
    exact (bc_bounded_tile S _ f hf hb).const_mul _
  have he : (fun y => bc_k S x y * f y) =
      fun y => S.u x y * f y - A.indicator (fun z => (S.eps / S.volP) * f z) y := by
    funext y
    by_cases hy : y ∈ A
    · have hy' : y ∈ bc_tile S (S.cell x) := hy
      simp only [bc_k, if_pos hx, Set.indicator_of_mem hy',
        Set.indicator_of_mem hy, sub_mul]
    · have hy' : y ∉ bc_tile S (S.cell x) := hy
      simp [bc_k, hx, hy', hy]
  unfold bc_step
  rw [he, integral_sub hu hi, integral_indicator (bc_tile_meas S _),
    integral_const_mul]
  unfold resolventOp cellAvgOp
  change _ - S.eps / S.volP * (∫ y in A, f y ∂S.ν) =
    _ - S.eps * (1 / S.volP * (∫ y in A, f y ∂S.ν))
  ring

private theorem bc_k_mass (S : CoverResolventSystem) {x : S.X}
    (hx : x ∈ bc_good S) :
    (∫ y, bc_k S x y ∂S.ν) = 1 - S.eps := by
  have h := bc_step_eq S (fun _ => 1) measurable_const
    (C := 1) (fun _ => by norm_num) hx
  have hq : cellAvgOp S (fun _ => 1) x = 1 := by
    change (1 / S.volP) * (∫ _ in bc_tile S (S.cell x), (1 : ℝ) ∂S.ν) = 1
    rw [setIntegral_const, Measure.real, bc_tile_vol,
      ENNReal.toReal_ofReal S.volP_pos.le, smul_eq_mul]
    field_simp [S.volP_pos.ne']
  rw [hq] at h
  simpa only [bc_step, resolventOp, mul_one, (S.u_markov x).2] using h

private theorem bc_step_act (S : CoverResolventSystem) (g : W9) (f : S.X → ℝ)
    (hf : Measurable f) (x : S.X) :
    bc_step S f (S.act g x) = bc_step S (fun y => f (S.act g y)) x := by
  have hk : Measurable (bc_k S (S.act g x)) :=
    (bc_k_meas S).comp
      ((measurable_const : Measurable (fun _ : S.X => S.act g x)).prodMk
        measurable_id)
  unfold bc_step
  rw [← bc_act_integral S g (fun y => bc_k S (S.act g x) y * f y)
    (hk.mul hf)]
  simp only [bc_k_inv]

private def bc_weight (S : CoverResolventSystem) (n : ℕ) : S.X → ℝ :=
  (bc_step S)^[n] (S.P.indicator (fun _ => 1))

private theorem bc_weight_zero (S : CoverResolventSystem) :
    bc_weight S 0 = S.P.indicator (fun _ => 1) := rfl

private theorem bc_weight_succ (S : CoverResolventSystem) (n : ℕ) :
    bc_weight S (n + 1) = bc_step S (bc_weight S n) := by
  unfold bc_weight
  rw [Function.iterate_succ_apply']

private theorem bc_weight_meas (S : CoverResolventSystem) (n : ℕ) :
    Measurable (bc_weight S n) := by
  induction n with
  | zero =>
      rw [bc_weight_zero]
      exact measurable_const.indicator S.P_measurable
  | succ n ih =>
      rw [bc_weight_succ]
      exact bc_step_meas S _ ih

private theorem bc_weight_nonneg (S : CoverResolventSystem) (n : ℕ) (x : S.X) :
    0 ≤ bc_weight S n x := by
  induction n generalizing x with
  | zero =>
      rw [bc_weight_zero]
      by_cases h : x ∈ S.P <;> simp [h]
  | succ n ih =>
      rw [bc_weight_succ]
      exact integral_nonneg (fun y => mul_nonneg (bc_k_nonneg S x y) (ih y))

private theorem bc_weight_bound (S : CoverResolventSystem) (n : ℕ) (x : S.X) :
    |bc_weight S n x| ≤ (1 - S.eps) ^ n := by
  have hq := sub_pos.mpr S.eps_lt_one
  induction n generalizing x with
  | zero =>
      rw [bc_weight_zero]
      by_cases h : x ∈ S.P <;> simp [h]
  | succ n ih =>
      rw [abs_of_nonneg (bc_weight_nonneg S _ _), bc_weight_succ]
      by_cases hx : x ∈ bc_good S
      · calc
          bc_step S (bc_weight S n) x ≤
              ∫ y, bc_k S x y * (1 - S.eps) ^ n ∂S.ν := by
            apply integral_mono
              (bc_step_integrable S _ (bc_weight_meas S n) ih x)
              ((bc_k_integrable S x).mul_const _)
            intro y
            exact mul_le_mul_of_nonneg_left
              ((le_abs_self _).trans (ih y)) (bc_k_nonneg S x y)
          _ = _ := by
            rw [integral_mul_const, bc_k_mass S hx, pow_succ]
            ring
      · simp only [bc_step, bc_k, if_neg hx, zero_mul, integral_zero]
        exact pow_nonneg hq.le _

private theorem bc_weight_period (S : CoverResolventSystem) (n : ℕ)
    {x : S.X} (hx : x ∈ bc_good S) :
    HasSum (fun g : W9 => bc_weight S n (S.act g x)) ((1 - S.eps) ^ n) := by
  classical
  induction n generalizing x with
  | zero =>
      rw [pow_zero]
      have he : (fun g : W9 => bc_weight S 0 (S.act g x)) =
          fun g => if g = (S.cell x)⁻¹ then (1 : ℝ) else 0 := by
        funext g
        have hm : S.act g x ∈ S.P ↔ g = (S.cell x)⁻¹ := by
          constructor
          · intro h
            have hc : S.cell (S.act g x) = 1 :=
              bc_tile_cell S (by rw [bc_tile_one]; exact h)
            rw [bc_cell_act S g hx] at hc
            exact eq_inv_of_mul_eq_one_left hc
          · intro h
            subst g
            exact (bc_mem_tile S _ _).mp (bc_good_tile S hx)
        simp only [bc_weight_zero, Set.indicator, hm]
      rw [he]
      simpa [eq_comm] using (hasSum_ite_eq (S.cell x)⁻¹ (1 : ℝ))
  | succ n ih =>
      let f : W9 → S.X → ℝ := fun g y =>
        bc_k S x y * bc_weight S n (S.act g y)
      let F : S.X → ℝ := fun y => bc_k S x y * (1 - S.eps) ^ n
      have hi (g : W9) : Integrable (f g) S.ν :=
        bc_step_integrable S _ ((bc_weight_meas S n).comp (S.act_measurable g))
          (fun y => bc_weight_bound S n (S.act g y)) x
      have hn (g : W9) (y : S.X) : 0 ≤ f g y :=
        mul_nonneg (bc_k_nonneg S x y) (bc_weight_nonneg S n _)
      have hs : ∀ᵐ y ∂S.ν, HasSum (fun g => f g y) (F y) := by
        filter_upwards [bc_good_ae S] with y hy
        exact (ih hy).mul_left _
      have hu := bc_exchange_sum f F hi hn hs ((bc_k_integrable S x).mul_const _)
      refine bc_hasSum_congr hu ?_ ?_
      · intro g
        rw [bc_weight_succ, bc_step_act S g _ (bc_weight_meas S n)]
        rfl
      · unfold F
        rw [integral_mul_const, bc_k_mass S hx, pow_succ]
        ring

private def bc_r (S : CoverResolventSystem) (x : S.X) : ℝ :=
  ∑' n : ℕ, S.eps * bc_weight S n x

private theorem bc_geometric (S : CoverResolventSystem) :
    HasSum (fun n : ℕ => S.eps * (1 - S.eps) ^ n) 1 := by
  have hq := sub_pos.mpr S.eps_lt_one
  have hq' : 1 - S.eps < 1 := by linarith [S.eps_pos]
  have h := (hasSum_geometric_of_lt_one hq.le hq').mul_left S.eps
  refine bc_hasSum_congr h (fun _ => rfl) ?_
  rw [sub_sub_cancel]
  exact mul_inv_cancel₀ S.eps_pos.ne'

private theorem bc_r_sum (S : CoverResolventSystem) (x : S.X) :
    HasSum (fun n : ℕ => S.eps * bc_weight S n x) (bc_r S x) := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ _ (bc_geometric S).summable
  · intro n
    exact mul_nonneg S.eps_pos.le (bc_weight_nonneg S n x)
  · intro n
    exact mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (bc_weight_bound S n x)) S.eps_pos.le

private theorem bc_r_meas (S : CoverResolventSystem) : Measurable (bc_r S) := by
  unfold bc_r
  exact Measurable.tsum (fun n => measurable_const.mul (bc_weight_meas S n))

private theorem bc_r_nonneg (S : CoverResolventSystem) (x : S.X) :
    0 ≤ bc_r S x :=
  tsum_nonneg (fun n => mul_nonneg S.eps_pos.le (bc_weight_nonneg S n x))

private theorem bc_r_bound (S : CoverResolventSystem) (x : S.X) :
    |bc_r S x| ≤ 1 := by
  rw [abs_of_nonneg (bc_r_nonneg S x)]
  exact hasSum_le (fun n => mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (bc_weight_bound S n x)) S.eps_pos.le)
    (bc_r_sum S x) (bc_geometric S)

private theorem bc_r_period (S : CoverResolventSystem) {x : S.X}
    (hx : x ∈ bc_good S) :
    HasSum (fun g : W9 => bc_r S (S.act g x)) 1 := by
  let f : ℕ → W9 → ℝ := fun n g => S.eps * bc_weight S n (S.act g x)
  have hn (n : ℕ) (g : W9) : 0 ≤ f n g :=
    mul_nonneg S.eps_pos.le (bc_weight_nonneg S n _)
  have hrow (n : ℕ) : HasSum (f n) (S.eps * (1 - S.eps) ^ n) :=
    (bc_weight_period S n hx).mul_left _
  have hp : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg (fun p => hn p.1 p.2)).mpr
    refine ⟨fun n => (hrow n).summable, ?_⟩
    change Summable (fun n => ∑' g, f n g)
    simp_rw [(fun n => (hrow n).tsum_eq)]
    exact (bc_geometric S).summable
  have he : (∑' g : W9, bc_r S (S.act g x)) = 1 := by
    change (∑' g, ∑' n, f n g) = 1
    rw [hp.tsum_comm]
    simp_rw [(fun n => (hrow n).tsum_eq)]
    exact (bc_geometric S).tsum_eq
  have hs : Summable (fun g : W9 => bc_r S (S.act g x)) := by
    by_contra hn'
    have hz := tsum_eq_zero_of_not_summable hn'
    exact one_ne_zero (he.symm.trans hz)
  exact bc_hasSum_congr hs.hasSum (fun _ => rfl) he

private theorem bc_r_step (S : CoverResolventSystem) (x : S.X) :
    bc_r S x = S.eps * S.P.indicator (fun _ => 1) x + bc_step S (bc_r S) x := by
  let f : ℕ → S.X → ℝ := fun n y =>
    bc_k S x y * (S.eps * bc_weight S n y)
  let F : S.X → ℝ := fun y => bc_k S x y * bc_r S y
  have hi (n : ℕ) : Integrable (f n) S.ν := by
    have h := bc_step_integrable S _ (bc_weight_meas S n)
      (bc_weight_bound S n) x
    convert h.const_mul S.eps using 1
    funext y
    unfold f
    ring
  have hn (n : ℕ) (y : S.X) : 0 ≤ f n y :=
    mul_nonneg (bc_k_nonneg S x y)
      (mul_nonneg S.eps_pos.le (bc_weight_nonneg S n y))
  have hs : ∀ᵐ y ∂S.ν, HasSum (fun n => f n y) (F y) :=
    Filter.Eventually.of_forall (fun y => (bc_r_sum S y).mul_left _)
  have hu := bc_exchange_sum f F hi hn hs
    (bc_step_integrable S _ (bc_r_meas S) (bc_r_bound S) x)
  have ht : HasSum (fun n : ℕ => S.eps * bc_weight S (n + 1) x)
      (bc_step S (bc_r S) x) := by
    refine bc_hasSum_congr hu ?_ rfl
    intro n
    rw [bc_weight_succ]
    unfold bc_step f
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    ring
  have h := (bc_r_sum S x).summable.tsum_eq_zero_add
  change bc_r S x = _ at h
  rw [h, ht.tsum_eq, bc_weight_zero]

private theorem bc_weight_iterate (S : CoverResolventSystem) (g : W9) (n : ℕ)
    {x : S.X} (hx : x ∈ bc_good S) :
    bc_weight S n (S.act g x) =
      (1 - S.eps) ^ n *
        ((nonRenewalOp S)^[n]
          ((bc_tile S g⁻¹).indicator (fun _ => 1))) x := by
  induction n generalizing x with
  | zero =>
      have he : S.act g x ∈ S.P ↔ x ∈ bc_tile S g⁻¹ := by
        rw [bc_mem_tile, inv_inv]
      rw [bc_weight_zero, Function.iterate_zero_apply, pow_zero, one_mul]
      by_cases h : S.act g x ∈ S.P
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (he.mp h)]
      · rw [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (mt he.mpr h)]
  | succ n ih =>
      let f := (nonRenewalOp S)^[n] ((bc_tile S g⁻¹).indicator (fun _ => 1))
      let u : S.X → ℝ := fun y => bc_weight S n (S.act g y)
      have hm : Measurable u :=
        (bc_weight_meas S n).comp (S.act_measurable g)
      have hb (y : S.X) : |u y| ≤ (1 - S.eps) ^ n :=
        bc_weight_bound S n _
      have he : ∀ᵐ y ∂S.ν, u y = (1 - S.eps) ^ n * f y := by
        filter_upwards [bc_good_ae S] with y hy
        exact ih hy
      have hu : resolventOp S u x = (1 - S.eps) ^ n * resolventOp S f x := by
        unfold resolventOp
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [he] with y hy
        rw [hy]
        ring
      have hq : cellAvgOp S u x = (1 - S.eps) ^ n * cellAvgOp S f x := by
        unfold cellAvgOp
        rw [← mul_assoc, mul_comm ((1 - S.eps) ^ n), mul_assoc]
        congr 1
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_restrict_of_ae he
      rw [bc_weight_succ, bc_step_act S g _ (bc_weight_meas S n),
        Function.iterate_succ_apply']
      change bc_step S u x = (1 - S.eps) ^ (n + 1) * nonRenewalOp S f x
      rw [bc_step_eq S u hm hb hx, hu, hq, pow_succ]
      unfold nonRenewalOp
      have hne := (sub_pos.mpr S.eps_lt_one).ne'
      field_simp
      <;> ring

private theorem bc_r_mass (S : CoverResolventSystem) (g : W9) :
    (∫ x in S.P, bc_r S (S.act g x) ∂S.ν) =
      S.volP * (renewalLaw S).prob g := by
  letI := bc_finite_P S
  let f : ℕ → S.X → ℝ := fun n x => S.eps * bc_weight S n (S.act g x)
  let F : S.X → ℝ := fun x => bc_r S (S.act g x)
  have hi (n : ℕ) : Integrable (f n) (S.ν.restrict S.P) := by
    have hm := (bc_weight_meas S n).comp (S.act_measurable g)
    have h : Integrable (fun x => bc_weight S n (S.act g x))
        (S.ν.restrict S.P) := by
      apply (integrable_const ((1 - S.eps) ^ n)).mono' hm.aestronglyMeasurable
      filter_upwards with x
      rw [Real.norm_eq_abs]
      exact bc_weight_bound S n _
    exact h.const_mul _
  have hF : Integrable F (S.ν.restrict S.P) := by
    apply (integrable_const (1 : ℝ)).mono'
      ((bc_r_meas S).comp (S.act_measurable g)).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact bc_r_bound S _
  have hs := bc_exchange_sum f F hi
    (fun n x => mul_nonneg S.eps_pos.le (bc_weight_nonneg S n _))
    (Filter.Eventually.of_forall (fun x => bc_r_sum S (S.act g x))) hF
  have he : (∫ x in S.P, F x ∂S.ν) = S.volP * (renewalLaw S).prob g⁻¹ := by
    rw [← hs.tsum_eq]
    change _ = S.volP * renewalLawProb S g⁻¹
    unfold renewalLawProb
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    let v := (nonRenewalOp S)^[n] ((bc_tile S g⁻¹).indicator (fun _ => 1))
    have he' : (∫ x in S.P, f n x ∂S.ν) =
        S.eps * ((1 - S.eps) ^ n * ∫ x in S.P, v x ∂S.ν) := by
      rw [← integral_const_mul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (bc_good_ae S)] with x hx
      exact congrArg (S.eps * ·) (bc_weight_iterate S g n hx)
    rw [he']
    change S.eps * ((1 - S.eps) ^ n * ∫ x in S.P, v x ∂S.ν) =
      S.volP * (S.eps * (1 - S.eps) ^ n * (1 / S.volP) *
        ∫ x in S.P, v x ∂S.ν)
    field_simp [S.volP_pos.ne']
    <;> ring
  rw [(renewalLaw S).symm] at he
  exact he

private theorem bc_r_avg (S : CoverResolventSystem) (x : S.X) :
    cellAvgOp S (bc_r S) x = (renewalLaw S).prob (S.cell x) := by
  change (1 / S.volP) * (∫ y in bc_tile S (S.cell x), bc_r S y ∂S.ν) = _
  rw [bc_tile_integral S _ _ (bc_r_meas S), bc_r_mass]
  field_simp [S.volP_pos.ne']

private theorem bc_r_resolvent (S : CoverResolventSystem) :
    ∀ᵐ x ∂S.ν, resolventOp S (bc_r S) x =
      bc_r S x + S.eps * (renewalLaw S).prob (S.cell x) -
        S.eps * S.P.indicator (fun _ => 1) x := by
  filter_upwards [bc_good_ae S] with x hx
  have h := bc_r_step S x
  rw [bc_step_eq S _ (bc_r_meas S) (bc_r_bound S) hx, bc_r_avg] at h
  linarith

private theorem bc_fold_invariant (S : CoverResolventSystem) (w : S.X → ℝ)
    (hm : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hi : IntegrableOn w S.P S.ν)
    (hinv : ∀ g x, w (S.act g x) = w x) :
    Integrable (fun x => bc_r S x * w x) S.ν ∧
      (∫ x, bc_r S x * w x ∂S.ν) = ∫ x in S.P, w x ∂S.ν := by
  let f : W9 → S.X → ℝ := fun g x => bc_r S (S.act g x) * w (S.act g x)
  have hfi (g : W9) : Integrable (f g) (S.ν.restrict S.P) := by
    apply hi.mono' (((bc_r_meas S).comp (S.act_measurable g)).mul
      (hm.comp (S.act_measurable g))).aestronglyMeasurable
    filter_upwards with x
    change ‖bc_r S (S.act g x) * w (S.act g x)‖ ≤ w x
    rw [hinv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn x)]
    exact mul_le_of_le_one_left (hn x) (bc_r_bound S _)
  have hfn (g : W9) (x : S.X) : 0 ≤ f g x :=
    mul_nonneg (bc_r_nonneg S _) (hn _)
  have hsum : ∀ᵐ x ∂S.ν.restrict S.P, HasSum (fun g => f g x) (w x) := by
    filter_upwards [ae_restrict_of_ae (bc_good_ae S)] with x hx
    refine bc_hasSum_congr ((bc_r_period S hx).mul_right (w x)) ?_ (one_mul _)
    intro g
    simp only [f, hinv]
  exact bc_fold S _ ((bc_r_meas S).mul hm)
    (fun x => mul_nonneg (bc_r_nonneg S x) (hn x)) hfi
    (bc_exchange_sum f w hfi hfn hsum hi)

private def bc_square {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) (t : ℝ) (x : S.X) : ℝ :=
  (M.H x - t) ^ 2

private def bc_mean {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) : ℝ :=
  (1 / S.volP) * ∫ x in S.P, M.H x ∂S.ν

private def bc_variance {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) : ℝ :=
  ∫ x in S.P, bc_square M (bc_mean M) x ∂S.ν

private theorem bc_H_bound {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S.P, |M.H x| ≤ C := by
  have hp : S.P.Nonempty := by
    by_contra h
    have he : S.P = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hv := S.volP_eq
    rw [he, measure_empty] at hv
    exact (ENNReal.ofReal_pos.mpr S.volP_pos).ne' hv.symm
  obtain ⟨y, hy⟩ := hp
  obtain ⟨B, hB⟩ := M.H_bdd_cell
  refine ⟨|B| + |M.H y|, by positivity, ?_⟩
  intro x hx
  calc
    |M.H x| = |M.H x - M.H y + M.H y| := by rw [sub_add_cancel]
    _ ≤ |M.H x - M.H y| + |M.H y| := abs_add_le _ _
    _ ≤ _ := add_le_add ((hB x hx y hy).trans (le_abs_self B)) le_rfl

private theorem bc_H_integrable {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) : IntegrableOn M.H S.P S.ν := by
  letI := bc_finite_P S
  obtain ⟨C, _, hC⟩ := bc_H_bound M
  apply (integrable_const C).mono' M.H_measurable.aestronglyMeasurable
  filter_upwards [ae_restrict_mem S.P_measurable] with x hx
  rw [Real.norm_eq_abs]
  exact hC x hx

private theorem bc_square_meas {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) (t : ℝ) :
    Measurable (bc_square M t) :=
  (M.H_measurable.sub measurable_const).pow_const 2

private theorem bc_square_bound {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : W9, ∀ x ∈ S.P,
      bc_square M t (S.act g x) ≤ (C + 3 * (g.wordLength : ℝ)) ^ 2 := by
  obtain ⟨B, hB, hb⟩ := bc_H_bound M
  refine ⟨B + |t|, by positivity, ?_⟩
  intro g x hx
  obtain ⟨s, b, hs, hbg, he⟩ := bc_affine_form c g
  have hs' : |s| = 1 := by
    have h : |s| ^ 2 = 1 := by rw [sq_abs, hs]
    nlinarith [abs_nonneg s]
  unfold bc_square
  rw [M.H_equiv, he, ← sq_abs (s * M.H x + b - t)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  calc
    |s * M.H x + b - t| ≤ |s * M.H x + b| + |t| := abs_sub _ _
    _ ≤ |s * M.H x| + |b| + |t| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by
      rw [abs_mul, hs', one_mul]
      linarith [hb x hx]

private theorem bc_square_integrable {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) (t : ℝ) (g : W9) :
    Integrable (fun x => bc_square M t (S.act g x)) (S.ν.restrict S.P) := by
  letI := bc_finite_P S
  obtain ⟨C, _, hC⟩ := bc_square_bound M t
  apply (integrable_const ((C + 3 * (g.wordLength : ℝ)) ^ 2)).mono'
    ((bc_square_meas M t).comp (S.act_measurable g)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem S.P_measurable] with x hx
  change ‖(M.H (S.act g x) - t) ^ 2‖ ≤ (C + 3 * (g.wordLength : ℝ)) ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hC g x hx

private theorem bc_square_P {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) (t : ℝ) :
    IntegrableOn (bc_square M t) S.P S.ν := by
  simpa only [IntegrableOn, S.act_one] using bc_square_integrable M t 1

private theorem bc_center_zero {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) :
    (∫ x in S.P, (M.H x - bc_mean M) ∂S.ν) = 0 := by
  letI := bc_finite_P S
  rw [integral_sub (bc_H_integrable M) (integrable_const _), bc_P_const]
  unfold bc_mean
  field_simp [S.volP_pos.ne']
  <;> ring

private theorem bc_cell_square {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) (t : ℝ) (g : W9) :
    (∫ x in S.P, bc_square M t (S.act g x) ∂S.ν) =
      bc_variance M + S.volP * (affineAction c g (bc_mean M) - t) ^ 2 := by
  letI := bc_finite_P S
  obtain ⟨s, b, hs, _, he⟩ := bc_affine_form c g
  let a := affineAction c g (bc_mean M) - t
  have hid (x : S.X) : bc_square M t (S.act g x) =
      bc_square M (bc_mean M) x + (2 * s * a) * (M.H x - bc_mean M) + a ^ 2 := by
    unfold bc_square a
    rw [M.H_equiv, he, he]
    have hh : (s * M.H x + b - t) ^ 2 =
        (s * (M.H x - bc_mean M)) ^ 2 +
        (2 * s * (s * bc_mean M + b - t)) * (M.H x - bc_mean M) +
        (s * bc_mean M + b - t) ^ 2 := by ring
    rw [hh, mul_pow, hs, one_mul]
  have hi := bc_square_P M (bc_mean M)
  have hc : Integrable (fun x => M.H x - bc_mean M) (S.ν.restrict S.P) :=
    (bc_H_integrable M).sub (integrable_const _)
  have hi' : Integrable (fun x => bc_square M (bc_mean M) x +
      (2 * s * a) * (M.H x - bc_mean M)) (S.ν.restrict S.P) :=
    hi.add (hc.const_mul (2 * s * a))
  simp_rw [hid]
  rw [integral_add hi' (integrable_const (a ^ 2)),
    integral_add hi (hc.const_mul (2 * s * a)), integral_const_mul,
    bc_center_zero, mul_zero, add_zero, bc_P_const]
  <;> rfl

private theorem bc_r_square_integrable {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) (t : ℝ) :
    Integrable (fun x => bc_r S x * bc_square M t x) S.ν := by
  letI := bc_finite_P S
  let f : S.X → ℝ := fun x => bc_r S x * bc_square M t x
  have hm : Measurable f := (bc_r_meas S).mul (bc_square_meas M t)
  have hn (x : S.X) : 0 ≤ f x :=
    mul_nonneg (bc_r_nonneg S x) (sq_nonneg _)
  have hi (g : W9) : Integrable (fun x => f (S.act g x)) (S.ν.restrict S.P) := by
    apply (bc_square_integrable M t g).mono'
      (hm.comp (S.act_measurable g)).aestronglyMeasurable
    filter_upwards with x
    change ‖bc_r S (S.act g x) * (M.H (S.act g x) - t) ^ 2‖ ≤
      (M.H (S.act g x) - t) ^ 2
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sq_nonneg (M.H (S.act g x) - t))]
    exact mul_le_of_le_one_left (sq_nonneg _) (bc_r_bound S _)
  obtain ⟨C, hC, hb⟩ := bc_square_bound M t
  have hs : Summable (fun g : W9 => ∫ x in S.P, f (S.act g x) ∂S.ν) := by
    apply Summable.of_nonneg_of_le _ _
      ((bc_growth_summable (renewalLaw S) C hC).mul_left S.volP)
    · intro g
      exact integral_nonneg (fun x => hn _)
    · intro g
      let D := (C + 3 * (g.wordLength : ℝ)) ^ 2
      have hr : Integrable (fun x => bc_r S (S.act g x)) (S.ν.restrict S.P) := by
        apply (integrable_const (1 : ℝ)).mono'
          ((bc_r_meas S).comp (S.act_measurable g)).aestronglyMeasurable
        filter_upwards with x
        rw [Real.norm_eq_abs]
        exact bc_r_bound S _
      calc
        (∫ x in S.P, f (S.act g x) ∂S.ν) ≤
            ∫ x in S.P, bc_r S (S.act g x) * D ∂S.ν := by
          apply integral_mono_ae (hi g) (hr.mul_const D)
          filter_upwards [ae_restrict_mem S.P_measurable] with x hx
          exact mul_le_mul_of_nonneg_left (hb g x hx) (bc_r_nonneg S _)
        _ = _ := by
          rw [integral_mul_const, bc_r_mass]
          unfold D
          ring
  exact (bc_fold S f hm hn hi hs.hasSum).1

private def bc_p (S : CoverResolventSystem) (x : S.X) : ℝ :=
  (renewalLaw S).prob (S.cell x)

private theorem bc_p_meas (S : CoverResolventSystem) : Measurable (bc_p S) :=
  (measurable_of_countable (renewalLaw S).prob).comp S.cell_measurable

private theorem bc_p_square {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) (t : ℝ) :
    Integrable (fun x => bc_p S x * bc_square M t x) S.ν ∧
    HasSum (fun g : W9 => (renewalLaw S).prob g *
      (bc_variance M + S.volP * (affineAction c g (bc_mean M) - t) ^ 2))
      (∫ x, bc_p S x * bc_square M t x ∂S.ν) := by
  let f : S.X → ℝ := fun x => bc_p S x * bc_square M t x
  have hm : Measurable f := (bc_p_meas S).mul (bc_square_meas M t)
  have hn (x : S.X) : 0 ≤ f x :=
    mul_nonneg ((renewalLaw S).pos _).le (sq_nonneg _)
  have he (g : W9) : (fun x => f (S.act g x)) =ᵐ[S.ν.restrict S.P]
      fun x => (renewalLaw S).prob g * bc_square M t (S.act g x) := by
    filter_upwards [ae_restrict_mem S.P_measurable] with x hx
    simp only [f, bc_p, S.cell_eq g x hx]
  have hi (g : W9) : Integrable (fun x => f (S.act g x)) (S.ν.restrict S.P) :=
    ((bc_square_integrable M t g).const_mul _).congr (he g).symm
  have he' (g : W9) : (∫ x in S.P, f (S.act g x) ∂S.ν) =
      (renewalLaw S).prob g *
        (bc_variance M + S.volP * (affineAction c g (bc_mean M) - t) ^ 2) := by
    rw [integral_congr_ae (he g), integral_const_mul, bc_cell_square]
  obtain ⟨C, hC, hb⟩ := bc_square_bound M t
  have hs : Summable (fun g : W9 => ∫ x in S.P, f (S.act g x) ∂S.ν) := by
    letI := bc_finite_P S
    apply Summable.of_nonneg_of_le _ _
      ((bc_growth_summable (renewalLaw S) C hC).mul_left S.volP)
    · intro g
      exact integral_nonneg (fun x => hn _)
    · intro g
      rw [integral_congr_ae (he g), integral_const_mul]
      have h : (∫ x in S.P, bc_square M t (S.act g x) ∂S.ν) ≤
          S.volP * (C + 3 * (g.wordLength : ℝ)) ^ 2 := by
        rw [← bc_P_const]
        apply integral_mono_ae (bc_square_integrable M t g) (integrable_const _)
        filter_upwards [ae_restrict_mem S.P_measurable] with x hx
        exact hb g x hx
      calc
        _ ≤ (renewalLaw S).prob g *
            (S.volP * (C + 3 * (g.wordLength : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left h ((renewalLaw S).pos g).le
        _ = _ := by ring
  obtain ⟨hfi, hfe⟩ := bc_fold S f hm hn hi hs.hasSum
  exact ⟨hfi, bc_hasSum_congr hs.hasSum he' hfe.symm⟩

private def bc_w {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) (x : S.X) : ℝ :=
  ∫ y, S.u x y * (M.H y - M.H x) ^ 2 ∂S.ν

private theorem bc_w_meas {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) : Measurable (bc_w M) := by
  have hm : Measurable (Function.uncurry
      (fun x y => S.u x y * (M.H y - M.H x) ^ 2)) :=
    S.u_measurable.mul (((M.H_measurable.comp measurable_snd).sub
      (M.H_measurable.comp measurable_fst)).pow_const 2)
  exact bc_integral_meas S _ hm

private theorem bc_w_nonneg {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) (x : S.X) : 0 ≤ bc_w M x :=
  integral_nonneg (fun y => mul_nonneg (S.u_pos x y).le (sq_nonneg _))

private theorem bc_w_inv {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) (g : W9) (x : S.X) :
    bc_w M (S.act g x) = bc_w M x := by
  have hu : Measurable (S.u (S.act g x)) :=
    S.u_measurable.comp
      ((measurable_const : Measurable (fun _ : S.X => S.act g x)).prodMk
        measurable_id)
  have hm : Measurable (fun y =>
      S.u (S.act g x) y * (M.H y - M.H (S.act g x)) ^ 2) :=
    hu.mul ((M.H_measurable.sub measurable_const).pow_const 2)
  unfold bc_w
  rw [← bc_act_integral S g _ hm]
  simp only [S.u_inv, M.H_equiv, bc_affine_sq]

private theorem bc_w_energy {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) :
    Integrable (fun x => bc_r S x * bc_w M x) S.ν ∧
      (∫ x, bc_r S x * bc_w M x ∂S.ν) = 2 * M.energy := by
  have he : (∫ x in S.P, bc_w M x ∂S.ν) = 2 * M.energy := by
    have h := M.green_variance
    change (1 / S.volP) * (∫ x in S.P, bc_w M x ∂S.ν) =
      2 * M.energy / S.volP at h
    field_simp [S.volP_pos.ne'] at h
    linarith
  have hi : IntegrableOn (bc_w M) S.P S.ν := by
    by_contra h
    have hz : (∫ x in S.P, bc_w M x ∂S.ν) = 0 := integral_undef h
    linarith [M.energy_pos]
  obtain ⟨hfi, hfe⟩ := bc_fold_invariant S _ (bc_w_meas M)
    (bc_w_nonneg M) hi (bc_w_inv M)
  exact ⟨hfi, hfe.trans he⟩

private theorem bc_weighted_square_identity {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) (t : ℝ) (x : S.X)
    (hi : Integrable (fun y => bc_square M t y * (S.u y x * bc_r S x)) S.ν) :
    (∫ y, bc_square M t y * (S.u y x * bc_r S x) ∂S.ν) =
      bc_r S x * bc_w M x + bc_r S x * bc_square M t x := by
  let r := bc_r S x
  let a := M.H x - t
  let L : S.X → ℝ := fun y => bc_square M t y * (S.u y x * r)
  let D : S.X → ℝ := fun y =>
    (2 * r * a) * (S.u x y * M.H y) +
      (r * (a ^ 2 - 2 * a * M.H x)) * S.u x y
  have hd : Integrable D S.ν :=
    ((M.H_harmonic x).1.const_mul _).add ((S.u_markov x).1.const_mul _)
  have hid : (fun y => r * (S.u x y * (M.H y - M.H x) ^ 2)) =
      fun y => L y - D y := by
    funext y
    unfold L D a bc_square
    rw [S.u_symm y x]
    ring
  have he : r * bc_w M x = (∫ y, L y ∂S.ν) - r * a ^ 2 := by
    unfold bc_w
    rw [← integral_const_mul, hid, integral_sub hi hd]
    unfold D
    rw [integral_add ((M.H_harmonic x).1.const_mul _)
      ((S.u_markov x).1.const_mul _), integral_const_mul, integral_const_mul,
      (M.H_harmonic x).2, (S.u_markov x).2]
    ring
  change (∫ y, L y ∂S.ν) = r * bc_w M x + r * a ^ 2
  linarith

set_option maxHeartbeats 1600000 in
private theorem bc_occupation_identity {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) (t : ℝ) :
    S.eps * (∫ x, bc_p S x * bc_square M t x ∂S.ν) =
      2 * M.energy + S.eps * (∫ x in S.P, bc_square M t x ∂S.ν) := by
  classical
  let f := bc_square M t
  let r := bc_r S
  let p := bc_p S
  let L : S.X → S.X → ℝ := fun x y => f x * (S.u x y * r y)
  have hf : Measurable f := bc_square_meas M t
  have hr : Measurable r := bc_r_meas S
  have hl : Measurable (Function.uncurry L) :=
    (hf.comp measurable_fst).mul (S.u_measurable.mul (hr.comp measurable_snd))
  have hln (x y : S.X) : 0 ≤ L x y :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (S.u_pos x y).le (bc_r_nonneg S y))
  have hli (x : S.X) : Integrable (L x) S.ν :=
    (bc_kernel_mul_integrable S _ _ (S.u_markov x).1 hr
      (fun y => (S.u_pos x y).le) (bc_r_bound S)).const_mul _
  have hrf : Integrable (fun x => r x * f x) S.ν :=
    bc_r_square_integrable M t
  have hpf : Integrable (fun x => p x * f x) S.ν :=
    (bc_p_square M t).1
  have hif : Integrable (S.P.indicator f) S.ν :=
    (integrable_indicator_iff S.P_measurable).mpr (bc_square_P M t)
  let A : S.X → ℝ := fun x =>
    r x * f x + S.eps * (p x * f x) - S.eps * S.P.indicator f x
  have hai : Integrable A S.ν :=
    (hrf.add (hpf.const_mul S.eps)).sub (hif.const_mul S.eps)
  have hae : (fun x => ∫ y, L x y ∂S.ν) =ᵐ[S.ν] A := by
    filter_upwards [bc_r_resolvent S] with x hx
    have h : (∫ y, L x y ∂S.ν) = f x * resolventOp S r x := by
      unfold L resolventOp
      rw [integral_const_mul]
    rw [h]
    change f x * resolventOp S (bc_r S) x = A x
    rw [hx]
    unfold A p r bc_p
    by_cases hP : x ∈ S.P
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP]
      ring
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP]
      ring
  have hA : ∀ᵐ x ∂S.ν, 0 ≤ A x := by
    filter_upwards [hae] with x hx
    rw [← hx]
    exact integral_nonneg (hln x)
  have hton :
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (L x y) ∂S.ν ∂S.ν) =
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (L y x) ∂S.ν ∂S.ν := by
    first
    | exact lintegral_lintegral_swap
        (f := fun x y => ENNReal.ofReal (L x y)) hl.ennreal_ofReal
    | exact lintegral_lintegral_swap
        (f := fun x y => ENNReal.ofReal (L x y))
        hl.ennreal_ofReal.aemeasurable
  have hlt :
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (L y x) ∂S.ν ∂S.ν) =
        ENNReal.ofReal (∫ x, A x ∂S.ν) := by
    rw [← hton, ofReal_integral_eq_lintegral_ofReal hai hA]
    apply lintegral_congr_ae
    filter_upwards [hae] with x hx
    rw [← hx]
    exact (ofReal_integral_eq_lintegral_ofReal (hli x)
      (Filter.Eventually.of_forall (hln x))).symm
  have hl' : Measurable (Function.uncurry (fun x y => L y x)) :=
    hl.comp measurable_swap
  have hml : Measurable (fun x => ∫⁻ y, ENNReal.ofReal (L y x) ∂S.ν) :=
    Measurable.lintegral_prod_right
      (f := fun x y => ENNReal.ofReal (L y x)) hl'.ennreal_ofReal
  have hfin :
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (L y x) ∂S.ν ∂S.ν) ≠ ⊤ := by
    rw [hlt]
    exact ENNReal.ofReal_lt_top.ne
  have hrev : ∀ᵐ x ∂S.ν, Integrable (fun y => L y x) S.ν := by
    filter_upwards [ae_lt_top hml hfin] with x hx
    have hm : Measurable (fun y => L y x) :=
      hl.comp (measurable_id.prodMk
        (measurable_const : Measurable (fun _ : S.X => x)))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    change (∫⁻ y, ‖L y x‖ₑ ∂S.ν) < ⊤
    have he : (∫⁻ y, ‖L y x‖ₑ ∂S.ν) =
        ∫⁻ y, ENNReal.ofReal (L y x) ∂S.ν := by
      apply lintegral_congr_ae
      filter_upwards with y
      have ht : ‖L y x‖ₑ ≠ ⊤ := by simp
      rw [← ENNReal.ofReal_toReal ht]
      change ENNReal.ofReal ‖L y x‖ = ENNReal.ofReal (L y x)
      rw [Real.norm_eq_abs, abs_of_nonneg (hln y x)]
    rw [he]
    exact hx
  have hbe : (fun x => ∫ y, L y x ∂S.ν) =ᵐ[S.ν]
      fun x => r x * bc_w M x + r x * f x := by
    filter_upwards [hrev] with x hx
    exact bc_weighted_square_identity M t x hx
  obtain ⟨hwi, hwe⟩ := bc_w_energy M
  change Integrable (fun x => r x * bc_w M x) S.ν at hwi
  have hbi : Integrable (fun x => r x * bc_w M x + r x * f x) S.ν :=
    hwi.add hrf
  have hB : ∀ᵐ x ∂S.ν, 0 ≤ r x * bc_w M x + r x * f x := by
    filter_upwards with x
    exact add_nonneg
      (mul_nonneg (bc_r_nonneg S x) (bc_w_nonneg M x))
      (mul_nonneg (bc_r_nonneg S x) (sq_nonneg _))
  have hswap : (∫ x, A x ∂S.ν) =
      ∫ x, r x * bc_w M x + r x * f x ∂S.ν := by
    have he : ENNReal.ofReal (∫ x, A x ∂S.ν) =
        ENNReal.ofReal (∫ x, r x * bc_w M x + r x * f x ∂S.ν) := by
      rw [← hlt, ofReal_integral_eq_lintegral_ofReal hbi hB]
      apply lintegral_congr_ae
      filter_upwards [hrev, hbe] with x hx he'
      rw [← he']
      exact (ofReal_integral_eq_lintegral_ofReal hx
        (Filter.Eventually.of_forall (fun y => hln y x))).symm
    have hh := congrArg ENNReal.toReal he
    rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hA),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hB)] at hh
  have hsum : Integrable (fun x => r x * f x + S.eps * (p x * f x)) S.ν :=
    hrf.add (hpf.const_mul S.eps)
  unfold A at hswap
  rw [integral_sub hsum (hif.const_mul S.eps),
    integral_add hrf (hpf.const_mul S.eps), integral_const_mul, integral_const_mul,
    integral_indicator S.P_measurable, integral_add hwi hrf] at hswap
  change (∫ x, r x * bc_w M x ∂S.ν) = 2 * M.energy at hwe
  rw [hwe] at hswap
  change S.eps * (∫ x, p x * f x ∂S.ν) =
    2 * M.energy + S.eps * (∫ x in S.P, f x ∂S.ν)
  linarith

private theorem bc_renewal_moments {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) (t : ℝ) :
    HasSum (fun g : W9 => (renewalLaw S).prob g *
      (affineAction c g (bc_mean M) - t) ^ 2)
      ((bc_mean M - t) ^ 2 + 2 * M.energy / (S.eps * S.volP)) := by
  have hp : HasSum (renewalLaw S).prob 1 := by
    rw [← (renewalLaw S).tsum_prob]
    exact (renewalLaw S).summable_prob.hasSum
  have hs := (bc_p_square M t).2
  have hv := bc_occupation_identity M t
  have hP : (∫ x in S.P, bc_square M t x ∂S.ν) =
      bc_variance M + S.volP * (bc_mean M - t) ^ 2 := by
    simpa only [S.act_one, map_one, Equiv.Perm.one_apply] using
      bc_cell_square M t 1
  rw [hP] at hv
  refine bc_hasSum_congr
    ((hs.sub (hp.mul_right (bc_variance M))).mul_right (1 / S.volP)) ?_ ?_
  · intro g
    field_simp [S.volP_pos.ne']
    <;> ring
  · have he : (∫ x, bc_p S x * bc_square M t x ∂S.ν) =
        2 * M.energy / S.eps +
          (bc_variance M + S.volP * (bc_mean M - t) ^ 2) := by
      apply mul_left_cancel₀ S.eps_pos.ne'
      rw [hv]
      field_simp [S.eps_pos.ne']
      <;> ring
    rw [he]
    field_simp [S.eps_pos.ne', S.volP_pos.ne']
    <;> ring

private theorem bc_conductance {S : CoverResolventSystem} {c : Colour}
    (M : DirichletMinimizerData S c) :
    conductanceD c (renewalLaw S) = M.energy / (S.eps * S.volP) := by
  have hs := bc_moments_to_sigma c (renewalLaw S) (bc_mean M)
    (2 * M.energy / (S.eps * S.volP)) (bc_renewal_moments M)
  unfold conductanceD
  rw [hs]
  ring

/-- Proposition 2.3 (`prop:conductance`): `D_c(μ_g) = E_c(g) / (ε · Vol(M))` for `c ∈ {red, blue}`,
and in particular `ψ(μ_g) = Ψ(g)`. -/
theorem prop_conductance (S : CoverResolventSystem)
    (minRed : DirichletMinimizerData S .red)
    (minBlue : DirichletMinimizerData S .blue) :
    conductanceD .red (renewalLaw S) = minRed.energy / (S.eps * S.volP) ∧
    conductanceD .blue (renewalLaw S) = minBlue.energy / (S.eps * S.volP) ∧
    conductanceRatio (renewalLaw S) = energyRatio minRed.energy minBlue.energy := by
  have hr := bc_conductance minRed
  have hb := bc_conductance minBlue
  refine ⟨hr, hb, ?_⟩
  unfold conductanceRatio energyRatio
  rw [hr, hb, ← add_div]
  have hd : S.eps * S.volP ≠ 0 := (mul_pos S.eps_pos S.volP_pos).ne'
  have he : minRed.energy + minBlue.energy ≠ 0 :=
    (add_pos minRed.energy_pos minBlue.energy_pos).ne'
  generalize S.eps * S.volP = d at hd ⊢
  field_simp [hd, he]
  <;> ring

/-- Lemma 2.4 (`lem:metrics`): given a metric stretching family `g_Λ` (`Λ ≥ 1`) on the connected
sum of nine copies of `ℝP^d` whose red test-function energy satisfies `E_red(g_Λ) ≤ C / Λ`
and whose blue energy is uniformly bounded below by `c₀ > 0` (from the Poincaré inequality on
the unstretched collar `V ∪ C_3 ∪ C_4`), there exist two metrics `g, g'` with `Ψ(g) ≠ Ψ(g')`. -/
theorem lem_metrics (B : ManifoldCoverBridge)
    (family : ℝ → B.Metric)
    (C_red c_blue : ℝ) (hC_red : 0 ≤ C_red) (hc_blue : 0 < c_blue)
    (hred : ∀ Λ : ℝ, 1 ≤ Λ → (B.minRed (family Λ)).energy ≤ C_red / Λ)
    (hblue : ∀ Λ : ℝ, 1 ≤ Λ → c_blue ≤ (B.minBlue (family Λ)).energy) :
    ∃ g g' : B.Metric, B.Psi g ≠ B.Psi g' := by
  let g := family 1
  have hPsi_g_pos : 0 < B.Psi g := by
    unfold ManifoldCoverBridge.Psi energyRatio
    exact div_pos (B.minRed g).energy_pos (add_pos (B.minRed g).energy_pos (B.minBlue g).energy_pos)
  let Λ : ℝ := max 1 (2 * C_red / (c_blue * B.Psi g) + 1)
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  have hΛ_pos : 0 < Λ := by linarith
  refine ⟨g, family Λ, ?_⟩
  have hredΛ : (B.minRed (family Λ)).energy ≤ C_red / Λ := hred Λ hΛ1
  have hblueΛ : c_blue ≤ (B.minBlue (family Λ)).energy := hblue Λ hΛ1
  have hdenom_pos : 0 < (B.minRed (family Λ)).energy + (B.minBlue (family Λ)).energy :=
    add_pos (B.minRed (family Λ)).energy_pos (B.minBlue (family Λ)).energy_pos
  have hPsiΛ_lt : B.Psi (family Λ) < B.Psi g := by
    unfold ManifoldCoverBridge.Psi energyRatio
    have h1 : (B.minRed (family Λ)).energy /
        ((B.minRed (family Λ)).energy + (B.minBlue (family Λ)).energy) ≤
        (C_red / Λ) / c_blue := by
      calc (B.minRed (family Λ)).energy /
            ((B.minRed (family Λ)).energy + (B.minBlue (family Λ)).energy)
          ≤ (C_red / Λ) / ((B.minRed (family Λ)).energy + (B.minBlue (family Λ)).energy) := by
            exact div_le_div_of_nonneg_right hredΛ (le_of_lt hdenom_pos)
        _ ≤ (C_red / Λ) / c_blue := by
            exact div_le_div_of_nonneg_left (div_nonneg hC_red (le_of_lt hΛ_pos)) hc_blue
              (by linarith [(B.minRed (family Λ)).energy_pos])
    have h2 : (C_red / Λ) / c_blue < B.Psi g := by
      rw [div_div, div_lt_iff₀ (mul_pos hΛ_pos hc_blue)]
      have hΛ2 : 2 * C_red / (c_blue * B.Psi g) + 1 ≤ Λ := le_max_right _ _
      have hcb : 0 < c_blue * B.Psi g := mul_pos hc_blue hPsi_g_pos
      have hmul : 2 * C_red + c_blue * B.Psi g ≤ Λ * (c_blue * B.Psi g) := by
        have := (div_le_iff₀ hcb).mp (by linarith : 2 * C_red / (c_blue * B.Psi g) ≤ Λ - 1)
        linarith
      nlinarith
    exact lt_of_le_of_lt h1 h2
  exact ne_of_gt hPsiΛ_lt

end LiouvilleRegularCovers
