-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiouvilleRegularCovers.Defs
public import LiouvilleRegularCovers.Proofs.LineConductance
public import LiouvilleRegularCovers.Proofs.ElementaryAmenable
public import LiouvilleRegularCovers.Proofs.CombBasic
public import LiouvilleRegularCovers.Proofs.CombHitMarks
public import LiouvilleRegularCovers.Proofs.GroupWalks
public import LiouvilleRegularCovers.Proofs.BrownianBridge

@[expose] public noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology

namespace LiouvilleRegularCovers.Paper

/-!
# Authoritative Paper Statements (version 1, partial formalization)

*The Liouville Property of a Regular Cover Can Depend on the Metric:
Answering a Question of Saloff-Coste (2004)* (version 1).

Zero custom axioms and zero unfinished proofs are used anywhere in this repository.
- **Unconditional random-walk core on lines and combs (`lemma_line`, `lemma_comb_basic`,
  `lemma_comb_hit`, `lemma_comb_marks`):** proved directly from Lean's three standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`) on the concrete free product `W9` and concrete
  combs over `ℤ`.
- **Section 5 group construction and Liouville descent (`theorem_walks`):** proved on the
  concrete quotient `W9 ⧸ R` acting on the countable product of labelled combs (including
  hidden bits, D'Ambrosio's element removal Lemma 2.3, the `O(n^{3/4})` comb site-range bound,
  the `Fin_0 → Fin → Γ̂ → D_∞³` three-step descent across the nine local models, and the
  locally finite normal subgroup with virtually abelian quotient), taking as explicit typed
  hypotheses `PropDichotomyHypothesis` (Proposition 4.1 of Section 4, not proved yet in this
  repository), `DA22Hypothesis` (`[DA]` Lemma 2.2), and `EntropyCriterion` (`[KV]/[De]`,
  with finite entropy and submonoid generation proved directly in `ElementaryAmenable.lean`).
- **Riemannian manifold / Brownian motion layer (`proposition_discrete`, `proposition_conductance`,
  `lemma_metrics`, `theorem_general`, `theorem_main_and_corollary`):** conditional on explicit
  typed analytic interface structures (`CoverResolventSystem`, `DirichletMinimizerData`,
  `ManifoldCoverBridge`, and the metric stretching bounds of Lemma 2.4) supplying the Riemannian
  manifold, resolvent minorization/exponential-moment, quasi-isometry, Dirichlet energy minimizer,
  Green variance identity, elliptic regularity, and Karlsson–Ledrappier `[KL]` equivalence that
  Mathlib does not yet formalize.
-/

/-- **Theorem 1.4 (`thm:general`)**: Given an abstract `ManifoldCoverBridge` `B` (supplying the
cover resolvent systems `B.sys g` with minorization `u_lower_P` and exponential distance moment
`u_exp_moment`, the red/blue Dirichlet minimizers `B.minRed g`, `B.minBlue g` with `H_equiv`,
`H_bdd_cell`, `H_harmonic`, `energy_pos`, and `green_variance`, elliptic regularity
`B.liouville_iff_U_liouville`, and Karlsson–Ledrappier `B.karlsson_ledrappier`) together with
the explicit discrete-walk hypotheses `hDich : PropDichotomyHypothesis` (Proposition 4.1,
Section 4 of the paper), `hDA22 : DA22Hypothesis` (`[DA]` Lem 2.2), and
`hKV : EntropyCriterion` (`[KV]/[De]`), for any nonempty countable sets `A, A'` of metrics with
`B.Psi g ≠ B.Psi g'` for all `g ∈ A, g' ∈ A'`, there exists a normal subgroup `R ⊴ W9` whose
quotient `W9 ⧸ R` has a locally finite normal subgroup with virtually abelian quotient (hence
is elementary amenable) such that `¬ B.IsCoverLiouville R g` for `g ∈ A` and
`B.IsCoverLiouville R g'` for `g' ∈ A'`. -/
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
  let M1 : Set ExpTailSymmetricLaw := (fun g => renewalLaw (B.sys g)) '' A
  let M2 : Set ExpTailSymmetricLaw := (fun g' => renewalLaw (B.sys g')) '' A'
  have hM1_ne : M1.Nonempty := hA_ne.image _
  have hM1_cnt : M1.Countable := hA_cnt.image _
  have hM2_ne : M2.Nonempty := hA'_ne.image _
  have hM2_cnt : M2.Countable := hA'_cnt.image _
  have hM_diff : ∀ μ ∈ M1, ∀ μ' ∈ M2, conductanceRatio μ ≠ conductanceRatio μ' := by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩
    have h1 := (prop_conductance (B.sys g) (B.minRed g) (B.minBlue g)).2.2
    have h2 := (prop_conductance (B.sys g') (B.minRed g') (B.minBlue g')).2.2
    rw [h1, h2]
    exact hdiff g hg g' hg'
  obtain ⟨R, hRn, h1, h2, hstruct, hea⟩ :=
    thm_walks hDich hDA22 hKV M1 M2 hM1_ne hM1_cnt hM2_ne hM2_cnt hM_diff
  refine ⟨R, hRn, ?_, ?_, hstruct, hea⟩
  · intro g hg
    rw [B.liouville_iff_U_liouville R g, prop_discrete (B.sys g) R]
    exact h1 (renewalLaw (B.sys g)) ⟨g, hg, rfl⟩
  · intro g' hg'
    rw [B.liouville_iff_U_liouville R g', prop_discrete (B.sys g') R]
    exact h2 (renewalLaw (B.sys g')) ⟨g', hg', rfl⟩

/-- **Theorem 1.1 (`thm:main`) and Corollary 1.2**: Given an abstract `ManifoldCoverBridge` `B`
(not constructing `M = #_{i=1}^9 ℝP^d` or proving `π₁(M) ↠ W9` in Lean), an explicit metric
family `family : ℝ → B.Metric` satisfying the paper's tube-stretching energy bounds
`hred : ∀ Λ ≥ 1, (B.minRed (family Λ)).energy ≤ C_red / Λ` and
`hblue : ∀ Λ ≥ 1, c_blue ≤ (B.minBlue (family Λ)).energy` (assumed here rather than proved from
the connected-sum geometry of Section 2.2), and the explicit discrete-walk hypotheses
`hDich : PropDichotomyHypothesis` (Proposition 4.1, Section 4 of the paper),
`hDA22 : DA22Hypothesis`, and `hKV : EntropyCriterion`, there exist two metrics
`g, g' : B.Metric` and a normal subgroup `R ⊴ W9` with elementary amenable quotient `W9 ⧸ R`
such that `¬ B.IsCoverLiouville R g`, `B.IsCoverLiouville R g'`,
`¬ B.HasZeroBrownianSpeed R g`, and `B.HasZeroBrownianSpeed R g'` (via `B.karlsson_ledrappier`). -/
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
  obtain ⟨g, g', hne⟩ := lem_metrics B family C_red c_blue hC_red hc_blue hred hblue
  obtain ⟨R, hRn, h1, h2, _, hea⟩ :=
    theorem_general B hDich hDA22 hKV {g} {g'}
      (Set.singleton_nonempty g) (Set.countable_singleton g)
      (Set.singleton_nonempty g') (Set.countable_singleton g')
      (by intro x hx y hy; rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]; exact hne)
  have hnotL : ¬ B.IsCoverLiouville R g := h1 g (Set.mem_singleton g)
  have hL : B.IsCoverLiouville R g' := h2 g' (Set.mem_singleton g')
  refine ⟨g, g', R, hRn, hnotL, hL, hea, ?_, ?_⟩
  · intro hs
    exact hnotL ((B.karlsson_ledrappier R g).mpr hs)
  · exact (B.karlsson_ledrappier R g').mp hL

/-- **Theorem 2.5 (`thm:walks`)** (standalone discrete random-walk core, zero Riemannian inputs):
Given the explicit hypotheses `hDich : PropDichotomyHypothesis` (Proposition 4.1, Section 4 of
the paper), `hDA22 : DA22Hypothesis` (`[DA]` Lem 2.2), and `hKV : EntropyCriterion` (`[KV]/[De]`),
for any nonempty countable sets `M1, M2 ⊂ ExpTailSymmetricLaw` with disjoint conductance ratios
`conductanceRatio μ ≠ conductanceRatio μ'`, there exists `R ⊴ W9` with `W9 ⧸ R` elementary
amenable (locally finite normal subgroup with virtually abelian quotient) such that
`¬ IsWalkLiouville (QuotientGroup.mk' R) μ` for `μ ∈ M1` and
`IsWalkLiouville (QuotientGroup.mk' R) μ'` for `μ' ∈ M2`. -/
theorem theorem_walks (hDich : PropDichotomyHypothesis) (hDA22 : DA22Hypothesis) (hKV : EntropyCriterion)
    (M1 M2 : Set ExpTailSymmetricLaw)
    (hM1_ne : M1.Nonempty) (hM1_cnt : M1.Countable)
    (hM2_ne : M2.Nonempty) (hM2_cnt : M2.Countable)
    (hdiff : ∀ μ ∈ M1, ∀ μ' ∈ M2, conductanceRatio μ ≠ conductanceRatio μ') :
    ∃ (R : Subgroup W9) (_ : R.Normal),
      (∀ μ ∈ M1, ¬ IsWalkLiouville (QuotientGroup.mk' R) μ) ∧
      (∀ μ' ∈ M2, IsWalkLiouville (QuotientGroup.mk' R) μ') ∧
      HasLocallyFiniteNormalVirtuallyAbelianQuotient (W9 ⧸ R) ∧
      IsElementaryAmenable (W9 ⧸ R) :=
  thm_walks hDich hDA22 hKV M1 M2 hM1_ne hM1_cnt hM2_ne hM2_cnt hdiff

/-- **Proposition 2.1 (`prop:discrete`)**: Given `S : CoverResolventSystem` (which assumes the
resolvent cell minorization `u_lower_P` and uniform exponential distance moment `u_exp_moment`
proved in Section 2 of the paper) and `R ⊴ W9`, the renewal law `μ = renewalLaw S` lies in
`ExpTailSymmetricLaw`, and `U`-Liouville on `S.X / R` (all bounded measurable `R`-invariant
`U`-invariant functions are constant) is equivalent to `IsWalkLiouville (QuotientGroup.mk' R) μ`.
(The elliptic regularity equivalence between geometric harmonicity and `U`-invariance is carried
separately by `ManifoldCoverBridge.liouville_iff_U_liouville`.) -/
theorem proposition_discrete (S : CoverResolventSystem) (R : Subgroup W9) [R.Normal] :
    ∃ μ : ExpTailSymmetricLaw,
      (∀ γ, μ.prob γ = renewalLawProb S γ) ∧
      ((∀ f : S.X → ℝ,
        Measurable f →
        (∀ r ∈ R, ∀ x, f (S.act r x) = f x) →
        (∃ C : ℝ, ∀ x, |f x| ≤ C) →
        (∀ x, ∫ y, S.u x y * f y ∂S.ν = f x) →
        ∀ x y, f x = f y) ↔
      IsWalkLiouville (QuotientGroup.mk' R) μ) :=
  ⟨renewalLaw S, fun _ => rfl, prop_discrete S R⟩

/-- **Lemma 2.2 (`lem:line`)** (unconditional, zero external hypotheses): For every colour `c`
and symmetric exponential-tail law `μ : ExpTailSymmetricLaw` on `W9`, `0 < lineParityFlip c μ`,
`lineH c μ` is `lineP`-harmonic, `0 < lineSigmaSq c μ` with constant step variance
`lineSigmaSq c μ`, and the flux across every cut `m : ℤ` equals `conductanceD c μ = σ_c² / 2`. -/
theorem lemma_line (c : Colour) (μ : ExpTailSymmetricLaw) :
    0 < lineParityFlip c μ ∧
    (∀ y : ℤ, Summable (fun y' : ℤ => lineP c μ y y' * lineH c μ y') ∧
      ∑' y' : ℤ, lineP c μ y y' * lineH c μ y' = lineH c μ y) ∧
    0 < lineSigmaSq c μ ∧
    (∀ y : ℤ, ∑' y' : ℤ, lineP c μ y y' * (lineH c μ y' - lineH c μ y) ^ 2 = lineSigmaSq c μ) ∧
    (∀ m : ℤ, ∑' p : {y : ℤ // y ≤ m} × {y' : ℤ // m < y'},
      lineP c μ p.1.val p.2.val * (lineH c μ p.2.val - lineH c μ p.1.val) = conductanceD c μ) :=
  ⟨lineParityFlip_pos c μ,
   lineH_harmonic c μ,
   lineSigmaSq_pos c μ,
   fun y => (lineSigmaSq_const c μ y).2,
   fun m => (line_flux_identity c μ m).2⟩

/-- **Proposition 2.3 (`prop:conductance`)**: Given `S : CoverResolventSystem` and red/blue
`DirichletMinimizerData` `minRed`, `minBlue` (which assume the existence, `W9`-equivariance
`H_equiv`, bounded cell oscillation `H_bdd_cell`, `U`-harmonicity `H_harmonic`, strict positivity
`energy_pos`, and Brownian-stationarity variance identity `green_variance` proved in Section 1
and Proposition 2.3 of the paper), the renewal law `μ` satisfies
`conductanceD .red μ = minRed.energy / (S.eps * S.volP)`,
`conductanceD .blue μ = minBlue.energy / (S.eps * S.volP)`, and
`conductanceRatio μ = energyRatio minRed.energy minBlue.energy`. -/
theorem proposition_conductance (S : CoverResolventSystem)
    (minRed : DirichletMinimizerData S .red)
    (minBlue : DirichletMinimizerData S .blue) :
    ∀ μ : ExpTailSymmetricLaw, (∀ γ, μ.prob γ = renewalLawProb S γ) →
      conductanceD .red μ = minRed.energy / (S.eps * S.volP) ∧
      conductanceD .blue μ = minBlue.energy / (S.eps * S.volP) ∧
      conductanceRatio μ = energyRatio minRed.energy minBlue.energy := by
  intro μ hμ
  have heq : μ = renewalLaw S := by
    cases μ
    simp only [renewalLaw, ExpTailSymmetricLaw.mk.injEq]
    exact funext hμ
  rw [heq]
  exact prop_conductance S minRed minBlue

/-- **Lemma 2.4 (`lem:metrics`)**: Given an abstract `ManifoldCoverBridge` `B`, an explicit
metric family `family : ℝ → B.Metric`, and the tube-stretching energy bounds
`hred : ∀ Λ ≥ 1, (B.minRed (family Λ)).energy ≤ C_red / Λ` and
`hblue : ∀ Λ ≥ 1, c_blue ≤ (B.minBlue (family Λ)).energy` (assumed as explicit hypotheses here
rather than derived from the connected-sum geometry `#_{i=1}^9 ℝP^d` of Section 2.2), there
exist two metrics `g, g' : B.Metric` with `B.Psi g ≠ B.Psi g'`. -/
theorem lemma_metrics (B : ManifoldCoverBridge)
    (family : ℝ → B.Metric)
    (C_red c_blue : ℝ) (hC_red : 0 ≤ C_red) (hc_blue : 0 < c_blue)
    (hred : ∀ Λ : ℝ, 1 ≤ Λ → (B.minRed (family Λ)).energy ≤ C_red / Λ)
    (hblue : ∀ Λ : ℝ, 1 ≤ Λ → c_blue ≤ (B.minBlue (family Λ)).energy) :
    ∃ g g' : B.Metric, B.Psi g ≠ B.Psi g' :=
  lem_metrics B family C_red c_blue hC_red hc_blue hred hblue

/-- **Lemma 3.1 (`lem:basic`)** (unconditional, zero external hypotheses): For any symmetric
exponential-tail law `μ : ExpTailSymmetricLaw` and any countable comb `C : Comb ι`:
- (a) the site chain is recurrent (`τ_s < ∞` a.s. for all `s`) and each site `y` has unit
  expected excursion visits `excursionVisits C μ y = 1`;
- (b) the expected number of tip label applications at tooth `j` in an excursion by steps
  starting at distance `≥ r` is at most `C e^{-cr}` (with `C, c > 0` depending only on `μ`);
- (c) the stopped Green function satisfies `dist(0, y) / M₂ ≤ G_0(y, y) ≤ dist(0, y) / η`,
  `G_0(y, y') ≤ G_0(y', y')`, `P_y(visit z before 0) = G_0(y, z) / G_0(z, z)`, and
  `G_0(y, z) / G_0(z, z) ≥ 1 - M₂ dist(y, z) / (η dist(0, z))`. -/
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
          combGreen C μ y z / combGreen C μ z z) :=
  ⟨fun C => lem_basic_a C μ, lem_basic_b μ, fun C y y' z hy hz => lem_basic_c C μ y y' z hy hz⟩

/-- **Lemma 3.2 (`lem:hit`)** (unconditional, zero external hypotheses): For a tooth `j` of
colour `c`, length `l`, and attachment `a ≤ l`, with `log² l ≤ r ≤ l / 4` and `l ≥ l₀(μ)`,
`|P_0(excursion visits B(z_j, r)) - D_c(μ) / l| ≤ C_hit · (D_c(μ) / l) · ((r + a) / l)`. -/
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
            (((r : ℝ) + (C.attach j : ℝ)) / (C.len j : ℝ)) :=
  lem_hit μ

/-- **Lemma 3.3 (`lem:marks`)** (unconditional, zero external hypotheses): For `T ≥ T₀(μ)` and
`1 ≤ u ≤ T^{1/100}`, there exists a probability coupling space `(Ω_c, P_c)` carrying a path
`Φ` distributed as `pathMeasure μ` and i.i.d. marks `M` on `Fin (batchTPlus T)` with marginal
`markProb μ u`, such that `GoodExcursionWord B (excursionWord B (Φ ω) s) (M ω s)` holds for all
`s < T^+` with probability at least `1 - C_m u² T^{-3/20}`. -/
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
            P_c.real {ω | ∀ s : Fin (batchTPlus T), GoodExcursionWord B (excursionWord B (Φ ω) s.val) (M ω s)} :=
  lem_marks μ

end LiouvilleRegularCovers.Paper
