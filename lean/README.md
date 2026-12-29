<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Eleven numbered results of the paper (in ten Lean declarations: 4 unconditional, 6 conditional) are proved in Lean 4 with zero custom axioms (partial formalization — Propositions 4.1 and 4.6 of Section 4 are not proved yet, and Proposition 4.1 is carried as an explicit typed hypothesis `PropDichotomyHypothesis`): Lemmas 2.2, 3.1, 3.2, and 3.3 are proved unconditionally; Theorem 2.5 (the full Section 5 group construction and Liouville descent on `W9 ⧸ R`) is proved given `PropDichotomyHypothesis`, D'Ambrosio's Lemma 2.2 (`DA22Hypothesis`), and the Kaimanovich–Vershik / Derriennic entropy criterion (`EntropyCriterion`); and Propositions 2.1 and 2.3, Lemma 2.4, Theorem 1.4, Theorem 1.1, and Corollary 1.2 are proved as abstract counterparts given those discrete-walk hypotheses (for Theorem 1.1, Corollary 1.2, and Theorem 1.4), Karlsson–Ledrappier Theorem 0.1, and explicit typed structures assuming Section 1–2.2 analytic and topological steps of this paper's own proof (not formalizing `d ≥ 2`, `M = #^9 ℝP^d`, or `π₁(M) ↠ W9`; none of these assumed inputs are proved in this repository).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | every proof step checked by Lean 4's kernel | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the compared theorems match their stated Lean declarations | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_liouville_property_regular_covers/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: The Liouville Property of a Regular Cover Can Depend on the Metric: Answering a Question of Saloff-Coste (2004)

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_liouville_property_regular_covers).

Theorem numbers as in version 1 of the paper.

## Formalized Results

All ten verified headline declarations (covering eleven numbered results) live in `LiouvilleRegularCovers/Paper/Statements.lean` (see `CLAIM_MAP.tsv` and `WHAT_TO_READ.md` for full details):

- **Lemma 2.2** (`LiouvilleRegularCovers.Paper.lemma_line`): Proved unconditionally from Lean's standard axioms for every colour and every symmetric exponential-tail law `μ ∈ ℳ` on `W9`.
- **Lemma 3.1** (`LiouvilleRegularCovers.Paper.lemma_comb_basic`): Proved unconditionally — recurrence, unit expected excursion visits, exponential tail for distant tip label applications (as a bound on the Bochner integral; integrability is not stated in the Lean statement), and Green function / hitting-probability bounds on any countable comb.
- **Lemma 3.2** (`LiouvilleRegularCovers.Paper.lemma_comb_hit`): Proved unconditionally — excursion hitting probability `D_c(μ) / l` with relative error `O((r + a) / l)` for a tooth of length `l ≥ l₀(μ)`, attachment `a ≤ l`, and `log² l ≤ r ≤ l/4`.
- **Lemma 3.3** (`LiouvilleRegularCovers.Paper.lemma_comb_marks`): Proved unconditionally — coupling of excursion words on `T^+` excursions with i.i.d. marks up to total error `C_m u² T^{-3/20}` for `T ≥ T₀(μ)`, `1 ≤ u ≤ T^{1/100}`, and a batch configuration as in Section 3.3 (`J` red and `J` blue teeth of length `l`, and at most `T` old teeth kept apart from the batch).
- **Theorem 2.5** (`LiouvilleRegularCovers.Paper.theorem_walks`): Full Section 5 construction of the quotient `Γ = W9 ⧸ R` (with a locally finite normal subgroup and virtually abelian quotient, hence elementary amenable) separating nonempty countable sets `M1, M2 ⊂ ℳ` with distinct conductance ratios — including hidden bits, D'Ambrosio's element removal Lemma 2.3, the `O(n^{3/4})` comb site-range bound, and the `Fin_0 → Fin → Γ̂ → D_∞³` three-step descent across all nine local models — proved from `PropDichotomyHypothesis` (Proposition 4.1), `DA22Hypothesis`, and `EntropyCriterion` (Kaimanovich–Vershik / Derriennic) with no manifold hypotheses.
- **Proposition 2.1** (`LiouvilleRegularCovers.Paper.proposition_discrete`): Renewal discretization `μ_g ∈ ℳ` and equivalence between `U`-Liouville on `M_W / R` and walk-Liouville on `(Γ, μ_g)`, proved assuming `CoverResolventSystem` (which assumes this paper's own Section 2 / Proposition 2.1 steps `u_lower_P` and `u_exp_moment`; the harmonic ↔ `U`-invariant equivalence of Proposition 2.1 is not proved and is assumed separately in `ManifoldCoverBridge.liouville_iff_U_liouville`).
- **Proposition 2.3** (`LiouvilleRegularCovers.Paper.proposition_conductance`): Conductance–energy identity `D_c(μ_g) = E_c(g) / (ε Vol(M))` and `ψ(μ_g) = Ψ(g)`, proved assuming `CoverResolventSystem` and red/blue `DirichletMinimizerData` (which assume this paper's own Section 1 minimizer/positivity steps `H`, `energy_pos`, Proposition 2.3's `green_variance` step, and `u_lower_P`, `u_exp_moment`; `energy` is an abstract positive number tied to `H` only by `green_variance`, not defined as the Dirichlet integral minimum (1.1)).
- **Lemma 2.4** (`LiouvilleRegularCovers.Paper.lemma_metrics`), **Theorem 1.4** (`LiouvilleRegularCovers.Paper.theorem_general`), and **Theorem 1.1 / Corollary 1.2** (`LiouvilleRegularCovers.Paper.theorem_main_and_corollary`): Abstract counterparts proved on `ManifoldCoverBridge` for nonempty countable sets of metrics with distinct ratios `Ψ(g) ≠ Ψ(g')` (omitting `d ≥ 2`, `M = #^9 ℝP^d`, and `π₁(M) ↠ W9`; both `IsCoverLiouville` — linked to the walk only through `liouville_iff_U_liouville` — and `HasZeroBrownianSpeed` — linked via `karlsson_ledrappier` — are abstract predicates; assuming this paper's own Section 1, Propositions 2.1 and 2.3, and Lemma 2.4 tube-stretching steps `family`, `hred`, `hblue` with a constant `c_blue > 0`) together with `PropDichotomyHypothesis`, `DA22Hypothesis`, and `EntropyCriterion`.

## Explicit Assumptions

Zero custom axioms are used anywhere in the repository; the external inputs, unproved internal propositions, and assumed Section 1–2.2 geometric steps below are passed as explicit typed hypotheses and are not proved in this repository.

1. **Unproved internal propositions of this paper (Section 4):** Proposition 4.1 (`prop:dichotomy`, carried as `PropDichotomyHypothesis`) and Proposition 4.6 (`prop:stage`, the inductive stage step feeding into Proposition 4.1) are not proved yet in this repository. Lemmas 3.1, 3.2, and 3.3, together with Lemma 4.5 for finite-dimensional `𝔽₂`-spaces `W', D'`, Kesten's `2√2/3` quadratic-form bound on `T3 →₀ ℝ`, and one-sided McDiarmid on `Fin n → α` (`Fintype α`, `∑ c_i² > 0`), are proved unconditionally in Lean.
2. **Cited literature hypotheses (discrete core):** `DA22Hypothesis` (D'Ambrosio, `hexagon:2612.08566v1`, Lemma 2.2 / paper Lemma 4.4) and `EntropyCriterion` (Kaimanovich–Vershik 1983 / Derriennic 1980, with explicit finite-entropy and semigroup-generation premises proved directly in `ElementaryAmenable.lean`).
3. **Geometric and unproved Section 1–2.2 hypotheses:** `CoverResolventSystem`, `DirichletMinimizerData`, `ManifoldCoverBridge` (including Karlsson–Ledrappier Theorem 0.1), and `(family, hred, hblue)` (with a constant `c_blue > 0`) assume Karlsson–Ledrappier together with this paper's own Section 1–2.2 analytic and topological steps (`u_lower_P`, `u_exp_moment`, `liouville_iff_U_liouville`, existence/harmonicity/boundedness/`energy_pos` of `H` where `energy` is an abstract positive number tied to `H` only by `green_variance` rather than the Dirichlet integral minimum (1.1), `green_variance`, `hred`/`hblue`, and an abstract `W9`-cover omitting `d ≥ 2`, `M = #^9 ℝP^d`, and `π₁(M) ↠ W9`). Mathlib lacks Laplace–Beltrami operators, harmonic functions on Riemannian covers, and manifold Brownian motion, so these geometric steps are not proved in this repository; `LiouvilleRegularCovers/Witnesses.lean` compiles concrete non-vacuous witnesses for six structures (`W9`, `ExpTailSymmetricLaw`, `Comb`, `LabelledComb`, `CoverResolventSystem`, and `DirichletMinimizerData`).

See `WHAT_TO_READ.md` for a detailed proof guide.

## How to Verify

Install `elan` (which automatically fetches Lean `v4.37.1` from `lean-toolchain`), then from this `lean/` directory run:

```bash
./scripts/check.sh
```

Expected final output: `=== ALL CHECKS PASSED ===`, with `PrintAxioms.lean` showing only Lean's three standard axioms for every verified declaration.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See `../LICENSE`.
