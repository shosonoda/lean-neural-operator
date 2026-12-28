# Comparator certificate

This directory holds a challenge/solution pair for `lake comparator` (the
[Comparator](https://github.com/leanprover/comparator) judge, part of Lean since 4.35)
certifying that the theorems listed below are proved in the libraries `NeuralOperator`
(first paper) and `LongTime` (second manuscript, a draft) from the standard axioms only.
The challenge has 107 theorems: 53 of the first paper and 54 of the second manuscript.

* `Challenge.lean` states the theorems (in `namespace NeuralOperator.Challenge` for the first
  paper and in `namespace LongTime.Challenge` for the second manuscript) with the proofs
  replaced by `sorry`. Everything in the import closure of the challenge is the trusted
  "vocabulary" of the certificate. The challenge imports `Mathlib` and the modules of this
  repository that are needed to *state* the theorems, and no root module (`NeuralOperator`,
  `LongTime`):
  * the definition modules of the first paper: `NeuralOperator.Setting.Picard`, `.Risk`,
    `.Rademacher`, `.Rollout`, `.Entropy`, `NeuralOperator.Torus.Defs`,
    `NeuralOperator.Torus.FNO`, `NeuralOperator.Torus.RolloutDefs` and
    `NeuralOperator.Torus.HolderData`. They contain the definitions and elementary lemmas
    about them (`NeuralOperator.Torus.HolderData` has one definition, the Hölder ball of
    initial data `Torus.holderData` of Remark F.13, and no theorem), and they import, from
    this repository, only each other and the general-purpose modules
    `NeuralOperator.ToMathlib.*` named below;
  * `NeuralOperator.Torus.SobolevData`, which defines the Sobolev ball of initial data
    `Torus.sobolevData` and the constant `Torus.fourierRateConst` of `prop:F:fourier-rate`
    (with a few lemmas about them). It brings four general-purpose modules that contain
    definitions and theorems: `NeuralOperator.ToMathlib.TorusSobolev`
    (`UnitAddTorus.sobolevBall`, `sobolevHolderConst`), `NeuralOperator.ToMathlib.FejerHolder`
    (`fejerMomentConst`), `NeuralOperator.ToMathlib.TorusHeatSmoothing` (`heatHolderConst`)
    and `NeuralOperator.ToMathlib.TorusHolder` (`UnitAddTorus.IsHolder`, which is also used
    in the definition of `Torus.holderData`);
  * `NeuralOperator.Picard.Semilinear`, a theorem module, because the hypothesis
    `IsSemilinearClass` of `prop:ass_app` is defined there. Its imports
    `NeuralOperator.Picard.WellPosed`, `NeuralOperator.Picard.Covering`,
    `NeuralOperator.ToMathlib.ContractingIterate` and
    `NeuralOperator.ToMathlib.DuhamelOperator` come with it. Apart from the general-purpose
    modules, these three modules of `NeuralOperator.Picard` are the only theorem modules in
    the import closure of the challenge;
  * through `NeuralOperator.Torus.Defs`, three general-purpose modules that contain
    definitions and theorems: `NeuralOperator.ToMathlib.DuhamelOperator`
    (`Duhamel.superposition`, used in the statement of `prop:ass_app`, and
    `Duhamel.picardBall`, used in the definition of the torus Picard map),
    `NeuralOperator.ToMathlib.LipschitzEntropy` (`lipClass`, the equation class of the torus
    statements) and `NeuralOperator.ToMathlib.TorusHeatKernel` (`UnitAddTorus.heatSemigroup`,
    used in the definition of the torus Picard map);
  * through `NeuralOperator.Torus.FNO`, two more such modules:
    `NeuralOperator.ToMathlib.FejerKernel` (`UnitAddTorus.fejerCutoff`, the Fejér operator
    in the truncated heat semigroup) and `NeuralOperator.ToMathlib.PiecewiseAffine`
    (`ShallowReLU`, the one-hidden-layer ReLU networks);
  * eight definition modules of the second manuscript: `LongTime.Setting.Rollout`,
    `LongTime.Setting.FiniteHorizon`, `LongTime.Setting.Dyadic`,
    `LongTime.Setting.OrderRisk`, `LongTime.Setting.AllenCahn`, `LongTime.PicardGrid.Defs`,
    `LongTime.PicardGrid.Norms` and `LongTime.AllenCahn.Defs`. They contain definitions only
    (no theorem) and import, from this repository, only each other;
  * two more definition modules of the second manuscript, which contain, besides the
    definitions, a few elementary lemmas about them and import, from this repository,
    nothing but modules of the previous item: `LongTime.Grid.Defs` (the grid equation
    `u' + A u = F(u)`: the periodic grid Laplacian `gridLaplacian`, `IsGridGenerator`, the
    heat pair `heatSemigroup`, `duhamelMatrix`, the constant `heatCompConst`, `gridField`,
    `IsGridSolution`, the time map `gridFlow` and the scalar flow `scalarFlow`; six lemmas:
    `gridLaplacian_apply`, `duhamelMatrix_apply`, `gridField_apply`, `gridFlow_spec` and
    `gridFlow_of_not_exists` unfold the definitions, and `isGridGenerator_zero` says that
    the zero matrix is a grid generator) and `LongTime.Setting.AllenCahnTime` (`acEntryStep`,
    `acTimeBound`, `acScalarBound`, `acTimeConst` of `prop:ac-time`; five lemmas:
    `acEntryStep_mem` and `acEntryStep_le` on the entry step, `acTimeBound_zero`,
    `acTimeBound_succ` and `acTimeBound_eq` on the bound `acTimeBound`).

  These are the 33 modules of this repository in the import closure of the challenge (21
  imported by `Challenge.lean`, 12 that come with them). They depend on `Mathlib` and on
  `Architect` (LeanArchitect), which provides the attribute `@[blueprint]`.
* `Solution.lean` imports the two libraries (`NeuralOperator`, `LongTime`) and proves each
  challenge statement by the corresponding library theorem
  (`:= NeuralOperator.<name> <args>`, `:= LongTime.<name> <args>`).
* `../comparator.json` (the default configuration file of `lake comparator`, at the
  repository root) lists the theorem names and the permitted axioms
  `propext`, `Quot.sound`, `Classical.choice`.

Comparator checks that each listed theorem has, in `Solution`, exactly the statement given in
`Challenge` (all constants occurring in the statement are identical in both environments)
and that its proof uses only the permitted axioms. Each challenge statement is copied verbatim
(binders, implicitness, instance arguments, hypothesis names and order, universe levels) from
the library theorem; each `section` of the two files reproduces the `open` and `variable`
lines of the source module, so that the challenge, the solution and the library statement
elaborate to the same term (up to the names of bound variables).

## How to run

```sh
./script/comparator.sh              # = lake comparator: builds, exports and judges in a sandbox
./script/comparator.sh --paranoid   # also runs the external checkers bundled with Lean
./script/verify.sh                  # lake build, leanchecker, lake check and lake comparator
lake build Challenge Solution       # fast iteration on the two files
```

`lake comparator` exits with 0 when the solution is accepted, 1 when it is rejected and 2
when it could not start. It builds and exports the judged code inside a bubblewrap sandbox,
which exists on Linux only; elsewhere the scripts stop with exit code 2 unless
`--no-sandbox` is passed (your own code only; a weaker certificate). No other tool is
needed: the exporter and the checkers ship with the Lean toolchain.

## Latest verification result

2026-12-28, commit `98590a8` of the development repository (clean checkout), Lean `v4.37.0`,
Mathlib `v4.37.0`, on Linux (aarch64, Ubuntu 24.04) with the bubblewrap sandbox: all four
steps of `./script/verify.sh` passed.

```
==> Verification summary
  date                2026-12-28
  commit              98590a8
  toolchain           Lean v4.37.0
  sandbox             bwrap
  1. lake build       ok (2 s); declarations using `sorry`: 0
  2. leanchecker      ok (30 s)
  3. lake check       ok (2615 s)
  4. lake comparator  ok (133 s)
==> Every requested step passed.
```

`lake comparator` judged the 107 theorems of `comparator.json` (53 of the first paper, 54 of
the second manuscript); `lake check` replayed the two libraries and everything they import
through the kernel and found only the three standard axioms and no `sorry`; `leanchecker`
replayed the modules of both libraries. `--paranoid` (the additional external checkers) was
not run.

## Mapping: paper label → challenge theorem → library theorem

A paper label that is formalized by several library theorems (parts of the statement, the
form with explicit constants and the form of the paper) has one row per theorem.

### First paper (library `NeuralOperator`)

| Paper label | `NeuralOperator.Challenge.` | Library theorem (`NeuralOperator.`) | Source file (`NeuralOperator/`) |
|---|---|---|---|
| `prop:LWP` (Proposition 3.2) (i) | `prop_LWP_i` | `prop_LWP_i` | `Picard/WellPosed.lean` |
| `prop:LWP` (Proposition 3.2) (ii) | `prop_LWP_ii` | `prop_LWP_ii` | `Picard/WellPosed.lean` |
| `lem:picard_error1` (Lemma 4.1), pointwise part (state space) | `lem_picard_error1` | `lem_picard_error1` | `Picard/Truncation.lean` |
| `lem:picard_error1` (Lemma 4.1), pointwise part (query points) | `lem_picard_error1_eval` | `lem_picard_error1_eval` | `Picard/Truncation.lean` |
| `lem:picard_error1` (Lemma 4.1), oracle part (true parameter) | `lem_picard_error1_risk` | `lem_picard_error1_risk` | `Picard/Truncation.lean` |
| `lem:picard_error1` (Lemma 4.1), oracle part (infimum) | `lem_picard_error1_oracle` | `lem_picard_error1_oracle` | `Picard/Truncation.lean` |
| `lem:picard_error2` (Lemma 4.2), pointwise part (state space) | `lem_picard_error2` | `lem_picard_error2` | `Picard/Truncation.lean` |
| `lem:picard_error2` (Lemma 4.2), pointwise part (query points) | `lem_picard_error2_eval` | `lem_picard_error2_eval` | `Picard/Truncation.lean` |
| `lem:picard_error2` (Lemma 4.2), oracle part (fixed reconstruction map) | `lem_picard_error2_risk` | `lem_picard_error2_risk` | `Picard/Truncation.lean` |
| `lem:picard_error2` (Lemma 4.2), oracle part (infimum, `ε_rec²(m)`) | `lem_picard_error2_oracle` | `lem_picard_error2_oracle` | `Picard/Truncation.lean` |
| `rem:uniform-deviation` (Remark D.1), explicit constants | `rem_uniform_deviation` | `rem_uniform_deviation` | `Generalization/UniformDeviation.lean` |
| `rem:uniform-deviation` (Remark D.1), form of the paper (`C = 16`, `√(log(2/ζ)/n)`) | `rem_uniform_deviation_paper` | `rem_uniform_deviation_paper` | `Generalization/UniformDeviation.lean` |
| `thm:generalization` (Theorem 5.1), part (i) alone, explicit constants | `thm_generalization_i` | `thm_generalization_i` | `Generalization/Main.lean` |
| `thm:generalization` (Theorem 5.1), part (ii) alone, fixed reconstruction map, explicit constants | `thm_generalization_ii` | `thm_generalization_ii` | `Generalization/Main.lean` |
| `thm:generalization` (Theorem 5.1), part (ii) alone, with `ε_rec²(m)`, explicit constants | `thm_generalization_ii_rec` | `thm_generalization_ii_rec` | `Generalization/Main.lean` |
| `thm:generalization` (Theorem 5.1), part (i) alone, `C = 16`, `√(log(2/ζ)/n)` | `thm_generalization_i_paper` | `thm_generalization_i_paper` | `Generalization/Main.lean` |
| `thm:generalization` (Theorem 5.1), part (ii) alone, fixed reconstruction map, `C = 16`, `√(log(2/ζ)/n)` | `thm_generalization_ii_paper` | `thm_generalization_ii_paper` | `Generalization/Main.lean` |
| `thm:generalization` (Theorem 5.1), part (ii) alone, with `ε_rec²(m)`, `C = 16`, `√(log(2/ζ)/n)` | `thm_generalization_ii_rec_paper` | `thm_generalization_ii_rec_paper` | `Generalization/Main.lean` |
| `thm:generalization` (Theorem 5.1), the statement of the paper: (i) and (ii) on one event, `C = 20`, `√(log(2/ζ)/n)` | `thm_generalization` | `thm_generalization` | `Generalization/Main.lean` |
| `thm:generalization` (Theorem 5.1), part (i), entropy form | `thm_generalization_i_entropy` | `thm_generalization_i_entropy` | `Generalization/Scaling.lean` |
| `cor:practical-scaling` (Corollary 5.3), full-information bound alone, any depth `ℓ ≥ ℓ_n`, explicit constants | `cor_practical_scaling_i` | `cor_practical_scaling_i` | `Generalization/Scaling.lean` |
| `thm:generalization` (Theorem 5.1), part (ii), entropy form | `thm_generalization_ii_entropy` | `thm_generalization_ii_entropy` | `Generalization/Scaling.lean` |
| `cor:practical-scaling` (Corollary 5.3), finite-observation bound alone, any depth `ℓ ≥ ℓ_n`, explicit constants | `cor_practical_scaling_ii` | `cor_practical_scaling_ii` | `Generalization/Scaling.lean` |
| `cor:practical-scaling` (Corollary 5.3), full-information bound alone, depth `ℓ_n`, `C = 192`, `√(log(2/ζ)/n)` | `cor_practical_scaling_i_paper` | `cor_practical_scaling_i_paper` | `Generalization/Scaling.lean` |
| `cor:practical-scaling` (Corollary 5.3), finite-observation bound alone, depth `ℓ_n`, one constant, `√(log(2/ζ)/n)` | `cor_practical_scaling_ii_paper` | `cor_practical_scaling_ii_paper` | `Generalization/Scaling.lean` |
| `cor:practical-scaling` (Corollary 5.3), the statement of the paper: both bounds on one event, depth `ℓ_n` | `cor_practical_scaling` | `cor_practical_scaling` | `Generalization/Scaling.lean` |
| `thm:blockwise-long-time` (Theorem 6.1), any bound `ε` of the local errors | `thm_blockwise_long_time` | `thm_blockwise_long_time` | `Rollout/Blockwise.lean` |
| `thm:blockwise-long-time` (Theorem 6.1), with `ε_loc^{[κ]}` | `thm_blockwise_long_time_localError` | `thm_blockwise_long_time_localError` | `Rollout/Blockwise.lean` |
| `prop:ass_app` (Proposition B.1) | `prop_ass_app` | `prop_ass_app` | `Picard/Semilinear.lean` |
| `rem:B:common-time` (Remark B.2) | `rem_common_local_time` | `rem_common_local_time` | `Picard/Semilinear.lean` |
| equation `picard-torus`: the nonlinear term is the pointwise composition | `superposition_extend_apply` | `Torus.superposition_extend_apply` | `Torus/Contraction.lean` |
| equation `picard-torus`: Duhamel form of the torus Picard map | `picardMap_apply` | `Torus.picardMap_apply` | `Torus/Contraction.lean` |
| Assumption 3.1 on the torus with `C_S = 1` (Appendix F.1, the displays after `eq:F:small-time-conditions`; blueprint label `prop:torus-contraction`) | `prop_torus_contraction` | `Torus.prop_torus_contraction` | `Torus/Contraction.lean` |
| torus Picard system: its maps are the torus Picard maps | `picardSystem_T` | `Torus.picardSystem_T` | `Torus/Contraction.lean` |
| equation `eq:F:picard-truncation-error` (Appendix F.1) | `picard_truncation_error` | `Torus.picard_truncation_error` | `Torus/Contraction.lean` |
| the equation metric on the torus, `d_Ω(F, G) ≤ T ‖F - G‖_∞` (display of Appendix F.1; blueprint label `lem:d-omega-torus`) | `lem_d_omega_torus` | `Torus.lem_d_omega_torus` | `Torus/Contraction.lean` |
| the oracle bound `inf_b L[b] ≤ M² δ^{2ℓ}` on the torus (display of Appendix F.1; blueprint label `lem:no-torus-truncation-oracle`) | `iInf_risk_b_le` | `Torus.iInf_risk_b_le` | `Torus/Contraction.lean` |
| equation `eq:F:approx-picard-map`: the nonlinear term is the pointwise composition | `superposition_nonlin_apply` | `Torus.superposition_nonlin_apply` | `Torus/Implementation.lean` |
| equation `eq:F:approx-picard-map`: form of the approximate Picard map | `approxPicardMap_apply` | `Torus.approxPicardMap_apply` | `Torus/Implementation.lean` |
| `thm:F:implementation-error-restated` (Theorem F.5; `thm:torus-implementation-error` without the rate, any compact `U₀`) | `thm_torus_implementation_error` | `Torus.thm_torus_implementation_error` | `Torus/Implementation.lean` |
| `prop:F:fourier-rate` (Proposition F.6), with `(N+1)^{-γ}`, all `N` | `prop_F_fourier_rate` | `Torus.prop_F_fourier_rate` | `Torus/FourierRate.lean` |
| `prop:F:fourier-rate` (Proposition F.6), with `N^{-γ}`, `N ≥ 1` | `prop_F_fourier_rate_of_pos` | `Torus.prop_F_fourier_rate_of_pos` | `Torus/FourierRate.lean` |
| `thm:torus-implementation-error` (Theorem 7.2; with the rate, `U₀` a Sobolev ball) | `thm_torus_implementation_error_sobolev` | `Torus.thm_torus_implementation_error_sobolev` | `Torus/FourierRate.lean` |
| `lem:rademacher-torus` (Lemma 7.3; restated as `lem:F:rademacher-torus-restated`, Lemma F.8) | `lem_rademacher_torus` | `Torus.lem_rademacher_torus` | `Torus/Rademacher.lean` |
| existence of the empirical risk minimizer of `thm:torus-fno-generalization` (first paragraph of the proof of Theorem F.9; blueprint label `lem:F:torus-erm-exists`) | `exists_isERM` | `Torus.exists_isERM` | `Torus/Generalization.lean` |
| `thm:torus-fno-generalization` (Theorem 7.4; restated as `thm:F:torus-fno-generalization-restated`, Theorem F.9), approximate minimizers, explicit constants | `thm_torus_fno_generalization` | `Torus.thm_torus_fno_generalization` | `Torus/Generalization.lean` |
| `thm:torus-fno-generalization` (Theorem 7.4; Theorem F.9), approximate minimizers, `C = 1408`, `√(log(2/ζ)/n)` | `thm_torus_fno_generalization_paper` | `Torus.thm_torus_fno_generalization_paper` | `Torus/Generalization.lean` |
| `thm:torus-fno-generalization` (Theorem 7.4; Theorem F.9), existence of the minimizer and the bound for exact minimizers, explicit constants | `thm_torus_fno_generalization_argmin` | `Torus.thm_torus_fno_generalization_argmin` | `Torus/Generalization.lean` |
| `thm:torus-fno-generalization` (Theorem 7.4; Theorem F.9), the statement of the paper: existence of the minimizer, one event for all `N`, `η` and networks, `C = 1408`, `√(log(2/ζ)/n)` | `thm_torus_fno_generalization_argmin_paper` | `Torus.thm_torus_fno_generalization_argmin_paper` | `Torus/Generalization.lean` |
| `cor:F:parameter-scaling` (Corollary F.10) | `cor_F_parameter_scaling` | `Torus.cor_F_parameter_scaling` | `Torus/ParameterScaling.lean` |
| `thm:F:long-time-fno` (Theorem F.12) | `thm_F_long_time_fno` | `Torus.thm_F_long_time_fno` | `Torus/Rollout.lean` |
| `rem:F:oracle-long-time-local-error` (Remark F.13), the two bounds on an arbitrary compact set `K` (blueprint label `lem:F:oracle-local-error-on-compact`) | `rem_F_oracle_long_time_local_error` | `Torus.rem_F_oracle_long_time_local_error` | `Torus/Rollout.lean` |
| `rem:F:oracle-long-time-local-error` (Remark F.13), with the Hölder ball as the common compact set | `rem_F_oracle_long_time_local_error_holder` | `Torus.rem_F_oracle_long_time_local_error_holder` | `Torus/RolloutHolder.lean` |

The labels and the numbers are those of the final camera-ready version of the paper. A row
that gives a *blueprint label* is about a display or a step of a proof that has no label of
its own in the paper; the blueprint label is the label of the statement in the blueprint of
this repository.

`thm:generalization`, `cor:practical-scaling` and `thm:torus-fno-generalization` have a row
"the statement of the paper": one event of probability at least `1 - ζ` for the whole
statement, a number in the place of the paper's universal constant `C`, and the confidence
term `√(log(2/ζ)/n)`. The other rows of these labels are parts and other forms of the
statement (for the first two labels, each bound on its own event): the rows "explicit
constants" have a numerical constant in every term and the sharper confidence term
`√(log(4/ζ)/(2n))`; the rows that name `√(log(2/ζ)/n)` have one constant and the confidence
term of the paper. `rem:uniform-deviation` has the same two forms. In the rows of
`thm:generalization` and `cor:practical-scaling` the event is a measurable set of samples,
the implementation maps are quantified after the event (one event serves all of them), and
the bound is stated for every `η`-approximate empirical risk minimizer with the additional
term `η` (`η = 0`: the minimizers of the paper). The rows "approximate minimizers" of
`thm:torus-fno-generalization` are stated in the same way (the cutoff `N`, the tolerance
`η` and the networks are quantified after the event); the two other rows of this label are
for the minimizer of the paper and also state that it exists.

In the rows of `lem:picard_error1`, `lem:picard_error2`, `thm:generalization` and
`cor:practical-scaling` the truncation term is `M δ^ℓ` (`M² δ^{2ℓ}` in the risks), as in the
paper, and the statements have the hypothesis `hsol`: the solution is within distance `M`
of the base point of the Picard iteration (`d(𝒢_ω[v], 0) ≤ M`; in the paper the state space
`U_M` is the closed ball of radius `M` about `0`). On the torus this is proved (the row of
`eq:F:picard-truncation-error`), and the torus statements do not have the hypothesis.

The rows `superposition_extend_apply`, `picardMap_apply`, `picardSystem_T`,
`superposition_nonlin_apply` and `approxPicardMap_apply` certify that the total definitions
of the torus section mean what the paper means: `Torus.picardMap` (a Picard map restricted
to a ball, which returns its argument if the map leaves the ball) has the Duhamel form of
equation `picard-torus`, the guarded definition `Torus.picardSystem` (constant maps if the
torus maps were not a Picard family) consists of the torus Picard maps, and the approximate
Picard map `Torus.approxPicardMap` of the Picard-type FNO has the form of equation
`eq:F:approx-picard-map`.

In the rows of `prop:F:fourier-rate`, `thm:torus-implementation-error` and
`cor:F:parameter-scaling` the set `U₀` is the Sobolev ball `Torus.sobolevData` (the paper's
`U₀`, in the normalization of the unit torus), and `a_N(ℓ)` is `Torus.fourierError`, the
Fourier truncation error measured with the exact nonlinearity. In the last row the common
compact set of Remark F.13 is the Hölder ball `Torus.holderData`.

The entropy forms of `thm:generalization` are the two displays of the paragraph "A more
explicit form" of the paper; their blueprint labels are `lem:no-generalization-entropy` and
`lem:no-generalization-entropy-obs`.

### Second manuscript (library `LongTime`)

| Label of the draft | `LongTime.Challenge.` | Library theorem (`LongTime.`) | Source file (`LongTime/`) |
|---|---|---|---|
| `prop:propagation` | `prop_propagation` | `prop_propagation` | `Deterministic/Propagation.lean` |
| `thm:local` | `thm_local` | `thm_local` | `Deterministic/Local.lean` |
| `rem:known`, worst-case error | `rem_known` | `rem_known` | `Deterministic/Local.lean` |
| `prop:refined` | `prop_refined` | `prop_refined` | `Deterministic/Local.lean` |
| `lem:ball` | `lem_ball` | `lem_ball` | `Stat/LocalBound.lean` |
| `thm:late`, for one fixed measurable map | `thm_late` | `thm_late` | `Stat/Late.lean` |
| `rem:known`, limiting test risk | `rem_known_late` | `rem_known_late` | `Stat/Late.lean` |
| `cor:power` | `cor_power` | `cor_power` | `Stat/Late.lean` |
| `thm:direct` | `thm_direct` | `thm_direct` | `Stat/Direct.lean` |
| `eq:tail`, for one fixed map and each pair `J ≥ N` | `eq_tail` | `eq_tail` | `Stat/Uniform.lean` |
| `eq:fixed-horizon`, if the training risk tends to `0` in probability | `eq_fixed_horizon` | `eq_fixed_horizon` | `Stat/Uniform.lean` |
| `eq:uniform`, if the training risk tends to `0` in probability | `eq_uniform` | `eq_uniform` | `Stat/Uniform.lean` |
| `thm:uniform`, if the training risk tends to `0` in probability | `thm_uniform` | `thm_uniform` | `Stat/Uniform.lean` |
| `thm:uniform`, with the hypothesis `eq:good` of the draft (blueprint label `cor:lt-uniform-good`) | `thm_uniform_of_good` | `thm_uniform_of_good` | `Stat/Uniform.lean` |
| `thm:finite-risk`, for one fixed measurable Lipschitz map (both displays) | `thm_finite_risk` | `thm_finite_risk` | `Stat/FiniteHorizon.lean` |
| `eq:miss` | `eq_miss` | `eq_miss` | `Stat/FiniteHorizon.lean` |
| `prop:entry`, for one fixed measurable map | `prop_entry` | `prop_entry` | `Stat/FiniteHorizon.lean` |
| `prop:transfer` | `prop_transfer` | `prop_transfer` | `Stat/Transfer.lean` |
| `eq:penalty` | `eq_penalty` | `eq_penalty` | `Stat/Dyadic.lean` |
| `thm:dyadic` | `thm_dyadic` | `thm_dyadic` | `Stat/Dyadic.lean` |
| `eq:sample` | `eq_sample` | `eq_sample` | `Stat/Dyadic.lean` |
| `thm:order-limit`, abstract form | `thm_order_limit` | `thm_order_limit` | `Order/Limit.lean` |
| `cor:ac-tail`, abstract form (upper bound and the two-sided bound of the gap) | `cor_ac_tail` | `cor_ac_tail` | `Order/Limit.lean` |
| `thm:order-risk`, abstract form | `thm_order_risk` | `thm_order_risk` | `Order/Risk.lean` |
| `prop:several`, abstract form | `prop_several` | `prop_several` | `Order/Risk.lean` |
| `prop:fno-equivalence` | `prop_fno_equivalence` | `prop_fno_equivalence` | `PicardGrid/Equivalence.lean` |
| `prop:rd-order`, for a globally Lipschitz reaction | `prop_rd_order` | `prop_rd_order` | `PicardGrid/Order.lean` |
| `lem:rd-sign`, for a globally Lipschitz reaction | `lem_rd_sign` | `lem_rd_sign` | `PicardGrid/Order.lean` |
| `lem:stage-box` | `lem_stage_box` | `lem_stage_box` | `PicardGrid/Order.lean` |
| `prop:rd-contract`, for secant slopes in `[-L_ρ, -μ]` on the whole line | `prop_rd_contract` | `prop_rd_contract` | `PicardGrid/Contract.lean` |
| `prop:rd-contract`, for inputs in the box and secant slopes in `[-L_ρ, -μ]` on `[a, b]` only | `prop_rd_contract_box` | `prop_rd_contract_box` | `PicardGrid/Contract.lean` |
| `lem:picard-stability`, the reaction term for two models with the same linear part, maximum norm (blueprint label `claim:lt-picard-stability-reaction`) | `picardMap_sub_le_of_reaction` | `picardMap_sub_le_of_reaction` | `PicardGrid/Stability.lean` |
| `cor:picard-risk`, for a finite set of linear parts, maximum norm | `cor_picard_risk` | `cor_picard_risk` | `PicardGrid/Cover.lean` |
| the periodic grid Laplacian `A_h = -ν Δ_h`, `ν ≥ 0`, is a grid generator (blueprint label `lem:lt-grid-laplacian-generator`) | `gridLaplacian_isGridGenerator` | `gridLaplacian_isGridGenerator` | `Grid/Heat.lean` |
| `eq:rd-domination`, the upper bound `𝓑_τ ≤ (∫₀^τ e^{λ s} ds) S_τ` | `duhamelMatrix_le` | `duhamelMatrix_le` | `Grid/Heat.lean` |
| the heat pair `(e^{-τA}, ∫₀^τ e^{-sA} ds)` of a grid generator satisfies the entrywise hypotheses `GridPair` (blueprint label `lem:lt-grid-pair-heat`) | `gridPair_heat` | `gridPair_heat` | `Grid/Heat.lean` |
| the heat pair of a grid generator satisfies the conditions of `thm:ac-zeros` on `(S_τ, 𝓑_τ)`, with the scalar test `2 M L ∫₀^τ e^{λ s} ds ≤ 1` (blueprint label `lem:lt-ac-model-heat`) | `acModelCondition_heat` | `acModelCondition_heat` | `Grid/Heat.lean` |
| `eq:rd-compare`, on the grid | `eq_rd_compare` | `eq_rd_compare` | `Grid/Flow.lean` |
| `prop:rd-true`, on the grid | `prop_rd_true` | `prop_rd_true` | `Grid/Flow.lean` |
| `eq:ac-true`, scalar form | `eq_ac_true` | `eq_ac_true` | `AllenCahn/Scalar.lean` |
| `cor:ac-tail`, the case `[a, b] = [1/2, 2]`: the gap is at most `3 e^{-2JT}` | `cor_ac_tail_gap` | `cor_ac_tail_gap` | `AllenCahn/Scalar.lean` |
| the numerical instance stated after `cor:ac-tail`: the gap is less than `6.19e-9` once `JT ≥ 10` | `ac_tail_gap_numeric` | `ac_tail_gap_numeric` | `AllenCahn/Scalar.lean` |
| `thm:ac-zeros` | `thm_ac_zeros` | `thm_ac_zeros` | `AllenCahn/Main.lean` |
| `cor:ac-data`, explicit bound (the paragraph on an explicit constant; blueprint label `lem:lt-ac-data-explicit`) | `cor_ac_data_explicit` | `cor_ac_data_explicit` | `AllenCahn/Main.lean` |
| `cor:ac-data` | `cor_ac_data` | `cor_ac_data` | `AllenCahn/Main.lean` |
| the exact time-`T` map of the grid Allen–Cahn equation satisfies the hypothesis `ACGridFlow` of `thm:ac-zeros` and `cor:ac-data` (blueprint label `lem:lt-ac-grid-flow-instance`) | `acGridFlow` | `acGridFlow` | `AllenCahn/GridFlow.lean` |
| `thm:ac-zeros`, for the exact flow of the grid equation (blueprint label `cor:lt-ac-zeros-true`) | `thm_ac_zeros_gridFlow` | `thm_ac_zeros_gridFlow` | `AllenCahn/GridFlow.lean` |
| `cor:ac-data`, explicit bound, for the exact flow of the grid equation (blueprint label `cor:lt-ac-data-explicit-true`) | `cor_ac_data_explicit_gridFlow` | `cor_ac_data_explicit_gridFlow` | `AllenCahn/GridFlow.lean` |
| `cor:ac-data`, for the exact flow of the grid equation (blueprint label `cor:lt-ac-data-true`) | `cor_ac_data_gridFlow` | `cor_ac_data_gridFlow` | `AllenCahn/GridFlow.lean` |
| `prop:ac-time`, for any bound `D_n` of the distance of `Ŷ_T` to `Y_T` on `I = [1/2, 3/2]` | `prop_ac_time` | `prop_ac_time` | `AllenCahn/Time.lean` |
| `eq:ac-d` | `eq_ac_d` | `eq_ac_d` | `AllenCahn/Time.lean` |
| `eq:ac-radius` | `eq_ac_radius` | `eq_ac_radius` | `AllenCahn/Time.lean` |
| `eq:ac-transient`, for the Picard-type grid model | `eq_ac_transient` | `eq_ac_transient` | `AllenCahn/Time.lean` |
| `eq:time`, as a statement about numbers | `eq_time` | `eq_time` | `AllenCahn/Time.lean` |

The second manuscript is a draft: the labels are those of its source, and its numbering is
not fixed. The rows with an `eq:` label are displays of the draft that are theorems of the
library. A row that gives a *blueprint label* is about a statement that has no label of its
own in the draft (a part or another form of a labelled statement, or a fact that the draft
uses without stating it separately); the blueprint label is the label of the statement in
the blueprint of this repository. The rows "abstract form" are for a true map and a model on
grid functions that preserve order on the box and act on constant states through scalar maps
(`OrderScalarMap`).

In the rows of `eq:fixed-horizon`, `eq:uniform` and `thm:uniform` the fits are random maps on
a probability space of training outcomes. The rows "if the training risk tends to `0` in
probability" have this convergence as a hypothesis; the draft obtains it from `eq:good`, and
the row "with the hypothesis `eq:good` of the draft" has `eq:good`, with `ε_n → 0` in
probability and `ζ_n → 0`, in its place. The row of `eq:tail` is for one fixed map; the
supremum over the horizons `J ≥ N` of the draft is not formed there.

`lem:picard-stability` and `cor:picard-risk` are in the table in part only, and in the
maximum norm: the row of the lemma is its term for two reactions with the same linear part
(the term with the difference of the linear parts is not formalized), and the row of the
corollary is for a finite set of linear parts (the assertion for a bounded set of generators
is not formalized).

The rows of `eq:rd-compare` and `prop:rd-true` are for the equation `u' + A u = F(u)` on a
finite grid with a grid generator `A` (`IsGridGenerator`: nonpositive off-diagonal entries
and zero row sums; by the row of the periodic grid Laplacian, the matrix `A_h` of the draft
is one). The statement of the draft on the torus is not part of them. The time map `gridFlow`
of the grid equation is a total function: the value at time `T` of a solution on `[0, T]`
from the given state if there is one, and the state itself otherwise; part (1) of
`prop:rd-true` says that for `T ≥ 0` and the states of `U₀` (the closed ball of radius `R_in`
about `0`) the solution exists and is unique. The rows of `eq:rd-domination` and of the heat
pair are about the matrices `S_τ = e^{-τA}` and `𝓑_τ = ∫₀^τ e^{-sA} ds` of a grid generator:
they satisfy the hypotheses on `(S_τ, 𝓑_τ)` of the statements on the grid models (`GridPair`,
`ACModelCondition`). The least comparison constant `γ_τ` of the draft is not formed; the
constant of these rows is `∫₀^τ e^{λ s} ds` for an upper bound `λ` of the diagonal entries
of `A`.

In the rows of `thm:ac-zeros` and `cor:ac-data` the model is the Picard-type model on a
finite grid, and the true map enters through the hypothesis `ACGridFlow` (it is odd and
order preserving on the box and acts on constant states as the scalar Allen–Cahn flow at
time `T`). By the row of `acGridFlow`, the exact time-`T` map of the grid equation
`u' + A u = u - u³` with a grid generator `A` satisfies this hypothesis, and the rows "for
the exact flow of the grid equation" are the same statements for that map, without a
hypothesis on the true map. In the rows of `prop:ac-time`, `eq:ac-d`, `eq:ac-radius` and
`eq:ac-transient` the true map enters through `ACGridFlow` in the same way. The prediction
map of `prop:ac-time`, `eq:ac-d` and `eq:ac-radius` is any map with the stated order and
scalar properties, and the one of `eq:ac-transient` is the Picard-type grid model. In
`prop:ac-time` the distance of the scalar maps `Ŷ_T` and `Y_T` on `I = [1/2, 3/2]` is
bounded by an arbitrary number `D_n`; `eq:ac-d` bounds it through the training risk, and
`eq:ac-radius` is `prop:ac-time` with that bound.

### Not included

* Other library declarations about the statements above (parts, special cases and other
  forms):
  * first paper: `lem_picard_error1_geom`, `lem_picard_error2_geom` and their `_eval`,
    `_risk`, `_oracle` forms (Lemmas 4.1 and 4.2 with `M δ^ℓ/(1-δ)` in the place of `M δ^ℓ`
    and without the hypothesis `hsol`); `cor_practical_scaling_i_practicalDepth`,
    `cor_practical_scaling_ii_practicalDepth` (`cor:practical-scaling` with explicit
    constants at the depth `ℓ_n`); `Torus.lem_rademacher_torus_88`,
    `Torus.lem_rademacher_torus_uniform` (other forms of `lem:rademacher-torus`);
    `Torus.thm_F_long_time_fno_of_le`, `Torus.thm_F_long_time_fno_reluClass` (other forms of
    `thm:F:long-time-fno`); the parts of `prop:ass_app` (`prop_ass_app_contraction`,
    `prop_ass_app_init`, `semilinearPicardMap_apply`, ...), of `prop:torus-contraction`
    (`Torus.norm_picardMap_le`, `Torus.dist_picardMap_le`) and of `lem:d-omega-torus`
    (`Torus.lipschitzWith_toParam`, `Torus.paramCoveringNumber_le`,
    `Torus.paramCoveringNumber_ne_top`);
  * second manuscript: `eq_risk_propagation`, `eq_density` (the two displays of
    `thm:finite-risk`, which are both in the row of the theorem), `prop_entry_of_le_mass`,
    `prop_entry_mem_closedBall`, `prop_transfer_lipschitz`, `thm_dyadic_stratified`,
    `thm_dyadic_penalty`, `eq_sample_explicit`, `ac_tail_upper`, `ac_tail_lower` (the two
    halves of `cor:ac-tail`), `ac_tail_gap_numeric_five_hundred`, `eq_ac_both`,
    `eq_ac_zeros`, `ac_zeros_uniform` (the parts of `thm:ac-zeros`) and `eq_ac_direct`;
    `uniform_of_tendsto_risk`, `tendstoInMeasure_risk_of_support_subset`,
    `tendstoInMeasure_risk_of_good` (the steps of `thm:uniform`);
    `GridPair.picardMap_sub_le_of_reaction`, `picardMap_sub_le_of_reaction_box`,
    `picardMap_gridNorm_sub_le_of_reaction` (the reaction part of `lem:picard-stability`
    under the entrywise hypotheses `GridPair`, on an invariant box and in the grid norms
    `‖·‖_{p,h}`); `exists_finset_picard_net`, `cor_picard_risk_gridPair`,
    `cor_picard_risk_box`, `cor_picard_risk_sample` (the net behind `cor:picard-risk` and
    other forms of the corollary); `heat_matrix_test`,
    `acModelCondition_heat_of_matrix_test`, `prop_rd_contract_heat`,
    `prop_rd_contract_box_heat`, `gridPair_gridLaplacian`, `acModelCondition_gridLaplacian`,
    `prop_rd_contract_gridLaplacian` (the matrix test of the draft and `prop:rd-contract`
    for the heat pair of a grid generator, and the statements on the heat pair for the
    periodic grid Laplacian); `IsGridSolution.mild` (a solution of the grid equation
    satisfies the mild equation `eq:mild`), `lipschitzOnWith_gridFlow`;
    `acGridFlow_local_contraction`, `ac_trueRadius_gridFlow`, `eq_ac_both_gridFlow`,
    `eq_ac_zeros_gridFlow`, `ac_zeros_uniform_gridFlow` (the local contraction of the exact
    grid flow, `eq:ac-true` on the grid and the parts of `thm:ac-zeros` for the exact grid
    flow); `ac_transient_of_le`, `ac_transient`, `ac_time_eq_entry`, `ac_time_limsup`,
    `ac_time_limsup_risk` (other forms and consequences of `prop:ac-time` and
    `eq:ac-transient`).
* The statements that go beyond the paper (`NeuralOperator/Extensions/`).
* The displays (`eq:` labels) that are not in the tables, and the helper lemmas (`lem:no-`,
  `lem:tm-`, `lem:tf-`, `lem:torus-`, `lem:fejer-`, `lem:lt-`, `claim:lt-` labels) of the
  two libraries, except the few that are rows of the tables.

A statement of the manuscripts that is not in the tables is not certified by this challenge.

## Maintenance

When a library theorem's statement changes, update the corresponding challenge statement
(never the library to fit the challenge) and regenerate the proof line in `Solution.lean`; the
argument list is the explicit variables of the section that the statement uses (`P`, `τ`,
`ωstar`, `d`), followed by the challenge's explicit binders in order. When a theorem is added,
add its name to `comparator.json` and a row to the tables above, and name every new module
of the import closure in the list at the top of this file and in the header of
`Challenge.lean`. Update `home_page/comparator.html`, then re-run `./script/verify.sh` and
record the result on the certificate page and in the section "Latest verification result".
