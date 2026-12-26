# Comparator certificate

This directory holds a challenge/solution pair for `lake comparator` (the
[Comparator](https://github.com/leanprover/comparator) judge, part of Lean since 4.35)
certifying that the theorems listed below are proved in the libraries `NeuralOperator`
(first paper) and `LongTime` (second manuscript, a draft) from the standard axioms only.

* `Challenge.lean` states the theorems (in `namespace NeuralOperator.Challenge` for the first
  paper and in `namespace LongTime.Challenge` for the second manuscript) with the proofs
  replaced by `sorry`. Everything in the import closure of the challenge is the trusted
  "vocabulary" of the certificate. The challenge imports `Mathlib` and the modules of this
  repository that are needed to *state* the theorems, and no root module (`NeuralOperator`,
  `LongTime`):
  * the definition modules `NeuralOperator.Setting.Picard`, `.Risk`, `.Rademacher`,
    `.Rollout`, `.Entropy`, `NeuralOperator.Torus.Defs`, `NeuralOperator.Torus.FNO`,
    `NeuralOperator.Torus.RolloutDefs`, `LongTime.Setting.Rollout` and
    `LongTime.PicardGrid.Defs`;
  * `NeuralOperator.Picard.Semilinear`, a theorem module, because the hypothesis
    `IsSemilinearClass` of `prop:ass_app` is defined there. Its imports
    `NeuralOperator.Picard.WellPosed`, `NeuralOperator.Picard.Covering`,
    `NeuralOperator.ToMathlib.ContractingIterate` and
    `NeuralOperator.ToMathlib.DuhamelOperator` come with it;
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
  * `NeuralOperator.Torus.SobolevData`, which defines the Sobolev ball of initial data
    `Torus.sobolevData` and the constant `Torus.fourierRateConst` of `prop:F:fourier-rate`
    (with a few lemmas about them). It brings four general-purpose modules that contain
    definitions and theorems: `NeuralOperator.ToMathlib.TorusSobolev`
    (`UnitAddTorus.sobolevBall`, `sobolevHolderConst`), `NeuralOperator.ToMathlib.FejerHolder`
    (`fejerMomentConst`), `NeuralOperator.ToMathlib.TorusHeatSmoothing` (`heatHolderConst`)
    and `NeuralOperator.ToMathlib.TorusHolder`.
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

2026-12-26, commit `dcfd1fe` of the development repository (clean checkout), Lean `v4.37.0`,
Mathlib `v4.37.0`, on Linux (aarch64, Ubuntu 24.04) with the bubblewrap sandbox: all four
steps of `./script/verify.sh` passed.

```
==> Verification summary
  date                2026-12-26
  commit              dcfd1fe
  toolchain           Lean v4.37.0
  sandbox             bwrap
  1. lake build       ok (3 s); declarations using `sorry`: 0
  2. leanchecker      ok (20 s)
  3. lake check       ok (2602 s)
  4. lake comparator  ok (114 s)
==> Every requested step passed.
```

`lake comparator` judged the 60 theorems of `comparator.json` (45 of the first paper, 15 of
the second manuscript); `lake check` replayed the two libraries and everything they import
through the kernel and found only the three standard axioms and no `sorry`. `--paranoid`
(the additional external checkers) was not run.

## Mapping: paper label → challenge theorem → library theorem

A paper label that is formalized by several library theorems (parts of the statement, or the
form proved first and the form of the paper) has one row per theorem.

### First paper (library `NeuralOperator`)

| Paper label | `NeuralOperator.Challenge.` | Library theorem (`NeuralOperator.`) | Source file (`NeuralOperator/`) |
|---|---|---|---|
| `prop:LWP` (i) | `prop_LWP_i` | `prop_LWP_i` | `Picard/WellPosed.lean` |
| `prop:LWP` (ii) | `prop_LWP_ii` | `prop_LWP_ii` | `Picard/WellPosed.lean` |
| `lem:picard_error1`, pointwise part (state space) | `lem_picard_error1` | `lem_picard_error1` | `Picard/Truncation.lean` |
| `lem:picard_error1`, pointwise part (query points) | `lem_picard_error1_eval` | `lem_picard_error1_eval` | `Picard/Truncation.lean` |
| `lem:picard_error1`, oracle part (true parameter) | `lem_picard_error1_risk` | `lem_picard_error1_risk` | `Picard/Truncation.lean` |
| `lem:picard_error1`, oracle part (infimum) | `lem_picard_error1_oracle` | `lem_picard_error1_oracle` | `Picard/Truncation.lean` |
| `lem:picard_error2`, pointwise part (state space) | `lem_picard_error2` | `lem_picard_error2` | `Picard/Truncation.lean` |
| `lem:picard_error2`, pointwise part (query points) | `lem_picard_error2_eval` | `lem_picard_error2_eval` | `Picard/Truncation.lean` |
| `lem:picard_error2`, oracle part (fixed reconstruction map) | `lem_picard_error2_risk` | `lem_picard_error2_risk` | `Picard/Truncation.lean` |
| `lem:picard_error2`, oracle part (infimum, `ε_rec²(m)`) | `lem_picard_error2_oracle` | `lem_picard_error2_oracle` | `Picard/Truncation.lean` |
| `rem:uniform-deviation`, explicit constants | `rem_uniform_deviation` | `rem_uniform_deviation` | `Generalization/UniformDeviation.lean` |
| `rem:uniform-deviation`, form of the paper (`C = 16`, `√(log(2/ζ)/n)`) | `rem_uniform_deviation_paper` | `rem_uniform_deviation_paper` | `Generalization/UniformDeviation.lean` |
| `thm:generalization` (i), explicit constants | `thm_generalization_i` | `thm_generalization_i` | `Generalization/Main.lean` |
| `thm:generalization` (ii), fixed reconstruction map | `thm_generalization_ii` | `thm_generalization_ii` | `Generalization/Main.lean` |
| `thm:generalization` (ii), with `ε_rec²(m)` | `thm_generalization_ii_rec` | `thm_generalization_ii_rec` | `Generalization/Main.lean` |
| `thm:generalization` (i), form of the paper (`C = 16`, `√(log(2/ζ)/n)`) | `thm_generalization_i_paper` | `thm_generalization_i_paper` | `Generalization/Main.lean` |
| `thm:generalization` (ii), fixed reconstruction map, form of the paper | `thm_generalization_ii_paper` | `thm_generalization_ii_paper` | `Generalization/Main.lean` |
| `thm:generalization` (ii), with `ε_rec²(m)`, form of the paper | `thm_generalization_ii_rec_paper` | `thm_generalization_ii_rec_paper` | `Generalization/Main.lean` |
| `thm:generalization` (i), entropy form | `thm_generalization_i_entropy` | `thm_generalization_i_entropy` | `Generalization/Scaling.lean` |
| `thm:generalization` (ii), entropy form | `thm_generalization_ii_entropy` | `thm_generalization_ii_entropy` | `Generalization/Scaling.lean` |
| `cor:practical-scaling`, full information | `cor_practical_scaling_i` | `cor_practical_scaling_i` | `Generalization/Scaling.lean` |
| `cor:practical-scaling`, finite observations | `cor_practical_scaling_ii` | `cor_practical_scaling_ii` | `Generalization/Scaling.lean` |
| `cor:practical-scaling`, full information, form of the paper | `cor_practical_scaling_i_paper` | `cor_practical_scaling_i_paper` | `Generalization/Scaling.lean` |
| `cor:practical-scaling`, finite observations, form of the paper | `cor_practical_scaling_ii_paper` | `cor_practical_scaling_ii_paper` | `Generalization/Scaling.lean` |
| `thm:blockwise-long-time`, any bound `ε` of the local errors | `thm_blockwise_long_time` | `thm_blockwise_long_time` | `Rollout/Blockwise.lean` |
| `thm:blockwise-long-time`, with `ε_loc^{[κ]}` | `thm_blockwise_long_time_localError` | `thm_blockwise_long_time_localError` | `Rollout/Blockwise.lean` |
| `prop:ass_app` | `prop_ass_app` | `prop_ass_app` | `Picard/Semilinear.lean` |
| Remark B.2 (choice of a common local time) | `rem_common_local_time` | `rem_common_local_time` | `Picard/Semilinear.lean` |
| equation `picard-torus`: the nonlinear term is the pointwise composition | `superposition_extend_apply` | `Torus.superposition_extend_apply` | `Torus/Contraction.lean` |
| equation `picard-torus`: Duhamel form of the torus Picard map | `picardMap_apply` | `Torus.picardMap_apply` | `Torus/Contraction.lean` |
| `prop:torus-contraction` | `prop_torus_contraction` | `Torus.prop_torus_contraction` | `Torus/Contraction.lean` |
| torus Picard system: its maps are the torus Picard maps | `picardSystem_T` | `Torus.picardSystem_T` | `Torus/Contraction.lean` |
| `lem:d-omega-torus` | `lem_d_omega_torus` | `Torus.lem_d_omega_torus` | `Torus/Contraction.lean` |
| equation `eq:F:approx-picard-map`: the nonlinear term is the pointwise composition | `superposition_nonlin_apply` | `Torus.superposition_nonlin_apply` | `Torus/Implementation.lean` |
| equation `eq:F:approx-picard-map`: form of the approximate Picard map | `approxPicardMap_apply` | `Torus.approxPicardMap_apply` | `Torus/Implementation.lean` |
| `thm:F:implementation-error-restated` (`thm:torus-implementation-error` without the rate, any compact `U₀`) | `thm_torus_implementation_error` | `Torus.thm_torus_implementation_error` | `Torus/Implementation.lean` |
| `prop:F:fourier-rate`, with `(N+1)^{-γ}`, all `N` | `prop_F_fourier_rate` | `Torus.prop_F_fourier_rate` | `Torus/FourierRate.lean` |
| `prop:F:fourier-rate`, with `N^{-γ}`, `N ≥ 1` | `prop_F_fourier_rate_of_pos` | `Torus.prop_F_fourier_rate_of_pos` | `Torus/FourierRate.lean` |
| `thm:torus-implementation-error` (with the rate, `U₀` a Sobolev ball) | `thm_torus_implementation_error_sobolev` | `Torus.thm_torus_implementation_error_sobolev` | `Torus/FourierRate.lean` |
| `lem:rademacher-torus` | `lem_rademacher_torus` | `Torus.lem_rademacher_torus` | `Torus/Rademacher.lean` |
| `thm:torus-fno-generalization`, explicit constants | `thm_torus_fno_generalization` | `Torus.thm_torus_fno_generalization` | `Torus/Generalization.lean` |
| `thm:torus-fno-generalization`, form of the paper (`C = 1408`, `√(log(2/ζ)/n)`) | `thm_torus_fno_generalization_paper` | `Torus.thm_torus_fno_generalization_paper` | `Torus/Generalization.lean` |
| `cor:F:parameter-scaling` | `cor_F_parameter_scaling` | `Torus.cor_F_parameter_scaling` | `Torus/ParameterScaling.lean` |
| `thm:F:long-time-fno` | `thm_F_long_time_fno` | `Torus.thm_F_long_time_fno` | `Torus/Rollout.lean` |
| `rem:F:oracle-long-time-local-error` | `rem_F_oracle_long_time_local_error` | `Torus.rem_F_oracle_long_time_local_error` | `Torus/Rollout.lean` |

The rows that name an equation instead of a statement certify that the total definitions of
the torus section mean what the paper means. Those next to `prop:torus-contraction` and
`lem:d-omega-torus` certify that the total definitions used in these two statements mean what the paper means:
`Torus.picardMap` (a Picard map restricted to a ball, which returns its argument if the map
leaves the ball) has the Duhamel form of equation `picard-torus`, and the guarded definition
`Torus.picardSystem` (constant maps if the torus maps were not a Picard family) consists of
the torus Picard maps. Those next to `thm:F:implementation-error-restated` do the same for the
approximate Picard map `Torus.approxPicardMap` of the Picard-type FNO.

The labels and the numbering are those of the camera-ready version of the paper. The rows
"form of the paper" have one numerical constant in the place of the paper's universal
constant `C` and the confidence term `√(log(2/ζ)/n)`; the rows "explicit constants" have the
sharper term `√(log(4/ζ)/(2n))`. In the rows of `prop:F:fourier-rate`,
`thm:torus-implementation-error` and `cor:F:parameter-scaling` the set `U₀` is the Sobolev
ball `Torus.sobolevData` (the paper's `U₀`, in the normalization of the unit torus), and
`a_N(ℓ)` is `Torus.fourierError`, the Fourier truncation error measured with the exact
nonlinearity.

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
| `thm:late` | `thm_late` | `thm_late` | `Stat/Late.lean` |
| `rem:known`, limiting test risk | `rem_known_late` | `rem_known_late` | `Stat/Late.lean` |
| `cor:power` | `cor_power` | `cor_power` | `Stat/Late.lean` |
| `thm:direct` | `thm_direct` | `thm_direct` | `Stat/Direct.lean` |
| `thm:order-limit` | `thm_order_limit` | `thm_order_limit` | `Order/Limit.lean` |
| `cor:ac-tail` (upper bound and the two-sided bound of the gap) | `cor_ac_tail` | `cor_ac_tail` | `Order/Limit.lean` |
| `prop:fno-equivalence` | `prop_fno_equivalence` | `prop_fno_equivalence` | `PicardGrid/Equivalence.lean` |
| `prop:rd-order` | `prop_rd_order` | `prop_rd_order` | `PicardGrid/Order.lean` |
| `lem:rd-sign` | `lem_rd_sign` | `lem_rd_sign` | `PicardGrid/Order.lean` |
| `lem:stage-box` | `lem_stage_box` | `lem_stage_box` | `PicardGrid/Order.lean` |

### Not included

* Other library declarations that carry one of the labels above (parts and special cases):
  `cor_practical_scaling_i_practicalDepth`, `cor_practical_scaling_ii_practicalDepth`
  (`cor:practical-scaling` with the depth `ℓ_n`); `ac_tail_upper`, `ac_tail_lower` (the two
  halves of `cor:ac-tail`); the parts of `prop:ass_app`
  (`prop_ass_app_contraction`, `prop_ass_app_init`, `semilinearPicardMap_apply`, ...), of
  `prop:torus-contraction` (`Torus.norm_picardMap_le`, `Torus.dist_picardMap_le`) and of
  `lem:d-omega-torus` (`Torus.lipschitzWith_toParam`, `Torus.paramCoveringNumber_le`,
  `Torus.paramCoveringNumber_ne_top`).
* Displays (`eq:` labels) and helper lemmas (`lem:no-`, `lem:tm-`, `lem:tf-`, `claim:lt-`
  labels) of the two libraries.

A statement of the manuscripts that is not in the tables is not certified by this challenge.

## Maintenance

When a library theorem's statement changes, update the corresponding challenge statement
(never the library to fit the challenge) and regenerate the proof line in `Solution.lean`; the
argument list is the explicit variables of the section that the statement uses (`P`, `τ`,
`ωstar`, `d`), followed by the challenge's explicit binders in order. Add the new theorem name
to `comparator.json`, update the table above and `home_page/comparator.html`, then re-run
`./script/verify.sh` and record the result on the certificate page.
