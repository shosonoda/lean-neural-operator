# Generalization Error Bounds for Neural Operator

<p align="center"><a href="https://github.com/shosonoda/lean-neural-operator/actions/workflows/ci.yml"><img alt="CI" src="https://img.shields.io/github/actions/workflow/status/shosonoda/lean-neural-operator/ci.yml?branch=main&amp;label=CI&amp;style=flat-square"></a> <a href="https://lean-lang.org/"><img alt="Lean v4.37.0" src="https://img.shields.io/badge/Lean-v4.37.0-0f4c81.svg?style=flat-square"></a> <a href="https://github.com/leanprover-community/mathlib4/tree/v4.37.0"><img alt="Mathlib v4.37.0" src="https://img.shields.io/badge/Mathlib-v4.37.0-0f4c81.svg?style=flat-square"></a> <a href="https://github.com/hanwenzhu/LeanArchitect/tree/v4.37.0"><img alt="LeanArchitect v4.37.0" src="https://img.shields.io/badge/LeanArchitect-v4.37.0-0f4c81.svg?style=flat-square"></a> <a href="https://arxiv.org/abs/2605.10277"><img alt="arXiv 2605.10277" src="https://img.shields.io/badge/arXiv-2605.10277-b31b1b.svg?style=flat-square"></a> <a href="LICENSE"><img alt="Apache 2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue.svg?style=flat-square"></a></p>

NeuralOperator is a **Lean 4** formalization of the paper *Generalization Error Bounds for
Picard-Type Operator Learning in Nonlinear Parabolic PDEs* by Koichi Taniguchi and Sho Sonoda
(NeurIPS 2026; [arXiv:2605.10277](https://arxiv.org/abs/2605.10277)). The statements and labels
are those of the final camera-ready version (December 2026). The paper studies operator learning for
nonlinear parabolic equations whose solution map is the fixed point of a Picard (Duhamel)
iteration. It bounds the population risk of an empirical risk minimizer over the class of
ℓ-step Picard iterates by an implementation error, the truncation error of the iteration, a
Rademacher complexity that does not grow with the depth ℓ, and a confidence term; it extends
the bound to long-time prediction by local rollout and works out the semilinear heat equation
on the torus with a Picard-type Fourier neural operator, including an explicit rate for the
Fourier truncation error on Sobolev balls. The formalization is built on
**Mathlib** and on [FoML](https://github.com/auto-res/lean-rademacher) (Rademacher complexity,
McDiarmid's inequality, Dudley's entropy integral).

The repository also contains `LongTime`, a formalization in progress of a second manuscript
(in preparation) on long-time prediction with learned solution operators, and, in
`NeuralOperator/Extensions/`, [statements that go beyond the paper](#extensions-beyond-the-paper).

**Start with the [Blueprint](https://shosonoda.github.io/lean-neural-operator/blueprint/).**
It is a mathematical guide with definitions, theorem statements, proofs and links to the Lean
code; the [dependency graph](https://shosonoda.github.io/lean-neural-operator/blueprint/dep_graph_document.html)
shows what depends on what, and a [PDF version](https://shosonoda.github.io/lean-neural-operator/blueprint.pdf)
is available. The [Comparator certificate](https://shosonoda.github.io/lean-neural-operator/comparator.html)
records the latest machine check that the paper's theorems are proved from the standard axioms only.

## What is formalized

A statement marked *proved* is proved in Lean without `sorry` and depends only on the standard
axioms `propext`, `Classical.choice` and `Quot.sound` (checked with `#print axioms` and,
independently, by [Comparator](#comparator-certificate)). Labels are the `\label`s of the paper.

| Paper | Content | Lean modules (`NeuralOperator/`) | Status |
| --- | --- | --- | --- |
| Sec. 3–4, `ass:contraction` | Abstract Picard system, ℓ-step Picard class, risks, block samples, Rademacher complexity | `Setting/Picard`, `Setting/Risk`, `Setting/Rademacher`, `Setting/Entropy` | definitions |
| `prop:LWP` | Well-posedness: the Picard iterates converge to the unique fixed point at a geometric rate | `Picard/WellPosed` | proved |
| `lem:picard_error1`, `lem:picard_error2` (Lemmas 4.1, 4.2) | Truncation error `M δ^ℓ` of the ℓ-step Picard model, with and without finite observation | `Picard/Truncation` | proved |
| `rem:uniform-deviation` (Remark D.1) | Uniform deviation of the block-wise empirical risk, with explicit constants and in the form of the paper | `Generalization/UniformDeviation` | proved |
| `thm:generalization` (Theorem 5.1) | Generalization error bound: one event of probability at least `1 − ζ` on which parts (i) and (ii) hold for all implementation maps; each part also separately, with explicit constants and in the form of the paper | `Generalization/Main` | proved |
| "A more explicit form", `cor:practical-scaling` (Corollary 5.3) | Entropy-integral form of the bound and the practical scaling of depth and observation size | `Generalization/Entropy`, `Generalization/Scaling` | proved |
| Existence of empirical risk minimizers (assumed in Appendix D, proved in Appendix F.5 for the torus) | For a compact parameter space the empirical risk of the Picard class attains its minimum, with and without finite observation | `Generalization/ERM` | proved |
| `thm:blockwise-long-time` (Theorem 6.1) | Long-time prediction by local rollout | `Setting/Rollout`, `Rollout/Blockwise` | proved |
| `prop:ass_app` (Proposition B.1), Remark B.2 | Semilinear equations satisfy the Picard assumption; choice of a common local time | `Picard/Semilinear` | proved |
| `key_para`, `prop:torus-contraction`, `lem:d-omega-torus` | Semilinear heat equation on the torus: heat semigroup, contraction, Lipschitz dependence on the nonlinearity | `Torus/Defs`, `Torus/Contraction` | proved |
| `def:F:picard-type-fno`, `thm:F:implementation-error-restated`, `lem:rademacher-torus` (Lemma 7.3), `thm:torus-fno-generalization` (Theorem 7.4) | Picard-type Fourier neural operator: implementation error on a compact set of initial data, Rademacher complexity, existence of empirical risk minimizers, and the generalization bound on one event for all Fourier cutoffs, all tolerances and all choices of ReLU networks | `Torus/FNO`, `Torus/Implementation`, `Torus/Rademacher`, `Torus/Generalization` | proved |
| `prop:F:fourier-rate` (Proposition F.6), `thm:torus-implementation-error` (Theorem 7.2) | Explicit Fourier truncation rate `a_N(ℓ) ≤ C N^{-γ}` on a Sobolev ball of initial data, and the implementation error theorem with this rate | `Torus/SobolevData`, `Torus/FourierRate` | proved |
| `cor:F:parameter-scaling` (Corollary F.10) | Parameter choices (depth, network size, Fourier cutoff, sample size) for a prescribed risk | `Torus/ParameterScaling` | proved |
| `thm:F:long-time-fno` (Theorem F.12), `rem:F:oracle-long-time-local-error` (Remark F.13) | Long-time rollout of the Picard-type Fourier neural operator; a Hölder ball as a common compact set that contains all rollout states, with the rate `a_{N,K}(ℓ) ≤ C_γ N^{-γ}` on it | `Torus/RolloutDefs`, `Torus/Rollout`, `Torus/HolderData`, `Torus/RolloutHolder` | proved |

General-purpose material that belongs upstream is kept apart from the project's own modules:
`ToMathlib/` (perturbation of contracting iterations, contractions on closed balls, the Duhamel
operator of a bounded strongly continuous family, the heat kernel, the heat semigroup and the
Fejér kernel on the torus, the rate of Fejér approximation of Hölder functions, Sobolev balls on
the torus (Hölder embedding, compactness in the space of continuous functions), Hölder smoothing
by the heat semigroup, compactness of Hölder balls and Hölder bounds of mild solutions, piecewise
affine interpolation, the metric entropy of a Lipschitz class, Khintchine's lower bound, a
Bernoulli tail bound, sample counts of sets of positive probability, Minkowski-type inequalities
for square roots of integrals of squares, the Schur test for matrices, entrywise nonnegativity
of exponentials of matrices with nonpositive off-diagonal entries, cooperative differential
inequalities and global solutions of clamped vector fields, finite nets of bounded Lipschitz
functions on an interval) and `ToFoML/` (Maurer's vector contraction inequality with the
constant √3, and block samples as single samples).

The second manuscript (`LongTime/`, a draft: its statements may still change) is formalized
for a spatially discretized equation (a grid); the continuous equation on the torus is not
formalized. Proved so far:

- error propagation along a rollout, the local and refined bounds, the late-time and direct
  statistical bounds, the order-limit theorem and the Picard-grid results (`prop:propagation`,
  `thm:local`, `rem:known`, `prop:refined`, `lem:ball`, `thm:late`, `cor:power`, `thm:direct`,
  `thm:order-limit`, `cor:ac-tail`, `prop:fno-equivalence`, `prop:rd-order`, `lem:rd-sign`,
  `lem:stage-box`);
- risk at a finite horizon, entry into the local region and transfer between input laws
  (`thm:finite-risk`, `eq:miss`, `prop:entry`, `prop:transfer`), the finite-sample bound from
  uniform covers (`thm:dyadic`, `eq:penalty`, `eq:sample`), order and risk (`thm:order-risk`,
  `prop:several`), the contraction bound of the learned map on a grid (`prop:rd-contract`);
- the explicit scalar Allen–Cahn flow: `eq:ac-true`, the sentence of `cor:ac-tail` on the
  interval `[1/2, 2]` (the gap is at most `3 e^{-2JT}`) and its numerical instance;
- the Allen–Cahn example on a grid: entry and limiting error (`thm:ac-zeros`, `eq:ac-both`,
  `eq:ac-zeros`, `eq:ac-entry`) and the bound for larger test amplitudes (`cor:ac-data`,
  `eq:ac-direct`, with an explicit constant). The model conditions are stated as a structure
  (`ACModelCondition`: a finite Lipschitz bound of the signed reaction on `[a, b]` that passes the
  entrywise matrix test, `M, K ≥ 1`). The true map is any map that is odd and order preserving
  on the box and acts as the scalar Allen–Cahn flow on constants (`ACGridFlow`); the exact
  time-`T` map of the grid equation is such a map (`acGridFlow`), and the two theorems are
  restated for it (`thm_ac_zeros_gridFlow`, `cor_ac_data_gridFlow`). The probability statement
  of `cor:ac-data` is one measurable event of the input sample on which the bound holds for
  both signs and all models;
- the heat semigroup of a grid generator (a matrix with nonpositive off-diagonal entries and
  zero row sums; the periodic discrete Laplacian is one) and the true flow of the grid
  reaction–diffusion equation `u' + A u = F(u)`: global existence and uniqueness, order
  preservation, invariant boxes, comparison with the scalar flow, the limit of the radius and
  the local contraction (`prop:rd-true` on the grid, `eq:rd-compare`, `eq:rd-domination`);
- convergence of the risk uniformly in the horizon (`thm:uniform`, `eq:uniform`,
  `eq:fixed-horizon`, `eq:tail`); the one-step generalization bound for Picard models with a
  finite set of linear parts (`cor:picard-risk`, with the reaction part of
  `lem:picard-stability`); the time outside the sampled interval in the Allen–Cahn example
  (`prop:ac-time`, `eq:ac-d`, `eq:ac-radius`, `eq:ac-transient`, `eq:time`).

Not formalized: the continuous equation on the torus, and the part of `cor:picard-risk` for an
infinite set of linear parts that is bounded in operator norm (with the term of
`lem:picard-stability` for two different linear parts).

### Deviations from the printed manuscript

The Lean statements follow the paper as closely as possible. Where a statement needed a
hypothesis the paper leaves implicit, or an explicit constant, the Lean statement is the
corrected one. Each blueprint node states its hypotheses in full; consult it when reusing a
result.

- **Constants are explicit.** Each part of `thm:generalization` alone reads
  `16·M·R̂ + 16·M²·√(log(4/ζ)/(2n)) + η` and `rem:uniform-deviation`
  `16·M·R̂ + 12·M²·√(log(4/ζ)/(2n))`, where the paper writes a universal constant `C` and
  `√(log(2/ζ)/n)`. The form of the paper is proved as a corollary: with `C = 16` for each part
  (`thm_generalization_i_paper` and its companions; `log(4/ζ)/2 ≤ log(2/ζ)` for `ζ ≤ 1`) and
  with `C = 20` for both parts on one event (`thm_generalization`). The entropy-integral form
  has the constant 12 (Dudley), and 192 = 16·12 in `cor:practical-scaling`.
- **Probability statements** have the form "there is a measurable event of probability at least
  `1 − ζ` on which, for every implementation map and every `η`-approximate empirical risk
  minimizer of that sample, the bound holds". The event is defined by the uniform deviation of
  the abstract class and does not depend on the implementation; neither the existence nor a
  measurable selection of a minimizer is assumed (on the torus the existence is proved, and
  the bound is also stated for exact minimizers). Separability of the parameter space is
  assumed, so that suprema over the class are measurable.
- **The truncation bound `M δ^ℓ`** of `lem:picard_error1` and `lem:picard_error2` compares the
  iterate with the fixed point directly and needs the solution to lie within `M` of the base
  point. In the abstract setting this is a hypothesis; in the setting of the paper (functions
  with values in `[−M, M]`) it always holds. The a posteriori form with `M δ^ℓ/(1 − δ)`, which
  needs no such hypothesis, is kept (`lem_picard_error1_geom`, `lem_picard_error2_geom`).
- **Classes are indexed by parameters**, not by functions: the map from a parameter to its
  ℓ-step iterate need not be injective, so `embed` is a map on parameters.
- **The loss** is the plain squared loss on functions with values in `[−M, M]`; there it equals
  the clipped loss of the paper (`clippedSqLoss_eq_sqLoss`).
- **`lem:picard_error2` and part (ii)** are stated for a fixed reconstruction map; the form with
  the infimum over reconstruction maps is a corollary under integrability hypotheses.
- **The entropy integral over parameters and reconstruction maps**, which the paper does not
  define, is taken with respect to the product distance
  `d_Ω + C_S · sup‖E(a) − E'(a)‖`.
- **`thm:blockwise-long-time`** assumes that the admissible set is measurable with positive
  probability and that the learned operator maps into the bounded class; the local error may be
  any upper bound.
- **`prop:ass_app`** is stated for a family of operators on `C(X)`, `X` a compact space, that is
  uniformly bounded and strongly continuous on `[0, T]`; the semigroup law is not used. The paper
  assumes a `C₀`-semigroup on `C_b(D)`; for its examples the space on which the semigroup is
  strongly continuous is a space of continuous functions on a compact set (the torus, or the
  closure of the domain with the boundary condition), which is the form used here.
- **The torus** is Mathlib's `UnitAddTorus (Fin d)` (period 1), and the heat semigroup is given
  by its Fourier multiplier `exp(−t|ξ|²)`, that is, the paper's `e^{tΔ}` in the variable
  `y = x / 2π`. The semigroup is defined as the identity for `t ≤ 0`. The nonlinearities are
  elements of `C([−M, M])`, extended by clamping. `0 ≤ R` and `0 ≤ T` are assumed explicitly.
- **The Picard-type Fourier neural operator.** The size of a ReLU network is the width of one
  hidden layer, and then `H(ρ_F) ≤ 3(1 + ML/η)`. The Fourier truncation error `a_N(ℓ)` is measured
  with the exact nonlinearity, so it does not depend on `η`. In
  `thm:F:implementation-error-restated`, `lem:rademacher-torus` and `thm:torus-fno-generalization`,
  `U₀` is any compact subset of `U_{0,R}` carrying the initial-data distribution. The constants
  are explicit: `24√(12 log 3) ≤ 88` in `lem:rademacher-torus`, and `16·24√(12 log 3) ≤ 1408` and
  `16·M²·√(log(4/ζ)/(2n))` in `thm:torus-fno-generalization`, whose target is the solution
  operator of some `F⋆` in the class. In `thm:torus-fno-generalization` the event is chosen
  before the Fourier cutoff `N`, the tolerance `η` and the networks: on it the bound holds for
  every family of one-hidden-layer ReLU networks, of any width, that approximates the
  nonlinearities within `η`; the size condition of the paper is not needed for the bound.
- **Remark F.13.** The common compact set is the Hölder ball
  `K = {v ∈ U_{0,R} : [v]_{C^{0,γ}} ≤ B}` with the Hölder seminorm of the unit torus and the
  sup-norm distance; `B` and the constant of the rate are explicit and depend on this
  normalization. The inclusion of the rollout states in `K` is proved for every network of the
  class, every cutoff and depth and every block index.
- **The Fourier truncation rate.** In `prop:F:fourier-rate`, `thm:torus-implementation-error` and
  `cor:F:parameter-scaling`, `U₀` is a Sobolev ball: the set of `u₀ ∈ U_{0,R}` with
  `∑_ξ (1 + |ξ|²)^{s₀} |û₀(ξ)|² ≤ R₀²`, with the Fourier coefficients of the unit torus (the
  paper does not fix the normalization of the `H^{s₀}` norm; another normalization changes `R₀`
  and the constant by a factor). The rate is proved in the form `(N + 1)^{-γ}` for every `N ≥ 0`
  and in the form `N^{-γ}` of the paper for `N ≥ 1` (at `N = 0` the paper's right-hand side is
  not defined). The constant `C_{γ,d,s₀}` is explicit.
- **Guarded definitions.** Lean's integral and supremum return 0 on non-integrable functions and
  unbounded families; statements carry integrability and boundedness hypotheses where needed.

## Extensions beyond the paper

`NeuralOperator/Extensions/` contains statements that go beyond the paper: weaker
hypotheses, stronger conclusions, or examples showing that a bound cannot be improved.
The paper's theorems do not depend on them; several of them contain a paper statement as a
special case, and the modules derive it. They are proved in the same sense as the statements
above (no `sorry`, standard axioms only) and have their own chapter in the blueprint; they are
not part of the Comparator challenge, which lists the paper's statements.

- **`TruncationOptimality`** (Lemmas 4.1 and 4.2). The truncation bound `M δ^ℓ` of Lemma 4.1
  is attained (`exists_picardSystem_truncation_eq`), and without the hypothesis that the
  solutions stay in the `M`-ball the weaker bound `M δ^ℓ/(1-δ)` is attained
  (`exists_picardSystem_truncation_eq_paper`). Lemma 4.2 holds with the factor
  `C_S (1-δ^ℓ)/(1-δ)` on the reconstruction term (`lem_picard_error2_geomFactor`). For
  semilinear classes the truncation error is also at most `C ‖u₀‖ δ^ℓ/(1-δ)`
  (`semilinear_truncation_error_le_init`).
- **`Agnostic`** (Theorems 5.1 and 7.4). The generalization bounds without realizability:
  for any bounded measurable target the truncation term is replaced by the best risk in the
  Picard class (`thm_generalization_agnostic_i`, `thm_generalization_agnostic_ii`,
  `Torus.thm_torus_fno_generalization_agnostic`), also for exact empirical risk minimizers
  (`thm_generalization_agnostic_i_erm`, `Torus.thm_torus_fno_generalization_erm`); the best
  risk is attained on a compact parameter space (`exists_risk_minimizer_picard`).
- **`TightSupport`** (Theorems 7.2 and 7.4). The law of the initial data need not be
  concentrated on a compact set: the bounds hold for every Borel probability measure on
  `U_{0,R}`, with a Fourier truncation error of the law that tends to zero by tightness
  (`Torus.implError_fno_le_tight`, `Torus.thm_torus_fno_generalization_tight`,
  `Torus.thm_torus_fno_generalization_tight_realizable`).
- **`SemilinearRademacher`** (Lemma 7.3). The Rademacher bound for every semilinear equation
  on `C(X)`, `X` compact, whose linear part is a bounded strongly continuous family, not only
  the heat equation on the torus (`thm_semilinear_rademacher`, `empRademacher_lipClass_le`).
- **`SemilinearTruncation`** (Remark F.3 and Theorem 7.2). The implementation error for any
  stable and consistent approximation of the linear part, not only the Fejér truncation of
  the heat semigroup (`thm_semilinear_no_clipping`, `tendsto_truncError`,
  `thm_semilinear_implementation_error`).
- **`RolloutCompact`** (Remark F.13). For any compact set of initial data, without Sobolev
  regularity, all rollout states of the Picard-type FNO lie in one compact set, and this
  compactness is necessary (`Torus.exists_isCompact_rolloutStates_fno`,
  `Torus.exists_isCompact_rolloutStates_fno_iff`,
  `Torus.rem_F_oracle_long_time_local_error_compact`).

The names starting with `thm_semilinear_` and `empRademacher_lipClass_le` are in the namespace
`NeuralOperator.Extensions`; the others in `NeuralOperator` or `NeuralOperator.Torus`.

## Building the Lean project

The project uses Lean `v4.37.0` (`lean-toolchain`). Mathlib, FoML and LeanArchitect are pinned in
`lakefile.toml` and `lake-manifest.json` to the revisions shown in the badges above.

Install Lean with [elan](https://github.com/leanprover/elan), then run:

```bash
git clone https://github.com/shosonoda/lean-neural-operator.git
cd lean-neural-operator
lake exe cache get   # Mathlib build cache
lake build
```

To inspect a statement interactively, open the clone in VS Code with the Lean 4 extension and
create a scratch file, for example:

```lean
import NeuralOperator.Generalization.Main

#check @NeuralOperator.thm_generalization_i
#print axioms NeuralOperator.thm_generalization_i
```

## Blueprint

The blueprint is generated from the Lean sources: every declaration carrying a
[LeanArchitect](https://github.com/hanwenzhu/LeanArchitect) `@[blueprint]` annotation becomes a
node, with its LaTeX statement and proof sketch taken from the annotation and the `\uses`
dependencies inferred from the constants occurring in the statement and proof.

```bash
lake build :blueprint            # extract the LaTeX into .lake/build/blueprint/
pip install -r requirements.txt  # leanblueprint (needs graphviz and pygraphviz)
leanblueprint web                # blueprint/web/
leanblueprint pdf                # blueprint/print/print.pdf (needs TeX Live)
lake exe checkdecls blueprint/lean_decls
```

`./script/generate.sh` runs all of the above (`--no-pdf` skips the PDF, `--serve` starts a local
server) and assembles the project page in `site/`. `blueprint/src/content.tex` holds the chapter
structure and pulls in the extracted nodes with `\inputleanmodule{...}`.

## Comparator certificate

`lake comparator` (the [Comparator](https://github.com/leanprover/comparator) judge, part of
Lean since 4.35) certifies that the paper's theorems are proved from the standard axioms
only. The repository contains:

- `comparator/Challenge.lean`: the results of the paper (one or several theorems per paper
  label), each stated with the proof replaced by `sorry`. It imports only the modules needed to
  state them: the definition modules, and a few modules that mix definitions with lemmas (they
  are listed at the top of the file);
- `comparator/Solution.lean`: the same statements proved by the corresponding library theorems;
- `comparator.json`: the theorem names and the permitted axioms `propext`, `Quot.sound`,
  `Classical.choice`;
- `comparator/README.md`: the mapping paper label -> challenge theorem -> library declaration.

It checks that each listed theorem has, in `Solution`, exactly the statement given in
`Challenge` (every constant occurring in the statement is identical in both environments), that
its proof uses only the permitted axioms, and that Lean's kernel accepts the exported solution.
`lake check` additionally exports the whole library and replays it through the kernel, failing
on any `sorry` or non-standard axiom. Both ship with the Lean toolchain; they build and export
the judged code inside a [bubblewrap](https://github.com/containers/bubblewrap) sandbox, so
they run on Linux (`sudo apt-get install bubblewrap`):

```bash
lake comparator   # exit code 0: every theorem of comparator.json is accepted
lake check        # whole library: kernel replay, standard axioms only (replays Mathlib: slow)
./script/verify.sh [--paranoid]   # lake build, leanchecker, lake check and lake comparator
```

`--paranoid` also runs the independent checkers bundled with Lean (`lean4lean`, `nanoda`,
`con-leche`, `con-ron`, `leanchecker-paranoid`). On macOS, `./script/verify.sh --local` runs
the part that needs no sandbox (build with the kernel and `leanchecker` replay). The latest
result is recorded on the
[Comparator certificate page](https://shosonoda.github.io/lean-neural-operator/comparator.html).

## Repository layout

- `NeuralOperator/`: the formalization of the paper (`Setting/` definitions, `Picard/`,
  `Generalization/`, `Rollout/`, `Torus/`, the upstream material in `ToMathlib/`, `ToFoML/`,
  and the statements beyond the paper in `Extensions/`)
- `LongTime/`: the second manuscript (in progress)
- `blueprint/src/`: leanblueprint sources (`content.tex`, `web.tex`, `print.tex`, macros)
- `comparator/`, `comparator.json`: Comparator challenge and solution, and the configuration
  of `lake comparator`
- `home_page/`: the static project page
- `script/`: `generate.sh` (blueprint and site), `verify.sh` and `comparator.sh` (verification),
  `fast.sh` (development loop without the kernel, checked by nano-lean with the settings of
  `nano-lean.toml`; not a verification)
- `.github/workflows/`: CI (build, blueprint extraction, `checkdecls`), verification
  (`verify.yml`, started by hand) and GitHub Pages deployment

## Citation

```bibtex
@article{taniguchi2026picard,
  title   = {Generalization Error Bounds for Picard-Type Operator Learning in Nonlinear Parabolic PDEs},
  author  = {Koichi Taniguchi and Sho Sonoda},
  journal = {arXiv preprint arXiv:2605.10277},
  year    = {2026},
  url     = {https://arxiv.org/abs/2605.10277}
}
```

## License

Apache-2.0; see [LICENSE](LICENSE).
