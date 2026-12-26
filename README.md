# Generalization Error Bounds for Neural Operator

<p align="center"><a href="https://github.com/shosonoda/lean-neural-operator/actions/workflows/ci.yml"><img alt="CI" src="https://img.shields.io/github/actions/workflow/status/shosonoda/lean-neural-operator/ci.yml?branch=main&amp;label=CI&amp;style=flat-square"></a> <a href="https://lean-lang.org/"><img alt="Lean v4.37.0" src="https://img.shields.io/badge/Lean-v4.37.0-0f4c81.svg?style=flat-square"></a> <a href="https://github.com/leanprover-community/mathlib4/tree/v4.37.0"><img alt="Mathlib v4.37.0" src="https://img.shields.io/badge/Mathlib-v4.37.0-0f4c81.svg?style=flat-square"></a> <a href="https://github.com/hanwenzhu/LeanArchitect/tree/v4.37.0"><img alt="LeanArchitect v4.37.0" src="https://img.shields.io/badge/LeanArchitect-v4.37.0-0f4c81.svg?style=flat-square"></a> <a href="https://arxiv.org/abs/2605.10277"><img alt="arXiv 2605.10277" src="https://img.shields.io/badge/arXiv-2605.10277-b31b1b.svg?style=flat-square"></a> <a href="LICENSE"><img alt="Apache 2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue.svg?style=flat-square"></a></p>

NeuralOperator is a **Lean 4** formalization of the paper *Generalization Error Bounds for
Picard-Type Operator Learning in Nonlinear Parabolic PDEs* by Koichi Taniguchi and Sho Sonoda
(NeurIPS 2026; [arXiv:2605.10277](https://arxiv.org/abs/2605.10277)). The statements and labels
are those of the camera-ready version. The paper studies operator learning for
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
(in preparation) on long-time prediction with learned solution operators.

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
| `lem:picard_error1`, `lem:picard_error2` | Truncation error of the ℓ-step Picard model, with and without finite observation | `Picard/Truncation` | proved |
| `rem:uniform-deviation` (Remark D.1) | Uniform deviation of the block-wise empirical risk, with explicit constants and in the form of the paper | `Generalization/UniformDeviation` | proved |
| `thm:generalization` (Theorem 5.1) | Generalization error bound, parts (i) and (ii), with explicit constants and in the form of the paper (`C = 16`) | `Generalization/Main` | proved |
| "A more explicit form", `cor:practical-scaling` (Corollary 5.3) | Entropy-integral form of the bound and the practical scaling of depth and observation size | `Generalization/Entropy`, `Generalization/Scaling` | proved |
| `thm:blockwise-long-time` (Theorem 6.1) | Long-time prediction by local rollout | `Setting/Rollout`, `Rollout/Blockwise` | proved |
| `prop:ass_app` (Proposition B.1), Remark B.2 | Semilinear equations satisfy the Picard assumption; choice of a common local time | `Picard/Semilinear` | proved |
| `key_para`, `prop:torus-contraction`, `lem:d-omega-torus` | Semilinear heat equation on the torus: heat semigroup, contraction, Lipschitz dependence on the nonlinearity | `Torus/Defs`, `Torus/Contraction` | proved |
| `def:F:picard-type-fno`, `thm:F:implementation-error-restated`, `lem:rademacher-torus` (Lemma 7.3), `thm:torus-fno-generalization` (Theorem 7.4) | Picard-type Fourier neural operator: implementation error on a compact set of initial data, Rademacher complexity, generalization bound | `Torus/FNO`, `Torus/Implementation`, `Torus/Rademacher`, `Torus/Generalization` | proved |
| `prop:F:fourier-rate` (Proposition F.6), `thm:torus-implementation-error` (Theorem 7.2) | Explicit Fourier truncation rate `a_N(ℓ) ≤ C N^{-γ}` on a Sobolev ball of initial data, and the implementation error theorem with this rate | `Torus/SobolevData`, `Torus/FourierRate` | proved |
| `cor:F:parameter-scaling` (Corollary F.10) | Parameter choices (depth, network size, Fourier cutoff, sample size) for a prescribed risk | `Torus/ParameterScaling` | proved |
| `thm:F:long-time-fno`, `rem:F:oracle-long-time-local-error` | Long-time rollout of the Picard-type Fourier neural operator | `Torus/RolloutDefs`, `Torus/Rollout` | proved |

General-purpose material that belongs upstream is kept apart from the project's own modules:
`ToMathlib/` (perturbation of contracting iterations, contractions on closed balls, the Duhamel
operator of a bounded strongly continuous family, the heat kernel, the heat semigroup and the
Fejér kernel on the torus, the rate of Fejér approximation of Hölder functions, Sobolev balls on
the torus (Hölder embedding, compactness in the space of continuous functions), Hölder smoothing
by the heat semigroup, piecewise affine interpolation, the metric entropy of a Lipschitz class,
Khintchine's lower bound, a Bernoulli tail bound) and `ToFoML/` (Maurer's vector contraction inequality with the
constant √3, and block samples as single samples).

The second manuscript (`LongTime/`, a draft: its statements may still change) is formalized up to
its PDE-independent core: error propagation along a rollout, the local and refined bounds, the
late-time and direct statistical bounds, the order-limit theorem and the Picard-grid results
(`prop:propagation`, `thm:local`, `rem:known`, `prop:refined`, `lem:ball`, `thm:late`,
`cor:power`, `thm:direct`, `thm:order-limit`, `cor:ac-tail`, `prop:fno-equivalence`,
`prop:rd-order`, `lem:rd-sign`, `lem:stage-box`), all proved.

### Deviations from the printed manuscript

The Lean statements follow the paper as closely as possible. Where a statement needed a
hypothesis the paper leaves implicit, or an explicit constant, the Lean statement is the
corrected one. Each blueprint node states its hypotheses in full; consult it when reusing a
result.

- **Constants are explicit.** The bound of `thm:generalization` reads
  `16·M·R̂ + 16·M²·√(log(4/ζ)/(2n)) + η` and that of `rem:uniform-deviation`
  `16·M·R̂ + 12·M²·√(log(4/ζ)/(2n))`, where the paper writes a universal constant `C` and
  `√(log(2/ζ)/n)`. The form of the paper, with `C = 16`, is proved as a corollary
  (`thm_generalization_i_paper` and its companions; `log(4/ζ)/2 ≤ log(2/ζ)` for `ζ ≤ 1`). The
  entropy-integral form has the constant 12 (Dudley), and 192 = 16·12 in `cor:practical-scaling`.
- **Probability statements** have the form "there is a measurable event of probability at least
  `1 − ζ` on which every `η`-approximate empirical risk minimizer satisfies the bound". Neither the
  existence nor a measurable selection of a minimizer is assumed. Separability of the parameter
  space is assumed, so that suprema over the class are measurable.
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
  operator of some `F⋆` in the class.
- **The Fourier truncation rate.** In `prop:F:fourier-rate`, `thm:torus-implementation-error` and
  `cor:F:parameter-scaling`, `U₀` is a Sobolev ball: the set of `u₀ ∈ U_{0,R}` with
  `∑_ξ (1 + |ξ|²)^{s₀} |û₀(ξ)|² ≤ R₀²`, with the Fourier coefficients of the unit torus (the
  paper does not fix the normalization of the `H^{s₀}` norm; another normalization changes `R₀`
  and the constant by a factor). The rate is proved in the form `(N + 1)^{-γ}` for every `N ≥ 0`
  and in the form `N^{-γ}` of the paper for `N ≥ 1` (at `N = 0` the paper's right-hand side is
  not defined). The constant `C_{γ,d,s₀}` is explicit.
- **Guarded definitions.** Lean's integral and supremum return 0 on non-integrable functions and
  unbounded families; statements carry integrability and boundedness hypotheses where needed.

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
  `Generalization/`, `Rollout/`, `Torus/`, and the upstream material in `ToMathlib/`, `ToFoML/`)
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
