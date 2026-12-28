import NeuralOperator.Generalization.UniformDeviation
import NeuralOperator.Picard.Truncation
import NeuralOperator.Picard.Covering

/-!
# Generalization error bounds (Theorem 5.1)

Theorem module for `thm:generalization` (Theorem 5.1). The deviation estimates it rests on (the
one-sided form of Remark D.1 and Hoeffding's inequality for one function) are in
`NeuralOperator.Generalization.UniformDeviation`; the truncation errors are Lemmas 4.1 and 4.2
(`NeuralOperator.Picard.Truncation`).

## Statements

* `thm_generalization`: Theorem 5.1 as one statement. For a depth `ℓ`, an observation map and a
  class of reconstruction maps (the paper's `m`) and `0 < ζ < 1`, there is **one** measurable
  event of probability at least `1 - ζ` on which, for **all** implementation maps `embed` and
  `embed_m` and all `η`-approximate empirical risk minimizers,
  `L[embed ω̂] ≤ ε_imp + M² δ^{2ℓ} + 20 M R̂^{Ω_eq} + 20 M² √(log (2 / ζ) / n) + η` and
  `L_m[embed_m (ω̂, Ê)] ≤ ε_imp^m + 2 M² δ^{2ℓ} + 2 C_S² / (1 - δ)² ε_rec²(m) + 20 M R̂_m^{Ω_eq}
    + 20 M² √(log (2 / ζ) / n) + η`:
  the universal constant of the paper is `C = 20`.
* `thm_generalization_i`: part (i) with its own event and the constants given by the proof: on
  a measurable event of probability at least `1 - ζ`, for every implementation map `embed` and
  every `η`-approximate empirical risk minimizer `ω̂` over the abstract Picard class,
  `L[embed ω̂] ≤ ε_imp + M² δ^{2ℓ} + 16 M R̂^{Ω_eq} + 16 M² √(log (4 / ζ) / (2 n)) + η`.
* `thm_generalization_ii`: the finite-observation bound for a **fixed** comparison
  reconstruction map `E₀ ∈ 𝓔` (the minimization is over the whole class `Ω × 𝓔`), with
  `𝔼 ‖E₀(P_m u₀) - u₀‖²` in place of `ε_rec²(m)`.
* `thm_generalization_ii_rec`: part (ii) with its own event, with `ε_rec²(m)`.
* `thm_generalization_i_paper`, `thm_generalization_ii_paper`,
  `thm_generalization_ii_rec_paper`: the same three statements with the universal constant
  `C = 16` in both statistical terms and the confidence term `√(log (2 / ζ) / n)` of the paper.
* `oracle_inequality_frequently`: the abstract form of these statements. For a sup-norm
  separable class `b` of `[-M, M]`-valued functions indexed by `ι` and a sequence
  `i₀ : ℕ → ι` of comparison parameters, on a measurable event of probability at least
  `1 - ζ`, for every embedding `embed` with `[-M, M]`-valued predictors, every `η`-approximate
  empirical risk minimizer `î` satisfies
  `L[embed î] ≤ ε_imp + L[b_{i₀ k}] + 16 M R̂_S(𝓑) + 16 M² √(log (4 / ζ) / (2 n)) + η` for
  infinitely many `k`.

Auxiliary lemmas: `riskObs_embed_le_of_deviation` (the deterministic chain of inequalities, on
a sample where the two deviation estimates hold), `measureReal_inter_ge_one_sub` (union bound)
and `measureReal_iInter_iUnion_ge` (the limit superior of events of probability at least `c`
has probability at least `c`), which are general measure theory; `empRademacher_nonneg`;
`sqrt_log_four_div_half_le` (the confidence term of the common event).

## Deviations from the paper

* **One event for all implementation maps.** In every statement the implementation map is
  quantified after the event: `∃ G, ℙ(G) ≥ 1 - ζ ∧ ∀ S ∈ G, ∀ embed, …`. The event is the
  event of two deviation estimates for the abstract Picard class and for comparison functions
  of that class; no implementation map enters it. An implementation map is any family of
  `[-M, M]`-valued jointly measurable predictors indexed by the parameters; it may be chosen
  after the sample is seen.
* **Constants and `log (k / ζ)`.** The paper states a universal constant `C` and the
  confidence term `C M² √(log (2 / ζ) / n)`. The statements for one part have the confidence
  term `16 M² √(log (4 / ζ) / (2 n))`, which is what the proof gives; since
  `log (4 / ζ) ≤ 2 log (2 / ζ)` for `ζ ≤ 1`, the paper's form follows with `C = 16` (the
  `_paper` statements). For the common event of `thm_generalization` each part is used with
  confidence `ζ / 2`; since `log (8 / ζ) ≤ 3 log (2 / ζ)` for `ζ ≤ 1` and `16 √(3 / 2) ≤ 20`,
  the paper's form follows with `C = 20`.
* **The hypothesis on the target solution.** The truncation terms `M² δ^{2ℓ}` and
  `2 M² δ^{2ℓ}` are those of Lemmas 4.1 and 4.2, which need `d(𝒢_{ω_*}[v], 0) ≤ M` for all `v`
  (hypothesis `hsol`). In the paper `U_M` is the closed ball of radius `M` around `0` and this
  always holds (`SolutionSpace.dist_zero_le`); the abstract `PicardSystem` does not contain it.
* **Events instead of random minimizers.** "With probability at least `1 - ζ`" is: there
  is a measurable set `G` of samples with `(Π ⊗ μ^{⊗q})^{⊗n}(G) ≥ 1 - ζ` such that for every
  sample in `G` and **every** (`η`-approximate) empirical risk minimizer of that sample the
  bound holds. The paper assumes (Appendix D, "Measurability assumptions") that empirical
  minimizers exist and can be chosen jointly measurably; here neither existence nor
  measurable selection is assumed, and `η = 0` is the paper's `argmin`.
* **Measurability and separability.** Joint measurability of the class, of the target and
  of the embedded predictors, separability of `(Ω_eq, d_Ω)`
  (`TopologicalSpace.SeparableSpace P.Param`), and in (ii) separability of the class of
  reconstruction maps for the uniform distance (`IsUniformlySeparable`). The paper assumes
  that all maps and predictor evaluations are measurable and that each predictor class is
  pointwise measurable (every member is the pointwise limit of a sequence from a fixed
  countable subclass); the separability hypotheses give a countable subclass that is dense in
  the sup norm, which is stronger. The measurability of the embedded predictors is not needed
  for the inequalities: it makes the risk on the left-hand side a genuine expectation
  (`integrable_sqLoss`).
* **The loss** is the squared loss; "all predictors are clipped to `[-M, M]`" is the
  hypothesis `|embed ω v z| ≤ M` (the Picard models and the target are `[-M, M]`-valued by
  Assumption 3.1). On `[-M, M]` it is the clipped loss of the paper
  (`clippedSqLoss_eq_sqLoss`).
* **(ii) for a fixed reconstruction map**; the form with the infimum `ε_rec²(m)` assumes
  that `𝓔` is nonempty and that every `u₀ ↦ ‖E(P_m u₀) - u₀‖²` is integrable. The infimum
  need not be attained, and the event of that form is a limit superior of events.
* **Parameters instead of functions**: the minimizer is a parameter `ω̂` (or `(ω̂, Ê)`), and
  `embed` is a family indexed by the parameters.
* **Realizability** `𝒢_* = 𝒢_{ω_*}` with `ω_* ∈ Ω_eq` is explicit; `n, q ≥ 1`.
* **The number of sensors** `m` enters through the observation map `obs : V → A` (the paper's
  `P_m : U₀ → ℝ^m`) and the class `𝓔` of reconstruction maps; both parts of
  `thm_generalization` are statements about the same sample `S` of trajectory blocks (part
  (ii) sees it through the observed inputs `S.mapInput obs`).
* The Rademacher complexity is the empirical one of the sample at hand, so the bound depends on
  the sample; the law of the initial data is called `ν` in the Lean code.
* **One-sided deviations.** The paper uses the two-sided uniform deviation estimate twice
  (`L[b̂] ≤ L̂[b̂] + Δ` and `L̂[b] ≤ L[b] + Δ` for every `b`, then the infimum over `b`). Here
  the second use is Hoeffding's inequality for the single comparison function `b_{ω_*,ℓ}`
  (resp. `b_{ω_*,E₀,ℓ}`), which gives the constants `16`, `16` instead of `32`, `24`.

## Proof

Write `t(k) = 4 M² √(log (k / ζ) / (2 n))`, so that `t(2) ≤ t(4)`.

1. Uniform event `G₁` (`uniform_deviation_oneSided` with confidence `ζ / 2`): for every member
   of the class, `L[b] ≤ L̂[b] + 16 M R̂ + 3 t(4)`.
2. Hoeffding events `G₂,k` (`fixed_deviation` with confidence `ζ / 2`) for the comparison
   functions `b_{i₀ k}`: `L̂[b_{i₀ k}] ≤ L[b_{i₀ k}] + t(2)`.
3. The event is `G = G₁ ∩ limsup_k G₂,k = G₁ ∩ ⋂_N ⋃_k G₂,N+k`. The sets `⋃_k G₂,N+k` decrease
   in `N` and contain `G₂,N`, so by continuity from above the limit superior has probability
   at least `1 - ζ / 2` (`measureReal_iInter_iUnion_ge`); the union bound gives
   `ℙ(G) ≥ 1 - ζ` (`measureReal_inter_ge_one_sub`). No implementation map has been used.
4. On `G₁ ∩ G₂,k`, for any embedding (`riskObs_embed_le_of_deviation`):
   `L[embed î] ≤ ε_imp + L[b_î]`, `L[b_î] ≤ L̂[b_î] + 16 M R̂ + 3 t(4)`,
   `L̂[b_î] ≤ L̂[b_{i₀ k}] + η`, `L̂[b_{i₀ k}] ≤ L[b_{i₀ k}] + t(2)`: in total
   `L[embed î] ≤ ε_imp + L[b_{i₀ k}] + 16 M R̂ + 4 t(4) + η`. A sample of `G` lies in
   `G₁ ∩ G₂,k` for infinitely many `k` (`oracle_inequality_frequently`).
5. (i): the model input is `u₀` itself, the comparison sequence is constantly `ω_*`, and
   `L[b_{ω_*,ℓ}] ≤ M² δ^{2ℓ}` (Lemma 4.1). (ii) for a fixed `E₀`: the model input is
   `P_m u₀`, the comparison sequence is constantly `(ω_*, E₀)`, and Lemma 4.2 for `E₀`.
   (ii) with `ε_rec²(m)`: the comparison sequence is `(ω_*, E_k)` with
   `𝔼 ‖E_k(P_m u₀) - u₀‖² < ε_rec²(m) + 1 / (k + 1)`; apply Lemma 4.2 for `E_k` and let
   `k → ∞` along the infinitely many `k` of step 4.
6. The common event of `thm_generalization` is the intersection of the events of (i) and of
   (ii) with `ε_rec²(m)`, each with confidence `ζ / 2`; then `4 t(4)` becomes
   `16 M² √(log (8 / ζ) / (2 n)) ≤ 20 M² √(log (2 / ζ) / n)`, and `16 M R̂ ≤ 20 M R̂`.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace NeuralOperator

/-! ### Two facts about events -/

/-- Union bound: two events of probability at least `1 - ζ / 2` meet in an event of probability
at least `1 - ζ`. -/
theorem measureReal_inter_ge_one_sub {α : Type*} [MeasurableSpace α] (m : Measure α)
    [IsProbabilityMeasure m] {G₁ G₂ : Set α} (hG₂ : MeasurableSet G₂) {ζ : ℝ}
    (h₁ : 1 - ζ / 2 ≤ m.real G₁) (h₂ : 1 - ζ / 2 ≤ m.real G₂) :
    1 - ζ ≤ m.real (G₁ ∩ G₂) := by
  have h := measureReal_union_add_inter (μ := m) (s := G₁) hG₂
  have h' : m.real (G₁ ∪ G₂) ≤ 1 := measureReal_le_one
  linarith

/-- The limit superior `⋂_N ⋃_k G_{N+k}` of a sequence of measurable events of probability at
least `c` (the set of points that belong to infinitely many of them) has probability at least
`c`. -/
@[blueprint "lem:no-limsup-events"
  (title := /-- Probability of the limit superior of events -/)
  (statement := /-- Let $(G_k)_{k\in\mathbb N}$ be measurable events of a probability space
    with $\mathbb P(G_k)\ge c$ for every $k$. Then the event
    $\limsup_k G_k=\bigcap_{N}\bigcup_{k}G_{N+k}$ of the points that belong to infinitely many
    $G_k$ satisfies $\mathbb P(\limsup_k G_k)\ge c$. -/)]
theorem measureReal_iInter_iUnion_ge {α : Type*} [MeasurableSpace α] (m : Measure α)
    [IsProbabilityMeasure m] {G : ℕ → Set α} (hG : ∀ k, MeasurableSet (G k)) {c : ℝ}
    (hc : ∀ k, c ≤ m.real (G k)) :
    c ≤ m.real (⋂ N, ⋃ k, G (N + k)) := by
  /-- The sets $A_N:=\bigcup_k G_{N+k}$ are measurable and decrease in $N$, so by continuity
  from above of the finite measure, $\mathbb P(\bigcap_N A_N)=\inf_N\mathbb P(A_N)$; and
  $\mathbb P(A_N)\ge\mathbb P(G_N)\ge c$ because $G_N\subset A_N$. -/
  have hanti : Antitone fun N => ⋃ k, G (N + k) := by
    intro N N' hNN' x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion.2 ⟨N' - N + k, ?_⟩
    have h : N + (N' - N + k) = N' + k := by omega
    rwa [h]
  have hmeas : ∀ N, MeasurableSet (⋃ k, G (N + k)) := fun N =>
    MeasurableSet.iUnion fun k => hG _
  rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _),
    hanti.measure_iInter (fun N => (hmeas N).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  refine le_iInf fun N => ?_
  calc ENNReal.ofReal c ≤ m (G N) :=
        (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 (hc N)
    _ ≤ m (⋃ k, G (N + k)) := measure_mono (Set.subset_iUnion_of_subset 0 (by simp))

/-! ### The confidence term of the common event -/

/-- `16 √(log (4 / (ζ / 2)) / (2 n)) ≤ 20 √(log (2 / ζ) / n)` for `0 < ζ ≤ 1`: the confidence
term of a bound used with confidence `ζ / 2` is at most `20 / 16` times that of the paper. -/
@[blueprint "lem:no-confidence-term-common"
  (title := /-- The confidence term of the common event -/)
  (statement := /-- For $0<\zeta\le1$ and $n\in\mathbb N$,
    \[
      16\sqrt{\frac{\log(4/(\zeta/2))}{2n}}=16\sqrt{\frac{\log(8/\zeta)}{2n}}
      \le20\sqrt{\frac{\log(2/\zeta)}{n}} .
    \] -/)]
theorem sqrt_log_four_div_half_le {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (n : ℕ) :
    16 * √(Real.log (4 / (ζ / 2)) / (2 * n)) ≤ 20 * √(Real.log (2 / ζ) / n) := by
  /-- Step 1. $8/\zeta\le(2/\zeta)^3$ because $\zeta\le1$, hence
  $\log(8/\zeta)\le3\log(2/\zeta)$, and $\log(2/\zeta)\ge0$. -/
  have hL2 : 0 ≤ Real.log (2 / ζ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hζ]; linarith)
  have h8 : (4 : ℝ) / (ζ / 2) ≤ (2 / ζ) ^ 3 := by
    rw [div_pow, div_div_eq_mul_div, div_le_div_iff₀ hζ (by positivity)]
    nlinarith [mul_nonneg hζ.le (sub_nonneg.2 hζ1), mul_nonneg hζ.le hζ.le,
      mul_nonneg (mul_nonneg hζ.le hζ.le) (sub_nonneg.2 hζ1)]
  have hL8 : Real.log (4 / (ζ / 2)) ≤ 3 * Real.log (2 / ζ) :=
    calc Real.log (4 / (ζ / 2)) ≤ Real.log ((2 / ζ) ^ 3) :=
          Real.log_le_log (by positivity) h8
      _ = 3 * Real.log (2 / ζ) := by
          rw [Real.log_pow]
          norm_num
  /-- Step 2. Therefore
  $16^2\cdot\frac{\log(8/\zeta)}{2n}\le384\,\frac{\log(2/\zeta)}{n}
    \le20^2\cdot\frac{\log(2/\zeta)}{n}$; take square roots. -/
  have e16 : (16 : ℝ) = √256 := by
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e20 : (20 : ℝ) = √400 := by
    rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hq : 0 ≤ Real.log (2 / ζ) / n := div_nonneg hL2 hn
  rw [e16, e20, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_sqrt ?_
  calc 256 * (Real.log (4 / (ζ / 2)) / (2 * n))
      ≤ 256 * (3 * Real.log (2 / ζ) / (2 * n)) := by gcongr
    _ = 384 * (Real.log (2 / ζ) / n) := by ring
    _ ≤ 400 * (Real.log (2 / ζ) / n) := by linarith

/-! ### The oracle inequality for an abstract class -/

section Abstract

variable {V 𝒳 Z ι : Type*} [MeasurableSpace V] [MeasurableSpace Z]

omit [MeasurableSpace Z] in
/-- The trajectory-normalized empirical Rademacher complexity of a nonempty class of
`[-M, M]`-valued functions is nonnegative. -/
@[blueprint "lem:no-rademacher-nonneg-trajectory"
  (title := /-- The trajectory-normalized Rademacher complexity is nonnegative -/)
  (statement := /-- Let $\mathcal B\neq\emptyset$ be a class of functions
    $\mathcal X\times Q_T\to[-M,M]$, $M\ge0$. Then the trajectory-normalized empirical
    Rademacher complexity
    $\widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal B)
      =\sqrt q\,\widehat{\mathfrak R}^{\rm pt}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal B)$
    is nonnegative for every sample. -/)]
theorem empRademacher_nonneg [Nonempty ι] {n q : ℕ} {M : ℝ} (hM : 0 ≤ M) (b : ι → 𝒳 → Z → ℝ)
    (S : BlockSample n q 𝒳 Z) (hb : ∀ i a z, |b i a z| ≤ M) : 0 ≤ empRademacher b S := by
  /-- By Lemma \ref{lem:no-rademacher-nonneg} and $\sqrt q\ge0$. -/
  exact mul_nonneg (Real.sqrt_nonneg _) (empRademacherPt_nonneg hM b S hb)

/-- **The deterministic part of the proof of Theorem 5.1.** On a sample `S` where the
one-sided uniform deviation estimate (confidence `ζ / 2`) and the deviation estimate for the
comparison function `b_{i₀}` (confidence `ζ / 2`) hold, every `η`-approximate empirical risk
minimizer `î` satisfies
`L[embed î] ≤ ε_imp + L[b_{i₀}] + 16 M R̂_S(𝓑) + 16 M² √(log (4 / ζ) / (2 n)) + η`,
for every embedding `embed` with `[-M, M]`-valued predictors. -/
@[blueprint "lem:no-oracle-chain"
  (title := /-- Oracle inequality on a good sample -/)
  (statement := /-- In the setting of Remark \ref{rem:uniform-deviation}, let
    $\{b_i\}_{i\in I}$ be a class of $[-M,M]$-valued functions, $\operatorname{embed}$ an
    embedding with $[-M,M]$-valued predictors, $y$ a $[-M,M]$-valued target and $\zeta>0$. Let
    $\mathcal S$ be a sample such that
    \[
      L_{\mathcal X}[b_i]-\widehat L_{\mathcal X,n,q}[b_i]
      \le 16M\,\widehat{\mathfrak R}_{\mathcal S}(\mathcal B)
        +12M^2\sqrt{\frac{\log(2/(\zeta/2))}{2n}}\quad(i\in I),
      \qquad
      \widehat L_{\mathcal X,n,q}[b_{i_0}]-L_{\mathcal X}[b_{i_0}]
      \le 4M^2\sqrt{\frac{\log(1/(\zeta/2))}{2n}}
    \]
    for a comparison parameter $i_0$. Then every $\eta$-approximate empirical risk minimizer
    $\widehat\imath$ on $\mathcal S$ satisfies
    \[
      L_{\mathcal X}[\operatorname{embed}\widehat\imath]\le\varepsilon_{\rm imp}
      +L_{\mathcal X}[b_{i_0}]+16M\,\widehat{\mathfrak R}_{\mathcal S}(\mathcal B)
      +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta .
    \]
    The two conditions on the sample do not involve the embedding. -/)]
theorem riskObs_embed_le_of_deviation (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] {n q : ℕ} {M : ℝ} (inp : V → 𝒳) (y : V → Z → ℝ)
    (b embed : ι → 𝒳 → Z → ℝ)
    (hy : ∀ v z, |y v z| ≤ M) (hb : ∀ i a z, |b i a z| ≤ M)
    (hembed : ∀ i a z, |embed i a z| ≤ M)
    {ζ : ℝ} (hζ : 0 < ζ) (S : BlockSample n q V Z) (i₀ : ι)
    (hunif : ∀ i, riskObs ν μ inp y (b i) - empRiskObs inp y (b i) S ≤
      16 * M * empRademacher b (S.mapInput inp) +
        12 * M ^ 2 * √(Real.log (2 / (ζ / 2)) / (2 * n)))
    (hfix : empRiskObs inp y (b i₀) S - riskObs ν μ inp y (b i₀) ≤
      4 * M ^ 2 * √(Real.log (1 / (ζ / 2)) / (2 * n)))
    {η : ℝ} {ihat : ι} (herm : IsApproxERM y (fun i => lift inp (b i)) S η ihat) :
    riskObs ν μ inp y (embed ihat) ≤
      implErrorObs ν μ inp y b embed + riskObs ν μ inp y (b i₀) +
        16 * M * empRademacher b (S.mapInput inp) +
        16 * M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η := by
  /-- Step 1 (implementation error). All risks lie in $[0,4M^2]$, so the supremum defining
  $\varepsilon_{\rm imp}$ is finite and
  $L_{\mathcal X}[\operatorname{embed}\widehat\imath]
    \le L_{\mathcal X}[b_{\widehat\imath}]+\varepsilon_{\rm imp}$. -/
  have h1 : riskObs ν μ inp y (embed ihat) ≤
      riskObs ν μ inp y (b ihat) + implErrorObs ν μ inp y b embed :=
    risk_embed_le_add_implError ν μ (b := fun i => lift inp (b i))
      (embed := fun i => lift inp (embed i)) hy (fun i v z => hb i (inp v) z)
      (fun i v z => hembed i (inp v) z) ihat
  /-- Step 2 (uniform deviation and minimality). By the first hypothesis for
  $b_{\widehat\imath}$ and $2/(\zeta/2)=4/\zeta$,
  $L_{\mathcal X}[b_{\widehat\imath}]\le\widehat L_{\mathcal X,n,q}[b_{\widehat\imath}]
    +16M\,\widehat{\mathfrak R}_{\mathcal S}(\mathcal B)+12M^2\sqrt{\log(4/\zeta)/(2n)}$, and
  by the $\eta$-minimality,
  $\widehat L_{\mathcal X,n,q}[b_{\widehat\imath}]
    \le\widehat L_{\mathcal X,n,q}[b_{i_0}]+\eta$. -/
  have h2 := hunif ihat
  have h3 : empRiskObs inp y (b ihat) S ≤ empRiskObs inp y (b i₀) S + η := herm i₀
  have e1 : 2 / (ζ / 2) = 4 / ζ := by field_simp; norm_num
  have e2 : 1 / (ζ / 2) = 2 / ζ := by field_simp
  /-- Step 3 (comparison function). By the second hypothesis, $1/(\zeta/2)=2/\zeta$ and the
  monotonicity of the logarithm,
  $\widehat L_{\mathcal X,n,q}[b_{i_0}]\le L_{\mathcal X}[b_{i_0}]
    +4M^2\sqrt{\log(2/\zeta)/(2n)}\le L_{\mathcal X}[b_{i_0}]+4M^2\sqrt{\log(4/\zeta)/(2n)}$.
  Add the four inequalities: $12+4=16$. -/
  have h4 : √(Real.log (2 / ζ) / (2 * n)) ≤ √(Real.log (4 / ζ) / (2 * n)) := by
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by positivity))
    exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hζ.le)
  rw [e1] at h2
  rw [e2] at hfix
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 4 * M ^ 2)
  linarith

/-- **Oracle inequality for an abstract class, with a sequence of comparison parameters.**
For a sup-norm separable class `b` of jointly measurable `[-M, M]`-valued functions and a
sequence `i₀ : ℕ → ι` of comparison parameters, there is a measurable event of probability at
least `1 - ζ` on which, for every embedding `embed` with `[-M, M]`-valued predictors, every
`η`-approximate empirical risk minimizer `î` satisfies
`L[embed î] ≤ ε_imp + L[b_{i₀ k}] + 16 M R̂_S(𝓑) + 16 M² √(log (4 / ζ) / (2 n)) + η`
for infinitely many `k`. The event does not depend on the embedding. For a constant sequence
this is the oracle inequality with a fixed comparison parameter; a sequence is needed when an
infimum of risks is not attained. -/
@[blueprint "lem:no-oracle-inequality"
  (title := /-- Oracle inequality for an abstract class -/)
  (statement := /-- In the setting of Remark \ref{rem:uniform-deviation} (sup-norm separable
    class $\mathcal B=\{b_i\}_{i\in I}$ of $[-M,M]$-valued functions, jointly measurable,
    $[-M,M]$-valued jointly measurable target, $n,q\ge1$, $0<\zeta<1$), let
    $(i_k)_{k\in\mathbb N}$ be a sequence of comparison parameters. There is a measurable
    event of probability at least $1-\zeta$ on which the following holds for every embedding
    $\operatorname{embed}$ with $[-M,M]$-valued predictors, with its implementation error
    $\varepsilon_{\rm imp}=\sup_{i}|L_{\mathcal X}[\operatorname{embed}i]
      -L_{\mathcal X}[b_i]|$: for every $\eta$-approximate empirical risk minimizer
    $\widehat\imath$, the inequality
    \[
      L_{\mathcal X}[\operatorname{embed}\widehat\imath]\le\varepsilon_{\rm imp}
      +L_{\mathcal X}[b_{i_k}]
      +16M\,\widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal B)
      +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta
    \]
    holds for infinitely many $k$. In particular, for a constant sequence $i_k=i_0$ it holds
    with $L_{\mathcal X}[b_{i_0}]$. The event does not depend on the embedding. -/)]
theorem oracle_inequality_frequently (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {M : ℝ}
    (inp : V → 𝒳) (y : V → Z → ℝ) (b : ι → 𝒳 → Z → ℝ)
    (hy : ∀ v z, |y v z| ≤ M) (hb : ∀ i a z, |b i a z| ≤ M)
    (hy_meas : Measurable (Function.uncurry y))
    (hb_meas : ∀ i, Measurable (Function.uncurry (lift inp (b i))))
    (hsep : IsSupSeparable b) (i₀ : ℕ → ι)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ embed : ι → 𝒳 → Z → ℝ, (∀ i a z, |embed i a z| ≤ M) →
        ∀ (η : ℝ) (ihat : ι),
        IsApproxERM y (fun i => lift inp (b i)) S η ihat →
        ∃ᶠ k in Filter.atTop,
          riskObs ν μ inp y (embed ihat) ≤
            implErrorObs ν μ inp y b embed + riskObs ν μ inp y (b (i₀ k)) +
              16 * M * empRademacher b (S.mapInput inp) +
              16 * M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η := by
  /-- Step 1 (uniform deviation). By the one-sided uniform deviation estimate
  (Lemma \ref{lem:no-uniform-deviation-one-sided}) with confidence $\zeta/2$, there is a
  measurable event $G_1$ with $\mathbb P(G_1)\ge1-\zeta/2$ on which
  $L_{\mathcal X}[b]\le\widehat L_{\mathcal X,n,q}[b]
    +16M\,\widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal B)
    +12M^2\sqrt{\log(4/\zeta)/(2n)}$ for every $b\in\mathcal B$. -/
  obtain ⟨G₁, hG₁m, hG₁p, hG₁⟩ := uniform_deviation_oneSided ν μ hn hq inp y b hy hb hy_meas
    hb_meas hsep (half_pos hζ) (by linarith)
  /-- Step 2 (one function). By Hoeffding's inequality for the $n$ independent block losses
  of the single function $b_{i_k}$ (Lemma \ref{lem:no-fixed-deviation}) with confidence
  $\zeta/2$, for every $k$ there is a measurable event $G_{2,k}$ with
  $\mathbb P(G_{2,k})\ge1-\zeta/2$ on which
  $\widehat L_{\mathcal X,n,q}[b_{i_k}]\le L_{\mathcal X}[b_{i_k}]
    +4M^2\sqrt{\log(2/\zeta)/(2n)}$. -/
  have hfix : ∀ k, ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ / 2 ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, empRiskObs inp y (b (i₀ k)) S - riskObs ν μ inp y (b (i₀ k)) ≤
        4 * M ^ 2 * √(Real.log (1 / (ζ / 2)) / (2 * n)) := fun k =>
    fixed_deviation ν μ hn hq inp y (b (i₀ k)) hy (hb (i₀ k)) hy_meas (hb_meas (i₀ k))
      (half_pos hζ) (by linarith)
  choose G₂ hG₂m hG₂p hG₂ using hfix
  /-- Step 3 (the event). Let $G:=G_1\cap\limsup_kG_{2,k}$, where
  $\limsup_kG_{2,k}=\bigcap_N\bigcup_kG_{2,N+k}$ is the set of samples that belong to
  infinitely many $G_{2,k}$. It is measurable, $\mathbb P(\limsup_kG_{2,k})\ge1-\zeta/2$ by
  Lemma \ref{lem:no-limsup-events}, and $\mathbb P(G)\ge1-\zeta$ by the union bound. Neither
  deviation estimate involves an embedding, so $G$ does not depend on one. -/
  have hG₂lim : MeasurableSet (⋂ N, ⋃ k, G₂ (N + k)) :=
    MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k => hG₂m _
  refine ⟨G₁ ∩ ⋂ N, ⋃ k, G₂ (N + k), hG₁m.inter hG₂lim,
    measureReal_inter_ge_one_sub _ hG₂lim hG₁p (measureReal_iInter_iUnion_ge _ hG₂m hG₂p), ?_⟩
  /-- Step 4 (oracle inequality). Let $\operatorname{embed}$ be an embedding with
  $[-M,M]$-valued predictors. A sample of $G$ belongs to $G_1\cap G_{2,k}$ for infinitely
  many $k$; for these $k$ the inequality is Lemma \ref{lem:no-oracle-chain} with $i_0=i_k$:
  $L_{\mathcal X}[\operatorname{embed}\widehat\imath]
    \le L_{\mathcal X}[b_{\widehat\imath}]+\varepsilon_{\rm imp}$ by the definition of the
  implementation error,
  $L_{\mathcal X}[b_{\widehat\imath}]\le\widehat L_{\mathcal X,n,q}[b_{\widehat\imath}]
    +16M\,\widehat{\mathfrak R}+12M^2\sqrt{\log(4/\zeta)/(2n)}$,
  $\widehat L_{\mathcal X,n,q}[b_{\widehat\imath}]\le\widehat L_{\mathcal X,n,q}[b_{i_k}]+\eta$
  and $\widehat L_{\mathcal X,n,q}[b_{i_k}]\le L_{\mathcal X}[b_{i_k}]
    +4M^2\sqrt{\log(4/\zeta)/(2n)}$. -/
  rintro S ⟨hS₁, hS₂⟩ embed hembed η ihat herm
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (Set.mem_iInter.1 hS₂ N)
  exact ⟨N + k, Nat.le_add_right N k,
    riskObs_embed_le_of_deviation ν μ inp y b embed hy hb hembed hζ S (i₀ (N + k)) (hG₁ S hS₁)
      (hG₂ (N + k) S hk) herm⟩

end Abstract

/-! ### Theorem 5.1, one part at a time -/

section Picard

variable {Ω V U Z : Type*} [PseudoMetricSpace V] [MetricSpace U] [CompleteSpace U]
  (P : PicardSystem Ω V U Z) [MeasurableSpace V] [MeasurableSpace Z]

/-- **Theorem 5.1 (i) (generalization error bound, full information)**, with its own event and
the constants of the proof. On a measurable event of probability at least `1 - ζ`, for every
implementation map `embed` with `[-M, M]`-valued jointly measurable predictors, every
`η`-approximate empirical risk minimizer `ω̂` over the abstract Picard class satisfies
`L[embed ω̂] ≤ ε_imp + M² δ^{2ℓ} + 16 M R̂^{Ω_eq} + 16 M² √(log (4 / ζ) / (2 n)) + η`.
The event does not depend on `embed`. The measurability of the embedded predictors is not
needed for the inequality; it makes the left-hand side a genuine expectation. -/
@[blueprint "thm:generalization-i"
  (title := /-- Generalization error bound (i), explicit constants -/)
  (statement := /-- Part (i) of Theorem \ref{thm:generalization}, with its own event and the
    constants given by the proof. Suppose that Assumption \ref{ass:contraction} holds, and let
    $\ell\in\mathbb N$ and $0<\zeta<1$. There is a measurable event of probability at least
    $1-\zeta$ on which the following holds for all implementation maps
    $\operatorname{embed}$ whose predictors are clipped to $[-M,M]$, with their implementation
    errors $\varepsilon_{\rm imp}$: every $\eta$-approximate empirical risk minimizer
    $\widehat\omega$ over $\mathcal B^{\Omega_{\rm eq}}_\ell$ satisfies
    \[
      L[\operatorname{embed}\widehat\omega]\le \varepsilon_{\rm imp}
      +M^2\delta^{2\ell}+16M\,\widehat{\mathfrak R}^{\Omega_{\rm eq}}
      +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta .
    \]

    \emph{Formalization.} The hypotheses are those of the formal
    Theorem \ref{thm:generalization} that concern part (i): the target is
    $\mathcal G_\ast=\mathcal G_{\omega_\ast}$ with $\omega_\ast\in\Omega_{\rm eq}$ and
    $d(\mathcal G_{\omega_\ast}[v],0)\le M$ for all $v$, the loss is the squared loss,
    $n,q\ge1$, $(\Omega_{\rm eq},d_\Omega)$ is separable, and the models, the target and the
    embedded predictors are jointly measurable. The implementation map is quantified after
    the event. The bound of the paper follows with $C=16$
    (Theorem \ref{thm:generalization-paper-i}), because $\log(4/\zeta)\le2\log(2/\zeta)$ for
    $0<\zeta\le1$. -/)]
theorem thm_generalization_i (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (ωstar : Ω) (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, Measurable (Function.uncurry (P.b ω ℓ)))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    [TopologicalSpace.SeparableSpace P.Param]
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ embed : Ω → V → Z → ℝ, (∀ ω v z, |embed ω v z| ≤ P.M) →
        (∀ ω, Measurable (Function.uncurry (embed ω))) →
        ∀ (η : ℝ) (ωhat : Ω),
        IsApproxERM (P.solutionEval ωstar) (fun ω => P.b ω ℓ) S η ωhat →
        risk ν μ (P.solutionEval ωstar) (embed ωhat) ≤
          implError ν μ (P.solutionEval ωstar) (fun ω => P.b ω ℓ) embed +
            P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
            16 * P.M * empRademacher (fun ω => P.b ω ℓ) S +
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η := by
  /-- Step 1 (the event). Put $\mathcal B_\ell:=\mathcal B^{\Omega_{\rm eq}}_\ell$. Since
  $\mathcal G_\ast[u_0]\in U_M$, the target values and the values of the Picard models
  belong to $[-M,M]$; the squared loss is bounded by $4M^2$. The class is sup-norm separable
  because $(\Omega_{\rm eq},d_\Omega)$ is separable (Lemma \ref{lem:no-class-separable}).
  Apply Lemma \ref{lem:no-oracle-inequality} with $W=u_0$, $A(W)=u_0$,
  $y(W,z)=\mathcal G_\ast(u_0)(z)$ and the constant comparison sequence $\omega_\ast$. Its
  event has probability at least $1-\zeta$: it is the intersection of the event of the
  one-sided uniform deviation estimate, on which
  $L[b]\le\widehat L_{n,q}[b]+\Delta_\ell$ for every $b\in\mathcal B_\ell$ with
  $\Delta_\ell=16M\widehat{\mathfrak R}^{\Omega_{\rm eq}}+12M^2\sqrt{\log(4/\zeta)/(2n)}$, and
  of the event of Hoeffding's inequality for the single function $b_{\omega_\ast,\ell}$, on
  which
  $\widehat L_{n,q}[b_{\omega_\ast,\ell}]\le L[b_{\omega_\ast,\ell}]
    +4M^2\sqrt{\log(2/\zeta)/(2n)}$; each fails with probability at most $\zeta/2$. Neither
  deviation estimate involves the implementation map. -/
  obtain ⟨G, hGm, hGp, hG⟩ := oracle_inequality_frequently ν μ hn hq id (P.solutionEval ωstar)
    (fun ω => P.b ω ℓ) (fun v z => P.abs_eval_le _ z) (fun ω v z => P.abs_eval_le _ z)
    hG_meas hb_meas (isSupSeparable_b P ℓ) (fun _ => ωstar) hζ hζ1
  refine ⟨G, hGm, hGp, fun S hS embed hembed hembed_meas η ωhat herm => ?_⟩
  /-- Step 2 (oracle inequality). Fix a sample of the event and an implementation map
  $\operatorname{embed}$ whose predictors are clipped to $[-M,M]$; by joint measurability
  every risk is a genuine expectation. By the definition of the implementation error and the
  empirical ($\eta$-)minimality of $\widehat b_\ell$,
  $L[\widehat\Gamma_\ell]\le\varepsilon_{\rm imp}+L[\widehat b_\ell]$ and
  $L[\widehat b_\ell]\le\widehat L_{n,q}[\widehat b_\ell]+\Delta_\ell
    \le\widehat L_{n,q}[b_{\omega_\ast,\ell}]+\eta+\Delta_\ell$, hence
  $L[\widehat\Gamma_\ell]\le\varepsilon_{\rm imp}+L[b_{\omega_\ast,\ell}]
    +16M\widehat{\mathfrak R}^{\Omega_{\rm eq}}+16M^2\sqrt{\log(4/\zeta)/(2n)}+\eta$. -/
  have _hint : ∀ ω, Integrable
      (fun p : V × Z => sqLoss (embed ω p.1 p.2) (P.solutionEval ωstar p.1 p.2)) (ν.prod μ) :=
    fun ω => integrable_sqLoss ν μ (hembed_meas ω) hG_meas (hembed ω)
      fun v z => P.abs_eval_le _ z
  obtain ⟨k, hk⟩ := (hG S hS embed hembed η ωhat herm).exists
  have hk' : risk ν μ (P.solutionEval ωstar) (embed ωhat) ≤
      implError ν μ (P.solutionEval ωstar) (fun ω => P.b ω ℓ) embed +
        risk ν μ (P.solutionEval ωstar) (P.b ωstar ℓ) +
        16 * P.M * empRademacher (fun ω => P.b ω ℓ) S +
        16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η := hk
  /-- Step 3. By Lemma \ref{lem:picard_error1},
  $L[b_{\omega_\ast,\ell}]\le M^2\delta^{2\ell}$. Collect the terms. -/
  have h := lem_picard_error1_risk P ν μ ωstar ℓ (hb_meas ωstar) hG_meas hsol
  linarith

variable {A : Type*}

/-- **Theorem 5.1 (ii) (generalization error bound, finite observations)** for a fixed
comparison reconstruction map `E₀ ∈ 𝓔`, with its own event. The empirical risk is minimized
over the whole class `Ω × 𝓔`, and the bound holds for every implementation map `embed` with
`[-M, M]`-valued jointly measurable predictors; the event does not depend on `embed`. The
measurability of the embedded predictors is not needed for the inequality; it makes the
left-hand side a genuine expectation. -/
@[blueprint "thm:generalization-ii-fixed"
  (title := /-- Generalization error bound (ii), fixed reconstruction map -/)
  (statement := /-- Part (ii) of Theorem \ref{thm:generalization} with a fixed comparison
    reconstruction map $E_0\in\mathcal E_m$, with its own event and the constants given by the
    proof. Suppose that Assumption \ref{ass:contraction} holds, and let $\ell,m\in\mathbb N$
    and $0<\zeta<1$. There is a measurable event of probability at least $1-\zeta$ on which
    the following holds for all implementation maps $\operatorname{embed}_m$ whose predictors
    are clipped to $[-M,M]$, with their implementation errors $\varepsilon_{\rm imp}^m$:
    every $\eta$-approximate empirical risk minimizer $(\widehat\omega,\widehat E)$ over
    $\mathcal B^{\Omega_{\rm eq}}_{m,\ell}$ satisfies
    \[
      L_m[\operatorname{embed}_m(\widehat\omega,\widehat E)]\le \varepsilon_{\rm imp}^{m}
      +2M^2\delta^{2\ell}
      +\frac{2C_S^2}{(1-\delta)^2}\mathbb E_{u_0\sim\Pi}\|E_0(P_mu_0)-u_0\|^2_{L^\infty(D)}
      +16M\,\widehat{\mathfrak R}_{m}^{\Omega_{\rm eq}}
      +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta .
    \]

    \emph{Formalization.} The target is $\mathcal G_\ast=\mathcal G_{\omega_\ast}$ with
    $\omega_\ast\in\Omega_{\rm eq}$ and $d(\mathcal G_{\omega_\ast}[v],0)\le M$ for all $v$,
    the loss is the squared loss, $n,q\ge1$, $(\Omega_{\rm eq},d_\Omega)$ is separable,
    $\mathcal E_m$ is separable for the uniform distance, $\|E_0(P_mu_0)-u_0\|^2$ is
    integrable, and the models, the target and the embedded predictors are jointly
    measurable. The implementation map is quantified after the event. -/)]
theorem thm_generalization_ii (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω) (ℓ : ℕ) {n q : ℕ}
    (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    [TopologicalSpace.SeparableSpace P.Param] (h𝓔 : IsUniformlySeparable 𝓔)
    (E₀ : A → V) (hE₀ : E₀ ∈ 𝓔) (hE₀_int : Integrable (fun v => dist (E₀ (obs v)) v ^ 2) ν)
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ embed : Ω × 𝓔 → A → Z → ℝ, (∀ i a z, |embed i a z| ≤ P.M) →
        (∀ i, Measurable (Function.uncurry (lift obs (embed i)))) →
        ∀ (η : ℝ) (ihat : Ω × 𝓔),
        IsApproxERM (P.solutionEval ωstar)
          (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val ℓ)) S η ihat →
        riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
          implErrorObs ν μ obs (P.solutionEval ωstar)
              (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
            2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
            2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSq ν obs E₀ +
            16 * P.M * empRademacher (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ)
              (S.mapInput obs) +
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η := by
  /-- Step 1 (the event). Put $\mathcal B_{m,\ell}:=\mathcal B^{\Omega_{\rm eq}}_{m,\ell}$.
  The models and the target take values in $[-M,M]$, and the class is sup-norm separable
  because $(\Omega_{\rm eq},d_\Omega)$ and $\mathcal E_m$ are separable
  (Lemma \ref{lem:no-class-separable-obs}). Apply Lemma \ref{lem:no-oracle-inequality} with
  $W=u_0$, $A(W)=P_m u_0$ and $y(W,z)=\mathcal G_\ast(u_0)(z)$ to the input space
  $P_m(U_0)$, the class $\mathcal B_{m,\ell}$ and the constant comparison sequence
  $(\omega_\ast,E_0)$. Its event has probability at least $1-\zeta$: it is the intersection
  of the event of the one-sided uniform deviation estimate, on which
  $L_m[b]\le\widehat L_{m,n,q}[b]+\Delta_{m,\ell}$ for every $b\in\mathcal B_{m,\ell}$ with
  $\Delta_{m,\ell}=16M\widehat{\mathfrak R}_m^{\Omega_{\rm eq}}
    +12M^2\sqrt{\log(4/\zeta)/(2n)}$, and of the event of Hoeffding's inequality for the
  single function $b_{\omega_\ast,E_0,\ell}$, on which
  $\widehat L_{m,n,q}[b_{\omega_\ast,E_0,\ell}]\le L_m[b_{\omega_\ast,E_0,\ell}]
    +4M^2\sqrt{\log(2/\zeta)/(2n)}$. Neither deviation estimate involves the implementation
  map. -/
  obtain ⟨G, hGm, hGp, hG⟩ := oracle_inequality_frequently ν μ hn hq obs (P.solutionEval ωstar)
    (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) (fun v z => P.abs_eval_le _ z)
    (fun i a z => P.abs_eval_le _ z) hG_meas
    (fun i => hb_meas i.1 i.2.val i.2.property) (isSupSeparable_bObs P h𝓔 ℓ)
    (fun _ => (ωstar, ⟨E₀, hE₀⟩)) hζ hζ1
  refine ⟨G, hGm, hGp, fun S hS embed hembed hembed_meas η ihat herm => ?_⟩
  /-- Step 2 (oracle inequality). Fix a sample of the event and an implementation map
  $\operatorname{embed}_m$ whose predictors are clipped to $[-M,M]$; by joint measurability
  every risk is a genuine expectation. By the definition of $\varepsilon_{\rm imp}^m$ and
  the empirical ($\eta$-)minimality of $\widehat b_{m,\ell}$,
  $L_m[\widehat\Gamma_{m,\ell}]\le L_m[\widehat b_{m,\ell}]+\varepsilon_{\rm imp}^m$ and
  $L_m[\widehat b_{m,\ell}]\le\widehat L_{m,n,q}[\widehat b_{m,\ell}]+\Delta_{m,\ell}
    \le\widehat L_{m,n,q}[b_{\omega_\ast,E_0,\ell}]+\eta+\Delta_{m,\ell}$, hence
  $L_m[\widehat\Gamma_{m,\ell}]\le\varepsilon_{\rm imp}^m+L_m[b_{\omega_\ast,E_0,\ell}]
    +16M\widehat{\mathfrak R}_m^{\Omega_{\rm eq}}+16M^2\sqrt{\log(4/\zeta)/(2n)}+\eta$. -/
  have _hint : ∀ i, Integrable
      (fun p : V × Z => sqLoss (embed i (obs p.1) p.2) (P.solutionEval ωstar p.1 p.2))
      (ν.prod μ) :=
    fun i => integrable_sqLoss ν μ (hembed_meas i) hG_meas (fun v z => hembed i (obs v) z)
      fun v z => P.abs_eval_le _ z
  obtain ⟨k, hk⟩ := (hG S hS embed hembed η ihat herm).exists
  /-- Step 3. By Lemma \ref{lem:picard_error2} for the fixed reconstruction map $E_0$,
  $L_m[b_{\omega_\ast,E_0,\ell}]\le2M^2\delta^{2\ell}
    +\frac{2C_S^2}{(1-\delta)^2}\mathbb E\|E_0(P_mu_0)-u_0\|^2$. Collect the terms. -/
  have h := lem_picard_error2_risk P ν μ ωstar E₀ obs ℓ (hb_meas ωstar E₀ hE₀) hG_meas hE₀_int
    hsol
  linarith

/-- **Theorem 5.1 (ii)** with its own event, with the reconstruction error
`ε_rec²(m) = inf_{E ∈ 𝓔} 𝔼 ‖E(P_m u₀) - u₀‖²`. The infimum need not be attained: the event is
the limit superior of the events of a minimizing sequence of reconstruction maps. The bound
holds for every implementation map `embed` with `[-M, M]`-valued jointly measurable
predictors; the event does not depend on `embed`. The measurability of the embedded predictors
is not needed for the inequality; it makes the left-hand side a genuine expectation. -/
@[blueprint "thm:generalization-ii"
  (title := /-- Generalization error bound (ii), explicit constants -/)
  (statement := /-- Part (ii) of Theorem \ref{thm:generalization}, with its own event and the
    constants given by the proof, for a nonempty class $\mathcal E_m$ whose members have
    integrable squared reconstruction errors. Suppose that Assumption \ref{ass:contraction}
    holds, and let $\ell,m\in\mathbb N$ and $0<\zeta<1$. There is a measurable event of
    probability at least $1-\zeta$ on which the following holds for all implementation maps
    $\operatorname{embed}_m$ whose predictors are clipped to $[-M,M]$, with their
    implementation errors $\varepsilon_{\rm imp}^m$: every $\eta$-approximate empirical risk
    minimizer $(\widehat\omega,\widehat E)$ over $\mathcal B^{\Omega_{\rm eq}}_{m,\ell}$
    satisfies
    \[
      L_m[\operatorname{embed}_m(\widehat\omega,\widehat E)]\le \varepsilon_{\rm imp}^{m}
      +2M^2\delta^{2\ell}
      +\frac{2C_S^2}{(1-\delta)^2}\varepsilon_{\rm rec}^2(m)
      +16M\,\widehat{\mathfrak R}_{m}^{\Omega_{\rm eq}}
      +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta .
    \]

    \emph{Formalization.} The hypotheses are those of the formal
    Theorem \ref{thm:generalization} that concern part (ii). The implementation map is
    quantified after the event. The bound of the paper follows with $C=16$
    (Theorem \ref{thm:generalization-paper-ii-rec}). -/)]
theorem thm_generalization_ii_rec (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω) (ℓ : ℕ) {n q : ℕ}
    (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    [TopologicalSpace.SeparableSpace P.Param] (h𝓔 : IsUniformlySeparable 𝓔)
    (h𝓔_ne : 𝓔.Nonempty) (h𝓔_int : ∀ E ∈ 𝓔, Integrable (fun v => dist (E (obs v)) v ^ 2) ν)
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ embed : Ω × 𝓔 → A → Z → ℝ, (∀ i a z, |embed i a z| ≤ P.M) →
        (∀ i, Measurable (Function.uncurry (lift obs (embed i)))) →
        ∀ (η : ℝ) (ihat : Ω × 𝓔),
        IsApproxERM (P.solutionEval ωstar)
          (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val ℓ)) S η ihat →
        riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
          implErrorObs ν μ obs (P.solutionEval ωstar)
              (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
            2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
            2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSqInf ν obs 𝓔 +
            16 * P.M * empRademacher (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ)
              (S.mapInput obs) +
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η := by
  have : Nonempty 𝓔 := h𝓔_ne.to_subtype
  have hK : 0 ≤ 2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 := by positivity
  /-- Step 1 (minimizing sequence). The class $\mathcal E_m$ is nonempty and the squared
  reconstruction errors are bounded below by $0$, so for every $k$ there is
  $E_k\in\mathcal E_m$ with
  $\mathbb E\|E_k(P_mu_0)-u_0\|^2<\varepsilon_{\rm rec}^2(m)+\frac1{k+1}$. -/
  have hseq : ∀ k : ℕ, ∃ E : 𝓔,
      recErrorSq ν obs E < recErrorSqInf ν obs 𝓔 + 1 / ((k : ℝ) + 1) := fun k =>
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  choose E hE using hseq
  /-- Step 2 (oracle inequality along the sequence). Apply
  Lemma \ref{lem:no-oracle-inequality} to the class $\mathcal B^{\Omega_{\rm eq}}_{m,\ell}$
  with the comparison sequence $(\omega_\ast,E_k)$. Its event is $G=G_1\cap\limsup_kG_{2,k}$,
  where $G_1$ is the event of the one-sided uniform deviation estimate and $G_{2,k}$ the
  event of Hoeffding's inequality for the single function $b_{\omega_\ast,E_k,\ell}$; only
  the latter depends on $k$, neither involves the implementation map, and
  $\mathbb P(G)\ge1-\zeta$ because
  $\mathbb P(\limsup_kG_{2,k})\ge1-\zeta/2$ (continuity from above of a finite measure). For a
  sample in $G$, an implementation map $\operatorname{embed}_m$ whose predictors are clipped
  to $[-M,M]$ and an $\eta$-approximate minimizer,
  $L_m[\widehat\Gamma_{m,\ell}]\le\varepsilon_{\rm imp}^m+L_m[b_{\omega_\ast,E_k,\ell}]
    +16M\widehat{\mathfrak R}_m^{\Omega_{\rm eq}}+16M^2\sqrt{\log(4/\zeta)/(2n)}+\eta$ for
  infinitely many $k$. -/
  obtain ⟨G, hGm, hGp, hG⟩ := oracle_inequality_frequently ν μ hn hq obs (P.solutionEval ωstar)
    (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) (fun v z => P.abs_eval_le _ z)
    (fun i a z => P.abs_eval_le _ z) hG_meas
    (fun i => hb_meas i.1 i.2.val i.2.property) (isSupSeparable_bObs P h𝓔 ℓ)
    (fun k => (ωstar, E k)) hζ hζ1
  /-- Step 3 (limit). Let $\varepsilon>0$ and choose such a $k$ with
  $\frac{2C_S^2}{(1-\delta)^2}\cdot\frac1{k+1}\le\varepsilon$. By
  Lemma \ref{lem:picard_error2} for the reconstruction map $E_k$,
  $L_m[b_{\omega_\ast,E_k,\ell}]\le2M^2\delta^{2\ell}
    +\frac{2C_S^2}{(1-\delta)^2}\mathbb E\|E_k(P_mu_0)-u_0\|^2
    \le2M^2\delta^{2\ell}
    +\frac{2C_S^2}{(1-\delta)^2}\varepsilon_{\rm rec}^2(m)+\varepsilon$.
  Hence the claimed bound holds up to $\varepsilon$, for every $\varepsilon>0$. -/
  refine ⟨G, hGm, hGp, fun S hS embed hembed hembed_meas η ihat herm =>
    le_of_forall_pos_le_add fun ε hε => ?_⟩
  have _hint : ∀ i, Integrable
      (fun p : V × Z => sqLoss (embed i (obs p.1) p.2) (P.solutionEval ωstar p.1 p.2))
      (ν.prod μ) :=
    fun i => integrable_sqLoss ν μ (hembed_meas i) hG_meas (fun v z => hembed i (obs v) z)
      fun v z => P.abs_eval_le _ z
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 / ε)
  obtain ⟨k, hNk, hk⟩ := Filter.frequently_atTop.1 (hG S hS embed hembed η ihat herm) N
  have h := lem_picard_error2_risk P ν μ ωstar (E k).val obs ℓ
    (hb_meas ωstar (E k).val (E k).property) hG_meas (h𝓔_int (E k).val (E k).property) hsol
  have h1 := mul_le_mul_of_nonneg_left (hE k).le hK
  have h2 : 2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * (1 / ((k : ℝ) + 1)) ≤ ε := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have hNk' : (N : ℝ) ≤ k := Nat.cast_le.2 hNk
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  rw [mul_add] at h1
  linarith

/-! ### One part at a time, in the form of the paper: one universal constant and `log (2 / ζ)` -/

/-- **Theorem 5.1 (i) in the form of the paper**, with its own event and the universal
constant `C = 16`: on a measurable event of probability at least `1 - ζ`, for every
implementation map `embed`, every `η`-approximate empirical risk minimizer `ω̂` over the
abstract Picard class satisfies
`L[embed ω̂] ≤ ε_imp + M² δ^{2ℓ} + 16 M R̂^{Ω_eq} + 16 M² √(log (2 / ζ) / n) + η`. -/
@[blueprint "thm:generalization-paper-i"
  (title := /-- Generalization error bound (i), the form of the paper -/)
  (statement := /-- Suppose that Assumption \ref{ass:contraction} holds and that all predictors
    are clipped to $[-M,M]$. Then, with the universal constant $C=16$, for any $0<\zeta<1$,
    there is a measurable event of probability at least $1-\zeta$ on which the following
    bound holds for all implementation maps $\operatorname{embed}$: for
    $\widehat b_{\ell}\in\operatorname*{argmin}_{b\in
    \mathcal B^{\Omega_{\rm eq}}_{\ell}}\widehat L_{n,q}[b]$ and
    $\widehat\Gamma_{\ell}:=\operatorname{embed}(\widehat b_{\ell})\in\mathfrak N_{\ell}$,
    \[
      L[\widehat\Gamma_{\ell}]\le \varepsilon_{\rm imp}
      +M^2\delta^{2\ell}+CM\widehat{\mathfrak R}^{\Omega_{\rm eq}}
      +CM^2\sqrt{\frac{\log(2/\zeta)}{n}}.
    \]

    \emph{Formalization.} The number $16$ plays the role of $C$ in both terms. The hypotheses
    are those of the formal Theorem \ref{thm:generalization-i}: the target is
    $\mathcal G_\ast=\mathcal G_{\omega_\ast}$ with $\omega_\ast\in\Omega_{\rm eq}$ and
    $d(\mathcal G_{\omega_\ast}[v],0)\le M$ for all $v$, the loss is the squared loss,
    $n,q\ge1$, $(\Omega_{\rm eq},d_\Omega)$ is separable, and the models, the target and the
    embedded predictors are jointly measurable. The bound holds, with the additional term
    $\eta$, for every sample of the event, every implementation map and every
    $\eta$-approximate empirical risk minimizer $\widehat\omega$ ($\eta=0$: the minimizers of
    the paper). This is part (i) alone; for the event common to both parts see
    Theorem \ref{thm:generalization} ($C=20$). -/)]
theorem thm_generalization_i_paper (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (ωstar : Ω) (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, Measurable (Function.uncurry (P.b ω ℓ)))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    [TopologicalSpace.SeparableSpace P.Param]
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ embed : Ω → V → Z → ℝ, (∀ ω v z, |embed ω v z| ≤ P.M) →
        (∀ ω, Measurable (Function.uncurry (embed ω))) →
        ∀ (η : ℝ) (ωhat : Ω),
        IsApproxERM (P.solutionEval ωstar) (fun ω => P.b ω ℓ) S η ωhat →
        risk ν μ (P.solutionEval ωstar) (embed ωhat) ≤
          implError ν μ (P.solutionEval ωstar) (fun ω => P.b ω ℓ) embed +
            P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
            16 * P.M * empRademacher (fun ω => P.b ω ℓ) S +
            16 * P.M ^ 2 * √(Real.log (2 / ζ) / n) + η := by
  /-- By Theorem \ref{thm:generalization-i} and Lemma \ref{lem:no-confidence-term}:
  $16M^2\sqrt{\log(4/\zeta)/(2n)}\le16M^2\sqrt{\log(2/\zeta)/n}$ for $0<\zeta\le1$. -/
  obtain ⟨G, hGm, hGp, hG⟩ := thm_generalization_i P ν μ ωstar ℓ hn hq hb_meas hG_meas hsol
    hζ hζ1
  refine ⟨G, hGm, hGp, fun S hS embed hembed hembed_meas η ωhat herm =>
    (hG S hS embed hembed hembed_meas η ωhat herm).trans ?_⟩
  have h := mul_le_mul_of_nonneg_left (sqrt_log_four_div_le hζ hζ1.le n)
    (by positivity : (0 : ℝ) ≤ 16 * P.M ^ 2)
  linarith

/-- **Theorem 5.1 (ii) in the form of the paper, for a fixed comparison reconstruction map**
`E₀ ∈ 𝓔`, with its own event, the universal constant `C = 16` and `log (2 / ζ)`. -/
@[blueprint "thm:generalization-paper-ii"
  (title := /-- Generalization error bound (ii), the form of the paper, fixed $E_0$ -/)
  (statement := /-- Part (ii) of Theorem \ref{thm:generalization} with the universal constant
    $C=16$ and a fixed comparison reconstruction map $E_0\in\mathcal E_m$: for any
    $0<\zeta<1$, there is a measurable event of probability at least $1-\zeta$ on which the
    following bound holds for all implementation maps $\operatorname{embed}_m$: for
    $\widehat b_{m,\ell}\in\operatorname*{argmin}_{b\in
    \mathcal B^{\Omega_{\rm eq}}_{m,\ell}}\widehat L_{m,n,q}[b]$ and
    $\widehat\Gamma_{m,\ell}:=\operatorname{embed}_m(\widehat b_{m,\ell})$,
    \[
      L_m[\widehat\Gamma_{m,\ell}]\le \varepsilon_{\rm imp}^{m}
      +2M^2\delta^{2\ell}
      +\frac{2C_S^2}{(1-\delta)^2}\mathbb E_{u_0\sim\Pi}\|E_0(P_mu_0)-u_0\|^2_{L^\infty(D)}
      +CM\widehat{\mathfrak R}_{m}^{\Omega_{\rm eq}}+CM^2\sqrt{\frac{\log(2/\zeta)}{n}}.
    \]

    \emph{Formalization.} The number $16$ plays the role of $C$ in both terms. The hypotheses
    are those of the formal Theorem \ref{thm:generalization-ii-fixed} (the hypothesis
    $d(\mathcal G_{\omega_\ast}[v],0)\le M$ on the target, separability of
    $(\Omega_{\rm eq},d_\Omega)$ and of $\mathcal E_m$, joint measurability, integrability of
    $\|E_0(P_mu_0)-u_0\|^2$, $n,q\ge1$); the bound holds, with the additional term $\eta$,
    for every sample of the event, every implementation map and every $\eta$-approximate
    empirical risk minimizer. -/)]
theorem thm_generalization_ii_paper (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω) (ℓ : ℕ) {n q : ℕ}
    (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    [TopologicalSpace.SeparableSpace P.Param] (h𝓔 : IsUniformlySeparable 𝓔)
    (E₀ : A → V) (hE₀ : E₀ ∈ 𝓔) (hE₀_int : Integrable (fun v => dist (E₀ (obs v)) v ^ 2) ν)
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ embed : Ω × 𝓔 → A → Z → ℝ, (∀ i a z, |embed i a z| ≤ P.M) →
        (∀ i, Measurable (Function.uncurry (lift obs (embed i)))) →
        ∀ (η : ℝ) (ihat : Ω × 𝓔),
        IsApproxERM (P.solutionEval ωstar)
          (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val ℓ)) S η ihat →
        riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
          implErrorObs ν μ obs (P.solutionEval ωstar)
              (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
            2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
            2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSq ν obs E₀ +
            16 * P.M * empRademacher (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ)
              (S.mapInput obs) +
            16 * P.M ^ 2 * √(Real.log (2 / ζ) / n) + η := by
  /-- By Theorem \ref{thm:generalization-ii-fixed} and
  Lemma \ref{lem:no-confidence-term}. -/
  obtain ⟨G, hGm, hGp, hG⟩ := thm_generalization_ii P ν μ obs 𝓔 ωstar ℓ hn hq hb_meas hG_meas
    h𝓔 E₀ hE₀ hE₀_int hsol hζ hζ1
  refine ⟨G, hGm, hGp, fun S hS embed hembed hembed_meas η ihat herm =>
    (hG S hS embed hembed hembed_meas η ihat herm).trans ?_⟩
  have h := mul_le_mul_of_nonneg_left (sqrt_log_four_div_le hζ hζ1.le n)
    (by positivity : (0 : ℝ) ≤ 16 * P.M ^ 2)
  linarith

/-- **Theorem 5.1 (ii) in the form of the paper**, with its own event, the reconstruction
error `ε_rec²(m)` and the universal constant `C = 16`: on a measurable event of probability at
least `1 - ζ`, for every implementation map `embed_m`, every `η`-approximate empirical risk
minimizer over the finite-observation Picard class satisfies
`L_m[embed_m (ω̂, Ê)] ≤ ε_imp^m + 2 M² δ^{2ℓ} + 2 C_S² / (1 - δ)² ε_rec²(m) + 16 M R̂_m^{Ω_eq}
  + 16 M² √(log (2 / ζ) / n) + η`. -/
@[blueprint "thm:generalization-paper-ii-rec"
  (title := /-- Generalization error bound (ii), the form of the paper -/)
  (statement := /-- Suppose that Assumption \ref{ass:contraction} holds and that all predictors
    are clipped to $[-M,M]$. Then, with the universal constant $C=16$, for any $0<\zeta<1$,
    there is a measurable event of probability at least $1-\zeta$ on which the following
    bound holds for all implementation maps $\operatorname{embed}_m$: for
    $\widehat b_{m,\ell}\in\operatorname*{argmin}_{b\in
    \mathcal B^{\Omega_{\rm eq}}_{m,\ell}}\widehat L_{m,n,q}[b]$ and
    $\widehat\Gamma_{m,\ell}:=\operatorname{embed}_m(\widehat b_{m,\ell})\in
    \mathfrak N_{m,\ell}$,
    \[
      L_m[\widehat\Gamma_{m,\ell}]\le \varepsilon_{\rm imp}^{m}
      +2M^2\delta^{2\ell}
      +\frac{2C_S^2}{(1-\delta)^2}\varepsilon_{\rm rec}^2(m)
      +CM\widehat{\mathfrak R}_{m}^{\Omega_{\rm eq}}+CM^2\sqrt{\frac{\log(2/\zeta)}{n}}.
    \]

    \emph{Formalization.} The number $16$ plays the role of $C$ in both terms. The hypotheses
    are those of the formal Theorem \ref{thm:generalization-ii}: the target is
    $\mathcal G_\ast=\mathcal G_{\omega_\ast}$ with $d(\mathcal G_{\omega_\ast}[v],0)\le M$
    for all $v$, the loss is the squared loss, $n,q\ge1$, $(\Omega_{\rm eq},d_\Omega)$ is
    separable, $\mathcal E_m$ is nonempty and separable for the uniform distance, every
    $\|E(P_mu_0)-u_0\|^2$ is integrable, and the models, the target and the embedded
    predictors are jointly measurable. The bound holds, with the additional term $\eta$, for
    every sample of the event, every implementation map and every $\eta$-approximate
    empirical risk minimizer $(\widehat\omega,\widehat E)$. This is part (ii) alone; for the
    event common to both parts see Theorem \ref{thm:generalization} ($C=20$). -/)]
theorem thm_generalization_ii_rec_paper (ν : Measure V) [IsProbabilityMeasure ν]
    (μ : Measure Z) [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω)
    (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    [TopologicalSpace.SeparableSpace P.Param] (h𝓔 : IsUniformlySeparable 𝓔)
    (h𝓔_ne : 𝓔.Nonempty) (h𝓔_int : ∀ E ∈ 𝓔, Integrable (fun v => dist (E (obs v)) v ^ 2) ν)
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ embed : Ω × 𝓔 → A → Z → ℝ, (∀ i a z, |embed i a z| ≤ P.M) →
        (∀ i, Measurable (Function.uncurry (lift obs (embed i)))) →
        ∀ (η : ℝ) (ihat : Ω × 𝓔),
        IsApproxERM (P.solutionEval ωstar)
          (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val ℓ)) S η ihat →
        riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
          implErrorObs ν μ obs (P.solutionEval ωstar)
              (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
            2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
            2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSqInf ν obs 𝓔 +
            16 * P.M * empRademacher (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ)
              (S.mapInput obs) +
            16 * P.M ^ 2 * √(Real.log (2 / ζ) / n) + η := by
  /-- By Theorem \ref{thm:generalization-ii} and Lemma \ref{lem:no-confidence-term}. -/
  obtain ⟨G, hGm, hGp, hG⟩ := thm_generalization_ii_rec P ν μ obs 𝓔 ωstar ℓ hn hq hb_meas
    hG_meas h𝓔 h𝓔_ne h𝓔_int hsol hζ hζ1
  refine ⟨G, hGm, hGp, fun S hS embed hembed hembed_meas η ihat herm =>
    (hG S hS embed hembed hembed_meas η ihat herm).trans ?_⟩
  have h := mul_le_mul_of_nonneg_left (sqrt_log_four_div_le hζ hζ1.le n)
    (by positivity : (0 : ℝ) ≤ 16 * P.M ^ 2)
  linarith

/-! ### Theorem 5.1: one event for both parts and all implementation maps -/

/-- **Theorem 5.1 (generalization error bounds).** For a depth `ℓ`, an observation map `obs`
and a class `𝓔` of reconstruction maps (the paper's `m`), and `0 < ζ < 1`, there is one
measurable event of probability at least `1 - ζ` on which, simultaneously for all
implementation maps `embed` and `embed_m` with `[-M, M]`-valued jointly measurable predictors
and all `η`-approximate empirical risk minimizers:

* (i) `L[embed ω̂] ≤ ε_imp + M² δ^{2ℓ} + C M R̂^{Ω_eq} + C M² √(log (2 / ζ) / n) + η`,
* (ii) `L_m[embed_m (ω̂, Ê)] ≤ ε_imp^m + 2 M² δ^{2ℓ} + 2 C_S² / (1 - δ)² ε_rec²(m)
  + C M R̂_m^{Ω_eq} + C M² √(log (2 / ζ) / n) + η`,

with the universal constant `C = 20`. The event depends on neither implementation map. -/
@[blueprint "thm:generalization"
  (title := /-- Generalization error bounds -/)
  (statement := /-- Fix $\ell,m\in\mathbb N$.
    Suppose that Assumption~\ref{ass:contraction} holds and
    that all predictors are clipped to $[-M,M]$.
    Then there exists a universal constant $C>0$ such that,
    for any $0<\zeta<1$, there is a measurable event
    of probability at least $1-\zeta$ on which the following
    bounds hold simultaneously for all implementation maps
    $\operatorname{embed}$ and $\operatorname{embed}_m$
    as above, with their respective implementation errors.
    \begin{enumerate}
    \item[\rm (i)] Let $\widehat b_{\ell}\in\operatorname*{argmin}_{b\in
    \mathcal B^{\Omega_{\rm eq}}_{\ell}}\widehat L_{n,q}[b]$ and set
    $\widehat\Gamma_{\ell}:=\operatorname{embed}(\widehat b_{\ell})\in\mathfrak N_{\ell}$. Then
    \[
      L[\widehat\Gamma_{\ell}]\le \varepsilon_{\rm imp}
      +M^2\delta^{2\ell}+CM\widehat{\mathfrak R}^{\Omega_{\rm eq}}
      +CM^2\sqrt{\frac{\log(2/\zeta)}{n}}.
    \]
    \item[\rm (ii)] Let $\widehat b_{m,\ell}\in\operatorname*{argmin}_{b\in
    \mathcal B^{\Omega_{\rm eq}}_{m,\ell}}\widehat L_{m,n,q}[b]$ and set
    $\widehat\Gamma_{m,\ell}:=\operatorname{embed}_m(\widehat b_{m,\ell})\in
    \mathfrak N_{m,\ell}$. Then
    \[
      L_m[\widehat\Gamma_{m,\ell}]\le \varepsilon_{\rm imp}^{m}
      +2M^2\delta^{2\ell}
      +\frac{2C_S^2}{(1-\delta)^2}\varepsilon_{\rm rec}^2(m)
      +CM\widehat{\mathfrak R}_{m}^{\Omega_{\rm eq}}+CM^2\sqrt{\frac{\log(2/\zeta)}{n}}.
    \]
    \end{enumerate}

    \emph{Formalization.} The statement is proved with the universal constant $C=20$, in
    both terms of both parts. The target is $\mathcal G_\ast=\mathcal G_{\omega_\ast}$ with
    $\omega_\ast\in\Omega_{\rm eq}$ and $d(\mathcal G_{\omega_\ast}[v],0)\le M$ for all $v$
    (this holds in the paper, where $U_M$ is the closed ball of radius $M$ around $0$,
    Lemma \ref{lem:no-carrier-ball}; it gives the truncation terms of
    Lemmas \ref{lem:picard_error1} and \ref{lem:picard_error2}). The loss is the squared loss
    (the clipped loss of the paper on $[-M,M]$), $n,q\ge1$, $(\Omega_{\rm eq},d_\Omega)$ is
    separable, $\mathcal E_m$ is nonempty and separable for the uniform distance, every
    $\|E(P_mu_0)-u_0\|^2$ is integrable, and the models and the target are jointly
    measurable. The separability replaces the pointwise measurability of the classes assumed
    in the paper, and neither the existence nor a measurable choice of empirical minimizers
    is assumed. The classes, the minimizers and the implementation maps are indexed by the
    parameters $\omega$ (resp. $(\omega,E)$); $m$ enters through the observation map $P_m$
    and the class $\mathcal E_m$, and both parts concern the same sample of trajectory
    blocks. The event is a measurable set of samples, of probability at least $1-\zeta$, and
    the implementation maps are quantified after it: for every sample of the event, every
    family $\operatorname{embed}$ (resp. $\operatorname{embed}_m$) of jointly measurable
    predictors with values in $[-M,M]$ and every $\eta$-approximate empirical risk minimizer
    $\widehat\omega$ (resp. $(\widehat\omega,\widehat E)$), the bound (i) (resp. (ii)) holds
    with the additional term $\eta$ ($\eta=0$: the minimizers of the paper). Each part alone
    holds on its own event with the constants $16M\,\widehat{\mathfrak R}$ and
    $16M^2\sqrt{\log(4/\zeta)/(2n)}$ (Theorems \ref{thm:generalization-i} and
    \ref{thm:generalization-ii}), hence with $C=16$
    (Theorems \ref{thm:generalization-paper-i} and
    \ref{thm:generalization-paper-ii-rec}). -/)]
theorem thm_generalization (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω) (ℓ : ℕ) {n q : ℕ}
    (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, Measurable (Function.uncurry (P.b ω ℓ)))
    (hbObs_meas : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    [TopologicalSpace.SeparableSpace P.Param] (h𝓔 : IsUniformlySeparable 𝓔)
    (h𝓔_ne : 𝓔.Nonempty) (h𝓔_int : ∀ E ∈ 𝓔, Integrable (fun v => dist (E (obs v)) v ^ 2) ν)
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G,
        (∀ embed : Ω → V → Z → ℝ, (∀ ω v z, |embed ω v z| ≤ P.M) →
          (∀ ω, Measurable (Function.uncurry (embed ω))) →
          ∀ (η : ℝ) (ωhat : Ω),
          IsApproxERM (P.solutionEval ωstar) (fun ω => P.b ω ℓ) S η ωhat →
          risk ν μ (P.solutionEval ωstar) (embed ωhat) ≤
            implError ν μ (P.solutionEval ωstar) (fun ω => P.b ω ℓ) embed +
              P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
              20 * P.M * empRademacher (fun ω => P.b ω ℓ) S +
              20 * P.M ^ 2 * √(Real.log (2 / ζ) / n) + η) ∧
        (∀ embed : Ω × 𝓔 → A → Z → ℝ, (∀ i a z, |embed i a z| ≤ P.M) →
          (∀ i, Measurable (Function.uncurry (lift obs (embed i)))) →
          ∀ (η : ℝ) (ihat : Ω × 𝓔),
          IsApproxERM (P.solutionEval ωstar)
            (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val ℓ)) S η ihat →
          riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
            implErrorObs ν μ obs (P.solutionEval ωstar)
                (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
              2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
              2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSqInf ν obs 𝓔 +
              20 * P.M * empRademacher (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ)
                (S.mapInput obs) +
              20 * P.M ^ 2 * √(Real.log (2 / ζ) / n) + η) := by
  /-- Step 1 (full information). The proof of part (i) (Theorem \ref{thm:generalization-i})
  with failure probability $\zeta/2$ gives a measurable event $G_{\rm (i)}$ with
  $\mathbb P(G_{\rm (i)})\ge1-\zeta/2$: the event of the deviation estimates for the class
  $\mathcal B^{\Omega_{\rm eq}}_\ell$, on which $L[b]\le\widehat L_{n,q}[b]+\Delta_\ell$ for
  every $b\in\mathcal B^{\Omega_{\rm eq}}_\ell$ and
  $\widehat L_{n,q}[b_{\omega_\ast,\ell}]\le L[b_{\omega_\ast,\ell}]+\Delta_\ell'$. On it, by
  the definition of the implementation error, the empirical minimality of $\widehat b_\ell$
  and Lemma \ref{lem:picard_error1}, for every implementation map,
  $L[\widehat\Gamma_\ell]\le\varepsilon_{\rm imp}+M^2\delta^{2\ell}
    +16M\widehat{\mathfrak R}^{\Omega_{\rm eq}}+16M^2\sqrt{\log(8/\zeta)/(2n)}$. -/
  obtain ⟨G₁, hG₁m, hG₁p, hG₁⟩ := thm_generalization_i P ν μ ωstar ℓ hn hq hb_meas hG_meas hsol
    (half_pos hζ) (by linarith)
  /-- Step 2 (finite observations). In the same way, the proof of part (ii)
  (Theorem \ref{thm:generalization-ii}) with failure probability $\zeta/2$ gives a
  measurable event $G_{\rm (ii)}$ with $\mathbb P(G_{\rm (ii)})\ge1-\zeta/2$ on which, by
  the definition of $\varepsilon_{\rm imp}^m$, the empirical minimality of
  $\widehat b_{m,\ell}$ and Lemma \ref{lem:picard_error2}, for every implementation map,
  $L_m[\widehat\Gamma_{m,\ell}]\le\varepsilon_{\rm imp}^m+2M^2\delta^{2\ell}
    +\frac{2C_S^2}{(1-\delta)^2}\varepsilon_{\rm rec}^2(m)
    +16M\widehat{\mathfrak R}_m^{\Omega_{\rm eq}}+16M^2\sqrt{\log(8/\zeta)/(2n)}$. -/
  obtain ⟨G₂, hG₂m, hG₂p, hG₂⟩ := thm_generalization_ii_rec P ν μ obs 𝓔 ωstar ℓ hn hq
    hbObs_meas hG_meas h𝓔 h𝓔_ne h𝓔_int hsol (half_pos hζ) (by linarith)
  /-- Step 3 (the common event). Applying the two deviation estimates with failure
  probability $\zeta/2$ each gives the common event $G:=G_{\rm (i)}\cap G_{\rm (ii)}$, which
  is measurable and has probability at least $1-\zeta$ by the union bound. Neither
  deviation estimate involves the implementation maps. Since the comparison between each
  abstract predictor and its implementation follows directly from the definition of the
  implementation error, both bounds hold on this event for all implementation maps. -/
  refine ⟨G₁ ∩ G₂, hG₁m.inter hG₂m, measureReal_inter_ge_one_sub _ hG₂m hG₁p hG₂p, ?_⟩
  rintro S ⟨hS₁, hS₂⟩
  /-- Step 4 (the universal constant). The resulting numerical factor is absorbed into the
  universal constant: $\log(8/\zeta)\le3\log(2/\zeta)$ for $0<\zeta\le1$, so
  $16\sqrt{\log(8/\zeta)/(2n)}\le16\sqrt{3/2}\,\sqrt{\log(2/\zeta)/n}
    \le20\sqrt{\log(2/\zeta)/n}$ (Lemma \ref{lem:no-confidence-term-common}), and
  $16M\widehat{\mathfrak R}\le20M\widehat{\mathfrak R}$ because the empirical Rademacher
  complexities are nonnegative (Lemma \ref{lem:no-rademacher-nonneg-trajectory}). Hence
  $C=20$. -/
  have hM := P.M_nonneg
  have hconf : 16 * P.M ^ 2 * √(Real.log (4 / (ζ / 2)) / (2 * n)) ≤
      20 * P.M ^ 2 * √(Real.log (2 / ζ) / n) := by
    have h := mul_le_mul_of_nonneg_left (sqrt_log_four_div_half_le hζ hζ1.le n)
      (sq_nonneg P.M)
    linarith
  refine ⟨fun embed hembed hembed_meas η ωhat herm => ?_,
    fun embed hembed hembed_meas η ihat herm => ?_⟩
  · have h1 := hG₁ S hS₁ embed hembed hembed_meas η ωhat herm
    have : Nonempty Ω := ⟨ωhat⟩
    have hR : 0 ≤ empRademacher (fun ω => P.b ω ℓ) S :=
      empRademacher_nonneg hM _ S fun ω v z => P.abs_eval_le _ z
    have hR' : 0 ≤ P.M * empRademacher (fun ω => P.b ω ℓ) S := mul_nonneg hM hR
    linarith
  · have h1 := hG₂ S hS₂ embed hembed hembed_meas η ihat herm
    have : Nonempty (Ω × 𝓔) := ⟨ihat⟩
    have hR : 0 ≤ empRademacher (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) (S.mapInput obs) :=
      empRademacher_nonneg hM _ _ fun i a z => P.abs_eval_le _ z
    have hR' : 0 ≤ P.M *
        empRademacher (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) (S.mapInput obs) :=
      mul_nonneg hM hR
    linarith

end Picard

end NeuralOperator
