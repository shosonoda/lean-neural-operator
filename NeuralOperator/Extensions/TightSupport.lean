import NeuralOperator.Extensions.Agnostic
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Extension of Theorems 7.2 and 7.4: the law of the initial data need not have compact support

Theorem 7.2 (c) (`thm:F:implementation-error-restated`, `eq:F:fno-implementation-error`) and
Theorem 7.4 (`thm:torus-fno-generalization`) of the paper assume that the distribution `Π` of
the initial data is concentrated on a compact set `U₀ ⊂ U_{0,R}`: the Fourier truncation error
`a_N(ℓ)` is a supremum over `U₀`, and it tends to `0` because `U₀` is compact. This module
proves the same bounds for every Borel probability measure `ν` on `U_{0,R}` (the closed ball
of `C(𝕋^d)` with the sup norm), without any compact set. The supremum over `U₀` is replaced by
a Fourier truncation error `a_N^ν(ℓ)` of the law `ν` itself. It still tends to `0` as
`N → ∞`, because every Borel probability measure on `U_{0,R}` is tight, and it is at most
`a_N(ℓ; U₀)` when `ν` is concentrated on a compact set `U₀`, so that the statements of the
paper are special cases.

The statements of the paper are `Torus.implError_fno_le` and
`Torus.thm_torus_implementation_error` (`NeuralOperator.Torus.Implementation`) and
`Torus.thm_torus_fno_generalization` (`NeuralOperator.Torus.Generalization`); the form of
Theorem 7.4 for an arbitrary bounded measurable target is
`Torus.thm_torus_fno_generalization_agnostic` (`NeuralOperator.Extensions.Agnostic`). All of
them assume `IsCompact U₀` and `ν U₀ᶜ = 0` for the law `ν = Π` of the initial data.

## Contents

1. *Risk comparison with an exceptional set* (`abs_risk_sub_le_of_exceptional_set`). If two
   `[-M, M]`-valued predictors differ by at most `ε` on a set `K` of initial data, their risks
   differ by at most `4 M ε + 4 M² ν(Kᶜ)`. The lemma `abs_risk_sub_le_of_ae` used for
   Theorem 7.2 is the case `ν(Kᶜ) = 0`. The constant `4 M²` is the right one: it is attained
   for every `ν` and every measurable `K` (`exists_abs_risk_sub_eq_of_exceptional_set`); the
   constant `8 M²` that one gets from `|Γ₁ - Γ₂| ≤ 2M` and the Lipschitz constant `4M` of the
   loss is twice too large, because on the exceptional set the two losses lie in `[0, 4M²]`.
   The set `K` need not be measurable (`ν(Kᶜ)` is then the outer measure), and the finer bound
   `4 M ε (1 - ν(Kᶜ)) + 4 M² ν(Kᶜ)` holds without `ε ≥ 0`
   (`abs_risk_sub_le_of_exceptional_set_convex`).
2. *Implementation error with an exceptional set*
   (`Torus.implError_fno_le_of_exceptional_set`): for every `ν` and every set `K`,
   `ε_imp^FNO ≤ 4M((1-δ^ℓ)/(1-δ) T η + a_N(ℓ; K)) + 4 M² ν(Kᶜ)`, where `a_N(ℓ; K)` is the
   Fourier truncation error `fourierError d h K ℓ N` over `K`.
3. *Tightness* (`exists_isCompact_measureReal_compl_le`,
   `exists_isCompact_initialData_compl_le`). `U_{0,R}` is a complete separable metric space
   (`C(X)` is second countable for a compact metrizable `X`), so every finite Borel measure
   on it is tight (Mathlib: `MeasureTheory.isTightMeasureSet_singleton`): for every `ε > 0`
   there is a compact `K` with `ν(Kᶜ) ≤ ε`.
4. *The Fourier truncation error of a law* (`Torus.tightFourierError`):
   `a_N^ν(ℓ) := inf_{K compact} (a_N(ℓ; K) + M ν(Kᶜ))`. It is nonnegative, at most `M`, at
   most `a_N(ℓ; U₀)` if `ν` is concentrated on a compact `U₀`
   (`Torus.tightFourierError_le_fourierError`: the statements of the paper are special
   cases), and it tends to `0` as `N → ∞` for every finite Borel measure `ν`
   (`Torus.tendsto_tightFourierError`), by 3. and `Torus.tendsto_fourierError`.
5. *Theorem 7.2 (c) without the support hypothesis*
   (`Torus.implError_fno_le_tightFourierError`, `Torus.implError_fno_le_tight`):
   `ε_imp^FNO(N, ℓ, η) ≤ 4M((1-δ^ℓ)/(1-δ) T η + a_N^ν(ℓ))` with `a_N^ν(ℓ) → 0`, for every
   Borel probability measure `ν`, every `μ` and every bounded measurable target.
6. *Theorem 7.4 without the support hypothesis*, for an arbitrary bounded measurable target
   with the best risk in the class (`Torus.thm_torus_fno_generalization_tight`) and for the
   target `𝒢_{F_*}` with the term `M² δ^{2ℓ}` of the paper
   (`Torus.thm_torus_fno_generalization_tight_realizable`). Both have the three parts of
   `Torus.thm_torus_fno_generalization`: one event for all Fourier cutoffs `N`, all `η` and
   all families of networks; `a_N^ν(ℓ) → 0`; and the existence of the networks. The `example`
   after them derives the statement of `Torus.thm_torus_fno_generalization` itself from the
   second one. A quantitative form keeps the exceptional set: for every set `K`, on one event,
   `L[Γ^FNO] ≤ 4M((1-δ^ℓ)/(1-δ) T η + a_N(ℓ; K)) + 4 M² ν(Kᶜ) + …`
   (`Torus.torus_fno_generalization_exceptional_set_of_family`); with `K` a Sobolev ball this
   is the bound of the paper for data in that ball plus the probability of leaving it.

## Which hypotheses remain, and why

* `KeyPara R M L T δ`, `n, q ≥ 1`, `ζ > 0`, and a jointly measurable target with values in
  `[-M, M]`, as in `NeuralOperator.Extensions.Agnostic`.
* `ν` is a probability measure for the Borel σ-algebra of the sup-norm topology of `U_{0,R}`
  (the instance used everywhere in the library). Nothing else is assumed on `ν`.
* The sequence `a_N^ν(ℓ) → 0` depends on `ν` (and on `d, R, M, L, T, ℓ`), not on a set `U₀`.
  This dependence cannot be removed: there is no sequence that serves all laws on `U_{0,R}`,
  because the Fourier truncation error over the whole ball does not tend to `0` (for `d ≥ 1`,
  `R > 0` and `ℓ ≥ 1` the initial data `R cos(2π k x₁)`, `k > N`, are annihilated by the
  cutoff, so that error is at least `R` for every `N`; this remark is not formalized). As in
  Theorem 7.4 there is no rate: a rate needs a quantitative hypothesis on `ν`, for which the
  form with an exceptional set is the tool.

## Junk values

`ν.real s = (ν s).toReal` is the true measure for a finite measure. `tightFourierError` is a
real infimum over the compact sets: the index type is nonempty (`∅` is compact) and the family
is bounded below by `0` (`Torus.bddBelow_tightFourierError`), so it is the genuine infimum.
`fourierError` is a genuine supremum (`Torus.bddAbove_fourierError`), and every risk is a
genuine expectation by joint measurability and boundedness (`integrable_sqLoss`).
-/

open Set MeasureTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology

namespace NeuralOperator

/-! ### The risk is Lipschitz for the sup norm outside an exceptional set -/

section Risk

variable {V Z : Type*} [MeasurableSpace V] [MeasurableSpace Z]

/-- **Risk comparison with an exceptional set, convex form.** If two `[-M, M]`-valued predictors
differ by at most `ε` on `K × Z`, then their risks differ by at most the convex combination
`4 M ε (1 - p) + 4 M² p`, `p = ν(Kᶜ)`. The set `K` need not be measurable (`ν.real Kᶜ` is the
outer measure of the complement), and `ε` may have any sign (if `ε < 0` then `K` is empty and
`p = 1`). -/
@[blueprint "lem:ext-risk-exceptional-set-convex"
  (title := /-- Risk comparison with an exceptional set, convex form -/)
  (statement := /-- Let $\nu$, $\mu$ be probability measures on $V$ and $Z$ and let
    $g,\Gamma_1,\Gamma_2:V\times Z\to[-M,M]$ be jointly measurable. Let $K\subset V$ be any set
    (not necessarily measurable) with $|\Gamma_1(v,z)-\Gamma_2(v,z)|\le\varepsilon$ for all
    $v\in K$ and $z\in Z$, and let $p:=\nu^*(V\setminus K)$ be the outer measure of the
    exceptional set. Then
    \[
      \bigl|L[\Gamma_1]-L[\Gamma_2]\bigr|\le4M\varepsilon\,(1-p)+4M^2\,p,
      \qquad L[\Gamma]=\mathbb E_{v\sim\nu,z\sim\mu}|\Gamma(v,z)-g(v,z)|^2 .
    \]
    For $p=0$ this is Lemma \ref{lem:no-risk-ae-lipschitz}. -/)]
theorem abs_risk_sub_le_of_exceptional_set_convex (ν : Measure V) [IsProbabilityMeasure ν]
    (μ : Measure Z) [IsProbabilityMeasure μ] {M ε : ℝ} {g Γ₁ Γ₂ : V → Z → ℝ}
    (hg : ∀ v z, |g v z| ≤ M) (hΓ₁ : ∀ v z, |Γ₁ v z| ≤ M) (hΓ₂ : ∀ v z, |Γ₂ v z| ≤ M)
    (hg_meas : Measurable (Function.uncurry g)) (hΓ₁_meas : Measurable (Function.uncurry Γ₁))
    (hΓ₂_meas : Measurable (Function.uncurry Γ₂)) (K : Set V)
    (hε : ∀ v ∈ K, ∀ z, |Γ₁ v z - Γ₂ v z| ≤ ε) :
    |risk ν μ g Γ₁ - risk ν μ g Γ₂| ≤
      4 * M * ε * (1 - ν.real Kᶜ) + 4 * M ^ 2 * ν.real Kᶜ := by
  /-- Step 1. $V$ and $Z$ carry probability measures, so they are nonempty and $M\ge0$. Both
  integrands are integrable (bounded and measurable), and
  $L[\Gamma_1]-L[\Gamma_2]=\int f\,d(\nu\otimes\mu)$ with
  $f(v,z):=|\Gamma_1(v,z)-g(v,z)|^2-|\Gamma_2(v,z)-g(v,z)|^2$. -/
  obtain ⟨v₀⟩ : Nonempty V := ν.nonempty_of_neZero
  obtain ⟨z₀⟩ : Nonempty Z := μ.nonempty_of_neZero
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg v₀ z₀)
  have h1 : Integrable (fun p : V × Z => sqLoss (Γ₁ p.1 p.2) (g p.1 p.2)) (ν.prod μ) :=
    integrable_sqLoss ν μ hΓ₁_meas hg_meas hΓ₁ hg
  have h2 : Integrable (fun p : V × Z => sqLoss (Γ₂ p.1 p.2) (g p.1 p.2)) (ν.prod μ) :=
    integrable_sqLoss ν μ hΓ₂_meas hg_meas hΓ₂ hg
  have hfi : Integrable (fun p : V × Z =>
      sqLoss (Γ₁ p.1 p.2) (g p.1 p.2) - sqLoss (Γ₂ p.1 p.2) (g p.1 p.2)) (ν.prod μ) := h1.sub h2
  have hrisk : risk ν μ g Γ₁ - risk ν μ g Γ₂ = ∫ p : V × Z,
      (sqLoss (Γ₁ p.1 p.2) (g p.1 p.2) - sqLoss (Γ₂ p.1 p.2) (g p.1 p.2)) ∂(ν.prod μ) := by
    rw [integral_sub h1 h2]
    rfl
  /-- Step 2 (measurable hull). Let $S\supset V\setminus K$ be measurable with
  $\nu(S)=\nu^*(V\setminus K)=p$. Then $V\setminus S\subset K$, and $A:=S\times Z$ is
  measurable with $(\nu\otimes\mu)(A)=p$ and $(\nu\otimes\mu)(A^c)=1-p$. -/
  have hSm : MeasurableSet (toMeasurable ν Kᶜ) := measurableSet_toMeasurable ν Kᶜ
  have hSK : ∀ v, v ∉ toMeasurable ν Kᶜ → v ∈ K := fun v hv =>
    by_contra fun hvK => hv (subset_toMeasurable ν Kᶜ hvK)
  have hAm : MeasurableSet (toMeasurable ν Kᶜ ×ˢ (univ : Set Z)) := hSm.prod MeasurableSet.univ
  have hA : (ν.prod μ).real (toMeasurable ν Kᶜ ×ˢ (univ : Set Z)) = ν.real Kᶜ := by
    rw [measureReal_prod_prod, probReal_univ, mul_one, measureReal_def, measure_toMeasurable,
      measureReal_def]
  have hAc : (ν.prod μ).real (toMeasurable ν Kᶜ ×ˢ (univ : Set Z))ᶜ = 1 - ν.real Kᶜ := by
    rw [probReal_compl_eq_one_sub hAm, hA]
  /-- Step 3 (on the exceptional set). Both squared losses lie in $[0,4M^2]$, so
  $|f|\le4M^2$ everywhere and $|\int_Af|\le4M^2p$. -/
  have b1 := norm_setIntegral_le_of_norm_le_const (μ := ν.prod μ)
    (s := toMeasurable ν Kᶜ ×ˢ (univ : Set Z)) (C := 4 * M ^ 2)
    (f := fun p : V × Z => sqLoss (Γ₁ p.1 p.2) (g p.1 p.2) - sqLoss (Γ₂ p.1 p.2) (g p.1 p.2))
    (measure_lt_top _ _) fun p _ => by
      rw [Real.norm_eq_abs]
      have a1 := sqLoss_nonneg (Γ₁ p.1 p.2) (g p.1 p.2)
      have a2 := sqLoss_nonneg (Γ₂ p.1 p.2) (g p.1 p.2)
      have a3 := sqLoss_le (hΓ₁ p.1 p.2) (hg p.1 p.2)
      have a4 := sqLoss_le (hΓ₂ p.1 p.2) (hg p.1 p.2)
      exact abs_le.2 ⟨by linarith, by linarith⟩
  /-- Step 4 (off the exceptional set). For $(v,z)\in A^c$ we have $v\in K$, hence
  $|f(v,z)|\le4M|\Gamma_1(v,z)-\Gamma_2(v,z)|\le4M\varepsilon$ because the squared loss is
  $4M$-Lipschitz in the prediction on $[-M,M]$; so $|\int_{A^c}f|\le4M\varepsilon(1-p)$. -/
  have b2 := norm_setIntegral_le_of_norm_le_const (μ := ν.prod μ)
    (s := (toMeasurable ν Kᶜ ×ˢ (univ : Set Z))ᶜ) (C := 4 * M * ε)
    (f := fun p : V × Z => sqLoss (Γ₁ p.1 p.2) (g p.1 p.2) - sqLoss (Γ₂ p.1 p.2) (g p.1 p.2))
    (measure_lt_top _ _) fun p hp => by
      rw [Real.norm_eq_abs]
      have hpK : p.1 ∈ K := hSK p.1 fun hpS => hp ⟨hpS, mem_univ _⟩
      exact (abs_sqLoss_sub_le (hΓ₁ _ _) (hΓ₂ _ _) (hg _ _)).trans
        (mul_le_mul_of_nonneg_left (hε p.1 hpK p.2) (by positivity))
  /-- Step 5. Split $\int f=\int_Af+\int_{A^c}f$ and add the two bounds. -/
  rw [hA] at b1
  rw [hAc] at b2
  rw [hrisk, ← integral_add_compl hAm hfi, ← Real.norm_eq_abs]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- **Risk comparison with an exceptional set.** If two `[-M, M]`-valued predictors differ by
at most `ε ≥ 0` on `K × Z`, then their risks differ by at most `4 M ε + 4 M² ν(Kᶜ)`. The set
`K` need not be measurable. The hypothesis `0 ≤ ε` is needed only when `K` is empty (for
`K = ∅` and `ε < 0` the hypothesis on `K` is void and the right-hand side `4Mε + 4M²` can be
negative). -/
@[blueprint "lem:ext-risk-exceptional-set"
  (title := /-- Risk comparison with an exceptional set -/)
  (statement := /-- Let $\nu$, $\mu$ be probability measures on $V$ and $Z$, let
    $g,\Gamma_1,\Gamma_2:V\times Z\to[-M,M]$ be jointly measurable and $\varepsilon\ge0$. If
    $K\subset V$ (not necessarily measurable) and
    $|\Gamma_1(v,z)-\Gamma_2(v,z)|\le\varepsilon$ for all $v\in K$ and $z\in Z$, then
    \[
      \bigl|L[\Gamma_1]-L[\Gamma_2]\bigr|\le4M\varepsilon+4M^2\,\nu(V\setminus K) .
    \]
    Lemma \ref{lem:no-risk-ae-lipschitz} is the case $\nu(V\setminus K)=0$. The constant
    $4M^2$ cannot be improved: it is attained for every $\nu$ and every measurable $K$. -/)]
theorem abs_risk_sub_le_of_exceptional_set (ν : Measure V) [IsProbabilityMeasure ν]
    (μ : Measure Z) [IsProbabilityMeasure μ] {M ε : ℝ} (hε0 : 0 ≤ ε) {g Γ₁ Γ₂ : V → Z → ℝ}
    (hg : ∀ v z, |g v z| ≤ M) (hΓ₁ : ∀ v z, |Γ₁ v z| ≤ M) (hΓ₂ : ∀ v z, |Γ₂ v z| ≤ M)
    (hg_meas : Measurable (Function.uncurry g)) (hΓ₁_meas : Measurable (Function.uncurry Γ₁))
    (hΓ₂_meas : Measurable (Function.uncurry Γ₂)) (K : Set V)
    (hε : ∀ v ∈ K, ∀ z, |Γ₁ v z - Γ₂ v z| ≤ ε) :
    |risk ν μ g Γ₁ - risk ν μ g Γ₂| ≤ 4 * M * ε + 4 * M ^ 2 * ν.real Kᶜ := by
  /-- By Lemma \ref{lem:ext-risk-exceptional-set-convex} and
  $4M\varepsilon(1-p)\le4M\varepsilon$ for $M,\varepsilon,p\ge0$. -/
  obtain ⟨v₀⟩ : Nonempty V := ν.nonempty_of_neZero
  obtain ⟨z₀⟩ : Nonempty Z := μ.nonempty_of_neZero
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg v₀ z₀)
  have h := abs_risk_sub_le_of_exceptional_set_convex ν μ hg hΓ₁ hΓ₂ hg_meas hΓ₁_meas hΓ₂_meas K hε
  have h0 : 0 ≤ 4 * M * ε * ν.real Kᶜ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) hε0) measureReal_nonneg
  linarith

/-- **The constant `4 M²` is attained.** For all probability measures `ν`, `μ` and every
measurable set `K` there are `[-M, M]`-valued measurable predictors that agree on `K × Z` and
whose risks differ by exactly `4 M² ν(Kᶜ)`. -/
@[blueprint "lem:ext-risk-exceptional-set-attained"
  (title := /-- The constant of the exceptional set is attained -/)
  (statement := /-- Let $\nu$, $\mu$ be probability measures on $V$ and $Z$, $M\ge0$ and
    $K\subset V$ measurable. There are jointly measurable
    $g,\Gamma_1,\Gamma_2:V\times Z\to[-M,M]$ with $\Gamma_1=\Gamma_2$ on $K\times Z$ and
    \[
      \bigl|L[\Gamma_1]-L[\Gamma_2]\bigr|=4M^2\,\nu(V\setminus K)
    \]
    (take $g=\Gamma_2=M$ and $\Gamma_1=M$ on $K$, $\Gamma_1=-M$ off $K$): the bound of
    Lemma \ref{lem:ext-risk-exceptional-set} is attained for $\varepsilon=0$. -/)]
theorem exists_abs_risk_sub_eq_of_exceptional_set (ν : Measure V) [IsProbabilityMeasure ν]
    (μ : Measure Z) [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M) {K : Set V}
    (hK : MeasurableSet K) :
    ∃ g Γ₁ Γ₂ : V → Z → ℝ,
      (∀ v z, |g v z| ≤ M) ∧ (∀ v z, |Γ₁ v z| ≤ M) ∧ (∀ v z, |Γ₂ v z| ≤ M) ∧
      Measurable (Function.uncurry g) ∧ Measurable (Function.uncurry Γ₁) ∧
      Measurable (Function.uncurry Γ₂) ∧ (∀ v ∈ K, ∀ z, Γ₁ v z = Γ₂ v z) ∧
      |risk ν μ g Γ₁ - risk ν μ g Γ₂| = 4 * M ^ 2 * ν.real Kᶜ := by
  /-- Step 1. Take $g=\Gamma_2=M$ and $\Gamma_1(v,z)=M-2M\,1_{V\setminus K}(v)$; all are
  measurable with values in $\{-M,M\}$, and $\Gamma_1=\Gamma_2$ on $K\times Z$. -/
  refine ⟨fun _ _ => M, fun v _ => M - Kᶜ.indicator (fun _ => 2 * M) v, fun _ _ => M,
    fun _ _ => (abs_of_nonneg hM).le, fun v _ => ?_, fun _ _ => (abs_of_nonneg hM).le,
    measurable_const, ?_, measurable_const, fun v hv _ => ?_, ?_⟩
  · change |M - Kᶜ.indicator (fun _ => 2 * M) v| ≤ M
    by_cases hv : v ∈ K
    · simp [hv, abs_of_nonneg hM]
    · have e : M - Kᶜ.indicator (fun _ => 2 * M) v = -M := by
        simp [hv]
        ring
      rw [e, abs_neg, abs_of_nonneg hM]
  · exact measurable_const.sub ((measurable_const.indicator hK.compl).comp measurable_fst)
  · simp [hv]
  /-- Step 2. $L[\Gamma_2]=0$, and $|\Gamma_1-g|^2=4M^2\,1_{(V\setminus K)\times Z}$, so
  $L[\Gamma_1]=4M^2(\nu\otimes\mu)((V\setminus K)\times Z)=4M^2\nu(V\setminus K)$. -/
  · have e1 : risk ν μ (fun _ _ => M) (fun _ _ => M) = 0 := by simp [risk, sqLoss]
    have e2 : (fun p : V × Z => sqLoss (M - Kᶜ.indicator (fun _ => 2 * M) p.1) M) =
        (Kᶜ ×ˢ (univ : Set Z)).indicator fun _ => 4 * M ^ 2 := by
      funext p
      by_cases hp : p.1 ∈ K
      · simp [sqLoss, hp]
      · simp [sqLoss, hp]
        ring
    have e3 : risk ν μ (fun _ _ => M) (fun v _ => M - Kᶜ.indicator (fun _ => 2 * M) v) =
        4 * M ^ 2 * ν.real Kᶜ := by
      unfold risk
      rw [e2, integral_indicator_const _ (hK.compl.prod MeasurableSet.univ),
        measureReal_prod_prod, probReal_univ, mul_one, smul_eq_mul, mul_comm]
    rw [e1, e3, sub_zero, abs_of_nonneg (by positivity)]

end Risk

/-! ### Tightness of Borel probability measures on the space of initial data -/

section Tight

/-- **Finite Borel measures on a complete separable metric space are tight**, in real form: for
every `ε > 0` there is a compact set whose complement has measure at most `ε`. (Mathlib:
`MeasureTheory.isTightMeasureSet_singleton`.) -/
@[blueprint "lem:ext-tight-real"
  (title := /-- Tightness of a finite Borel measure -/)
  (statement := /-- Let $\nu$ be a finite Borel measure on a second-countable completely
    pseudo-metrizable space $E$ (for instance a complete separable metric space). For every
    $\varepsilon>0$ there is a compact set $K\subset E$ with
    $\nu(E\setminus K)\le\varepsilon$. -/)]
theorem exists_isCompact_measureReal_compl_le {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [IsCompletelyPseudoMetrizableSpace α] [SecondCountableTopology α]
    [BorelSpace α] (ν : Measure α) [IsFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set α, IsCompact K ∧ ν.real Kᶜ ≤ ε := by
  /-- The singleton $\{\nu\}$ is a tight set of measures (Ulam's theorem, in Mathlib); apply
  the characterization of tightness with $\varepsilon$ and pass to real numbers. -/
  obtain ⟨K, hK, hKν⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le (S := {ν})).1
    isTightMeasureSet_singleton (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  exact ⟨K, hK, ENNReal.toReal_le_of_le_ofReal hε.le (hKν ν rfl)⟩

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X]

/-- **Every finite Borel measure on `U_{0,R}` is tight.** For a compact metrizable space `X`
(compact, Hausdorff, second countable), the closed ball `U_{0,R}` of `C(X)` is a complete
separable metric space, so for every finite Borel measure `ν` on it and every `ε > 0` there is
a compact `K ⊂ U_{0,R}` with `ν(Kᶜ) ≤ ε`. -/
@[blueprint "lem:ext-tight-initial-data"
  (title := /-- Tightness of the law of the initial data -/)
  (statement := /-- Let $X$ be a compact metrizable space (compact, Hausdorff and second
    countable; for instance $\mathbb T^d$ or the closure of a bounded domain). Then
    $U_{0,R}=\{u_0\in C(X):\|u_0\|_{L^\infty}\le R\}$ is a complete separable metric space,
    and every finite Borel measure $\nu$ on $U_{0,R}$ is tight: for every $\varepsilon>0$
    there is a compact $K\subset U_{0,R}$ with $\nu(U_{0,R}\setminus K)\le\varepsilon$. -/)]
theorem exists_isCompact_initialData_compl_le {R : ℝ} (ν : Measure (InitialData X R))
    [IsFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (InitialData X R), IsCompact K ∧ ν.real Kᶜ ≤ ε := by
  /-- $C(X)$ is second countable because $X$ is compact and second countable, and
  $U_{0,R}$ is closed in the complete space $C(X)$; apply Lemma \ref{lem:ext-tight-real}. -/
  exact exists_isCompact_measureReal_compl_le ν hε

end Tight

namespace Torus

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-! ### The implementation error with an exceptional set -/

/-- **Implementation error with an exceptional set.** For every probability measure `ν` on
`U_{0,R}` (no hypothesis on its support) and every set `K` of initial data (not necessarily
measurable or compact),
`ε_imp^FNO(N, ℓ, η) ≤ 4M((1-δ^ℓ)/(1-δ) T η + a_N(ℓ; K)) + 4 M² ν(Kᶜ)`, where `a_N(ℓ; K)` is
the Fourier truncation error over `K`. `Torus.implError_fno_le` is the case `ν(Kᶜ) = 0`. -/
@[blueprint "lem:ext-impl-error-exceptional-set"
  (title := /-- Implementation error of the Picard-type FNO with an exceptional set -/)
  (statement := /-- Assume \eqref{key_para}. Let $\nu$ be any probability measure on
    $U_{0,R}$, $\mu$ a probability measure on $Q_T$, $g:U_{0,R}\times Q_T\to[-M,M]$ jointly
    measurable, and let $F\mapsto\rho_F$ be a family of ReLU networks with
    \eqref{eq:F:rho-F-approx} for some $\eta$. Then for every set $K\subset U_{0,R}$ and all
    $\ell,N$,
    \[
      \varepsilon_{\rm imp}^{\rm FNO}(N,\ell,\eta)
      \le4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell;K)\right\}
      +4M^2\,\nu(U_{0,R}\setminus K),
    \]
    where $a_N(\ell;K)$ is the Fourier truncation error \eqref{eq:F:a-N-ell-definition} with
    the supremum over $u_0\in K$. For $\nu(U_{0,R}\setminus K)=0$ this is
    \eqref{eq:F:fno-implementation-error}. -/)]
theorem implError_fno_le_of_exceptional_set (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    (K : Set (InitialData (UnitAddTorus (Fin d)) R))
    {g : InitialData (UnitAddTorus (Fin d)) R → QuerySpace (UnitAddTorus (Fin d)) T → ℝ}
    (hg : ∀ u₀ z, |g u₀ z| ≤ M) (hg_meas : Measurable (Function.uncurry g)) (ℓ N : ℕ) {H : ℕ}
    {η : ℝ} {ρF : lipClass M L → ShallowReLU H} (hρF : ∀ F, IsReLUApprox L η F.val (ρF F)) :
    implError ν μ g (fun F : lipClass M L => (picardSystem d h).b F ℓ)
        (fnoEmbed d N ℓ h.M_nonneg ρF) ≤
      4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + fourierError d h K ℓ N) +
        4 * M ^ 2 * ν.real Kᶜ := by
  /-- Step 1. The sup bound
  $\varepsilon:=\frac{1-\delta^\ell}{1-\delta}T\eta+a_N(\ell;K)$ is nonnegative: $\eta\ge0$
  because $|F(0)-\rho_F(0)|\le\eta$, and $a_N(\ell;K)\ge0$. -/
  have hM := h.M_nonneg
  have hη : 0 ≤ η := (abs_nonneg _).trans ((hρF default).approx ⟨0, ⟨by linarith, hM⟩⟩)
  have hc : 0 ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) := (picardSystem d h).geomFactor_nonneg ℓ
  have hε : 0 ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + fourierError d h K ℓ N :=
    add_nonneg (mul_nonneg (mul_nonneg hc h.T_nonneg) hη) (fourierError_nonneg d h K ℓ N)
  /-- Step 2. For every $F$, the embedded predictor and the Picard model are
  $[-M,M]$-valued, jointly measurable, and differ by at most $\varepsilon$ on $K\times Q_T$
  (the pointwise form of \eqref{eq:F:implementation-sup-error}, which holds for every set of
  initial data). Apply Lemma \ref{lem:ext-risk-exceptional-set} and take the supremum over
  $F$. -/
  refine ciSup_le fun F => ?_
  exact abs_risk_sub_le_of_exceptional_set ν μ hε hg
    (fun u₀ z => abs_fnoPredictor_le d N ℓ h.M_nonneg (ρF F) u₀ z)
    (fun u₀ z => (picardSystem d h).abs_eval_le _ z) hg_meas
    (measurable_uncurry_fnoPredictor d N ℓ h (hρF F).mem) (measurable_uncurry_b d h F ℓ) K
    (fun u₀ hu₀ z => abs_fnoEmbed_sub_b_le d h ℓ N hρF F hu₀ z)

/-! ### The Fourier truncation error of a law -/

/-- The Fourier truncation error of a law `ν` of the initial data,
`a_N^ν(ℓ) = inf_{K compact} (a_N(ℓ; K) + M ν(Kᶜ))`: the best compromise between the Fourier
truncation error over a compact set `K` and the mass that `ν` leaves outside `K`. It depends
on `d, R, M, L, T, ν, ℓ, N` only. (Meaningful for a finite measure `ν`; the infimum is over a
nonempty family that is bounded below by `0`.) -/
@[blueprint "def:ext-tight-fourier-error"
  (title := /-- Fourier truncation error of a law -/)
  (statement := /-- For a finite Borel measure $\nu$ on $U_{0,R}$ define
    \[
      a_N^\nu(\ell):=\inf_{K\subset U_{0,R}\ \text{compact}}
      \bigl\{a_N(\ell;K)+M\,\nu(U_{0,R}\setminus K)\bigr\},
    \]
    where $a_N(\ell;K)$ is the Fourier truncation error \eqref{eq:F:a-N-ell-definition} with
    the supremum over $u_0\in K$. The infimum is over a nonempty family of nonnegative
    numbers. -/)]
noncomputable def tightFourierError (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) (ℓ N : ℕ) : ℝ :=
  ⨅ K : {K : Set (InitialData (UnitAddTorus (Fin d)) R) // IsCompact K},
    (fourierError d h K.val ℓ N + M * ν.real K.valᶜ)

/-- The family in the definition of `tightFourierError` is bounded below by `0`. -/
@[blueprint "lem:ext-tight-fourier-error-bdd"
  (statement := /-- For every compact $K\subset U_{0,R}$,
    $a_N(\ell;K)+M\nu(U_{0,R}\setminus K)\ge0$: the infimum defining $a_N^\nu(\ell)$ is over
    a family that is bounded below. -/)]
theorem bddBelow_tightFourierError (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) (ℓ N : ℕ) :
    BddBelow (range fun K : {K : Set (InitialData (UnitAddTorus (Fin d)) R) // IsCompact K} =>
      fourierError d h K.val ℓ N + M * ν.real K.valᶜ) :=
  ⟨0, by
    rintro _ ⟨K, rfl⟩
    exact add_nonneg (fourierError_nonneg d h K.val ℓ N)
      (mul_nonneg h.M_nonneg measureReal_nonneg)⟩

@[blueprint "lem:ext-tight-fourier-error-nonneg"
  (statement := /-- $a_N^\nu(\ell)\ge0$. -/)]
theorem tightFourierError_nonneg (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) (ℓ N : ℕ) :
    0 ≤ tightFourierError d h ν ℓ N :=
  Real.iInf_nonneg fun K => add_nonneg (fourierError_nonneg d h K.val ℓ N)
    (mul_nonneg h.M_nonneg measureReal_nonneg)

/-- `a_N^ν(ℓ) ≤ a_N(ℓ; K) + M ν(Kᶜ)` for every compact `K`. -/
@[blueprint "lem:ext-tight-fourier-error-le"
  (statement := /-- For every compact $K\subset U_{0,R}$,
    $a_N^\nu(\ell)\le a_N(\ell;K)+M\,\nu(U_{0,R}\setminus K)$. -/)]
theorem tightFourierError_le (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) (ℓ N : ℕ)
    {K : Set (InitialData (UnitAddTorus (Fin d)) R)} (hK : IsCompact K) :
    tightFourierError d h ν ℓ N ≤ fourierError d h K ℓ N + M * ν.real Kᶜ :=
  ciInf_le (bddBelow_tightFourierError d h ν ℓ N) ⟨K, hK⟩

/-- **The statements of the paper are special cases**: if `ν` is concentrated on a compact set
`U₀`, then `a_N^ν(ℓ) ≤ a_N(ℓ; U₀)`, the Fourier truncation error of Theorems 7.2 and 7.4. -/
@[blueprint "lem:ext-tight-fourier-error-support"
  (title := /-- Laws with compact support -/)
  (statement := /-- If $U_0\subset U_{0,R}$ is compact and $\nu(U_{0,R}\setminus U_0)=0$, then
    $a_N^\nu(\ell)\le a_N(\ell;U_0)$, the Fourier truncation error of
    Theorem \ref{thm:F:implementation-error-restated} and
    Theorem \ref{thm:torus-fno-generalization}: the bounds of this module imply those of the
    paper. -/)]
theorem tightFourierError_le_fourierError (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) (ℓ N : ℕ)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsCompact U₀) (hν : ν U₀ᶜ = 0) :
    tightFourierError d h ν ℓ N ≤ fourierError d h U₀ ℓ N := by
  have h1 := tightFourierError_le d h ν ℓ N hU₀
  rwa [measureReal_def, hν, ENNReal.toReal_zero, mul_zero, add_zero] at h1

/-- `a_N^ν(ℓ) ≤ M` for a probability measure (take `K = ∅`): the bound
`4 M a_N^ν(ℓ)` never exceeds the trivial bound `4 M²` of a difference of risks. -/
@[blueprint "lem:ext-tight-fourier-error-le-M"
  (statement := /-- For a probability measure $\nu$, $a_N^\nu(\ell)\le M$ (take
    $K=\emptyset$). -/)]
theorem tightFourierError_le_M (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν] (ℓ N : ℕ) :
    tightFourierError d h ν ℓ N ≤ M := by
  have h1 := tightFourierError_le d h ν ℓ N isCompact_empty
  have h2 : fourierError d h (∅ : Set (InitialData (UnitAddTorus (Fin d)) R)) ℓ N = 0 := by
    unfold fourierError
    exact Real.iSup_of_isEmpty _
  rwa [h2, compl_empty, probReal_univ, mul_one, zero_add] at h1

/-- **The Fourier truncation error of a law tends to zero**: for every finite Borel measure
`ν` on `U_{0,R}` (no hypothesis on its support) and every fixed `ℓ`, `a_N^ν(ℓ) → 0` as
`N → ∞`. -/
@[blueprint "lem:ext-tight-fourier-error-tendsto"
  (title := /-- The Fourier truncation error of a law tends to zero -/)
  (statement := /-- Assume \eqref{key_para}. For every finite Borel measure $\nu$ on
    $U_{0,R}$ and every fixed $\ell$, $a_N^\nu(\ell)\to0$ as $N\to\infty$. -/)]
theorem tendsto_tightFourierError (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsFiniteMeasure ν] (ℓ : ℕ) :
    Tendsto (fun N : ℕ => tightFourierError d h ν ℓ N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM := h.M_nonneg
  /-- Step 1 (tightness). By Lemma \ref{lem:ext-tight-initial-data} there is a compact
  $K\subset U_{0,R}$ with $\nu(U_{0,R}\setminus K)\le\varepsilon/(2(M+1))$, so
  $M\nu(U_{0,R}\setminus K)\le\varepsilon/2$. -/
  obtain ⟨K, hK, hKν⟩ := exists_isCompact_initialData_compl_le ν
    (ε := ε / (2 * (M + 1))) (by positivity)
  have h1 : M * ν.real Kᶜ ≤ ε / 2 := by
    have h2 : M * ν.real Kᶜ ≤ M * (ε / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hKν hM
    have h3 : M * (ε / (2 * (M + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact h2.trans h3
  /-- Step 2. Since $K$ is compact, $a_N(\ell;K)\to0$
  (Theorem \ref{thm:F:implementation-error-restated}, \texttt{eq:F:fourier-error-recursion}): for
  $N$ large $a_N(\ell;K)<\varepsilon/2$, hence
  $0\le a_N^\nu(\ell)\le a_N(\ell;K)+M\nu(U_{0,R}\setminus K)<\varepsilon$. -/
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((tendsto_fourierError d h hK ℓ).eventually_lt_const (show (0 : ℝ) < ε / 2 by positivity))
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tightFourierError_nonneg d h ν ℓ N)]
  have h4 := tightFourierError_le d h ν ℓ N hK
  have h5 := hN₀ N hN
  linarith

/-! ### Theorem 7.2 (c) without the support hypothesis -/

/-- **Implementation error for an arbitrary law of the initial data.** For every probability
measure `ν` on `U_{0,R}` (no hypothesis on its support),
`ε_imp^FNO(N, ℓ, η) ≤ 4M((1-δ^ℓ)/(1-δ) T η + a_N^ν(ℓ))` with the Fourier truncation error
`a_N^ν(ℓ) = tightFourierError d h ν ℓ N` of the law `ν`. -/
@[blueprint "lem:ext-tight-impl-error"
  (title := /-- Implementation error for an arbitrary law, explicit sequence -/)
  (statement := /-- Assume \eqref{key_para}. Let $\nu$ be any Borel probability measure on
    $U_{0,R}$, $\mu$ a probability measure on $Q_T$, $g:U_{0,R}\times Q_T\to[-M,M]$ jointly
    measurable, and let $F\mapsto\rho_F$ be a family of ReLU networks with
    \eqref{eq:F:rho-F-approx} for some $\eta$. Then for all $\ell,N$,
    \[
      \varepsilon_{\rm imp}^{\rm FNO}(N,\ell,\eta)
      \le4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N^\nu(\ell)\right\},
    \]
    with $a_N^\nu(\ell)$ of Definition \ref{def:ext-tight-fourier-error}. -/)]
theorem implError_fno_le_tightFourierError (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    {g : InitialData (UnitAddTorus (Fin d)) R → QuerySpace (UnitAddTorus (Fin d)) T → ℝ}
    (hg : ∀ u₀ z, |g u₀ z| ≤ M) (hg_meas : Measurable (Function.uncurry g)) (ℓ N : ℕ) {H : ℕ}
    {η : ℝ} {ρF : lipClass M L → ShallowReLU H} (hρF : ∀ F, IsReLUApprox L η F.val (ρF F)) :
    implError ν μ g (fun F : lipClass M L => (picardSystem d h).b F ℓ)
        (fnoEmbed d N ℓ h.M_nonneg ρF) ≤
      4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + tightFourierError d h ν ℓ N) := by
  have hM := h.M_nonneg
  /-- Step 1. For every compact $K$, Lemma \ref{lem:ext-impl-error-exceptional-set} gives
  $\varepsilon_{\rm imp}^{\rm FNO}-4M\frac{1-\delta^\ell}{1-\delta}T\eta
    \le4M\{a_N(\ell;K)+M\nu(U_{0,R}\setminus K)\}$. -/
  have key : ∀ K : {K : Set (InitialData (UnitAddTorus (Fin d)) R) // IsCompact K},
      implError ν μ g (fun F : lipClass M L => (picardSystem d h).b F ℓ)
          (fnoEmbed d N ℓ h.M_nonneg ρF) -
        4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η) ≤
      4 * M * (fourierError d h K.val ℓ N + M * ν.real K.valᶜ) := by
    intro K
    have h1 := implError_fno_le_of_exceptional_set d h ν μ K.val hg hg_meas ℓ N hρF
    linarith
  /-- Step 2. The left-hand side does not depend on $K$: take the infimum over the compact
  sets, and use $\inf_K4M\,x_K=4M\inf_Kx_K$ for $M\ge0$. -/
  have : Nonempty {K : Set (InitialData (UnitAddTorus (Fin d)) R) // IsCompact K} :=
    ⟨⟨∅, isCompact_empty⟩⟩
  have h2 := le_ciInf key
  rw [← Real.mul_iInf_of_nonneg (by positivity)] at h2
  unfold tightFourierError
  linarith

/-- **Theorem 7.2 (c) without the support hypothesis** (extension of `implError_fno_le` and
of part (c) of `thm_torus_implementation_error`). For every Borel probability measure `ν`
on `U_{0,R}` and every `ℓ` there is a sequence `a_N(ℓ) → 0`, depending only on
`d, R, M, L, T, ν, ℓ`, such that the implementation error of `embed_{N,η}` is at most
`4M((1-δ^ℓ)/(1-δ) T η + a_N(ℓ))` for every law `μ` of the query points, every bounded
measurable target, every `N`, every `η` and every family of networks within `η`. -/
@[blueprint "thm:ext-impl-error-tight"
  (title := /-- Implementation error of the Picard-type FNO for an arbitrary law of the
    initial data -/)
  (statement := /-- Assume \eqref{key_para} and let $\nu$ be any Borel probability measure on
    $U_{0,R}$ (no compact set $U_0$ with $\nu(U_{0,R}\setminus U_0)=0$ is assumed). For each
    fixed $\ell$ there is a sequence $a_N(\ell)\to0$ as $N\to\infty$, depending only on
    $d,R,M,L,T,\nu,\ell$, such that for every probability measure $\mu$ on $Q_T$, every
    jointly measurable target $g:U_{0,R}\times Q_T\to[-M,M]$, every $N$, every $\eta$ and
    every family $F\mapsto\rho_F$ of ReLU networks with \eqref{eq:F:rho-F-approx},
    \[
      \varepsilon_{\rm imp}^{\rm FNO}(N,\ell,\eta)
      \le4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell)\right\}.
    \]
    One may take $a_N(\ell)=a_N^\nu(\ell)$ (Definition \ref{def:ext-tight-fourier-error}),
    which is at most the sequence of Theorem \ref{thm:F:implementation-error-restated} when $\nu$
    is concentrated on a compact set. -/)]
theorem implError_fno_le_tight (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν] (ℓ : ℕ) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      ∀ (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
        (g : InitialData (UnitAddTorus (Fin d)) R → QuerySpace (UnitAddTorus (Fin d)) T → ℝ),
        (∀ u₀ z, |g u₀ z| ≤ M) → Measurable (Function.uncurry g) →
        ∀ (N H : ℕ) (η : ℝ) (ρF : lipClass M L → ShallowReLU H),
          (∀ F, IsReLUApprox L η F.val (ρF F)) →
          implError ν μ g (fun F : lipClass M L => (picardSystem d h).b F ℓ)
              (fnoEmbed d N ℓ h.M_nonneg ρF) ≤
            4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a N) := by
  /-- Take $a_N(\ell):=a_N^\nu(\ell)$: it tends to $0$ by
  Lemma \ref{lem:ext-tight-fourier-error-tendsto} (tightness of $\nu$), and the bound is
  Lemma \ref{lem:ext-tight-impl-error}. -/
  exact ⟨fun N => tightFourierError d h ν ℓ N, tendsto_tightFourierError d h ν ℓ,
    fun μ _ _ hg hg_meas N _ _ _ hρF =>
      implError_fno_le_tightFourierError d h ν μ hg hg_meas ℓ N hρF⟩

/-! ### Theorem 7.4 without the support hypothesis -/

/-- **Generalization bound with an exceptional set, for all families of networks on one
event.** For every probability measure `ν` on `U_{0,R}` and any jointly measurable target `g`
with `|g| ≤ M` there is a measurable event of probability at least `1 - ζ`, depending only on
`g`, `ℓ`, `n`, `q`, `ζ`, on which, for every set `K` of initial data, every `N`, every `η`,
every family of networks within `η` and every `η_erm`-approximate empirical risk minimizer
`F̂`, `L[Γ^FNO_{N,ℓ,ρ_F̂}] ≤ 4M((1-δ^ℓ)/(1-δ) T η + a_N(ℓ; K)) + 4 M² ν(Kᶜ) + inf_F L[b_{F,ℓ}]
  + 16 C₀ M² √(L T (1-δ^ℓ)/((1-δ) n)) + 16 M² √(log(4/ζ)/(2n)) + η_erm`. -/
@[blueprint "thm:ext-torus-fno-generalization-exceptional-set"
  (title := /-- Generalization bound of the Picard-type FNO with an exceptional set -/)
  (statement := /-- Assume \eqref{key_para}. Let $\nu$ be any probability measure on
    $U_{0,R}$, $\mu$ a probability measure on $Q_T$, $g:U_{0,R}\times Q_T\to[-M,M]$ any
    jointly measurable target, $\ell\in\mathbb N$, $n,q\ge1$ and $\zeta>0$. There is a
    measurable event of probability at least $1-\zeta$ on which, simultaneously for every set
    $K\subset U_{0,R}$, every $N$, every $\eta$, every family $F\mapsto\rho_F$ of ReLU
    networks with \eqref{eq:F:rho-F-approx}, every $\eta_{\rm erm}$ and every
    $\eta_{\rm erm}$-approximate empirical risk minimizer $\widehat F$ over
    $\mathcal B_\ell^{\Omega_{\rm eq}}$,
    \[
    \begin{aligned}
      L\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}\right]\le\;&
      4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell;K)\right\}
      +4M^2\,\nu(U_{0,R}\setminus K)
      +\inf_{F\in\mathcal F_{M,L}}L[b_{F,\ell}]\\
      &+16\,C_0M^2\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}}
      +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta_{\rm erm},
    \end{aligned}
    \]
    where $C_0=24\sqrt{12\log3}$ and $a_N(\ell;K)$ is the Fourier truncation error
    \eqref{eq:F:a-N-ell-definition} over $K$. With $K$ a compact set (for instance a Sobolev
    ball) this is the bound of Theorem \ref{thm:ext-torus-fno-generalization-agnostic} for
    initial data in $K$ plus the term $4M^2\,\nu(U_{0,R}\setminus K)$ for the probability of
    leaving $K$. -/)]
theorem torus_fno_generalization_exceptional_set_of_family (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    (g : InitialData (UnitAddTorus (Fin d)) R → QuerySpace (UnitAddTorus (Fin d)) T → ℝ)
    (hg : ∀ u₀ z, |g u₀ z| ≤ M) (hg_meas : Measurable (Function.uncurry g))
    (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ G : Set (BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
        (QuerySpace (UnitAddTorus (Fin d)) T)),
      MeasurableSet G ∧ 1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ (K : Set (InitialData (UnitAddTorus (Fin d)) R)) (N H : ℕ) (η : ℝ)
        (ρF : lipClass M L → ShallowReLU H), (∀ F, IsReLUApprox L η F.val (ρF F)) →
        ∀ (ηerm : ℝ) (Fhat : lipClass M L),
          IsApproxERM g (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ηerm Fhat →
          risk ν μ g (fnoEmbed d N ℓ h.M_nonneg ρF Fhat) ≤
            4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + fourierError d h K ℓ N) +
              4 * M ^ 2 * ν.real Kᶜ +
              (⨅ F : lipClass M L, risk ν μ g ((picardSystem d h).b F ℓ)) +
              16 * (24 * √(12 * Real.log 3)) * M ^ 2 *
                √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) +
              16 * M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + ηerm := by
  /-- Step 1. Take the event of Theorem \ref{thm:ext-torus-generalization-class}, on which
  $L[b_{\widehat F,\ell}]\le\inf_FL[b_{F,\ell}]
    +16C_0M^2\sqrt{LT(1-\delta^\ell)/((1-\delta)n)}+16M^2\sqrt{\log(4/\zeta)/(2n)}
    +\eta_{\rm erm}$; it involves neither the implementation nor the support of $\nu$. -/
  obtain ⟨G, hG, hGprob, hGbound⟩ :=
    torus_generalization_agnostic_class d h ν μ g hg hg_meas ℓ hn hq hζ
  refine ⟨G, hG, hGprob, fun S hS K N H η ρF hρF ηerm Fhat hFhat => ?_⟩
  have h1 := hGbound S hS ηerm Fhat hFhat
  /-- Step 2. The embedded predictors and the Picard models are $[-M,M]$-valued, so
  $L[\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}]\le L[b_{\widehat F,\ell}]
    +\varepsilon_{\rm imp}^{\rm FNO}(N,\ell,\eta)$; bound the implementation error by
  Lemma \ref{lem:ext-impl-error-exceptional-set}. -/
  have h2 := implError_fno_le_of_exceptional_set d h ν μ K hg hg_meas ℓ N hρF
  have h3 := risk_embed_le_add_implError ν μ
    (b := fun F : lipClass M L => (picardSystem d h).b F ℓ)
    (embed := fnoEmbed d N ℓ h.M_nonneg ρF) hg
    (fun F u₀ z => (picardSystem d h).abs_eval_le _ z)
    (fun F u₀ z => abs_fnoPredictor_le d N ℓ h.M_nonneg (ρF F) u₀ z) Fhat
  linarith

/-- **Theorem 7.4 for an arbitrary law of the initial data, for all families of networks on
one event.** For every Borel probability measure `ν` on `U_{0,R}` (no hypothesis on its
support) and any jointly measurable target `g` with `|g| ≤ M` there is a measurable event of
probability at least `1 - ζ` on which the bound holds for every `N`, every `η`, every family
of networks within `η` and every `η_erm`-approximate empirical risk minimizer `F̂`, with the
Fourier truncation error `a_N^ν(ℓ) = tightFourierError d h ν ℓ N` of the law `ν`. -/
@[blueprint "thm:ext-torus-fno-generalization-tight-family"
  (title := /-- Generalization bound of the Picard-type FNO for an arbitrary law, uniform in
    the implementation -/)
  (statement := /-- Assume \eqref{key_para}. Let $\nu$ be any Borel probability measure on
    $U_{0,R}$, $\mu$ a probability measure on $Q_T$, $g:U_{0,R}\times Q_T\to[-M,M]$ any
    jointly measurable target, $\ell\in\mathbb N$, $n,q\ge1$ and $\zeta>0$. There is a
    measurable event of probability at least $1-\zeta$ on which, simultaneously for every $N$,
    every $\eta$, every family $F\mapsto\rho_F$ of ReLU networks with
    \eqref{eq:F:rho-F-approx}, every $\eta_{\rm erm}$ and every $\eta_{\rm erm}$-approximate
    empirical risk minimizer $\widehat F$ over $\mathcal B_\ell^{\Omega_{\rm eq}}$,
    \[
    \begin{aligned}
      L\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}\right]\le\;&
      4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N^\nu(\ell)\right\}
      +\inf_{F\in\mathcal F_{M,L}}L[b_{F,\ell}]\\
      &+16\,C_0M^2\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}}
      +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta_{\rm erm},
    \end{aligned}
    \]
    where $C_0=24\sqrt{12\log3}$ and $a_N^\nu(\ell)$ is the Fourier truncation error of the
    law $\nu$ (Definition \ref{def:ext-tight-fourier-error}). -/)]
theorem torus_fno_generalization_tight_of_family (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    (g : InitialData (UnitAddTorus (Fin d)) R → QuerySpace (UnitAddTorus (Fin d)) T → ℝ)
    (hg : ∀ u₀ z, |g u₀ z| ≤ M) (hg_meas : Measurable (Function.uncurry g))
    (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ G : Set (BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
        (QuerySpace (UnitAddTorus (Fin d)) T)),
      MeasurableSet G ∧ 1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ (N H : ℕ) (η : ℝ) (ρF : lipClass M L → ShallowReLU H),
        (∀ F, IsReLUApprox L η F.val (ρF F)) →
        ∀ (ηerm : ℝ) (Fhat : lipClass M L),
          IsApproxERM g (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ηerm Fhat →
          risk ν μ g (fnoEmbed d N ℓ h.M_nonneg ρF Fhat) ≤
            4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + tightFourierError d h ν ℓ N) +
              (⨅ F : lipClass M L, risk ν μ g ((picardSystem d h).b F ℓ)) +
              16 * (24 * √(12 * Real.log 3)) * M ^ 2 *
                √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) +
              16 * M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + ηerm := by
  /-- Step 1. Take the event of Theorem \ref{thm:ext-torus-generalization-class}, which
  involves neither the implementation nor the support of $\nu$. -/
  obtain ⟨G, hG, hGprob, hGbound⟩ :=
    torus_generalization_agnostic_class d h ν μ g hg hg_meas ℓ hn hq hζ
  refine ⟨G, hG, hGprob, fun S hS N H η ρF hρF ηerm Fhat hFhat => ?_⟩
  have h1 := hGbound S hS ηerm Fhat hFhat
  /-- Step 2. $L[\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}]\le L[b_{\widehat F,\ell}]
    +\varepsilon_{\rm imp}^{\rm FNO}(N,\ell,\eta)$, and the implementation error is bounded
  by Lemma \ref{lem:ext-tight-impl-error}, which needs no hypothesis on the support of
  $\nu$. -/
  have h2 := implError_fno_le_tightFourierError d h ν μ hg hg_meas ℓ N hρF
  have h3 := risk_embed_le_add_implError ν μ
    (b := fun F : lipClass M L => (picardSystem d h).b F ℓ)
    (embed := fnoEmbed d N ℓ h.M_nonneg ρF) hg
    (fun F u₀ z => (picardSystem d h).abs_eval_le _ z)
    (fun F u₀ z => abs_fnoPredictor_le d N ℓ h.M_nonneg (ρF F) u₀ z) Fhat
  linarith

/-- **Theorem 7.4 for every Borel probability measure on `U_{0,R}`, arbitrary target.** The
statement of `thm_torus_fno_generalization_agnostic` without the compact set `U₀`: `ν` is any
Borel probability measure on `U_{0,R}` and the target is any jointly measurable function with
values in `[-M, M]`. There is an event of probability at least `1 - ζ`, the same for all
Fourier cutoffs `N`, all `η` and all families of networks, on which every `η_erm`-approximate
empirical risk minimizer satisfies the bound with the Fourier truncation error `a_N^ν(ℓ)` of
the law `ν`; `a_N^ν(ℓ) → 0` as `N → ∞`; and for every `η > 0` there is a family of networks of
width `H ≤ 3 (1 + M L / η)`. -/
@[blueprint "thm:ext-torus-fno-generalization-tight"
  (title := /-- Agnostic generalization error bound for the Picard-type FNO, arbitrary law of
    the initial data -/)
  (statement := /-- Assume \eqref{key_para}. Let $\nu$ be \emph{any} Borel probability
    measure on $U_{0,R}$ (the hypothesis of Theorem \ref{thm:torus-fno-generalization} that
    $\nu$ is concentrated on a compact set $U_0$ is dropped), $\mu$ a probability measure on
    $Q_T$, $g:U_{0,R}\times Q_T\to[-M,M]$ any jointly measurable target, $\ell\in\mathbb N$,
    $n,q\ge1$ and $\zeta>0$. Then:
    \begin{enumerate}
    \item there is a measurable event of probability at least $1-\zeta$ on which, for all
      $N$, all $\eta$, all families $F\mapsto\rho_F$ of ReLU networks (of any width $H$) with
      \eqref{eq:F:rho-F-approx}, all $\eta_{\rm erm}$ and all $\eta_{\rm erm}$-approximate
      empirical risk minimizers $\widehat F$ over $\mathcal B_\ell^{\Omega_{\rm eq}}$,
      \[
      \begin{aligned}
        L\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}\right]\le\;&
        4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N^\nu(\ell)\right\}
        +\inf_{F\in\mathcal F_{M,L}}L[b_{F,\ell}]\\
        &+16\,C_0M^2\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}}
        +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta_{\rm erm},
        \qquad C_0=24\sqrt{12\log3}\le88 ;
      \end{aligned}
      \]
    \item $a_N^\nu(\ell)\to0$ as $N\to\infty$, where $a_N^\nu(\ell)$ is the Fourier truncation
      error of the law $\nu$ (Definition \ref{def:ext-tight-fourier-error}), which depends
      only on $d,R,M,L,T,\nu,\ell,N$ and is at most the $a_N(\ell)$ of
      Theorem \ref{thm:torus-fno-generalization} when $\nu$ is concentrated on a compact set;
    \item for every $\eta>0$ there is such a family of networks, of one width
      $H\le3(1+ML\eta^{-1})$.
    \end{enumerate} -/)]
theorem thm_torus_fno_generalization_tight (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    (g : InitialData (UnitAddTorus (Fin d)) R → QuerySpace (UnitAddTorus (Fin d)) T → ℝ)
    (hg : ∀ u₀ z, |g u₀ z| ≤ M) (hg_meas : Measurable (Function.uncurry g)) (ℓ : ℕ)
    {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {ζ : ℝ} (hζ : 0 < ζ) :
    (∃ G : Set (BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
          (QuerySpace (UnitAddTorus (Fin d)) T)),
        MeasurableSet G ∧ 1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
        ∀ S ∈ G, ∀ (N H : ℕ) (η : ℝ) (ρF : lipClass M L → ShallowReLU H),
          (∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F)) →
          ∀ (ηerm : ℝ) (Fhat : lipClass M L),
          IsApproxERM g (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ηerm Fhat →
          risk ν μ g (fnoEmbed d N ℓ h.M_nonneg ρF Fhat) ≤
            4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + tightFourierError d h ν ℓ N) +
              (⨅ F : lipClass M L, risk ν μ g ((picardSystem d h).b F ℓ)) +
              16 * (24 * √(12 * Real.log 3)) * M ^ 2 *
                √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) +
              16 * M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + ηerm) ∧
      Tendsto (fun N : ℕ => tightFourierError d h ν ℓ N) atTop (𝓝 0) ∧
      ∀ η : ℝ, 0 < η → ∃ (H : ℕ) (ρF : lipClass M L → ShallowReLU H),
        (H : ℝ) ≤ 3 * (1 + M * L / η) ∧ ∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F) := by
  /-- Step 1. The event and the bound are those of
  Theorem \ref{thm:ext-torus-fno-generalization-tight-family}. -/
  refine ⟨torus_fno_generalization_tight_of_family d h ν μ g hg hg_meas ℓ hn hq hζ, ?_, ?_⟩
  · /-- Step 2. The Fourier truncation error $a_N^\nu(\ell)$ of the law $\nu$ tends to $0$
    because $\nu$ is tight (Lemma \ref{lem:ext-tight-fourier-error-tendsto}). -/
    exact tendsto_tightFourierError d h ν ℓ
  · /-- Step 3. The networks $\rho_F$ exist by part (a) of
    Theorem \ref{thm:F:implementation-error-restated}. -/
    exact fun η hη => thm_torus_implementation_error_a h.M_nonneg L hη

/-- **Theorem 7.4 for every Borel probability measure on `U_{0,R}`.** The statement of
`thm_torus_fno_generalization` (target `𝒢_{F_*}`, `F_* ∈ 𝓕_{M,L}`, term `M² δ^{2ℓ}`) without
the compact set `U₀`: `ν` is any Borel probability measure on `U_{0,R}`, the Fourier truncation
error is `a_N^ν(ℓ)`, and `ζ < 1` is not assumed. -/
@[blueprint "thm:ext-torus-fno-generalization-tight-realizable"
  (title := /-- Theorem 7.4 for an arbitrary law of the initial data -/)
  (statement := /-- Assume \eqref{key_para}. Let $\nu$ be \emph{any} Borel probability
    measure on $U_{0,R}$, $\mu$ a probability measure on $Q_T$ and
    $F_\ast\in\mathcal F_{M,L}$, with the target $\mathcal G_{F_\ast}$, and let
    $\ell\in\mathbb N$, $n,q\ge1$ and $\zeta>0$. Then:
    \begin{enumerate}
    \item there is a measurable event of probability at least $1-\zeta$ on which, for all
      $N$, all $\eta$, all families $F\mapsto\rho_F$ of ReLU networks (of any width $H$) with
      \eqref{eq:F:rho-F-approx}, all $\eta_{\rm erm}$ and all $\eta_{\rm erm}$-approximate
      empirical risk minimizers $\widehat F$ over $\mathcal B_\ell^{\Omega_{\rm eq}}$,
      \[
      \begin{aligned}
        L\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}\right]\le\;&
        4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N^\nu(\ell)\right\}
        +M^2\delta^{2\ell}\\
        &+16\,C_0M^2\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}}
        +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta_{\rm erm},
        \qquad C_0=24\sqrt{12\log3}\le88 ;
      \end{aligned}
      \]
    \item $a_N^\nu(\ell)\to0$ as $N\to\infty$ (Definition \ref{def:ext-tight-fourier-error});
    \item for every $\eta>0$ there is such a family of networks, of one width
      $H\le3(1+ML\eta^{-1})$.
    \end{enumerate}
    This is Theorem \ref{thm:torus-fno-generalization} without the hypothesis that the law of
    the initial data is concentrated on a compact set $U_0$; when it is,
    $a_N^\nu(\ell)\le a_N(\ell)$ (Lemma \ref{lem:ext-tight-fourier-error-support}) and the
    bound of that theorem follows. -/)]
theorem thm_torus_fno_generalization_tight_realizable (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    (Fstar : lipClass M L) (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {ζ : ℝ} (hζ : 0 < ζ) :
    (∃ G : Set (BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
          (QuerySpace (UnitAddTorus (Fin d)) T)),
        MeasurableSet G ∧ 1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
        ∀ S ∈ G, ∀ (N H : ℕ) (η : ℝ) (ρF : lipClass M L → ShallowReLU H),
          (∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F)) →
          ∀ (ηerm : ℝ) (Fhat : lipClass M L),
          IsApproxERM ((picardSystem d h).solutionEval Fstar)
            (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ηerm Fhat →
          risk ν μ ((picardSystem d h).solutionEval Fstar)
              (fnoEmbed d N ℓ h.M_nonneg ρF Fhat) ≤
            4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + tightFourierError d h ν ℓ N) +
              M ^ 2 * (δ : ℝ) ^ (2 * ℓ) +
              16 * (24 * √(12 * Real.log 3)) * M ^ 2 *
                √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) +
              16 * M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + ηerm) ∧
      Tendsto (fun N : ℕ => tightFourierError d h ν ℓ N) atTop (𝓝 0) ∧
      ∀ η : ℝ, 0 < η → ∃ (H : ℕ) (ρF : lipClass M L → ShallowReLU H),
        (H : ℝ) ≤ 3 * (1 + M * L / η) ∧ ∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F) := by
  /-- Step 1. The target $\mathcal G_{F_\ast}$ is $[-M,M]$-valued and jointly measurable
  (Lemma \ref{lem:no-torus-measurable}): apply
  Theorem \ref{thm:ext-torus-fno-generalization-tight} with $g=\mathcal G_{F_\ast}$. -/
  obtain ⟨⟨G, hG, hGprob, hGbound⟩, ha, hnet⟩ := thm_torus_fno_generalization_tight d h ν μ
    ((picardSystem d h).solutionEval Fstar) (fun u₀ z => (picardSystem d h).abs_eval_le _ z)
    (measurable_uncurry_solutionEval d h Fstar) ℓ hn hq hζ
  refine ⟨⟨G, hG, hGprob, fun S hS N H η ρF hρF ηerm Fhat hFhat => ?_⟩, ha, hnet⟩
  have h1 := hGbound S hS N H η ρF hρF ηerm Fhat hFhat
  /-- Step 2. By Lemma \ref{lem:picard_error1} for the torus Picard system, whose solutions
  stay in the ball of radius $M$ around the base point (Lemma \ref{lem:no-torus-ball}),
  $\inf_FL[b_{F,\ell}]\le M^2\delta^{2\ell}$. -/
  have h2 := lem_picard_error1_oracle (picardSystem d h) ν μ Fstar ℓ
    (fun F => measurable_uncurry_b d h F ℓ) (measurable_uncurry_solutionEval d h Fstar)
    (fun _ => dist_base_le d h _)
  rw [picardSystem_M, picardSystem_δ] at h2
  linarith

/-! ### Theorem 7.4 of the paper as a special case

The `example` below has, as its statement, the statement of `thm_torus_fno_generalization`. -/

/-- **Theorem 7.4 is the case of a law concentrated on a compact set.** If `ν U₀ᶜ = 0` for a
compact `U₀`, then `a_N^ν(ℓ) ≤ a_N(ℓ; U₀)` (`tightFourierError_le_fourierError`), so the
event of `thm_torus_fno_generalization_tight_realizable` carries the bound of
`thm_torus_fno_generalization`. Compactness of `U₀` is used only for `a_N(ℓ; U₀) → 0`. -/
example : type_of% @thm_torus_fno_generalization := by
  intro d R M L T δ h ν _ μ _ U₀ hU₀ hν Fstar ℓ n q hn hq ζ hζ _
  obtain ⟨⟨G, hG, hGprob, hGbound⟩, -, hnet⟩ :=
    thm_torus_fno_generalization_tight_realizable d h ν μ Fstar ℓ hn hq hζ
  refine ⟨⟨G, hG, hGprob, fun S hS N H η ρF hρF ηerm Fhat hFhat => ?_⟩,
    tendsto_fourierError d h hU₀ ℓ, hnet⟩
  have h1 := hGbound S hS N H η ρF hρF ηerm Fhat hFhat
  have h2 : 4 * M * tightFourierError d h ν ℓ N ≤ 4 * M * fourierError d h U₀ ℓ N :=
    mul_le_mul_of_nonneg_left (tightFourierError_le_fourierError d h ν ℓ N hU₀ hν)
      (mul_nonneg (by norm_num) h.M_nonneg)
  linarith

/-! ### Non-vacuity -/

/-- Non-vacuity of the hypotheses of `thm_torus_fno_generalization_tight`: for `R = 1`,
`M = 2`, `L = 1`, `T = 1/2`, `δ = 1/2` (`key_para`), any Borel probability measure `ν` on
`U_{0,1}` (no hypothesis on its support; such measures exist, for instance Dirac measures),
the Dirac measure at a query point, the constant target `g = 2`, `ℓ = 1`, `n = q = 1` and
`ζ = 1/2`, all hypotheses hold; hence the conclusion holds for them. In particular the Fourier
truncation error of the law `ν` tends to `0`, and for every `η > 0` there is a family of
networks to which the bound applies. -/
example (d : ℕ) (ν : Measure (InitialData (UnitAddTorus (Fin d)) 1)) [IsProbabilityMeasure ν] :
    ∃ h : KeyPara (1 : ℝ) 2 1 (1 / 2) (1 / 2),
      Tendsto (fun N : ℕ => tightFourierError d h ν 1 N) atTop (𝓝 0) ∧
      ∀ η : ℝ, 0 < η → ∃ (H : ℕ) (ρF : lipClass 2 1 → ShallowReLU H),
        (H : ℝ) ≤ 3 * (1 + 2 * ((1 : ℝ≥0) : ℝ) / η) ∧
        ∀ F : lipClass 2 1, IsReLUApprox 1 η F.val (ρF F) := by
  have h : KeyPara 1 2 1 (1 / 2) (1 / 2) :=
    ⟨zero_le_one, by norm_num, by push_cast; norm_num, by push_cast; norm_num,
      by rw [← NNReal.coe_lt_coe]; push_cast; norm_num⟩
  let z : QuerySpace (UnitAddTorus (Fin d)) (1 / 2) :=
    (0, ⟨0, Set.left_mem_Icc.2 (by norm_num)⟩)
  have : IsProbabilityMeasure (Measure.dirac z) := Measure.dirac.isProbabilityMeasure
  obtain ⟨-, ha, hnet⟩ := thm_torus_fno_generalization_tight d h ν (Measure.dirac z)
    (fun _ _ => 2) (fun _ _ => by norm_num) measurable_const 1 (n := 1) (q := 1) one_pos one_pos
    (ζ := 1 / 2) (by norm_num)
  exact ⟨h, ha, hnet⟩

end Torus

end NeuralOperator
