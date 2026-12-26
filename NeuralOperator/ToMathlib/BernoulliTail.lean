import Mathlib
import Architect

/-!
# Lower tail of a sum of independent indicators

General lemmas (candidates for Mathlib) about the number of successes among independent
events with possibly different probabilities.

Let `X i : Ω → E i` (`i : ι`) be independent random elements on a probability space
`(Ω, P)`, let `B i ⊆ E i` be measurable sets and let `s` be a finite set of indices. Write

* `N ω = ∑ i ∈ s, 𝟙{X i ω ∈ B i}` for the number of successes, and
* `μ = ∑ i ∈ s, P (X i ∈ B i)` for its mean.

Then

* `ProbabilityTheory.iIndepFun.integral_exp_neg_count_eq`,
  `ProbabilityTheory.iIndepFun.integral_exp_neg_count_le`:
  `E exp (-N) = ∏ i ∈ s, (1 - (1 - e⁻¹) pᵢ) ≤ exp (-(1 - e⁻¹) μ)`;
* `ProbabilityTheory.iIndepFun.measureReal_count_lt_half_le`:
  `P {N < μ / 2} ≤ exp (-μ / 8)` (multiplicative Chernoff bound for the lower tail, with the
  constant `1 / 2 - e⁻¹ ≥ 1 / 8`);
* `ProbabilityTheory.iIndepFun.measureReal_mean_ge_le`: for every real `D`,
  `P {c₀ (N + D) ≤ μ} ≤ exp (-D)` with `c₀ = (1 - e⁻¹)⁻¹`, i.e. with probability at least
  `1 - exp (-D)` the mean is bounded by the count: `μ < c₀ (N + D)`.

The laws of the `X i` need not be identical. The events are written as preimages
`X i ⁻¹' B i` of measurable sets under independent random elements, which is the form in
which they arise from a product measure (`ProbabilityTheory.iIndepFun_pi`). The count is the
real-valued sum of indicator functions, which avoids decidability hypotheses; probabilities
are `Measure.real` (real-valued), which is harmless for a probability measure.

Mathlib has Hoeffding-type bounds for sub-Gaussian variables
(`ProbabilityTheory.HasSubgaussianMGF`); the bounds here are of Bernstein/Chernoff type (the
exponent is proportional to the mean) and are not consequences of those.

The proofs use the moment generating function API (`ProbabilityTheory.iIndepFun.mgf_sum`
for the product formula, `ProbabilityTheory.measure_le_le_exp_mul_mgf` for the Chernoff
bound at `t = -1`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

namespace iIndepFun

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type*} {E : ι → Type*} [∀ i, MeasurableSpace (E i)] {X : ∀ i, Ω → E i}
  {B : ∀ i, Set (E i)}

omit [IsProbabilityMeasure P] in
/-- The number of successes is a measurable function. -/
theorem measurable_count (hXm : ∀ i, Measurable (X i)) (hB : ∀ i, MeasurableSet (B i))
    (s : Finset ι) :
    Measurable fun ω => ∑ i ∈ s, (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω :=
  Finset.measurable_fun_sum s fun i _ => measurable_const.indicator (hXm i (hB i))

/-- `exp (-N)` is integrable: it is measurable and takes values in `(0, 1]`. -/
theorem integrable_exp_neg_count (hXm : ∀ i, Measurable (X i)) (hB : ∀ i, MeasurableSet (B i))
    (s : Finset ι) :
    Integrable
      (fun ω => Real.exp (-∑ i ∈ s, (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω)) P := by
  refine Integrable.of_bound
    (measurable_count hXm hB s).neg.exp.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  exact Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω

/-- The moment generating function of the number of successes among independent events at
`-1`, as a product: `E exp (-N) = ∏ i ∈ s, (1 - (1 - e⁻¹) pᵢ)`. -/
@[blueprint "lem:tm-bernoulli-mgf-eq"
  (statement := /-- Let $X_i$ ($i\in s$, $s$ finite) be independent random elements and
  $B_i$ measurable sets. Put $p_i=\mathbb P(X_i\in B_i)$ and
  $N=\sum_{i\in s}\mathbf 1\{X_i\in B_i\}$. Then
  \[
   \mathbb E e^{-N}=\prod_{i\in s}\bigl[1-(1-e^{-1})p_i\bigr].
  \]
  -/)]
theorem integral_exp_neg_count_eq (hX : iIndepFun X P) (hXm : ∀ i, Measurable (X i))
    (hB : ∀ i, MeasurableSet (B i)) (s : Finset ι) :
    ∫ ω, Real.exp (-∑ i ∈ s, (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω) ∂P =
      ∏ i ∈ s, (1 - (1 - Real.exp (-1)) * P.real (X i ⁻¹' B i)) := by
  /-- Step 1. The indicators $Z_i=\mathbf 1\{X_i\in B_i\}$ are measurable functions of the
  independent $X_i$, hence independent, so the moment generating function of their sum at
  $-1$ factorizes: $\mathbb E e^{-N}=\prod_i\mathbb E e^{-Z_i}$. -/
  have hZm : ∀ i, Measurable ((X i ⁻¹' B i).indicator (fun _ => (1 : ℝ))) :=
    fun i => measurable_const.indicator (hXm i (hB i))
  have hZind : iIndepFun (fun i => (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ))) P :=
    hX.comp (fun i => (B i).indicator (fun _ => (1 : ℝ)))
      (fun i => measurable_const.indicator (hB i))
  have h1 : ∫ ω, Real.exp (-∑ i ∈ s, (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω) ∂P =
      ∏ i ∈ s, mgf ((X i ⁻¹' B i).indicator (fun _ => (1 : ℝ))) P (-1) := by
    rw [← hZind.mgf_sum hZm s]
    simp [mgf]
  rw [h1]
  refine Finset.prod_congr rfl fun i _ => ?_
  /-- Step 2. Since $Z_i\in\{0,1\}$, $e^{-Z_i}=1-(1-e^{-1})Z_i$, and
  $\mathbb E Z_i=p_i$. -/
  have h2 : ∀ ω, Real.exp (-1 * (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω) =
      1 - (1 - Real.exp (-1)) * (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases h : ω ∈ X i ⁻¹' B i <;> simp [h]
  have hint : Integrable ((X i ⁻¹' B i).indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const 1).indicator (hXm i (hB i))
  simp only [mgf, h2]
  rw [integral_sub (integrable_const 1) (hint.const_mul _), integral_const_mul,
    integral_indicator_const _ (hXm i (hB i))]
  simp

/-- Moment generating function bound for the number of successes among independent events:
`E exp (-N) ≤ exp (-(1 - e⁻¹) μ)`. -/
@[blueprint "lem:tm-bernoulli-mgf"
  (statement := /-- Let $X_i$ ($i\in s$, $s$ finite) be independent random elements and
  $B_i$ measurable sets. Put $p_i=\mathbb P(X_i\in B_i)$, $\mu=\sum_{i\in s}p_i$ and
  $N=\sum_{i\in s}\mathbf 1\{X_i\in B_i\}$. Then
  \[
   \mathbb E e^{-N}=\prod_{i\in s}\bigl[1-(1-e^{-1})p_i\bigr]\le e^{-(1-e^{-1})\mu}.
  \]
  The laws of the $X_i$ need not be identical. -/)]
theorem integral_exp_neg_count_le (hX : iIndepFun X P) (hXm : ∀ i, Measurable (X i))
    (hB : ∀ i, MeasurableSet (B i)) (s : Finset ι) :
    ∫ ω, Real.exp (-∑ i ∈ s, (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω) ∂P ≤
      Real.exp (-(1 - Real.exp (-1)) * ∑ i ∈ s, P.real (X i ⁻¹' B i)) := by
  /-- Step 1. The indicators $Z_i=\mathbf 1\{X_i\in B_i\}$ are independent, so
  $\mathbb E e^{-N}=\prod_i\mathbb E e^{-Z_i}=\prod_i[1-(1-e^{-1})p_i]$
  (\texttt{lem:tm-bernoulli-mgf-eq}). -/
  rw [integral_exp_neg_count_eq hX hXm hB s, Finset.mul_sum, Real.exp_sum]
  /-- Step 2. Each factor is nonnegative and
  $1-(1-e^{-1})p_i\le e^{-(1-e^{-1})p_i}$ by $1-x\le e^{-x}$; multiply over $i\in s$. -/
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · have hp : P.real (X i ⁻¹' B i) ≤ 1 := measureReal_le_one
    have hp0 : 0 ≤ P.real (X i ⁻¹' B i) := measureReal_nonneg
    have he : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    nlinarith [Real.exp_pos (-1)]
  · linarith [Real.add_one_le_exp (-(1 - Real.exp (-1)) * P.real (X i ⁻¹' B i))]

/-- Lower tail of the number of successes among independent events:
`P {N < μ / 2} ≤ exp (-μ / 8)`. -/
@[blueprint "lem:tm-bernoulli-lower-tail"
  (statement := /-- With the notation of \texttt{lem:tm-bernoulli-mgf},
  \[
   \mathbb P\left\{N<\frac{\mu}{2}\right\}\le e^{\frac{\mu}{2}}\,\mathbb E e^{-N}
   \le e^{-(\frac{1}{2}-e^{-1})\mu}\le e^{-\frac{\mu}{8}} .
  \]
  -/)]
theorem measureReal_count_lt_half_le (hX : iIndepFun X P) (hXm : ∀ i, Measurable (X i))
    (hB : ∀ i, MeasurableSet (B i)) (s : Finset ι) :
    P.real {ω | ∑ i ∈ s, (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω <
        (∑ i ∈ s, P.real (X i ⁻¹' B i)) / 2} ≤
      Real.exp (-(∑ i ∈ s, P.real (X i ⁻¹' B i)) / 8) := by
  set μ : ℝ := ∑ i ∈ s, P.real (X i ⁻¹' B i) with hμ
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun i _ => measureReal_nonneg
  have hint : Integrable (fun ω => Real.exp
      (-1 * ∑ i ∈ s, (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω)) P := by
    simpa using integrable_exp_neg_count (P := P) hXm hB s
  /-- Step 1. Markov's inequality for $e^{-N}$ (the Chernoff bound at $t=-1$):
  $\mathbb P\{N<\mu/2\}\le\mathbb P\{N\le\mu/2\}\le e^{\mu/2}\,\mathbb E e^{-N}$. -/
  have hch := measure_le_le_exp_mul_mgf (μ := P)
    (X := fun ω => ∑ i ∈ s, (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω) (t := -1) (μ / 2)
    (by norm_num) hint
  have hmgf : mgf (fun ω => ∑ i ∈ s, (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω) P (-1) ≤
      Real.exp (-(1 - Real.exp (-1)) * μ) := by
    have := integral_exp_neg_count_le hX hXm hB s
    simpa [mgf] using this
  /-- Step 2. By \texttt{lem:tm-bernoulli-mgf} the right-hand side is at most
  $e^{-(\frac12-e^{-1})\mu}$, and $\frac12-e^{-1}\ge\frac18$ because $e\ge\frac83$. -/
  calc P.real {ω | ∑ i ∈ s, (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω < μ / 2}
      ≤ P.real {ω | ∑ i ∈ s, (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω ≤ μ / 2} :=
        measureReal_mono fun ω hω => by
          simp only [Set.mem_ofPred_eq] at hω ⊢
          exact hω.le
    _ ≤ Real.exp (- -1 * (μ / 2)) *
          mgf (fun ω => ∑ i ∈ s, (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω) P (-1) := hch
    _ ≤ Real.exp (- -1 * (μ / 2)) * Real.exp (-(1 - Real.exp (-1)) * μ) := by gcongr
    _ = Real.exp (-(1 / 2 - Real.exp (-1)) * μ) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-μ / 8) := by
        have he : Real.exp (-1) ≤ 3 / 8 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
          have := Real.exp_one_gt_d9
          norm_num at this ⊢
          linarith
        apply Real.exp_le_exp.2
        nlinarith

/-- One-sided bound of the mean by the count: `P {c₀ (N + D) ≤ μ} ≤ exp (-D)` with
`c₀ = (1 - e⁻¹)⁻¹`. -/
@[blueprint "lem:tm-bernoulli-one-sided"
  (statement := /-- With the notation of \texttt{lem:tm-bernoulli-mgf} and
  $c_0=(1-e^{-1})^{-1}$, for every real $D$,
  \[
   \mathbb P\bigl\{\mu\ge c_0(N+D)\bigr\}\le e^{-D}.
  \]
  Thus $\mu<c_0(N+D)$ except on an event of probability at most $e^{-D}$. For identically
  distributed events with $\mu=np$ and $N=n\widehat p$ this reads
  $p\le c_0(\widehat p+D/n)$. -/)]
theorem measureReal_mean_ge_le (hX : iIndepFun X P) (hXm : ∀ i, Measurable (X i))
    (hB : ∀ i, MeasurableSet (B i)) (s : Finset ι) (D : ℝ) :
    P.real {ω | (1 - Real.exp (-1))⁻¹ *
        (∑ i ∈ s, (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω + D) ≤
          ∑ i ∈ s, P.real (X i ⁻¹' B i)} ≤
      Real.exp (-D) := by
  set μ : ℝ := ∑ i ∈ s, P.real (X i ⁻¹' B i) with hμ
  have hc : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    linarith
  have hint : Integrable (fun ω => Real.exp
      (-1 * ∑ i ∈ s, (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω)) P := by
    simpa using integrable_exp_neg_count (P := P) hXm hB s
  /-- Step 1. By \texttt{lem:tm-bernoulli-mgf},
  $\mathbb E\exp(\mu/c_0-N)\le1$, that is $\mathbb E e^{-N}\le e^{-\mu/c_0}$. -/
  have hmgf : mgf (fun ω => ∑ i ∈ s, (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω) P (-1) ≤
      Real.exp (-(1 - Real.exp (-1)) * μ) := by
    have := integral_exp_neg_count_le hX hXm hB s
    simpa [mgf] using this
  /-- Step 2. The event is $\{N\le\mu/c_0-D\}$; Markov's inequality for $e^{-N}$ (the
  Chernoff bound at $t=-1$) gives
  $\mathbb P\{\mu/c_0-N\ge D\}\le e^{\mu/c_0-D}\,\mathbb E e^{-N}\le e^{-D}$. -/
  have hch := measure_le_le_exp_mul_mgf (μ := P)
    (X := fun ω => ∑ i ∈ s, (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω) (t := -1)
    ((1 - Real.exp (-1)) * μ - D) (by norm_num) hint
  calc P.real {ω | (1 - Real.exp (-1))⁻¹ *
        (∑ i ∈ s, (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω + D) ≤ μ}
      = P.real {ω | ∑ i ∈ s, (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω ≤
          (1 - Real.exp (-1)) * μ - D} := by
        congr 1
        ext ω
        simp only [Set.mem_ofPred_eq]
        rw [inv_mul_le_iff₀ hc]
        constructor <;> intro h <;> linarith
    _ ≤ Real.exp (- -1 * ((1 - Real.exp (-1)) * μ - D)) *
          mgf (fun ω => ∑ i ∈ s, (X i ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω) P (-1) := hch
    _ ≤ Real.exp (- -1 * ((1 - Real.exp (-1)) * μ - D)) *
          Real.exp (-(1 - Real.exp (-1)) * μ) := by gcongr
    _ = Real.exp (-D) := by rw [← Real.exp_add]; ring_nf

end iIndepFun

end ProbabilityTheory
