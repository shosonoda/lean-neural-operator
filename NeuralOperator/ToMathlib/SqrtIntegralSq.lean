import Mathlib
import Architect

/-!
# The `L²` norm as the square root of the integral of the square

General lemmas (candidates for Mathlib) about the quantity `√(∫ f² dμ)` for a real function
`f`, which is how an `L²(μ)` norm is written when it has to be a real number (a root mean
square, a root of a risk):

* `MeasureTheory.MemLp.toReal_eLpNorm_two`: for `f ∈ L²(μ)` it is `(eLpNorm f 2 μ).toReal`;
* `MeasureTheory.sqrt_integral_sq_sum_le`: Minkowski's inequality for a finite sum,
  `√(∫ (∑ i, g i)²) ≤ ∑ i, √(∫ (g i)²)`;
* `MeasureTheory.sqrt_integral_sq_le_of_abs_le`: monotonicity, `|f| ≤ |g|` almost everywhere
  implies `√(∫ f²) ≤ √(∫ g²)` when `g²` is integrable (no measurability of `f` is needed:
  if `f²` is not integrable its Bochner integral is `0`);
* `MeasureTheory.sqrt_integral_sq_const_mul`: homogeneity, `√(∫ (c f)²) = c √(∫ f²)` for
  `c ≥ 0`;
* `MeasureTheory.sqrt_integral_sq_le_sum_of_abs_le`: the three combined, the form used to
  pass from a pointwise bound `|f| ≤ ∑ i, c i * |g i|` to a bound of root mean squares.

Mathlib states Minkowski's inequality for the extended seminorm `eLpNorm`
(`MeasureTheory.eLpNorm_sum_le`); these lemmas are the glue to Bochner integrals of squares.
The integrals are Bochner integrals, so every lemma assumes the integrability (membership in
`L²`) that makes them the mathematical integrals.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}

/-- For `f ∈ L²(μ)` real-valued, the `L²` seminorm is the square root of the integral of the
square. -/
@[blueprint "lem:tm-l2-sqrt"
  (statement := /-- Let $f\in L^2(\mu)$ be real-valued. Then
  $\|f\|_{L^2(\mu)}=\sqrt{\int f^2\,d\mu}$, where the left-hand side is the real value of
  the extended seminorm. -/)]
theorem MemLp.toReal_eLpNorm_two {f : α → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  /-- The seminorm is $(\int|f|^2\,d\mu)^{1/2}$ by definition; $|f|^2=f^2$ and the power
  $\tfrac12$ is the square root. -/
  have h0 : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  have h1 : (fun a => ‖f a‖ ^ (2 : ℝ≥0∞).toReal) = fun a => f a ^ 2 := by
    funext a
    rw [show (2 : ℝ≥0∞).toReal = 2 by simp, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [h1, show (2 : ℝ≥0∞).toReal⁻¹ = 1 / 2 by simp, ← Real.sqrt_eq_rpow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Minkowski's inequality in `L²` for a finite sum, with the norms written as square roots
of integrals of squares. -/
@[blueprint "lem:tm-l2-minkowski"
  (statement := /-- Let $g_i\in L^2(\mu)$ be real-valued, $i\in s$ ($s$ finite). Then
  \[
   \sqrt{\int\Bigl(\sum_{i\in s}g_i\Bigr)^2d\mu}\le\sum_{i\in s}\sqrt{\int g_i^2\,d\mu}.
  \]
  -/)]
theorem sqrt_integral_sq_sum_le {ι : Type*} (s : Finset ι) {g : ι → α → ℝ}
    (hg : ∀ i ∈ s, MemLp (g i) 2 μ) :
    Real.sqrt (∫ x, (∑ i ∈ s, g i x) ^ 2 ∂μ) ≤ ∑ i ∈ s, Real.sqrt (∫ x, g i x ^ 2 ∂μ) := by
  /-- This is the triangle inequality of the seminorm of $L^2(\mu)$
  (\texttt{MeasureTheory.eLpNorm\_sum\_le}), rewritten with \texttt{lem:tm-l2-sqrt}; all
  seminorms are finite. -/
  have hsum : MemLp (∑ i ∈ s, g i) 2 μ := memLp_finsetSum' s hg
  have h1 : (fun x => (∑ i ∈ s, g i x) ^ 2) = fun x => (∑ i ∈ s, g i) x ^ 2 := by
    funext x
    rw [Finset.sum_apply]
  rw [h1, ← hsum.toReal_eLpNorm_two]
  have h2 : ∑ i ∈ s, Real.sqrt (∫ x, g i x ^ 2 ∂μ) = ∑ i ∈ s, (eLpNorm (g i) 2 μ).toReal :=
    Finset.sum_congr rfl fun i hi => ((hg i hi).toReal_eLpNorm_two).symm
  rw [h2, ← ENNReal.toReal_sum fun i hi => (hg i hi).eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i hi => (hg i hi).eLpNorm_ne_top)
    (eLpNorm_sum_le (by norm_num))

/-- Monotonicity of the root mean square: no measurability of the smaller function is
needed. -/
@[blueprint "lem:tm-l2-sqrt-mono"
  (statement := /-- Let $f,g$ be real functions with $g^2$ integrable and $|f|\le|g|$
  almost everywhere. Then $\sqrt{\int f^2\,d\mu}\le\sqrt{\int g^2\,d\mu}$, where the integrals
  are Bochner integrals (no measurability of $f$ is assumed). -/)]
theorem sqrt_integral_sq_le_of_abs_le {f g : α → ℝ} (hg : Integrable (fun x => g x ^ 2) μ)
    (h : ∀ᵐ x ∂μ, |f x| ≤ |g x|) :
    Real.sqrt (∫ x, f x ^ 2 ∂μ) ≤ Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  /-- $0\le f^2\le g^2$ almost everywhere and $g^2$ is integrable; the Bochner integral is
  monotone on such pairs (it is $0$ if $f^2$ is not integrable), and so is the square
  root. -/
  refine Real.sqrt_le_sqrt (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hg ?_)
  filter_upwards [h] with x hx
  exact sq_le_sq.2 hx

/-- Homogeneity of the root mean square. -/
@[blueprint "lem:tm-l2-sqrt-const-mul"
  (statement := /-- For a real function $f$ and $c\ge0$,
  $\sqrt{\int(cf)^2\,d\mu}=c\sqrt{\int f^2\,d\mu}$ (Bochner integrals; no hypothesis on
  $f$). -/)]
theorem sqrt_integral_sq_const_mul {c : ℝ} (hc : 0 ≤ c) (f : α → ℝ) :
    Real.sqrt (∫ x, (c * f x) ^ 2 ∂μ) = c * Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  /-- $(cf)^2=c^2f^2$, the Bochner integral is homogeneous and $\sqrt{c^2}=c$. -/
  simp_rw [mul_pow]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- From a pointwise bound by a nonnegative combination to a bound of root mean squares. -/
@[blueprint "lem:tm-l2-sqrt-sum"
  (statement := /-- Let $g_i\in L^2(\mu)$ be real-valued and $c_i\ge0$, $i\in s$ ($s$
  finite), and let $f$ be a real function with $|f|\le\sum_{i\in s}c_i|g_i|$ almost
  everywhere. Then
  \[
   \sqrt{\int f^2\,d\mu}\le\sum_{i\in s}c_i\sqrt{\int g_i^2\,d\mu}.
  \]
  -/)]
theorem sqrt_integral_sq_le_sum_of_abs_le {ι : Type*} (s : Finset ι) {f : α → ℝ}
    {g : ι → α → ℝ} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) (hg : ∀ i ∈ s, MemLp (g i) 2 μ)
    (h : ∀ᵐ x ∂μ, |f x| ≤ ∑ i ∈ s, c i * |g i x|) :
    Real.sqrt (∫ x, f x ^ 2 ∂μ) ≤ ∑ i ∈ s, c i * Real.sqrt (∫ x, g i x ^ 2 ∂μ) := by
  /-- Step 1. The functions $c_i|g_i|$ belong to $L^2(\mu)$ and
  $\int(c_i|g_i|)^2=c_i^2\int g_i^2$. -/
  have hG : ∀ i ∈ s, MemLp (fun x => c i * |g i x|) 2 μ := fun i hi =>
    ((hg i hi).abs).const_mul (c i)
  have hsum : MemLp (∑ i ∈ s, fun x => c i * |g i x|) 2 μ := memLp_finsetSum' s hG
  have hsq : Integrable (fun x => (∑ i ∈ s, c i * |g i x|) ^ 2) μ := by
    have := hsum.integrable_sq
    simpa only [Finset.sum_apply] using this
  /-- Step 2. Monotonicity (\texttt{lem:tm-l2-sqrt-mono}), Minkowski's inequality
  (\texttt{lem:tm-l2-minkowski}) and homogeneity (\texttt{lem:tm-l2-sqrt-const-mul}). -/
  calc Real.sqrt (∫ x, f x ^ 2 ∂μ)
      ≤ Real.sqrt (∫ x, (∑ i ∈ s, c i * |g i x|) ^ 2 ∂μ) := by
        refine sqrt_integral_sq_le_of_abs_le hsq ?_
        filter_upwards [h] with x hx
        exact hx.trans (le_abs_self _)
    _ ≤ ∑ i ∈ s, Real.sqrt (∫ x, (c i * |g i x|) ^ 2 ∂μ) := sqrt_integral_sq_sum_le s hG
    _ = ∑ i ∈ s, c i * Real.sqrt (∫ x, g i x ^ 2 ∂μ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [sqrt_integral_sq_const_mul (hc i hi)]
        simp_rw [sq_abs]

end MeasureTheory
