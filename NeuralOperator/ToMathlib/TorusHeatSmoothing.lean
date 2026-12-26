import Mathlib
import Architect
import NeuralOperator.ToMathlib.TorusHeatKernel
import NeuralOperator.ToMathlib.TorusHolder

/-!
# Hölder smoothing by the heat semigroup on the unit torus

General material (a candidate for Mathlib) on the heat semigroup `heatSemigroup ι t` on the space
`C(UnitAddTorus ι, ℝ)`: it does not increase a Hölder seminorm, and for `t > 0` it maps a
continuous function to a Hölder function, with the parabolic rate `t^{-γ/2}` in the sup norm of
the function. It imports Mathlib, the heat-kernel module and the Hölder module only.

These are the two properties of the heat semigroup that are used in the proof of the explicit
Fourier truncation rate (`prop:F:fourier-rate` of the paper):

* "the heat semigroup does not increase the Hölder seminorm": `IsHolder.heatSemigroup`;
* `[S(s) f]_{C^{0,γ}} ≤ C_{γ,d} s^{-γ/2} ‖f‖_{L^∞}` for `s > 0`: `isHolder_heatSemigroup`, for
  `0 < γ ≤ 1`, with the explicit constant `heatHolderConst ι γ = 2 d π^{γ/2}` (unit torus, sup
  norm of the torus). The factor `s^{-γ/2}` is integrable at `s = 0`, which is what the Duhamel
  integral of the paper needs.

## Method

The paper derives the second estimate from the gradient estimate
`‖∇ S(s) f‖_∞ ≤ C_d s^{-1/2} ‖f‖_∞`, which it does not prove. Here no derivative is taken: the
gradient estimate is replaced by the `L¹` modulus of continuity of the kernel `p_t`,

  `∫ |p_t(x + h) - p_t(x)| dx ≤ d min (2, 2 √π ‖h‖ / √t)`

(`integral_abs_heatKernel_add_sub_le`). It gives
`|S(t) f (x + h) - S(t) f (x)| ≤ d min (2, 2 √π ‖h‖ / √t) ‖f‖_∞`
(`abs_heatSemigroup_apply_add_sub_le`: the bound `2 √π d ‖h‖ / √t` is the gradient estimate in
integrated form, the bound `2 d` is the `L^∞` contraction), and the Hölder estimate follows from
`min (2, a) ≤ 2^{1-γ} a^γ`. The steps are:

* line: for `G(x) = e^{-b x²}`, `∫_ℝ |G(x + r) - G(x)| dx ≤ 2 |r|`
  (`integral_abs_exp_neg_mul_sq_add_sub_le`). Since `G` is even and decreasing in `|x|`, the
  integral is `2 ∫ G` over the interval between `-|r|/2` and `|r|/2`; no derivative and no Fubini
  theorem are needed;
* circle: by Poisson summation (`circleHeatKernel_coe`) the kernel `θ_t` is the periodization of
  `√(π/t) e^{-π² x²/t}`, and the `L¹(ℝ/ℤ)` norm of the difference of two periodizations is at
  most the `L¹(ℝ)` norm of the difference (`integral_abs_circleHeatKernel_add_coe_sub_le`). A
  point `h` of the circle has a representative `r` with `|r| = ‖h‖`, and the bound `2` is the
  mass of the two kernels (`integral_abs_circleHeatKernel_add_sub_le`);
* torus: the modulus `h ↦ ∫ |p_t(x + h) - p_t(x)| dx` is subadditive, `h` is the sum of its
  coordinate vectors `Pi.single i (h i)`, and for a coordinate vector the integral over the torus
  factorizes (`integral_abs_heatKernel_add_sub_le_sum`).

## Normalization

As in the heat-kernel module, the measure on `ℝ / ℤ` is the Haar probability measure and
`S(t)` is the multiplier `e^{-t|ξ|²}` on the characters `e^{2πi ξ·x}`; the four local instances
are repeated here. In the coordinates `x = 2π y` of the paper's torus `ℝ^d / (2πℤ)^d` a Hölder
seminorm changes by the factor `(2π)^γ` (see the Hölder module); the exponent of `t` does not
change.
-/

open MeasureTheory Set
open scoped NNReal

noncomputable section

/-- In this file the measure on `ℝ / ℤ` is normalised to have total mass 1, as in
`Mathlib.Analysis.Fourier.AddCircleMulti`. (The four local instances have explicit names: an
anonymous `local instance` gets a generated name that depends on the imports only, and two
modules with the same imports would then declare the same constant.) -/
local instance UnitAddTorus.HeatSmoothing.instMeasureSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

/-- The measure on `ℝ / ℤ` is a Haar measure. -/
local instance UnitAddTorus.HeatSmoothing.instIsAddHaarMeasure :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- The measure on `ℝ / ℤ` is a probability measure. -/
local instance UnitAddTorus.HeatSmoothing.instIsProbabilityMeasure :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The measure on `ℝ / ℤ` is invariant under negation (it is a regular Haar measure on an
abelian group). Used for the substitution `y ↦ x - y` in the convolution. -/
local instance UnitAddTorus.HeatSmoothing.instIsNegInvariant :
    Measure.IsNegInvariant (volume : Measure UnitAddCircle) :=
  haveI : Measure.Regular (AddCircle.haarAddCircle (T := 1)) :=
    inferInstanceAs (Measure.Regular (Measure.addHaarMeasure ⊤))
  inferInstanceAs (Measure.IsNegInvariant (AddCircle.haarAddCircle (T := 1)))

namespace UnitAddTorus

variable {ι : Type*} [Fintype ι]

/-! ### The Gaussian on the line -/

/-- The `L¹` modulus of continuity of a Gaussian: `∫ |G(x + r) - G(x)| dx ≤ 2 |r|` for
`G(x) = e^{-b x²}`, `b > 0`. -/
@[blueprint "lem:torus-heat-kernel-translation-gaussian"
  (title := /-- $L^1$ translation modulus of a Gaussian -/)
  (statement := /-- For $b>0$ and $r\in\mathbb R$,
    \[
      \int_{\mathbb R}\bigl|e^{-b(x+r)^2}-e^{-bx^2}\bigr|\,dx\le2|r| .
    \]
    (For $G(x)=e^{-bx^2}$ this is $\|G(\cdot+r)-G\|_{L^1}\le|r|\,\|G'\|_{L^1}=2|r|\,G(0)$; the
    proof does not use the derivative.) -/)]
theorem integral_abs_exp_neg_mul_sq_add_sub_le {b : ℝ} (hb : 0 < b) (r : ℝ) :
    ∫ x : ℝ, |Real.exp (-b * (x + r) ^ 2) - Real.exp (-b * x ^ 2)| ≤ 2 * |r| := by
  /-- Step 1. The function $G(x)=e^{-bx^2}$ is integrable on $\mathbb R$
  (`integrable\_exp\_neg\_mul\_sq`), $0\le G\le1$, and $G(y)\le G(x)$ whenever $|x|\le|y|$. -/
  set G : ℝ → ℝ := fun x => Real.exp (-b * x ^ 2) with hG
  have hGint : Integrable G := integrable_exp_neg_mul_sq hb
  have hGle : ∀ x, G x ≤ 1 := fun x => by
    rw [hG]
    exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  have hGnn : ∀ x, 0 ≤ G x := fun x => (Real.exp_pos _).le
  have hGanti : ∀ x y : ℝ, |x| ≤ |y| → G y ≤ G x := fun x y hxy => by
    rw [hG]
    have := sq_le_sq.2 hxy
    exact Real.exp_le_exp.2 (by nlinarith)
  have key : ∀ s : ℝ, 0 ≤ s → ∫ x : ℝ, |G (x + s) - G x| ≤ 2 * s := by
    intro s hs
    have hGs : Integrable fun x => G (x + s) := hGint.comp_add_right s
    /-- Step 2 (the case $r=s\ge0$, pointwise). For $x>-s/2$ one has $|x|\le|x+s|$, hence
    $G(x+s)\le G(x)$; for $x\le-s/2$ one has $|x+s|\le|x|$, hence $G(x)\le G(x+s)$. Therefore
    \[
      |G(x+s)-G(x)|=\bigl(G(x+s)-G(x)\bigr)
        +2\cdot\mathbf 1_{(-s/2,\infty)}(x)\bigl(G(x)-G(x+s)\bigr).
    \] -/
    have hpt : ∀ x : ℝ, |G (x + s) - G x| =
        (G (x + s) - G x) + 2 * (Ioi (-s / 2)).indicator (fun x => G x - G (x + s)) x := by
      intro x
      by_cases hx : x ∈ Ioi (-s / 2)
      · rw [indicator_of_mem hx]
        have hx' : -s / 2 < x := hx
        have h1 : G (x + s) ≤ G x := hGanti _ _ (by
          rw [abs_le]
          constructor
          · have := neg_abs_le (x + s); have := le_abs_self (x + s); linarith [abs_nonneg (x + s)]
          · have := le_abs_self (x + s); linarith)
        rw [abs_of_nonpos (by linarith)]
        ring
      · rw [indicator_of_notMem hx]
        have hx' : x ≤ -s / 2 := not_lt.1 hx
        have h1 : G x ≤ G (x + s) := hGanti _ _ (by
          rw [abs_le]
          constructor
          · have := neg_abs_le x; linarith
          · have := neg_abs_le x; linarith)
        rw [abs_of_nonneg (by linarith)]
        ring
    /-- Step 3 (integration). The first term has integral $0$ by the translation invariance of
    the Lebesgue measure (`integral\_add\_right\_eq\_self`). For the second term, the same
    invariance gives $\int_{(-s/2,\infty)}G(x+s)\,dx=\int_{(s/2,\infty)}G$, so that
    \[
      \int_{\mathbb R}|G(x+s)-G(x)|\,dx
      =2\Bigl(\int_{(-s/2,\infty)}G-\int_{(s/2,\infty)}G\Bigr)=2\int_{-s/2}^{s/2}G\le2s
    \]
    (`intervalIntegral.integral\_Ioi\_sub\_Ioi`, and $G\le1$ on an interval of length $s$). -/
    simp_rw [hpt]
    have hind : Integrable ((Ioi (-s / 2)).indicator fun x => G x - G (x + s)) :=
      (hGint.sub' hGs).indicator measurableSet_Ioi
    rw [integral_add (hGs.sub' hGint) (hind.const_mul 2), integral_sub hGs hGint,
      integral_add_right_eq_self G s, sub_self, zero_add, integral_const_mul,
      integral_indicator measurableSet_Ioi, integral_sub hGint.integrableOn hGs.integrableOn]
    have htr : ∫ x in Ioi (-s / 2), G (x + s) = ∫ x in Ioi (s / 2), G x := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_right_eq_self ((Ioi (s / 2)).indicator G) s]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change (Ioi (-s / 2)).indicator (fun x => G (x + s)) x = (Ioi (s / 2)).indicator G (x + s)
      by_cases hx : x ∈ Ioi (-s / 2)
      · have hx' : -s / 2 < x := hx
        rw [indicator_of_mem hx, indicator_of_mem (show x + s ∈ Ioi (s / 2) from by
          rw [mem_Ioi]; linarith)]
      · have hx' : x ≤ -s / 2 := not_lt.1 hx
        rw [indicator_of_notMem hx, indicator_of_notMem (show x + s ∉ Ioi (s / 2) from by
          rw [mem_Ioi]; linarith)]
    rw [htr, intervalIntegral.integral_Ioi_sub_Ioi hGint.integrableOn (by linarith)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := -s / 2) (b := s / 2)
      (f := G) (C := 1) fun x _ => by
        rw [Real.norm_of_nonneg (hGnn x)]
        exact hGle x
    rw [Real.norm_eq_abs] at hbd
    have h2 : |s / 2 - -s / 2| = s := by
      rw [abs_of_nonneg (by linarith)]
      ring
    rw [h2] at hbd
    linarith [le_abs_self (∫ x in -s / 2..s / 2, G x)]
  /-- Step 4 (the sign of $r$). For $r\ge0$ this is the claim. For $r<0$ substitute $y=x+r$
  (translation invariance again):
  $\int|G(x+r)-G(x)|\,dx=\int|G(y)-G(y-r)|\,dy=\int|G(y+|r|)-G(y)|\,dy\le2|r|$. -/
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr]
    exact key r hr
  · rw [abs_of_neg hr]
    have h' : ∫ x : ℝ, |G (x + r) - G x| = ∫ y : ℝ, |G (y + -r) - G y| := by
      rw [← integral_add_right_eq_self (fun y : ℝ => |G (y + -r) - G y|) r]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [add_neg_cancel_right, abs_sub_comm]
    rw [h']
    exact key (-r) (by linarith)

/-- The translates of a Gaussian by the integers are summable at every point. -/
@[blueprint "lem:torus-heat-kernel-translation-gaussian-summable"
  (title := /-- The periodization of a Gaussian converges -/)
  (statement := /-- For $b>0$ and $x\in\mathbb R$,
    $\sum_{k\in\mathbb Z}e^{-b(x+k)^2}<\infty$. -/)]
theorem summable_exp_neg_mul_add_int_sq {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Summable fun k : ℤ => Real.exp (-b * (x + k) ^ 2) := by
  /-- Since $2(x+k)^2+2x^2-k^2=(2x+k)^2\ge0$, one has $-b(x+k)^2\le bx^2-\tfrac b2k^2$, so the
  terms are bounded by $e^{bx^2}e^{-(b/2)k^2}$, which is summable over $k\in\mathbb Z$
  (`summable\_exp\_neg\_mul\_int\_sq`; `Summable.of\_nonneg\_of\_le`). -/
  refine Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) (fun k => ?_)
    ((summable_exp_neg_mul_int_sq (half_pos hb)).mul_left (Real.exp (b * x ^ 2)))
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [sq_nonneg (2 * x + k), mul_nonneg hb.le (sq_nonneg (2 * x + k))]

/-- A countable sum of nonnegative integrable functions with summable integrals is integrable
(the Bochner form of the monotone convergence theorem for series). -/
@[blueprint "lem:torus-heat-kernel-translation-tsum-integrable"
  (title := /-- Integrability of a series of nonnegative functions -/)
  (statement := /-- Let $(F_i)_{i\in I}$ be a countable family of nonnegative integrable
    functions on a measure space $(X,\mu)$ with $\sum_i\int F_i\,d\mu<\infty$. Then the function
    $x\mapsto\sum_iF_i(x)$ is integrable. (In Lean the sum is `tsum`, with the value $0$ at the
    points where the series diverges; they form a null set.) -/)]
theorem integrable_tsum_of_nonneg {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    [Countable κ] {F : κ → α → ℝ} (hF : ∀ i, Integrable (F i) μ) (hnn : ∀ i a, 0 ≤ F i a)
    (hsum : Summable fun i => ∫ a, F i a ∂μ) : Integrable (fun a => ∑' i, F i a) μ := by
  /-- Step 1. Pointwise, $\sum_iF_i(x)$ is the real part of the sum
  $\sum_iF_i(x)\in[0,\infty]$ of extended nonnegative numbers (`ENNReal.tsum\_toReal\_eq`,
  which holds without a summability hypothesis). -/
  have h1 : (fun a => ∑' i, F i a) = fun a => (∑' i, ENNReal.ofReal (F i a)).toReal := by
    funext a
    rw [ENNReal.tsum_toReal_eq fun i => ENNReal.ofReal_ne_top]
    exact tsum_congr fun i => (ENNReal.toReal_ofReal (hnn i a)).symm
  have h2 : ∀ i, ∫⁻ a, ENNReal.ofReal (F i a) ∂μ = ENNReal.ofReal (∫ a, F i a ∂μ) := fun i =>
    (ofReal_integral_eq_lintegral_ofReal (hF i) (ae_of_all _ (hnn i))).symm
  /-- Step 2. By the monotone convergence theorem for series of $[0,\infty]$-valued functions
  (`lintegral\_tsum`), $\int\sum_iF_i\,d\mu=\sum_i\int F_i\,d\mu<\infty$, so the real part is
  integrable (`integrable\_toReal\_of\_lintegral\_ne\_top`). -/
  rw [h1]
  refine integrable_toReal_of_lintegral_ne_top
    (AEMeasurable.tsum fun i => (hF i).aemeasurable.ennreal_ofReal) ?_
  rw [lintegral_tsum fun i => (hF i).aemeasurable.ennreal_ofReal]
  simp_rw [h2]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (hnn i)) hsum]
  exact ENNReal.ofReal_ne_top

/-! ### The kernel on the circle -/

/-- The integral over the circle `ℝ / ℤ` (Haar probability measure) is the integral of the lift
over `[0, 1]`. -/
@[blueprint "lem:torus-heat-kernel-translation-unfold"
  (title := /-- Integrals over the circle as integrals over a period -/)
  (statement := /-- For every function $\Phi:\mathbb R/\mathbb Z\to\mathbb R$,
    $\int_{\mathbb R/\mathbb Z}\Phi(x)\,dx=\int_0^1\Phi(y+\mathbb Z)\,dy$, where the measure on
    the left is the Haar probability measure. -/)]
theorem integral_unitAddCircle_eq_intervalIntegral (Φ : UnitAddCircle → ℝ) :
    ∫ x : UnitAddCircle, Φ x = ∫ y in (0 : ℝ)..1, Φ (y : UnitAddCircle) := by
  /-- Mathlib's `AddCircle.intervalIntegral\_preimage` for the period $1$; its measure is the
  Lebesgue measure of the circle, which is the Haar probability measure for the period $1$
  (`AddCircle.volume\_eq\_smul\_haarAddCircle`). -/
  have h := AddCircle.intervalIntegral_preimage 1 0 Φ
  rw [AddCircle.volume_eq_smul_haarAddCircle] at h
  simp only [zero_add, ENNReal.ofReal_one, one_smul] at h
  exact h.symm

/-- The `L¹` modulus of continuity of the circle heat kernel, for a translation by the class of
a real number `r`: it is at most `2 √(π/t) |r|`. -/
@[blueprint "lem:torus-heat-kernel-translation-circle-lift"
  (title := /-- $L^1$ translation modulus of the circle heat kernel: real representatives -/)
  (statement := /-- For $t>0$ and $r\in\mathbb R$,
    \[
      \int_{\mathbb R/\mathbb Z}|\theta_t(x+r)-\theta_t(x)|\,dx\le2\sqrt{\frac{\pi}{t}}\,|r| ,
    \]
    where $x+r$ is the translate of $x$ by the class of $r$. -/)]
theorem integral_abs_circleHeatKernel_add_coe_sub_le {t : ℝ} (ht : 0 < t) (r : ℝ) :
    ∫ x : UnitAddCircle, |circleHeatKernel t (x + (r : UnitAddCircle)) - circleHeatKernel t x| ≤
      2 * Real.sqrt (Real.pi / t) * |r| := by
  have hb : 0 < Real.pi ^ 2 / t := by positivity
  set b : ℝ := Real.pi ^ 2 / t with hbdef
  set c : ℝ := Real.sqrt (Real.pi / t)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  set G : ℝ → ℝ := fun y => Real.exp (-b * y ^ 2) with hG
  set F : ℝ → ℝ := fun y => |G (y + r) - G y|
  have hGint : Integrable G := integrable_exp_neg_mul_sq hb
  have hFint : Integrable F := ((hGint.comp_add_right r).sub' hGint).abs
  have hFnn : ∀ y, 0 ≤ F y := fun y => abs_nonneg _
  /-- Step 1 (Poisson summation). With $b=\pi^2/t$, $c=\sqrt{\pi/t}$ and $G(y)=e^{-by^2}$, the
  kernel is the periodized Gaussian: $\theta_t(y+\mathbb Z)=c\sum_{k\in\mathbb Z}G(y+k)$ for
  every $y\in\mathbb R$ (`circleHeatKernel\_coe`), and the series converges. -/
  have hθ : ∀ y : ℝ, circleHeatKernel t (y : UnitAddCircle) = c * ∑' k : ℤ, G (y + k) := by
    intro y
    rw [circleHeatKernel_coe ht]
    congr 2
    funext k
    rw [hG]
    congr 1
    rw [hbdef]
    ring
  have hsum : ∀ y : ℝ, Summable fun k : ℤ => G (y + k) := fun y =>
    summable_exp_neg_mul_add_int_sq hb y
  /-- Step 2 (pointwise bound). Let $F(y)=|G(y+r)-G(y)|$. For every $y\in\mathbb R$, by the
  triangle inequality for convergent series (`norm\_tsum\_le\_tsum\_norm`),
  \[
    |\theta_t(y+r)-\theta_t(y)|=c\,\Bigl|\sum_k\bigl(G(y+k+r)-G(y+k)\bigr)\Bigr|
    \le c\sum_kF(y+k) .
  \] -/
  have hpt : ∀ y : ℝ, |circleHeatKernel t ((y : UnitAddCircle) + (r : UnitAddCircle)) -
      circleHeatKernel t (y : UnitAddCircle)| ≤ c * ∑' k : ℤ, F (y + k) := by
    intro y
    have hs1 : Summable fun k : ℤ => G (y + k + r) := by
      refine (hsum (y + r)).congr fun k => ?_
      rw [add_right_comm]
    have hs2 : Summable fun k : ℤ => ‖G (y + k + r) - G (y + k)‖ := (hs1.sub (hsum y)).norm
    rw [← AddCircle.coe_add, hθ, hθ, ← mul_sub, abs_mul, abs_of_nonneg hc0]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    have h1 : ∑' k : ℤ, G (y + r + k) - ∑' k : ℤ, G (y + k) =
        ∑' k : ℤ, (G (y + k + r) - G (y + k)) := by
      rw [hs1.tsum_sub (hsum y)]
      congr 2
      funext k
      rw [add_right_comm]
    rw [h1, ← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm hs2
  /-- Step 3 (unfolding). The function $F$ is integrable on $\mathbb R$, so
  $\sum_k\int_0^1F(y+k)\,dy=\int_{\mathbb R}F$
  (`MeasureTheory.Integrable.hasSum\_intervalIntegral\_comp\_add\_int`). Hence the series
  $\sum_kF(\cdot+k)$ of nonnegative functions is integrable on $(0,1]$ (previous lemma), with
  $\int_0^1\sum_kF(y+k)\,dy=\int_{\mathbb R}F$
  (`integral\_tsum\_of\_summable\_integral\_norm`). -/
  have hint : ∀ k : ℤ, Integrable (fun y => F (y + k)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    fun k => (hFint.comp_add_right (k : ℝ)).integrableOn
  have hhas : HasSum (fun k : ℤ => ∫ y in Ioc (0 : ℝ) 1, F (y + k)) (∫ y, F y) := by
    have h := hFint.hasSum_intervalIntegral_comp_add_int
    simp_rw [intervalIntegral.integral_of_le (zero_le_one' ℝ)] at h
    exact h
  have hTint : Integrable (fun y => ∑' k : ℤ, F (y + k)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    integrable_tsum_of_nonneg hint (fun k y => hFnn _) hhas.summable
  have hT : ∫ y in Ioc (0 : ℝ) 1, ∑' k : ℤ, F (y + k) = ∫ y, F y := by
    rw [← integral_tsum_of_summable_integral_norm hint]
    · exact hhas.tsum_eq
    · refine hhas.summable.congr fun k => ?_
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      exact (Real.norm_of_nonneg (hFnn _)).symm
  /-- Step 4. Write the integral over the circle as an integral over $(0,1]$, integrate the
  pointwise bound and use the bound for the Gaussian on the line:
  \[
    \int_{\mathbb R/\mathbb Z}|\theta_t(x+r)-\theta_t(x)|\,dx
    \le c\int_0^1\sum_kF(y+k)\,dy=c\int_{\mathbb R}|G(y+r)-G(y)|\,dy\le2c|r| .
  \] -/
  rw [integral_unitAddCircle_eq_intervalIntegral,
    intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  calc ∫ y in Ioc (0 : ℝ) 1, |circleHeatKernel t ((y : UnitAddCircle) + (r : UnitAddCircle)) -
        circleHeatKernel t (y : UnitAddCircle)|
      ≤ ∫ y in Ioc (0 : ℝ) 1, c * ∑' k : ℤ, F (y + k) :=
        integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _) (hTint.const_mul c)
          (ae_of_all _ hpt)
    _ = c * ∫ y, F y := by rw [integral_const_mul, hT]
    _ ≤ c * (2 * |r|) :=
        mul_le_mul_of_nonneg_left (integral_abs_exp_neg_mul_sq_add_sub_le hb r) hc0
    _ = 2 * c * |r| := by ring

/-- Every point of the circle has a real representative whose absolute value is its norm. -/
@[blueprint "lem:torus-heat-kernel-translation-representative"
  (title := /-- Shortest representatives on the circle -/)
  (statement := /-- Every $h\in\mathbb R/\mathbb Z$ has a representative $r\in\mathbb R$ with
    $|r|=\|h\|$, where $\|h\|$ is the distance of a representative of $h$ to $\mathbb Z$. -/)]
theorem exists_coe_eq_and_abs_eq_norm (h : UnitAddCircle) :
    ∃ r : ℝ, (r : UnitAddCircle) = h ∧ |r| = ‖h‖ := by
  /-- If $y$ is a representative of $h$, take $r=y-\operatorname{round}(y)$: it represents $h$
  because $\operatorname{round}(y)\in\mathbb Z$, and $\|h\|=|y-\operatorname{round}(y)|$
  (`UnitAddCircle.norm\_eq`). -/
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective h
  refine ⟨y - round y, ?_, UnitAddCircle.norm_eq.symm⟩
  have h0 : ((round y : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨round y, by simp⟩
  rw [AddCircle.coe_sub, h0, sub_zero]

/-- **The `L¹` modulus of continuity of the circle heat kernel**:
`∫ |θ_t(x + h) - θ_t(x)| dx ≤ min 2 (2 √π ‖h‖ / √t)`. -/
@[blueprint "lem:torus-heat-kernel-translation-circle"
  (title := /-- $L^1$ translation modulus of the circle heat kernel -/)
  (statement := /-- For $t>0$ and $h\in\mathbb R/\mathbb Z$,
    \[
      \int_{\mathbb R/\mathbb Z}|\theta_t(x+h)-\theta_t(x)|\,dx
      \le\min\Bigl\{2,\ \frac{2\sqrt\pi\,\|h\|}{\sqrt t}\Bigr\}.
    \] -/)]
theorem integral_abs_circleHeatKernel_add_sub_le {t : ℝ} (ht : 0 < t) (h : UnitAddCircle) :
    ∫ x : UnitAddCircle, |circleHeatKernel t (x + h) - circleHeatKernel t x| ≤
      min 2 (2 * Real.sqrt Real.pi * ‖h‖ / Real.sqrt t) := by
  have hcont := continuous_circleHeatKernel ht
  refine le_min ?_ ?_
  · /-- Step 1 (the bound $2$). Since $\theta_t\ge0$,
    $|\theta_t(x+h)-\theta_t(x)|\le\theta_t(x+h)+\theta_t(x)$, and both terms have integral $1$
    (translation invariance of the Haar measure, `integral\_add\_right\_eq\_self`). -/
    have hint2 : Integrable (circleHeatKernel t) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint1 : Integrable fun x : UnitAddCircle => circleHeatKernel t (x + h) :=
      hint2.comp_add_right h
    calc ∫ x : UnitAddCircle, |circleHeatKernel t (x + h) - circleHeatKernel t x|
        ≤ ∫ x : UnitAddCircle, (circleHeatKernel t (x + h) + circleHeatKernel t x) :=
          integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) (hint1.add hint2)
            (ae_of_all _ fun x => by
              have h1 := circleHeatKernel_nonneg ht (x + h)
              have h2 := circleHeatKernel_nonneg ht x
              simp only
              rw [abs_le]
              constructor <;> linarith)
      _ = 2 := by
          rw [integral_add hint1 hint2, integral_add_right_eq_self (circleHeatKernel t) h,
            integral_circleHeatKernel ht]
          norm_num
  · /-- Step 2 (the bound in $\|h\|$). Choose a representative $r$ of $h$ with $|r|=\|h\|$ and
    apply the bound for real representatives; $\sqrt{\pi/t}=\sqrt\pi/\sqrt t$. -/
    obtain ⟨r, rfl, hr⟩ := exists_coe_eq_and_abs_eq_norm h
    have h1 := integral_abs_circleHeatKernel_add_coe_sub_le ht r
    rw [hr, Real.sqrt_div Real.pi_pos.le] at h1
    refine h1.trans (le_of_eq ?_)
    ring

/-! ### The kernel on the torus -/

/-- The `L¹` modulus of continuity of the torus heat kernel is subadditive in the translation. -/
@[blueprint "lem:torus-heat-kernel-translation-subadditive"
  (title := /-- The $L^1$ translation modulus is subadditive -/)
  (statement := /-- For $t>0$ let $\omega_t(h):=\int_{\mathbb T^d}|p_t(x+h)-p_t(x)|\,dx$. Then
    $\omega_t(h+h')\le\omega_t(h)+\omega_t(h')$ for all $h,h'\in\mathbb T^d$. -/)]
theorem integral_abs_heatKernel_add_add_sub_le {t : ℝ} (ht : 0 < t) (h h' : UnitAddTorus ι) :
    ∫ x : UnitAddTorus ι, |heatKernel t (x + (h + h')) - heatKernel t x| ≤
      (∫ x : UnitAddTorus ι, |heatKernel t (x + h) - heatKernel t x|) +
        ∫ x : UnitAddTorus ι, |heatKernel t (x + h') - heatKernel t x| := by
  /-- By the triangle inequality,
  $|p_t(x+h+h')-p_t(x)|\le|p_t(x+h+h')-p_t(x+h)|+|p_t(x+h)-p_t(x)|$; the integrands are
  continuous, hence integrable, and the integral of the first term is $\omega_t(h')$ by the
  translation invariance of the Haar measure (`integral\_add\_right\_eq\_self`). -/
  have hc := continuous_heatKernel (ι := ι) ht
  have hI : ∀ a b : UnitAddTorus ι,
      Integrable fun x : UnitAddTorus ι => |heatKernel t (x + a + b) - heatKernel t (x + a)| :=
    fun a b => integrable_of_continuous (by fun_prop)
  have hI0 : ∀ b : UnitAddTorus ι,
      Integrable fun x : UnitAddTorus ι => |heatKernel t (x + b) - heatKernel t x| :=
    fun b => integrable_of_continuous (by fun_prop)
  have e : ∫ x : UnitAddTorus ι, |heatKernel t (x + h + h') - heatKernel t (x + h)| =
      ∫ x : UnitAddTorus ι, |heatKernel t (x + h') - heatKernel t x| :=
    integral_add_right_eq_self
      (fun x : UnitAddTorus ι => |heatKernel t (x + h') - heatKernel t x|) h
  calc ∫ x : UnitAddTorus ι, |heatKernel t (x + (h + h')) - heatKernel t x|
      ≤ ∫ x : UnitAddTorus ι, (|heatKernel t (x + h + h') - heatKernel t (x + h)| +
          |heatKernel t (x + h) - heatKernel t x|) :=
        integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) ((hI h h').add (hI0 h))
          (ae_of_all _ fun x => by
            simp only
            rw [← add_assoc]
            exact abs_sub_le _ _ _)
    _ = _ := by rw [integral_add (hI h h') (hI0 h), e, add_comm]

/-- For a translation in one coordinate, the `L¹` modulus of continuity of the torus heat kernel
is the one of the circle heat kernel. -/
@[blueprint "lem:torus-heat-kernel-translation-single"
  (title := /-- Translation in one coordinate -/)
  (statement := /-- For $t>0$, a coordinate $i$ and $a\in\mathbb R/\mathbb Z$, let
    $ae_i\in\mathbb T^d$ be the point with $i$-th coordinate $a$ and the other coordinates $0$.
    Then
    \[
      \int_{\mathbb T^d}|p_t(x+ae_i)-p_t(x)|\,dx
      =\int_{\mathbb R/\mathbb Z}|\theta_t(u+a)-\theta_t(u)|\,du .
    \] -/)]
theorem integral_abs_heatKernel_add_single_sub [DecidableEq ι] {t : ℝ} (ht : 0 < t) (i : ι)
    (a : UnitAddCircle) :
    ∫ x : UnitAddTorus ι, |heatKernel t (x + Pi.single i a) - heatKernel t x| =
      ∫ u : UnitAddCircle, |circleHeatKernel t (u + a) - circleHeatKernel t u| := by
  /-- Step 1. Since $p_t(x)=\prod_j\theta_t(x_j)$ and $\theta_t\ge0$,
  \[
    |p_t(x+ae_i)-p_t(x)|=|\theta_t(x_i+a)-\theta_t(x_i)|\prod_{j\ne i}\theta_t(x_j)
    =\prod_jF_j(x_j),
  \]
  with $F_i(u)=|\theta_t(u+a)-\theta_t(u)|$ and $F_j=\theta_t$ for $j\ne i$
  (`Finset.mul\_prod\_erase`). -/
  let F : ι → UnitAddCircle → ℝ := fun j u =>
    if j = i then |circleHeatKernel t (u + a) - circleHeatKernel t u| else circleHeatKernel t u
  have hpt : ∀ x : UnitAddTorus ι,
      |heatKernel t (x + Pi.single i a) - heatKernel t x| = ∏ j, F j (x j) := by
    intro x
    have e1 : heatKernel t (x + Pi.single i a) =
        circleHeatKernel t (x i + a) * ∏ j ∈ Finset.univ.erase i, circleHeatKernel t (x j) := by
      unfold heatKernel
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Pi.add_apply,
        Pi.single_eq_same]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]
    have e2 : heatKernel t x =
        circleHeatKernel t (x i) * ∏ j ∈ Finset.univ.erase i, circleHeatKernel t (x j) := by
      unfold heatKernel
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have e3 : ∏ j, F j (x j) = |circleHeatKernel t (x i + a) - circleHeatKernel t (x i)| *
        ∏ j ∈ Finset.univ.erase i, circleHeatKernel t (x j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · exact ite_eq_left rfl
      · exact Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [e1, e2, e3, ← sub_mul, abs_mul,
      abs_of_nonneg (Finset.prod_nonneg fun j _ => circleHeatKernel_nonneg ht _)]
  /-- Step 2. The integral of a product of functions of the separate coordinates against the
  product measure is the product of the integrals
  (`MeasureTheory.integral\_fintype\_prod\_volume\_eq\_prod`), and
  $\int\theta_t=1$: only the factor $i$ remains. -/
  simp_rw [hpt]
  rw [integral_fintype_prod_volume_eq_prod F, Fintype.prod_eq_single i fun j hj => ?_]
  · simp only [F, ite_true]
  · simp only [F, ite_eq_right hj]
    exact integral_circleHeatKernel ht

/-- The `L¹` modulus of continuity of the torus heat kernel is at most the sum of the moduli of
the circle heat kernel in the coordinates of the translation. -/
@[blueprint "lem:torus-heat-kernel-translation-sum"
  (title := /-- $L^1$ translation modulus of the torus heat kernel: coordinatewise bound -/)
  (statement := /-- For $t>0$ and $h\in\mathbb T^d$,
    \[
      \int_{\mathbb T^d}|p_t(x+h)-p_t(x)|\,dx
      \le\sum_{i=1}^d\int_{\mathbb R/\mathbb Z}|\theta_t(u+h_i)-\theta_t(u)|\,du .
    \] -/)]
theorem integral_abs_heatKernel_add_sub_le_sum {t : ℝ} (ht : 0 < t) (h : UnitAddTorus ι) :
    ∫ x : UnitAddTorus ι, |heatKernel t (x + h) - heatKernel t x| ≤
      ∑ i, ∫ u : UnitAddCircle, |circleHeatKernel t (u + h i) - circleHeatKernel t u| := by
  classical
  /-- Step 1. By induction on a finite set $s$ of indices (`Finset.induction\_on`), the
  subadditivity gives $\omega_t\bigl(\sum_{i\in s}g_i\bigr)\le\sum_{i\in s}\omega_t(g_i)$ for
  every family $(g_i)$ in $\mathbb T^d$; for $s=\emptyset$ the integrand vanishes. -/
  have key : ∀ (s : Finset ι) (g : ι → UnitAddTorus ι),
      ∫ x : UnitAddTorus ι, |heatKernel t (x + ∑ i ∈ s, g i) - heatKernel t x| ≤
        ∑ i ∈ s, ∫ x : UnitAddTorus ι, |heatKernel t (x + g i) - heatKernel t x| := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      rw [Finset.sum_insert his, Finset.sum_insert his]
      exact (integral_abs_heatKernel_add_add_sub_le ht _ _).trans (add_le_add le_rfl ih)
  /-- Step 2. Apply this to the coordinate vectors $g_i=h_ie_i$, whose sum is $h$
  (`Finset.univ\_sum\_single`), and use the formula for a translation in one coordinate. -/
  have h1 := key Finset.univ fun i => Pi.single i (h i)
  rw [Finset.univ_sum_single] at h1
  simp_rw [integral_abs_heatKernel_add_single_sub ht] at h1
  exact h1

/-- **The `L¹` modulus of continuity of the torus heat kernel**:
`∫ |p_t(x + h) - p_t(x)| dx ≤ d min 2 (2 √π ‖h‖ / √t)`. -/
@[blueprint "lem:torus-heat-kernel-translation-torus"
  (title := /-- $L^1$ translation modulus of the torus heat kernel -/)
  (statement := /-- For $t>0$ and $h\in\mathbb T^d$,
    \[
      \int_{\mathbb T^d}|p_t(x+h)-p_t(x)|\,dx
      \le d\,\min\Bigl\{2,\ \frac{2\sqrt\pi\,\|h\|}{\sqrt t}\Bigr\},
      \qquad\|h\|=\max_i\|h_i\| .
    \] -/)]
theorem integral_abs_heatKernel_add_sub_le {t : ℝ} (ht : 0 < t) (h : UnitAddTorus ι) :
    ∫ x : UnitAddTorus ι, |heatKernel t (x + h) - heatKernel t x| ≤
      Fintype.card ι * min 2 (2 * Real.sqrt Real.pi * ‖h‖ / Real.sqrt t) := by
  /-- The coordinatewise bound, the bound on the circle for each $h_i$, and
  $\|h_i\|\le\|h\|$ (`norm\_le\_pi\_norm`); the sum has $d$ equal terms. -/
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  calc ∫ x : UnitAddTorus ι, |heatKernel t (x + h) - heatKernel t x|
      ≤ ∑ i, ∫ u : UnitAddCircle, |circleHeatKernel t (u + h i) - circleHeatKernel t u| :=
        integral_abs_heatKernel_add_sub_le_sum ht h
    _ ≤ ∑ _i : ι, min 2 (2 * Real.sqrt Real.pi * ‖h‖ / Real.sqrt t) :=
        Finset.sum_le_sum fun i _ => (integral_abs_circleHeatKernel_add_sub_le ht (h i)).trans
          (min_le_min le_rfl (by
            gcongr
            exact norm_le_pi_norm h i))
    _ = Fintype.card ι * min 2 (2 * Real.sqrt Real.pi * ‖h‖ / Real.sqrt t) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### The semigroup -/

/-- **Modulus of continuity of `S(t) f`** for `t > 0`, in terms of the sup norm of `f`:
`|S(t) f (x + h) - S(t) f (x)| ≤ d min 2 (2 √π ‖h‖ / √t) ‖f‖`. -/
@[blueprint "lem:torus-heat-translation-modulus"
  (title := /-- Modulus of continuity of the heat semigroup -/)
  (statement := /-- For $t>0$, $f\in C(\mathbb T^d,\mathbb R)$ and $x,h\in\mathbb T^d$,
    \[
      |(S(t)f)(x+h)-(S(t)f)(x)|
      \le d\,\min\Bigl\{2,\ \frac{2\sqrt\pi\,\|h\|}{\sqrt t}\Bigr\}\,\|f\|_\infty .
    \]
    The second bound is the integrated form of the gradient estimate
    $\|\nabla S(t)f\|_{L^\infty}\le C_dt^{-1/2}\|f\|_{L^\infty}$ of the paper, with
    $C_d=2\sqrt\pi\,d$ in the coordinates of the unit torus and for the sup norm of the torus;
    the first one is the $L^\infty$ contraction. -/)]
theorem abs_heatSemigroup_apply_add_sub_le {t : ℝ} (ht : 0 < t) (f : C(UnitAddTorus ι, ℝ))
    (x h : UnitAddTorus ι) :
    |heatSemigroup ι t f (x + h) - heatSemigroup ι t f x| ≤
      Fintype.card ι * min 2 (2 * Real.sqrt Real.pi * ‖h‖ / Real.sqrt t) * ‖f‖ := by
  have hc := continuous_heatKernel (ι := ι) ht
  have hI : Integrable fun y : UnitAddTorus ι =>
      |heatKernel t (x + h - y) - heatKernel t (x - y)| :=
    integrable_of_continuous (by fun_prop)
  /-- Step 1. The substitution $z=x-y$ (`integral\_sub\_left\_eq\_self`: the Haar measure is
  invariant under translations and under negation) gives
  $\int|p_t(x+h-y)-p_t(x-y)|\,dy=\int|p_t(z+h)-p_t(z)|\,dz$. -/
  have e : ∫ y : UnitAddTorus ι, |heatKernel t (x + h - y) - heatKernel t (x - y)| =
      ∫ z : UnitAddTorus ι, |heatKernel t (z + h) - heatKernel t z| := by
    rw [← integral_sub_left_eq_self
      (fun z : UnitAddTorus ι => |heatKernel t (z + h) - heatKernel t z|) volume x]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [sub_add_eq_add_sub]
  /-- Step 2. By the convolution formula for $S(t)$ (`heatSemigroup\_apply`),
  \[
    |(S(t)f)(x+h)-(S(t)f)(x)|=\Bigl|\int\bigl(p_t(x+h-y)-p_t(x-y)\bigr)f(y)\,dy\Bigr|
    \le\|f\|_\infty\int|p_t(x+h-y)-p_t(x-y)|\,dy ,
  \]
  and the last integral is bounded by the $L^1$ translation modulus of the kernel. -/
  rw [heatSemigroup_apply ht, heatSemigroup_apply ht,
    ← integral_sub (integrable_heatKernel_sub_mul ht f _) (integrable_heatKernel_sub_mul ht f _)]
  calc |∫ y : UnitAddTorus ι, (heatKernel t (x + h - y) * f y - heatKernel t (x - y) * f y)|
      ≤ ∫ y : UnitAddTorus ι, |heatKernel t (x + h - y) * f y - heatKernel t (x - y) * f y| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y : UnitAddTorus ι, |heatKernel t (x + h - y) - heatKernel t (x - y)| * ‖f‖ :=
        integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _) (hI.mul_const _)
          (ae_of_all _ fun y => by
            simp only
            rw [← sub_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm y) (abs_nonneg _))
    _ = (∫ z : UnitAddTorus ι, |heatKernel t (z + h) - heatKernel t z|) * ‖f‖ := by
        rw [integral_mul_const, e]
    _ ≤ _ := mul_le_mul_of_nonneg_right (integral_abs_heatKernel_add_sub_le ht h) (norm_nonneg _)

/-- Interpolation between a bounded and a linear modulus: `min 2 a ≤ 2^{1-γ} a^γ` for `a ≥ 0`
and `0 < γ ≤ 1`. -/
@[blueprint "lem:torus-heat-holder-interpolation"
  (title := /-- Interpolation of the two bounds -/)
  (statement := /-- For $a\ge0$ and $0<\gamma\le1$,
    $\min\{2,a\}\le2^{1-\gamma}a^\gamma$. -/)]
theorem min_two_le_two_rpow_mul_rpow {a γ : ℝ} (ha : 0 ≤ a) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    min 2 a ≤ 2 ^ (1 - γ) * a ^ γ := by
  /-- With $m=\min\{2,a\}\ge0$: $m=m^{1-\gamma}m^\gamma$ (`Real.rpow\_add'`, the exponents add
  up to $1\ne0$), $m^{1-\gamma}\le2^{1-\gamma}$ and $m^\gamma\le a^\gamma$
  (`Real.rpow\_le\_rpow`). -/
  have hm : 0 ≤ min 2 a := le_min zero_le_two ha
  calc min 2 a = (min 2 a) ^ ((1 - γ) + γ) := by rw [sub_add_cancel, Real.rpow_one]
    _ = (min 2 a) ^ (1 - γ) * (min 2 a) ^ γ :=
        Real.rpow_add' hm (by rw [sub_add_cancel]; exact one_ne_zero)
    _ ≤ 2 ^ (1 - γ) * a ^ γ :=
        mul_le_mul (Real.rpow_le_rpow hm (min_le_left _ _) (by linarith))
          (Real.rpow_le_rpow hm (min_le_right _ _) hγ0.le) (Real.rpow_nonneg hm _)
          (Real.rpow_nonneg zero_le_two _)

/-- The constant `2 d π^{γ/2}` of the Hölder smoothing estimate of the heat semigroup on the
unit torus `(ℝ / ℤ)^ι`, `d = card ι`. -/
@[blueprint "def:torus-heat-holder-const"
  (title := /-- Constant of the H\"older smoothing estimate -/)
  (statement := /-- For $\gamma\in\mathbb R$ and the unit torus $\mathbb T^d$,
    $C^{\mathrm{heat}}_{\gamma,d}:=2d\,\pi^{\gamma/2}$. -/)]
def heatHolderConst (ι : Type*) [Fintype ι] (γ : ℝ) : ℝ :=
  Fintype.card ι * (2 * Real.pi ^ (γ / 2))

/-- The constant of the Hölder smoothing estimate is nonnegative. -/
@[blueprint "lem:torus-heat-holder-const-nonneg"
  (statement := /-- $C^{\mathrm{heat}}_{\gamma,d}\ge0$ for every real $\gamma$. -/)]
theorem heatHolderConst_nonneg (ι : Type*) [Fintype ι] (γ : ℝ) : 0 ≤ heatHolderConst ι γ := by
  unfold heatHolderConst
  positivity

/-- **Hölder smoothing by the heat semigroup**: for `t > 0` and `0 < γ ≤ 1`, `S(t) f` is
`γ`-Hölder with constant `heatHolderConst ι γ * t^{-γ/2} * ‖f‖`. -/
@[blueprint "lem:torus-heat-holder-smoothing"
  (title := /-- H\"older smoothing by the heat semigroup -/)
  (statement := /-- For $s>0$, $0<\gamma\le1$ and $f\in C(\mathbb T^d,\mathbb R)$,
    \[
      [S(s)f]_{C^{0,\gamma}}\le C_{\gamma,d}\,s^{-\gamma/2}\,\|f\|_{L^\infty} .
    \]
    \emph{Formalization.} The paper states this estimate in the proof of the explicit Fourier
    truncation rate (its Proposition `prop:F:fourier-rate`) and derives it from the $L^\infty$
    contraction and the gradient estimate
    $\|\nabla S(s)f\|_{L^\infty}\le C_ds^{-1/2}\|f\|_{L^\infty}$, which is not proved there.
    In Lean: unit torus $(\mathbb R/\mathbb Z)^d$ with $S(s)e_\xi=e^{-s|\xi|^2}e_\xi$,
    H\"older condition for the sup norm of the torus (`IsHolder`), explicit constant
    $C_{\gamma,d}=2d\,\pi^{\gamma/2}$ (`heatHolderConst`), $f$ continuous, and $\gamma=1$ is
    allowed. The gradient estimate is replaced by the $L^1$ translation modulus of the heat
    kernel. -/)]
theorem isHolder_heatSemigroup {t : ℝ} (ht : 0 < t) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (f : C(UnitAddTorus ι, ℝ)) :
    IsHolder (heatHolderConst ι γ * t ^ (-γ / 2) * ‖f‖) γ (heatSemigroup ι t f) := by
  /-- Step 1. By the translation form of the H\"older condition it suffices to bound
  $|(S(t)f)(x+h)-(S(t)f)(x)|$. By the modulus of continuity of $S(t)f$ and the interpolation
  inequality with $a=2\sqrt\pi\,\|h\|/\sqrt t$,
  \[
    |(S(t)f)(x+h)-(S(t)f)(x)|\le d\,\min\{2,a\}\,\|f\|_\infty
    \le d\,2^{1-\gamma}a^\gamma\,\|f\|_\infty .
  \] -/
  rw [isHolder_iff_add]
  intro x h
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have ha : 0 ≤ 2 * Real.sqrt Real.pi * ‖h‖ / Real.sqrt t := by positivity
  have h1 := min_two_le_two_rpow_mul_rpow ha hγ0 hγ1
  /-- Step 2 (the constant). Since $(\sqrt\pi)^\gamma=\pi^{\gamma/2}$,
  $(\sqrt t)^{-\gamma}=t^{-\gamma/2}$ and $2^{1-\gamma}2^\gamma=2$,
  \[
    2^{1-\gamma}a^\gamma=2\pi^{\gamma/2}\,t^{-\gamma/2}\,\|h\|^\gamma .
  \] -/
  have h2 : 2 ^ (1 - γ) * (2 * Real.sqrt Real.pi * ‖h‖ / Real.sqrt t) ^ γ =
      2 * Real.pi ^ (γ / 2) * t ^ (-γ / 2) * ‖h‖ ^ γ := by
    have e1 : Real.sqrt Real.pi ^ γ = Real.pi ^ (γ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le]
      congr 1
      ring
    have e2 : Real.sqrt t ^ γ = t ^ (γ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
      congr 1
      ring
    have e3 : t ^ (-γ / 2) = (t ^ (γ / 2))⁻¹ := by rw [neg_div, Real.rpow_neg ht.le]
    have e4 : (2 : ℝ) ^ (1 - γ) * 2 ^ γ = 2 := by
      rw [← Real.rpow_add two_pos, sub_add_cancel, Real.rpow_one]
    rw [Real.div_rpow (by positivity) hst.le, Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.mul_rpow zero_le_two (Real.sqrt_nonneg _), e1, e2, e3]
    calc (2 : ℝ) ^ (1 - γ) * (2 ^ γ * Real.pi ^ (γ / 2) * ‖h‖ ^ γ / t ^ (γ / 2))
        = (2 ^ (1 - γ) * 2 ^ γ) * Real.pi ^ (γ / 2) * (t ^ (γ / 2))⁻¹ * ‖h‖ ^ γ := by ring
      _ = 2 * Real.pi ^ (γ / 2) * (t ^ (γ / 2))⁻¹ * ‖h‖ ^ γ := by rw [e4]
  calc |heatSemigroup ι t f (x + h) - heatSemigroup ι t f x|
      ≤ Fintype.card ι * min 2 (2 * Real.sqrt Real.pi * ‖h‖ / Real.sqrt t) * ‖f‖ :=
        abs_heatSemigroup_apply_add_sub_le ht f x h
    _ ≤ Fintype.card ι *
          (2 ^ (1 - γ) * (2 * Real.sqrt Real.pi * ‖h‖ / Real.sqrt t) ^ γ) * ‖f‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
          (norm_nonneg _)
    _ = heatHolderConst ι γ * t ^ (-γ / 2) * ‖f‖ * ‖h‖ ^ γ := by
        rw [h2, heatHolderConst]
        ring

/-- **The heat semigroup does not increase the Hölder seminorm**: if `f` is `γ`-Hölder with
constant `A`, so is `S(t) f`, for every real `t` (`S(t) = id` for `t ≤ 0`). No sign condition
on `A` or `γ` is needed. -/
@[blueprint "lem:torus-heat-holder-preserved"
  (title := /-- The heat semigroup does not increase the H\"older seminorm -/)
  (statement := /-- If $f\in C(\mathbb T^d,\mathbb R)$ is $\gamma$-H\"older with constant $A$,
    then so is $S(t)f$ for every $t\ge0$: $[S(t)f]_{C^{0,\gamma}}\le[f]_{C^{0,\gamma}}$.

    \emph{Formalization.} The paper uses this in the proof of the explicit Fourier truncation
    rate (its Proposition `prop:F:fourier-rate`: ``the heat semigroup does not increase the
    H\"older seminorm''). In Lean: unit torus, H\"older condition for the sup norm of the torus
    (`IsHolder`), all real $A$, $\gamma$ and $t$ (with $S(t)=\mathrm{id}$ for $t\le0$). -/)]
theorem IsHolder.heatSemigroup {A γ : ℝ} {f : C(UnitAddTorus ι, ℝ)} (hf : IsHolder A γ f)
    (t : ℝ) : IsHolder A γ (UnitAddTorus.heatSemigroup ι t f) := by
  /-- Step 1. For $t\le0$ the operator is the identity. -/
  rcases le_or_gt t 0 with ht | ht
  · rw [heatSemigroup_of_nonpos ht]
    exact hf
  intro x y
  have hc := continuous_heatKernel (ι := ι) ht
  /-- Step 2. For $t>0$, the substitution $z=x-y'$ in the convolution formula
  (`integral\_sub\_left\_eq\_self`) gives $(S(t)f)(x)=\int p_t(z)f(x-z)\,dz$: $S(t)f$ is an
  average of translates of $f$. -/
  have e : ∀ x : UnitAddTorus ι,
      UnitAddTorus.heatSemigroup ι t f x = ∫ z, heatKernel t z * f (x - z) := by
    intro x
    rw [heatSemigroup_apply ht,
      ← integral_sub_left_eq_self (fun z : UnitAddTorus ι => heatKernel t z * f (x - z)) volume x]
    simp only [sub_sub_cancel]
  have hI : ∀ x : UnitAddTorus ι,
      Integrable fun z : UnitAddTorus ι => heatKernel t z * f (x - z) :=
    fun x => integrable_of_continuous (by fun_prop)
  /-- Step 3. Since $p_t\ge0$, $\int p_t=1$ and $(x-z)-(y-z)=x-y$,
  \[
    |(S(t)f)(x)-(S(t)f)(y)|\le\int p_t(z)\,|f(x-z)-f(y-z)|\,dz
    \le\int p_t(z)\,A\|x-y\|^\gamma\,dz=A\|x-y\|^\gamma .
  \] -/
  rw [e x, e y, ← integral_sub (hI x) (hI y)]
  calc |∫ z : UnitAddTorus ι, (heatKernel t z * f (x - z) - heatKernel t z * f (y - z))|
      ≤ ∫ z : UnitAddTorus ι, |heatKernel t z * f (x - z) - heatKernel t z * f (y - z)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z : UnitAddTorus ι, heatKernel t z * (A * ‖x - y‖ ^ γ) :=
        integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _)
          ((integrable_of_continuous hc).mul_const _) (ae_of_all _ fun z => by
            simp only
            rw [← mul_sub, abs_mul, abs_of_nonneg (heatKernel_nonneg ht z)]
            refine mul_le_mul_of_nonneg_left ?_ (heatKernel_nonneg ht z)
            have h1 := hf (x - z) (y - z)
            rwa [sub_sub_sub_cancel_right] at h1)
    _ = A * ‖x - y‖ ^ γ := by rw [integral_mul_const, integral_heatKernel ht, one_mul]

end UnitAddTorus
