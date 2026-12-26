import Mathlib
import Architect
import NeuralOperator.ToMathlib.FejerKernel
import NeuralOperator.ToMathlib.TorusHolder

/-!
# The Fejér approximation rate for Hölder functions on the unit torus

General material (a candidate for Mathlib): for `0 < γ < 1` the tensor-product Fejér cutoff
`P_N = fejerCutoff ι N` on `C(UnitAddTorus ι, ℝ)` approximates a `γ`-Hölder function at the rate
`(N + 1)^{-γ}` in the sup norm,

`‖P_N f - f‖ ≤ C_γ · d · A · (N + 1)^{-γ}`, `C_γ = 1 + 1 / (2 (1 - γ))`, `d = card ι`,

where `A` is a Hölder constant of `f` for the sup-norm distance of the unit torus
(`UnitAddTorus.IsHolder A γ f`). This is equation `eq:F:fejer-holder-rate` in the proof of
`prop:F:fourier-rate` of the paper. The module imports Mathlib, the Fejér-kernel module and the
Hölder module only.

## The argument

It is the argument of the paper, with explicit constants.

* **Pointwise bounds of the kernel.** The Fejér kernel of the unit circle is
  `F_N(x) = (N + 1)⁻¹ |∑_{j=0}^{N} e^{2πijx}|²` (`circleFejerKernel_eq_normSq`). The sum has
  `N + 1` terms of modulus one, so `F_N ≤ N + 1` (`circleFejerKernel_le`). It is a geometric sum,
  `(∑_{j=0}^{N} z^j)(z - 1) = z^{N+1} - 1` with `z = e^{2πix}`, and
  `|z - 1| = 2 |sin(πx)| ≥ 4 ‖x‖` (`four_mul_abs_le_norm_exp_sub_one`), where `‖x‖` is the
  distance of a representative of `x` to the nearest integer. Hence
  `F_N(x) · 4 (N + 1) ‖x‖² ≤ 1` (`circleFejerKernel_mul_le`; `circleFejerKernel_le_div` and
  `circleFejerKernel_le_min` are the forms with a division, for `x ≠ 0`).
* **The moment bound.** With `δ = 1 / (N + 1)`: where `‖x‖ ≤ δ` use `‖x‖^γ ≤ δ^γ` and the mass
  one of `F_N`; where `‖x‖ > δ` use the decay, `F_N(x) ‖x‖^γ ≤ ‖x‖^{γ-2} / (4 (N + 1))`, and
  `∫_{‖x‖>δ} ‖x‖^{γ-2} dx ≤ 2 ∫_δ^∞ t^{γ-2} dt = 2 δ^{γ-1} / (1 - γ)`
  (`integral_indicator_rpow_norm_le`). This gives
  `∫ F_N(x) ‖x‖^γ dx ≤ C_γ (N + 1)^{-γ}` (`integral_circleFejerKernel_mul_norm_rpow_le`).
* **The product kernel.** `‖z‖^γ ≤ ∑_i ‖z_i‖^γ` for the sup norm of the torus, and by Fubini and
  the mass one of the other factors `∫ K_N(z) ‖z_i‖^γ dz = ∫ F_N(t) ‖t‖^γ dt`
  (`integral_fejerKernel_mul_norm_apply_rpow`), so
  `∫ K_N(z) ‖z‖^γ dz ≤ C_γ d (N + 1)^{-γ}` (`integral_fejerKernel_mul_norm_rpow_le`).
* **The rate.** `P_N f(x) - f(x) = ∫ K_N(x - y) (f(y) - f(x)) dy` because `K_N ≥ 0` has mass
  one, so `|P_N f(x) - f(x)| ≤ A ∫ K_N(z) ‖z‖^γ dz` (`abs_fejerCutoff_sub_le_of_isHolder`).

## Remarks on the statements

* **`γ = 1` is excluded.** The first moment `∫ F_N(x) ‖x‖ dx` is of order `log N / N`, not
  `1 / N` (the tail `∫_δ^{1/2} t^{-1} dt` is a logarithm), and the Fejér means of a Lipschitz
  function converge at the rate `log N / N` only. The constant `C_γ` tends to infinity as
  `γ ↑ 1`.
* **`N = 0` is included** in the form with `(N + 1)^{-γ}`. The form `N^{-γ}` of the paper is the
  corollary `norm_fejerCutoff_sub_le_of_isHolder_of_pos`, for `1 ≤ N`: in Lean
  `(0 : ℝ) ^ (-γ) = 0`, so the bound with `N^{-γ}` would be false for `N = 0`.
* **No sign condition on the Hölder constant.** If `ι` is nonempty, `IsHolder A γ f` forces
  `0 ≤ A` (`IsHolder.const_nonneg`). If `ι` is empty the torus is a point, `card ι = 0`, and
  both sides of the bound are `0`.
* The measure on `ℝ / ℤ` is the Haar probability measure, as in the Fejér-kernel module; the four
  local instances are repeated here, with explicit names (`UnitAddTorus.FejerHolder.inst…`), so
  that this module can be imported together with any other module that repeats them.

## Normalization

The paper works on `ℝ^d / (2πℤ)^d`. In the coordinates `y = x / (2π)` of the unit torus, a
function with Hölder seminorm `[f]` for the Euclidean distance of `ℝ^d / (2πℤ)^d` is
`γ`-Hölder with the constant `A = (2π √d)^γ [f]` for the sup-norm distance of the unit torus, so
the constant `C_{γ,d}` of the paper is `(2π √d)^γ d C_γ`.
-/

open MeasureTheory Set Filter
open scoped NNReal Topology

noncomputable section

/-- In this file the measure on `ℝ / ℤ` is normalised to have total mass 1, as in
`Mathlib.Analysis.Fourier.AddCircleMulti`. (The four local instances have explicit names: an
anonymous `local instance` gets a generated name that depends on the imports only, and two
modules with the same imports would then declare the same constant.) -/
local instance UnitAddTorus.FejerHolder.instMeasureSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

/-- The measure on `ℝ / ℤ` is a Haar measure. -/
local instance UnitAddTorus.FejerHolder.instIsAddHaarMeasure :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- The measure on `ℝ / ℤ` is a probability measure. -/
local instance UnitAddTorus.FejerHolder.instIsProbabilityMeasure :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The measure on `ℝ / ℤ` is invariant under negation (it is a regular Haar measure on an
abelian group). Used for the substitution `y ↦ x - y` in the convolution. -/
local instance UnitAddTorus.FejerHolder.instIsNegInvariant :
    Measure.IsNegInvariant (volume : Measure UnitAddCircle) :=
  haveI : Measure.Regular (AddCircle.haarAddCircle (T := 1)) :=
    inferInstanceAs (Measure.Regular (Measure.addHaarMeasure ⊤))
  inferInstanceAs (Measure.IsNegInvariant (AddCircle.haarAddCircle (T := 1)))

/-! ### An even function of `|x|` is integrable on the line -/

/-- If `f` is integrable on `(0, ∞)` then `x ↦ f |x|` is integrable on `ℝ` (the integrability
statement that goes with Mathlib's `integral_comp_abs`). -/
@[blueprint "lem:fejer-holder-integrable-comp-abs"
  (title := /-- Integrability of an even function -/)
  (statement := /-- If $f:\mathbb R\to\mathbb R$ is integrable on $(0,\infty)$, then
    $x\mapsto f(|x|)$ is integrable on $\mathbb R$ (and
    $\int_{\mathbb R}f(|x|)\,dx=2\int_0^\infty f(x)\,dx$ by Mathlib's
    `integral\_comp\_abs`). -/)]
theorem MeasureTheory.integrable_comp_abs_of_integrableOn_Ioi {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) : Integrable fun x : ℝ => f |x| := by
  /-- Step 1. On $(0,\infty)$ the function is $f$ itself. -/
  have hpos : IntegrableOn (fun x : ℝ => f |x|) (Ioi 0) :=
    hf.congr_fun (fun x hx => by rw [abs_of_pos (mem_Ioi.1 hx)]) measurableSet_Ioi
  /-- Step 2. On $(-\infty,0]$ substitute $x\mapsto-x$: Lebesgue measure is invariant under
  the reflection, which maps $(-\infty,0]$ onto $[0,\infty)$, and $|-x|=|x|$. -/
  have hneg : IntegrableOn (fun x : ℝ => f |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hpos
  /-- Step 3. $\mathbb R=(-\infty,0]\cup(0,\infty)$. -/
  have h := hneg.union hpos
  rwa [Iic_union_Ioi, integrableOn_univ] at h

namespace UnitAddTorus

/-! ### Representatives on the unit circle -/

/-- Every point of `ℝ / ℤ` has a representative `t` with `|t| ≤ 1 / 2`, and then `‖x‖ = |t|`. -/
@[blueprint "lem:fejer-holder-circle-representative"
  (title := /-- Representatives of the points of the circle -/)
  (statement := /-- Every $x\in\mathbb R/\mathbb Z$ has a representative $t\in\mathbb R$ with
    $|t|\le\frac12$, and for it $\|x\|=|t|$, where $\|x\|$ is the norm of $\mathbb R/\mathbb Z$
    (the distance of a representative to the nearest integer). -/)]
theorem exists_coe_eq_norm_eq_abs (x : UnitAddCircle) :
    ∃ t : ℝ, (t : UnitAddCircle) = x ∧ |t| ≤ 1 / 2 ∧ ‖x‖ = |t| := by
  /-- For a representative $s$ take $t=s-\operatorname{round}(s)$: the integer
  $\operatorname{round}(s)$ is $0$ in $\mathbb R/\mathbb Z$, $|s-\operatorname{round}(s)|\le
  \frac12$ (`abs\_sub\_round`) and $\|x\|=|s-\operatorname{round}(s)|$
  (`UnitAddCircle.norm\_eq`). -/
  induction x using QuotientAddGroup.induction_on with
  | H s =>
    refine ⟨s - round s, ?_, abs_sub_round s, UnitAddCircle.norm_eq⟩
    have h : ((round s : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff 1).2 ⟨round s, by simp⟩
    rw [AddCircle.coe_sub, h, sub_zero]

/-- For `|t| ≤ 1 / 2` the norm of the class of `t` in `ℝ / ℤ` is `|t|`. -/
@[blueprint "lem:fejer-holder-circle-norm-coe"
  (statement := /-- For $t\in\mathbb R$ with $|t|\le\frac12$, the class of $t$ in
    $\mathbb R/\mathbb Z$ has norm $|t|$. -/)]
theorem norm_coe_eq_abs_of_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) : ‖(t : UnitAddCircle)‖ = |t| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by rwa [abs_one])

/-- The integral over `ℝ / ℤ` (Haar probability measure) is the integral over the fundamental
domain `(-1/2, 1/2]`. -/
@[blueprint "lem:fejer-holder-circle-integral"
  (title := /-- Integrals over the circle and over the fundamental domain -/)
  (statement := /-- For every $g:\mathbb R/\mathbb Z\to\mathbb R$,
    $\int_{\mathbb R/\mathbb Z}g(x)\,dx=\int_{(-1/2,1/2]}g(t+\mathbb Z)\,dt$, where the measure
    on the left is the Haar probability measure and the measure on the right is the Lebesgue
    measure. -/)]
theorem integral_eq_setIntegral_Ioc (g : UnitAddCircle → ℝ) :
    ∫ x : UnitAddCircle, g x = ∫ t in Ioc (-(1 / 2) : ℝ) (1 / 2), g (t : UnitAddCircle) := by
  /-- Mathlib's `UnitAddCircle.integral\_preimage` for the interval $(t,t+1]$ with
  $t=-\frac12$; it is stated for the measure of total mass $T$ of $\mathbb R/T\mathbb Z$, which
  for $T=1$ is the Haar probability measure (`AddCircle.integral\_haarAddCircle`). -/
  have h := UnitAddCircle.integral_preimage (-(1 / 2) : ℝ) g
  have h2 := AddCircle.integral_haarAddCircle (T := 1) (f := g)
  rw [inv_one, one_smul] at h2
  rw [show (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle from rfl, h2, ← h]
  norm_num

/-! ### Pointwise bounds of the Fejér kernel on the circle -/

/-- The Fejér kernel is at most `N + 1`. -/
@[blueprint "lem:fejer-holder-kernel-sup"
  (title := /-- Sup bound of the Fejér kernel -/)
  (statement := /-- For $N\in\mathbb N$ and $x\in\mathbb R/\mathbb Z$, $F_N(x)\le N+1$. -/)]
theorem circleFejerKernel_le (N : ℕ) (x : UnitAddCircle) :
    circleFejerKernel N x ≤ (N : ℝ) + 1 := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  /-- Step 1. The sum $\sum_{j=0}^Ne^{2\pi ijx}$ has $N+1$ terms of modulus $1$, so its modulus
  is at most $N+1$. -/
  have h1 : ‖∑ j ∈ Finset.range (N + 1), AddCircle.fourier (j : ℤ) x‖ ≤ (N : ℝ) + 1 := by
    refine (norm_sum_le _ _).trans ?_
    simp
  /-- Step 2. By Lemma \ref{lem:tm-circle-fejer-kernel-sq},
  $F_N(x)=(N+1)^{-1}\bigl|\sum_{j=0}^Ne^{2\pi ijx}\bigr|^2\le(N+1)^{-1}(N+1)^2$. -/
  rw [circleFejerKernel_eq_normSq]
  calc ((N : ℝ) + 1)⁻¹ * ‖∑ j ∈ Finset.range (N + 1), AddCircle.fourier (j : ℤ) x‖ ^ 2
      ≤ ((N : ℝ) + 1)⁻¹ * ((N : ℝ) + 1) ^ 2 := by gcongr
    _ = (N : ℝ) + 1 := by field_simp

/-- The chord `|e^{2πit} - 1| = 2 |sin(πt)|` is at least `4 |t|` for `|t| ≤ 1 / 2`. -/
@[blueprint "lem:fejer-holder-chord"
  (title := /-- Lower bound of the chord -/)
  (statement := /-- For $t\in\mathbb R$ with $|t|\le\frac12$,
    $4|t|\le|e^{2\pi it}-1|=2|\sin(\pi t)|$. -/)]
theorem four_mul_abs_le_norm_exp_sub_one {t : ℝ} (ht : |t| ≤ 1 / 2) :
    4 * |t| ≤ ‖Complex.exp (2 * Real.pi * Complex.I * t) - 1‖ := by
  /-- Step 1. $|e^{i\theta}-1|=2|\sin(\theta/2)|$ with $\theta=2\pi t$
  (`Complex.norm\_exp\_I\_mul\_ofReal\_sub\_one`). -/
  have h1 : Complex.exp (2 * Real.pi * Complex.I * t) =
      Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    congr 1
    push_cast
    ring
  rw [h1, Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * Real.pi * t / 2 = Real.pi * t by ring,
    norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
  /-- Step 2. Jordan's inequality $\frac2\pi u\le\sin u$ on $[0,\frac\pi2]$
  (`Real.mul\_le\_sin`) at $u=\pi|t|$: $2|t|\le\sin(\pi|t|)$. -/
  have h2 : 2 * |t| ≤ Real.sin (Real.pi * |t|) := by
    have h3 := Real.mul_le_sin (x := Real.pi * |t|) (by positivity)
      (by nlinarith [Real.pi_pos])
    have h4 : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by
      field_simp
    rwa [h4] at h3
  /-- Step 3. $\sin(\pi|t|)\le|\sin(\pi t)|$, since $\sin$ is odd. -/
  have h5 : Real.sin (Real.pi * |t|) ≤ |Real.sin (Real.pi * t)| := by
    rcases abs_choice t with h | h
    · rw [h]
      exact le_abs_self _
    · rw [h, mul_neg, Real.sin_neg]
      exact neg_le_abs _
  linarith

/-- **Decay of the Fejér kernel**: `F_N(x) · 4 (N + 1) ‖x‖² ≤ 1`, for every `x` (the form
without a division). -/
@[blueprint "lem:fejer-holder-kernel-decay"
  (title := /-- Decay of the Fejér kernel -/)
  (statement := /-- For $N\in\mathbb N$ and $x\in\mathbb R/\mathbb Z$,
    \[
      4(N+1)\|x\|^2F_N(x)\le1,
    \]
    where $\|x\|$ is the distance of a representative of $x$ to the nearest integer. -/)]
theorem circleFejerKernel_mul_le (N : ℕ) (x : UnitAddCircle) :
    circleFejerKernel N x * (4 * ((N : ℝ) + 1) * ‖x‖ ^ 2) ≤ 1 := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  /-- Step 1. Choose a representative $t$ of $x$ with $|t|\le\frac12$ and $\|x\|=|t|$
  (Lemma \ref{lem:fejer-holder-circle-representative}) and put $z=e^{2\pi it}$, so that
  $e^{2\pi ijx}=z^j$ and $|z|=1$. -/
  obtain ⟨t, rfl, ht, hnorm⟩ := exists_coe_eq_norm_eq_abs x
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * t) with hz
  have hpow : ∀ j : ℕ, AddCircle.fourier (j : ℤ) (t : UnitAddCircle) = z ^ j := by
    intro j
    rw [AddCircle.fourier_coe_apply, hz, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hznorm : ‖z‖ = 1 := by
    have h := hpow 1
    rw [pow_one] at h
    rw [← h]
    simp
  /-- Step 2 (geometric sum). With $S=\sum_{j=0}^Nz^j$, $S(z-1)=z^{N+1}-1$
  (`geom\_sum\_mul`), hence $|S|\,|z-1|\le2$. -/
  set S : ℂ := ∑ j ∈ Finset.range (N + 1), AddCircle.fourier (j : ℤ) (t : UnitAddCircle) with hS
  have hgeom : S * (z - 1) = z ^ (N + 1) - 1 := by
    rw [hS, Finset.sum_congr rfl fun j _ => hpow j, geom_sum_mul]
  have h2 : ‖S‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    calc ‖z ^ (N + 1) - 1‖ ≤ ‖z ^ (N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hznorm, one_pow, norm_one]; norm_num
  /-- Step 3. By Lemma \ref{lem:fejer-holder-chord}, $|z-1|\ge4|t|$, so $2|t|\,|S|\le1$ and
  $4|t|^2|S|^2\le1$. -/
  have h3 : ‖S‖ * (2 * |t|) ≤ 1 := by
    have h4 := mul_le_mul_of_nonneg_left (four_mul_abs_le_norm_exp_sub_one ht) (norm_nonneg S)
    linarith
  have h5 : (‖S‖ * (2 * |t|)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h3
  /-- Step 4. By Lemma \ref{lem:tm-circle-fejer-kernel-sq}, $F_N(x)=(N+1)^{-1}|S|^2$, so
  $4(N+1)\|x\|^2F_N(x)=4|t|^2|S|^2\le1$. -/
  rw [circleFejerKernel_eq_normSq, hnorm]
  calc ((N : ℝ) + 1)⁻¹ * ‖S‖ ^ 2 * (4 * ((N : ℝ) + 1) * |t| ^ 2)
      = (‖S‖ * (2 * |t|)) ^ 2 := by field_simp; ring
    _ ≤ 1 := h5

/-- Decay of the Fejér kernel, with a division: `F_N(x) ≤ 1 / (4 (N + 1) ‖x‖²)` for `x ≠ 0`
(for `x = 0` the right-hand side is `0` in Lean and the bound is false). -/
@[blueprint "lem:fejer-holder-kernel-decay-div"
  (statement := /-- For $N\in\mathbb N$ and $x\in\mathbb R/\mathbb Z$ with $x\ne0$,
    \[
      F_N(x)\le\frac1{4(N+1)\|x\|^2}.
    \] -/)]
theorem circleFejerKernel_le_div (N : ℕ) {x : UnitAddCircle} (hx : x ≠ 0) :
    circleFejerKernel N x ≤ 1 / (4 * ((N : ℝ) + 1) * ‖x‖ ^ 2) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  /-- Divide Lemma \ref{lem:fejer-holder-kernel-decay} by $4(N+1)\|x\|^2>0$. -/
  rw [le_div_iff₀ (by positivity)]
  exact circleFejerKernel_mul_le N x

/-- **The pointwise bound of the Fejér kernel** in the form of the paper:
`F_N(x) ≤ min (N + 1) (1 / (4 (N + 1) ‖x‖²))` for `x ≠ 0`. -/
@[blueprint "lem:fejer-holder-kernel-min"
  (title := /-- Pointwise bound of the Fejér kernel -/)
  (statement := /-- The normalized one-dimensional Fej\'er kernel $K_N$ satisfies
    \[
      K_N(y)\le C\min\{N+1,(N+1)^{-1}|y|^{-2}\},\quad 0<|y|\le\pi.
    \]
    \emph{Formalization.} On the unit circle $\mathbb R/\mathbb Z$, for $x\ne0$,
    \[
      F_N(x)\le\min\Bigl\{N+1,\frac1{4(N+1)\|x\|^2}\Bigr\}.
    \]
    With $y=2\pi x$, $|y|=2\pi\|x\|$ and $K_N(y)=F_N(x)/(2\pi)$ (the kernel of mass one for
    $dy$) this is the bound of the paper with $C=\pi/2$. -/)]
theorem circleFejerKernel_le_min (N : ℕ) {x : UnitAddCircle} (hx : x ≠ 0) :
    circleFejerKernel N x ≤ min ((N : ℝ) + 1) (1 / (4 * ((N : ℝ) + 1) * ‖x‖ ^ 2)) :=
  le_min (circleFejerKernel_le N x) (circleFejerKernel_le_div N hx)

/-! ### The moment of order `γ` of the Fejér kernel on the circle -/

/-- The constant `C_γ = 1 + 1 / (2 (1 - γ))` of the moment bound
`∫ F_N(x) ‖x‖^γ dx ≤ C_γ (N + 1)^{-γ}`, for `0 < γ < 1`. It tends to infinity as `γ ↑ 1`, and
no constant works for `γ = 1`: the first moment `∫ F_N(x) ‖x‖ dx` is of order `log N / N`.
(For `γ = 1` the value in Lean is the junk value `1 + 1 / 0 = 1`; the theorems assume
`γ < 1`.) -/
@[blueprint "def:fejer-holder-moment-const"
  (title := /-- Constant of the Fejér moment bound -/)
  (statement := /-- For $0<\gamma<1$ put
    \[
      C_\gamma:=1+\frac1{2(1-\gamma)} .
    \]
    It is the constant of the moment bound
    $\int F_N(x)\|x\|^\gamma\,dx\le C_\gamma(N+1)^{-\gamma}$ of
    Lemma \ref{lem:fejer-holder-moment}. It tends to infinity as $\gamma\uparrow1$, and no
    constant works for $\gamma=1$: the first moment $\int F_N(x)\|x\|\,dx$ is of order
    $\log N/N$. -/)]
def fejerMomentConst (γ : ℝ) : ℝ := 1 + 1 / (2 * (1 - γ))

@[blueprint "lem:fejer-holder-moment-const-ge-one"
  (statement := /-- For $\gamma<1$, $C_\gamma\ge1$. -/)]
theorem one_le_fejerMomentConst {γ : ℝ} (hγ : γ < 1) : 1 ≤ fejerMomentConst γ := by
  have h : 0 < 1 - γ := by linarith
  have h2 : 0 ≤ 1 / (2 * (1 - γ)) := by positivity
  unfold fejerMomentConst
  linarith

@[blueprint "lem:fejer-holder-moment-const-pos"
  (statement := /-- For $\gamma<1$, $C_\gamma>0$. -/)]
theorem fejerMomentConst_pos {γ : ℝ} (hγ : γ < 1) : 0 < fejerMomentConst γ :=
  zero_lt_one.trans_le (one_le_fejerMomentConst hγ)

/-- The truncated power `x ↦ 1_{‖x‖ > δ} ‖x‖^a` (`a ≤ 0`, `δ > 0`) is integrable on the circle:
it is measurable and bounded by `δ^a`. -/
@[blueprint "lem:fejer-holder-tail-integrable"
  (statement := /-- For $\delta>0$ and $a\le0$ the function
    $x\mapsto\mathbf 1_{\{\|x\|>\delta\}}\|x\|^a$ is integrable on $\mathbb R/\mathbb Z$. -/)]
theorem integrable_indicator_rpow_norm {δ a : ℝ} (hδ : 0 < δ) (ha : a ≤ 0) :
    Integrable fun x : UnitAddCircle => (Ioi δ).indicator (fun s : ℝ => s ^ a) ‖x‖ := by
  /-- It is measurable, and bounded by $\delta^a$ because $s\mapsto s^a$ is nonincreasing on
  $(0,\infty)$; the measure is finite (`Integrable.of\_bound`). -/
  refine Integrable.of_bound (C := δ ^ a) ?_ (ae_of_all _ fun x => ?_)
  · exact (((measurable_id.pow_const a).indicator measurableSet_Ioi).comp
      measurable_norm).aestronglyMeasurable
  · by_cases hx : ‖x‖ ∈ Ioi δ
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) a)]
      exact Real.rpow_le_rpow_of_nonpos hδ (mem_Ioi.1 hx).le ha
    · rw [indicator_of_notMem hx, norm_zero]
      exact Real.rpow_nonneg hδ.le a

/-- **The tail integral**: `∫_{‖x‖ > δ} ‖x‖^a dx ≤ 2 δ^{a+1} / (-(a + 1))` for `a < -1`,
`δ > 0`. -/
@[blueprint "lem:fejer-holder-tail-integral"
  (title := /-- Tail integral of a power on the circle -/)
  (statement := /-- For $\delta>0$ and $a<-1$,
    \[
      \int_{\{x\in\mathbb R/\mathbb Z:\ \|x\|>\delta\}}\|x\|^a\,dx
      \le2\int_\delta^\infty t^a\,dt=\frac{2\delta^{a+1}}{-(a+1)} .
    \]
    (In Lean the right-hand side is written $2\cdot\bigl(-\delta^{a+1}/(a+1)\bigr)$.) -/)]
theorem integral_indicator_rpow_norm_le {δ a : ℝ} (hδ : 0 < δ) (ha : a < -1) :
    ∫ x : UnitAddCircle, (Ioi δ).indicator (fun s : ℝ => s ^ a) ‖x‖ ≤
      2 * (-δ ^ (a + 1) / (a + 1)) := by
  /-- Step 1. Let $\kappa(s)=\mathbf 1_{\{s>\delta\}}s^a\ge0$. It is integrable on
  $\mathbb R$ (`integrableOn\_Ioi\_rpow\_of\_lt`, since $a<-1$), hence so is
  $t\mapsto\kappa(|t|)$ (Lemma \ref{lem:fejer-holder-integrable-comp-abs}). -/
  set κ : ℝ → ℝ := (Ioi δ).indicator (fun s : ℝ => s ^ a) with hκ
  have hκ0 : ∀ s, 0 ≤ κ s := fun s =>
    indicator_nonneg (fun s hs => Real.rpow_nonneg (hδ.le.trans (mem_Ioi.1 hs).le) a) s
  have hκint : Integrable κ :=
    (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_Ioi_rpow_of_lt ha hδ)
  have habs : Integrable fun t : ℝ => κ |t| :=
    integrable_comp_abs_of_integrableOn_Ioi hκint.integrableOn
  /-- Step 2. Pass to the fundamental domain $(-\frac12,\frac12]$
  (Lemma \ref{lem:fejer-holder-circle-integral}), where $\|t+\mathbb Z\|=|t|$
  (Lemma \ref{lem:fejer-holder-circle-norm-coe}); enlarge the domain to $\mathbb R$
  ($\kappa\ge0$); use $\int_{\mathbb R}\kappa(|t|)\,dt=2\int_0^\infty\kappa(t)\,dt
  =2\int_\delta^\infty t^a\,dt$ (`integral\_comp\_abs`) and
  $\int_\delta^\infty t^a\,dt=-\delta^{a+1}/(a+1)$ (`integral\_Ioi\_rpow\_of\_lt`). -/
  calc ∫ x : UnitAddCircle, κ ‖x‖
      = ∫ t in Ioc (-(1 / 2) : ℝ) (1 / 2), κ ‖(t : UnitAddCircle)‖ :=
        integral_eq_setIntegral_Ioc fun x => κ ‖x‖
    _ = ∫ t in Ioc (-(1 / 2) : ℝ) (1 / 2), κ |t| := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        rw [norm_coe_eq_abs_of_le_half (abs_le.2 ⟨ht.1.le, ht.2⟩)]
    _ ≤ ∫ t : ℝ, κ |t| := setIntegral_le_integral habs (ae_of_all _ fun t => hκ0 _)
    _ = 2 * ∫ t in Ioi (0 : ℝ), κ t := integral_comp_abs
    _ = 2 * ∫ t in Ioi δ, t ^ a := by
        rw [hκ, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, sup_eq_right.2 hδ.le]
    _ = 2 * (-δ ^ (a + 1) / (a + 1)) := by rw [integral_Ioi_rpow_of_lt ha hδ]

/-- **The moment bound of the Fejér kernel**: for `0 < γ < 1`,
`∫ F_N(x) ‖x‖^γ dx ≤ C_γ (N + 1)^{-γ}` with `C_γ = fejerMomentConst γ`. -/
@[blueprint "lem:fejer-holder-moment"
  (title := /-- Moment bound of the Fejér kernel -/)
  (statement := /-- From the pointwise bound of the kernel,
    \[
      \int_{-\pi}^{\pi}|y|^\gamma K_N(y)\,dy\le C_\gamma N^{-\gamma}.
    \]
    \emph{Formalization.} On the unit circle, for $0<\gamma<1$ and every $N\in\mathbb N$,
    \[
      \int_{\mathbb R/\mathbb Z}F_N(x)\|x\|^\gamma\,dx\le C_\gamma(N+1)^{-\gamma},
      \qquad C_\gamma=1+\frac1{2(1-\gamma)}
    \]
    (the left-hand side of the paper is $(2\pi)^\gamma$ times this integral; $(N+1)^{-\gamma}$
    is smaller than $N^{-\gamma}$ and is meaningful for $N=0$). -/)]
theorem integral_circleFejerKernel_mul_norm_rpow_le (N : ℕ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) :
    ∫ x : UnitAddCircle, circleFejerKernel N x * ‖x‖ ^ γ ≤
      fejerMomentConst γ * ((N : ℝ) + 1) ^ (-γ) := by
  set M : ℝ := (N : ℝ) + 1 with hM
  have hMpos : 0 < M := by positivity
  set κ : ℝ → ℝ := (Ioi M⁻¹).indicator (fun s : ℝ => s ^ (γ - 2)) with hκ
  have hδ : 0 < M⁻¹ := inv_pos.2 hMpos
  have hδγ : M⁻¹ ^ γ = M ^ (-γ) := by rw [Real.inv_rpow hMpos.le, Real.rpow_neg hMpos.le]
  /-- Step 1 (pointwise). Put $M=N+1$, $\delta=M^{-1}$ and
  $\kappa(s)=\mathbf 1_{\{s>\delta\}}s^{\gamma-2}$. Then for every $x$
  \[
    F_N(x)\|x\|^\gamma\le M^{-\gamma}F_N(x)+\frac1{4M}\kappa(\|x\|):
  \]
  if $\|x\|\le\delta$ then $\|x\|^\gamma\le\delta^\gamma=M^{-\gamma}$; if $\|x\|>\delta$ then
  $F_N(x)\|x\|^\gamma\le\|x\|^{\gamma-2}/(4M)$ by the decay
  $4M\|x\|^2F_N(x)\le1$ (Lemma \ref{lem:fejer-holder-kernel-decay}). -/
  have hpt : ∀ x : UnitAddCircle, circleFejerKernel N x * ‖x‖ ^ γ ≤
      M ^ (-γ) * circleFejerKernel N x + (4 * M)⁻¹ * κ ‖x‖ := by
    intro x
    have hF := circleFejerKernel_nonneg N x
    by_cases hx : ‖x‖ ∈ Ioi M⁻¹
    · have hxpos : 0 < ‖x‖ := hδ.trans (mem_Ioi.1 hx)
      have h1 := circleFejerKernel_mul_le N x
      have h2 : κ ‖x‖ = ‖x‖ ^ γ / ‖x‖ ^ 2 := by
        rw [hκ, indicator_of_mem hx, Real.rpow_sub hxpos, Real.rpow_two]
      have h3 : circleFejerKernel N x * ‖x‖ ^ γ =
          circleFejerKernel N x * (4 * M * ‖x‖ ^ 2) * ((4 * M)⁻¹ * (‖x‖ ^ γ / ‖x‖ ^ 2)) := by
        field_simp
      have h4 : 0 ≤ (4 * M)⁻¹ * (‖x‖ ^ γ / ‖x‖ ^ 2) := by positivity
      have h5 : 0 ≤ M ^ (-γ) * circleFejerKernel N x := by positivity
      rw [h2, h3]
      nlinarith [mul_le_mul_of_nonneg_right h1 h4]
    · have h1 : ‖x‖ ^ γ ≤ M ^ (-γ) := by
        rw [← hδγ]
        exact Real.rpow_le_rpow (norm_nonneg x) (not_lt.1 hx) hγ0.le
      rw [hκ, indicator_of_notMem hx, mul_zero, add_zero, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 hF
  /-- Step 2 (integrability). $F_N$ and $F_N\|\cdot\|^\gamma$ are continuous on the compact
  circle; $\kappa(\|\cdot\|)$ is integrable by Lemma \ref{lem:fejer-holder-tail-integrable}. -/
  have hFint : Integrable (circleFejerKernel N) :=
    (continuous_circleFejerKernel N).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hκint : Integrable fun x : UnitAddCircle => κ ‖x‖ :=
    integrable_indicator_rpow_norm hδ (by linarith)
  have hlhs : Integrable fun x : UnitAddCircle => circleFejerKernel N x * ‖x‖ ^ γ :=
    ((continuous_circleFejerKernel N).mul
      ((Real.continuous_rpow_const hγ0.le).comp continuous_norm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hrhs : Integrable fun x : UnitAddCircle =>
      M ^ (-γ) * circleFejerKernel N x + (4 * M)⁻¹ * κ ‖x‖ :=
    (hFint.const_mul _).add (hκint.const_mul _)
  /-- Step 3 (integration). $\int F_N=1$ (Lemma \ref{lem:tm-circle-fejer-kernel-integral}) and
  $\int\kappa(\|x\|)\,dx\le2\delta^{\gamma-1}/(1-\gamma)=2M\,M^{-\gamma}/(1-\gamma)$
  (Lemma \ref{lem:fejer-holder-tail-integral} with $a=\gamma-2<-1$), so
  \[
    \int F_N(x)\|x\|^\gamma\,dx\le M^{-\gamma}+\frac1{4M}\cdot\frac{2M\,M^{-\gamma}}{1-\gamma}
    =\Bigl(1+\frac1{2(1-\gamma)}\Bigr)M^{-\gamma}.
  \] -/
  have htail := integral_indicator_rpow_norm_le hδ (show γ - 2 < -1 by linarith)
  have hpow : M⁻¹ ^ (γ - 2 + 1) = M * M ^ (-γ) := by
    rw [Real.inv_rpow hMpos.le, ← Real.rpow_neg hMpos.le,
      show -(γ - 2 + 1) = 1 + -γ by ring, Real.rpow_add hMpos, Real.rpow_one]
  have h1γ : 0 < 1 - γ := by linarith
  calc ∫ x : UnitAddCircle, circleFejerKernel N x * ‖x‖ ^ γ
      ≤ ∫ x : UnitAddCircle, (M ^ (-γ) * circleFejerKernel N x + (4 * M)⁻¹ * κ ‖x‖) :=
        integral_mono hlhs hrhs hpt
    _ = M ^ (-γ) + (4 * M)⁻¹ * ∫ x : UnitAddCircle, κ ‖x‖ := by
        rw [integral_add (hFint.const_mul _) (hκint.const_mul _), integral_const_mul,
          integral_const_mul, integral_circleFejerKernel, mul_one]
    _ ≤ M ^ (-γ) + (4 * M)⁻¹ * (2 * (-M⁻¹ ^ (γ - 2 + 1) / (γ - 2 + 1))) := by
        gcongr
    _ = fejerMomentConst γ * M ^ (-γ) := by
        rw [hpow, fejerMomentConst]
        have h6 : γ - 2 + 1 = -(1 - γ) := by ring
        rw [h6]
        field_simp
        ring

/-! ### The moment of order `γ` of the tensor-product kernel -/

variable {ι : Type*} [Fintype ι]

/-- For the sup norm of the torus, `‖z‖^γ ≤ ∑ i, ‖z i‖^γ` (also for the empty index type, where
both sides are `0`). -/
@[blueprint "lem:fejer-holder-norm-sum"
  (title := /-- The sup norm and the coordinates -/)
  (statement := /-- For $\gamma>0$ and $z\in\mathbb T^d$,
    $\|z\|^\gamma\le\sum_{i=1}^d\|z_i\|^\gamma$, where $\|z\|=\max_i\|z_i\|$ (for $d=0$ both
    sides are $0$). -/)]
theorem norm_rpow_le_sum_norm_apply_rpow {γ : ℝ} (hγ : 0 < γ) (z : UnitAddTorus ι) :
    ‖z‖ ^ γ ≤ ∑ i, ‖z i‖ ^ γ := by
  have hsum : 0 ≤ ∑ i, ‖z i‖ ^ γ :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) γ
  /-- Step 1. Each coordinate satisfies
  $\|z_i\|=(\|z_i\|^\gamma)^{1/\gamma}\le\bigl(\sum_j\|z_j\|^\gamma\bigr)^{1/\gamma}$, hence so
  does the sup norm (`pi\_norm\_le\_iff\_of\_nonneg`). -/
  have h1 : ‖z‖ ≤ (∑ i, ‖z i‖ ^ γ) ^ γ⁻¹ := by
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hsum _)]
    intro i
    calc ‖z i‖ = (‖z i‖ ^ γ) ^ γ⁻¹ := (Real.rpow_rpow_inv (norm_nonneg _) hγ.ne').symm
      _ ≤ (∑ i, ‖z i‖ ^ γ) ^ γ⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) γ)
          (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (norm_nonneg (z j)) γ)
            (Finset.mem_univ i)) (inv_nonneg.2 hγ.le)
  /-- Step 2. Raise to the power $\gamma$. -/
  calc ‖z‖ ^ γ ≤ ((∑ i, ‖z i‖ ^ γ) ^ γ⁻¹) ^ γ := Real.rpow_le_rpow (norm_nonneg z) h1 hγ.le
    _ = ∑ i, ‖z i‖ ^ γ := Real.rpow_inv_rpow hsum hγ.ne'

/-- The moment of one coordinate against the tensor-product kernel is the one-dimensional
moment. -/
@[blueprint "lem:fejer-holder-coordinate-moment"
  (title := /-- Moment of one coordinate -/)
  (statement := /-- For every coordinate $i$ and $\gamma\in\mathbb R$,
    \[
      \int_{\mathbb T^d}K_N(z)\|z_i\|^\gamma\,dz
      =\int_{\mathbb R/\mathbb Z}F_N(t)\|t\|^\gamma\,dt ,
    \]
    where $K_N(z)=\prod_jF_N(z_j)$ is the tensor-product Fej\'er kernel. -/)]
theorem integral_fejerKernel_mul_norm_apply_rpow (N : ℕ) (γ : ℝ) (i : ι) :
    ∫ z : UnitAddTorus ι, fejerKernel N z * ‖z i‖ ^ γ =
      ∫ t : UnitAddCircle, circleFejerKernel N t * ‖t‖ ^ γ := by
  classical
  /-- Step 1. The integrand is the product over $j$ of the functions
  $F_N(z_j)w_j(z_j)$ of the separate coordinates, with $w_i=\|\cdot\|^\gamma$ and $w_j=1$ for
  $j\ne i$. -/
  have h : ∀ z : UnitAddTorus ι, fejerKernel N z * ‖z i‖ ^ γ =
      ∏ j, (circleFejerKernel N (z j) * if j = i then ‖z j‖ ^ γ else 1) := by
    intro z
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
    rfl
  /-- Step 2. By Fubini for product functions
  (`MeasureTheory.integral\_fintype\_prod\_volume\_eq\_prod`) the integral is the product of
  the one-dimensional integrals; the factors with $j\ne i$ are $\int F_N=1$
  (Lemma \ref{lem:tm-circle-fejer-kernel-integral}). -/
  simp_rw [h]
  rw [integral_fintype_prod_volume_eq_prod
    (fun (j : ι) (t : UnitAddCircle) => circleFejerKernel N t * if j = i then ‖t‖ ^ γ else 1),
    Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, integral_circleFejerKernel]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

@[blueprint "lem:fejer-holder-product-moment-nonneg"
  (statement := /-- For every $\gamma\in\mathbb R$,
    $\int_{\mathbb T^d}K_N(z)\|z\|^\gamma\,dz\ge0$. -/)]
theorem integral_fejerKernel_mul_norm_rpow_nonneg (N : ℕ) (γ : ℝ) :
    0 ≤ ∫ z : UnitAddTorus ι, fejerKernel N z * ‖z‖ ^ γ :=
  integral_nonneg fun z => mul_nonneg (fejerKernel_nonneg N z) (Real.rpow_nonneg (norm_nonneg z) γ)

/-- **The moment bound of the tensor-product Fejér kernel**: for `0 < γ < 1`,
`∫ K_N(z) ‖z‖^γ dz ≤ C_γ · d · (N + 1)^{-γ}`. -/
@[blueprint "lem:fejer-holder-product-moment"
  (title := /-- Moment bound of the tensor-product Fejér kernel -/)
  (statement := /-- For $0<\gamma<1$ and every $N\in\mathbb N$,
    \[
      \int_{\mathbb T^d}K_N(z)\|z\|^\gamma\,dz\le C_\gamma\,d\,(N+1)^{-\gamma},
    \]
    where $\|z\|=\max_i\|z_i\|$ and $C_\gamma=1+\frac1{2(1-\gamma)}$. -/)]
theorem integral_fejerKernel_mul_norm_rpow_le (N : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∫ z : UnitAddTorus ι, fejerKernel N z * ‖z‖ ^ γ ≤
      fejerMomentConst γ * (Fintype.card ι : ℝ) * ((N : ℝ) + 1) ^ (-γ) := by
  have hcont : Continuous fun z : UnitAddTorus ι => fejerKernel N z * ‖z‖ ^ γ :=
    (continuous_fejerKernel N).mul ((Real.continuous_rpow_const hγ0.le).comp continuous_norm)
  have hconti : ∀ i : ι, Continuous fun z : UnitAddTorus ι => fejerKernel N z * ‖z i‖ ^ γ :=
    fun i => (continuous_fejerKernel N).mul
      ((Real.continuous_rpow_const hγ0.le).comp (continuous_norm.comp (continuous_apply i)))
  /-- Since $K_N\ge0$ and $\|z\|^\gamma\le\sum_i\|z_i\|^\gamma$
  (Lemma \ref{lem:fejer-holder-norm-sum}),
  \[
    \int K_N(z)\|z\|^\gamma\,dz\le\sum_{i=1}^d\int K_N(z)\|z_i\|^\gamma\,dz
    =d\int F_N(t)\|t\|^\gamma\,dt\le d\,C_\gamma(N+1)^{-\gamma}
  \]
  by Lemma \ref{lem:fejer-holder-coordinate-moment} and Lemma \ref{lem:fejer-holder-moment}
  (all integrands are continuous on the compact torus, hence integrable). -/
  calc ∫ z : UnitAddTorus ι, fejerKernel N z * ‖z‖ ^ γ
      ≤ ∫ z : UnitAddTorus ι, ∑ i, fejerKernel N z * ‖z i‖ ^ γ := by
        refine integral_mono (integrable_of_continuous hcont)
          (integrable_finsetSum _ fun i _ => integrable_of_continuous (hconti i)) fun z => ?_
        simp only
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (norm_rpow_le_sum_norm_apply_rpow hγ0 z)
          (fejerKernel_nonneg N z)
    _ = ∑ _i : ι, ∫ t : UnitAddCircle, circleFejerKernel N t * ‖t‖ ^ γ := by
        rw [integral_finsetSum _ fun i _ => integrable_of_continuous (hconti i)]
        exact Finset.sum_congr rfl fun i _ => integral_fejerKernel_mul_norm_apply_rpow N γ i
    _ ≤ ∑ _i : ι, fejerMomentConst γ * ((N : ℝ) + 1) ^ (-γ) :=
        Finset.sum_le_sum fun _ _ => integral_circleFejerKernel_mul_norm_rpow_le N hγ0 hγ1
    _ = fejerMomentConst γ * (Fintype.card ι : ℝ) * ((N : ℝ) + 1) ^ (-γ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-! ### The Fejér approximation rate for Hölder functions -/

/-- The pointwise error of the Fejér cutoff of a Hölder function is at most the Hölder constant
times the moment of order `γ` of the kernel. No sign condition on `A`, and any `γ ≥ 0`. -/
@[blueprint "lem:fejer-holder-pointwise"
  (title := /-- Pointwise error of the Fejér cutoff -/)
  (statement := /-- Let $\gamma\ge0$, $A\in\mathbb R$ and $f\in C(\mathbb T^d,\mathbb R)$ with
    $|f(x)-f(y)|\le A\|x-y\|^\gamma$ for all $x,y$. Then for every $N\in\mathbb N$ and
    $x\in\mathbb T^d$,
    \[
      |(P_Nf)(x)-f(x)|\le A\int_{\mathbb T^d}K_N(z)\|z\|^\gamma\,dz .
    \] -/)]
theorem abs_fejerCutoff_sub_le_of_isHolder (N : ℕ) {γ A : ℝ} (hγ : 0 ≤ γ)
    {f : C(UnitAddTorus ι, ℝ)} (hf : IsHolder A γ f) (x : UnitAddTorus ι) :
    |fejerCutoff ι N f x - f x| ≤ A * ∫ z : UnitAddTorus ι, fejerKernel N z * ‖z‖ ^ γ := by
  have hKc : Continuous fun y : UnitAddTorus ι => fejerKernel N (x - y) :=
    (continuous_fejerKernel N).comp (continuous_const.sub continuous_id)
  have hK : Integrable fun y : UnitAddTorus ι => fejerKernel N (x - y) :=
    integrable_of_continuous hKc
  have hKf : Integrable fun y : UnitAddTorus ι => fejerKernel N (x - y) * f y :=
    integrable_of_continuous (hKc.mul f.continuous)
  /-- Step 1. By the convolution form (Lemma \ref{lem:tm-fejer-cutoff-convolution}) and
  $\int K_N(x-y)\,dy=1$ (Lemma \ref{lem:tm-fejer-kernel-integral}),
  $(P_Nf)(x)-f(x)=\int K_N(x-y)\bigl(f(y)-f(x)\bigr)\,dy$. -/
  have hdiff : fejerCutoff ι N f x - f x =
      ∫ y : UnitAddTorus ι, fejerKernel N (x - y) * (f y - f x) := by
    have h1 : ∫ y : UnitAddTorus ι, fejerKernel N (x - y) * f x = f x := by
      rw [integral_mul_const, integral_fejerKernel_sub N, one_mul]
    rw [fejerCutoff_apply_eq_integral]
    calc (∫ y : UnitAddTorus ι, fejerKernel N (x - y) * f y) - f x
        = (∫ y : UnitAddTorus ι, fejerKernel N (x - y) * f y) -
            ∫ y : UnitAddTorus ι, fejerKernel N (x - y) * f x := by rw [h1]
      _ = ∫ y : UnitAddTorus ι, (fejerKernel N (x - y) * f y - fejerKernel N (x - y) * f x) :=
          (integral_sub hKf (hK.mul_const _)).symm
      _ = ∫ y : UnitAddTorus ι, fejerKernel N (x - y) * (f y - f x) :=
          integral_congr_ae (ae_of_all _ fun y => by ring)
  have hmaj : Integrable fun y : UnitAddTorus ι => fejerKernel N (x - y) * (A * ‖x - y‖ ^ γ) :=
    integrable_of_continuous (hKc.mul (continuous_const.mul
      ((Real.continuous_rpow_const hγ).comp (continuous_norm.comp
        (continuous_const.sub continuous_id)))))
  /-- Step 2. Since $K_N\ge0$ and $|f(y)-f(x)|\le A\|x-y\|^\gamma$,
  $|(P_Nf)(x)-f(x)|\le\int K_N(x-y)A\|x-y\|^\gamma\,dy=A\int K_N(z)\|z\|^\gamma\,dz$, by the
  substitution $z=x-y$ (`MeasureTheory.integral\_sub\_left\_eq\_self`). -/
  calc |fejerCutoff ι N f x - f x|
      = ‖∫ y : UnitAddTorus ι, fejerKernel N (x - y) * (f y - f x)‖ := by
        rw [hdiff, Real.norm_eq_abs]
    _ ≤ ∫ y : UnitAddTorus ι, ‖fejerKernel N (x - y) * (f y - f x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : UnitAddTorus ι, fejerKernel N (x - y) * (A * ‖x - y‖ ^ γ) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) hmaj
          (ae_of_all _ fun y => ?_)
        simp only
        rw [norm_mul, Real.norm_of_nonneg (fejerKernel_nonneg N _), Real.norm_eq_abs,
          norm_sub_rev x y]
        exact mul_le_mul_of_nonneg_left (hf y x) (fejerKernel_nonneg N _)
    _ = ∫ z : UnitAddTorus ι, fejerKernel N z * (A * ‖z‖ ^ γ) :=
        integral_sub_left_eq_self (fun z : UnitAddTorus ι => fejerKernel N z * (A * ‖z‖ ^ γ))
          volume x
    _ = A * ∫ z : UnitAddTorus ι, fejerKernel N z * ‖z‖ ^ γ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun z => by ring)

/-- On a torus of positive dimension a Hölder constant is nonnegative. -/
@[blueprint "lem:fejer-holder-const-nonneg"
  (title := /-- A Hölder constant is nonnegative -/)
  (statement := /-- Let $d\ge1$. If $f\in C(\mathbb T^d)$ is $\gamma$-H\"older with constant
    $A\in\mathbb R$, then $A\ge0$. (For $d=0$ the torus is a point and every $A\in\mathbb R$
    is a H\"older constant when $\gamma\neq0$.) -/)]
theorem IsHolder.const_nonneg [Nonempty ι] {A γ : ℝ} {f : C(UnitAddTorus ι, ℝ)}
    (hf : IsHolder A γ f) : 0 ≤ A := by
  /-- The points $x=(\frac12,\cdots,\frac12)$ and $0$ have distance $\frac12$, so
  $0\le|f(x)-f(0)|\le A\,2^{-\gamma}$ with $2^{-\gamma}>0$. -/
  set x : UnitAddTorus ι := fun _ => ((1 / 2 : ℝ) : UnitAddCircle) with hx
  have hnorm : ‖x - 0‖ = 1 / 2 := by
    rw [sub_zero, hx, pi_norm_const, norm_coe_eq_abs_of_le_half (by norm_num)]
    norm_num
  have h := (abs_nonneg _).trans (hf x 0)
  rw [hnorm] at h
  exact nonneg_of_mul_nonneg_left h (by positivity)

/-- `d · A ≥ 0` for a Hölder constant `A` on the `d`-dimensional torus, in every dimension
`d ≥ 0`. -/
@[blueprint "lem:fejer-holder-card-mul-nonneg"
  (statement := /-- If $f\in C(\mathbb T^d)$ is $\gamma$-H\"older with constant
    $A\in\mathbb R$, then $d\,A\ge0$ (for $d=0$ the product is $0$; for $d\ge1$,
    $A\ge0$). -/)]
theorem IsHolder.card_mul_nonneg {A γ : ℝ} {f : C(UnitAddTorus ι, ℝ)}
    (hf : IsHolder A γ f) : 0 ≤ (Fintype.card ι : ℝ) * A := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  · exact mul_nonneg (Nat.cast_nonneg _) hf.const_nonneg

/-- **The Fejér approximation rate for Hölder functions** (`eq:F:fejer-holder-rate`): for
`0 < γ < 1` and a `γ`-Hölder function `f` with constant `A` on the unit torus,
`‖P_N f - f‖ ≤ C_γ · d · A · (N + 1)^{-γ}` for every `N`, with `C_γ = fejerMomentConst γ` and
`d = card ι`. -/
@[blueprint "eq:F:fejer-holder-rate"
  (title := /-- Fejér approximation rate for Hölder functions -/)
  (statement := /-- For $0<\gamma<1$, the tensor-product Fej\'er operator satisfies
    \[
      \|(P_N-I)f\|_{L^\infty}
      \le C_{\gamma,d}N^{-\gamma}[f]_{C^{0,\gamma}},
    \]
    where $[f]_{C^{0,\gamma}}$ denotes the H\"older seminorm on $\mathbb T^d$.

    \emph{Formalization.} On the unit torus $(\mathbb R/\mathbb Z)^d$ with the distance
    $\|x-y\|=\max_i\|x_i-y_i\|$: let $0<\gamma<1$, $A\in\mathbb R$ and
    $f\in C(\mathbb T^d,\mathbb R)$ with $|f(x)-f(y)|\le A\|x-y\|^\gamma$ for all $x,y$. Then
    for every $N\in\mathbb N$,
    \[
      \|P_Nf-f\|_\infty\le C_\gamma\,d\,A\,(N+1)^{-\gamma},
      \qquad C_\gamma=1+\frac1{2(1-\gamma)} .
    \]
    Differences: (i) the constant is explicit, $C_{\gamma,d}=d\,C_\gamma$ in the coordinates
    of the unit torus; a function with seminorm $[f]_{C^{0,\gamma}}$ for the Euclidean
    distance of $\mathbb R^d/(2\pi\mathbb Z)^d$ satisfies the hypothesis with
    $A=(2\pi\sqrt d)^\gamma[f]_{C^{0,\gamma}}$. (ii) $A$ is any H\"older constant, not
    necessarily the smallest one; the bound is linear in $A$. (iii) The rate is
    $(N+1)^{-\gamma}\le N^{-\gamma}$, and $N=0$ is included; the form with $N^{-\gamma}$ is
    Lemma \ref{lem:fejer-holder-rate-pos}. (iv) No sign condition on $A$ is assumed: for
    $d\ge1$ the hypothesis implies $A\ge0$, and for $d=0$ the torus is a point, $P_Nf=f$ and
    both sides are $0$. (v) $\gamma=1$ is excluded, as in the paper: for Lipschitz functions
    the rate is $\log N/N$ only. -/)]
theorem norm_fejerCutoff_sub_le_of_isHolder (N : ℕ) {γ A : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {f : C(UnitAddTorus ι, ℝ)} (hf : IsHolder A γ f) :
    ‖fejerCutoff ι N f - f‖ ≤
      fejerMomentConst γ * (Fintype.card ι : ℝ) * A * ((N : ℝ) + 1) ^ (-γ) := by
  /-- Step 1. Let $I:=\int_{\mathbb T^d}K_N(z)\|z\|^\gamma\,dz$. Then
  $0\le I\le C_\gamma\,d\,(N+1)^{-\gamma}$ (Lemma \ref{lem:fejer-holder-product-moment}). -/
  have hI0 := integral_fejerKernel_mul_norm_rpow_nonneg (ι := ι) N γ
  have hI := integral_fejerKernel_mul_norm_rpow_le (ι := ι) N hγ0 hγ1
  /-- Step 2. $A\,I\le C_\gamma\,d\,A\,(N+1)^{-\gamma}$: if $d\ge1$ then $A\ge0$
  (Lemma \ref{lem:fejer-holder-const-nonneg}) and Step 1 is multiplied by $A$; if $d=0$ then
  $I=0$ by Step 1 and both sides are $0$. -/
  have hAI : A * ∫ z : UnitAddTorus ι, fejerKernel N z * ‖z‖ ^ γ ≤
      fejerMomentConst γ * (Fintype.card ι : ℝ) * A * ((N : ℝ) + 1) ^ (-γ) := by
    rcases isEmpty_or_nonempty ι with h | h
    · have hI' : ∫ z : UnitAddTorus ι, fejerKernel N z * ‖z‖ ^ γ = 0 := by
        refine le_antisymm ?_ hI0
        simpa using hI
      simp [hI']
    · calc A * ∫ z : UnitAddTorus ι, fejerKernel N z * ‖z‖ ^ γ
          ≤ A * (fejerMomentConst γ * (Fintype.card ι : ℝ) * ((N : ℝ) + 1) ^ (-γ)) :=
            mul_le_mul_of_nonneg_left hI hf.const_nonneg
        _ = fejerMomentConst γ * (Fintype.card ι : ℝ) * A * ((N : ℝ) + 1) ^ (-γ) := by ring
  /-- Step 3. By Lemma \ref{lem:fejer-holder-pointwise}, $|(P_Nf)(x)-f(x)|\le A\,I$ for every
  $x$; take the supremum over $x$ (`ContinuousMap.norm\_le\_of\_nonempty`). -/
  rw [ContinuousMap.norm_le_of_nonempty]
  intro x
  rw [sub_apply, Real.norm_eq_abs]
  exact (abs_fejerCutoff_sub_le_of_isHolder N hγ0.le hf x).trans hAI

/-- The Fejér approximation rate in the form of the paper, with `N^{-γ}`, for `1 ≤ N`
(`N = 0` is excluded: in Lean `(0 : ℝ) ^ (-γ) = 0`, and the bound would be false). -/
@[blueprint "lem:fejer-holder-rate-pos"
  (title := /-- Fejér approximation rate, form of the paper -/)
  (statement := /-- Let $0<\gamma<1$, $A\in\mathbb R$ and $f\in C(\mathbb T^d,\mathbb R)$ with
    $|f(x)-f(y)|\le A\|x-y\|^\gamma$ for all $x,y$. Then for every integer $N\ge1$,
    \[
      \|P_Nf-f\|_\infty\le C_\gamma\,d\,A\,N^{-\gamma},
      \qquad C_\gamma=1+\frac1{2(1-\gamma)} .
    \]
    ($N=0$ is excluded: the right-hand side is infinite in the paper, and in Lean
    $0^{-\gamma}=0$, for which the inequality is false.) -/)]
theorem norm_fejerCutoff_sub_le_of_isHolder_of_pos {N : ℕ} (hN : 1 ≤ N) {γ A : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) {f : C(UnitAddTorus ι, ℝ)} (hf : IsHolder A γ f) :
    ‖fejerCutoff ι N f - f‖ ≤ fejerMomentConst γ * (Fintype.card ι : ℝ) * A * (N : ℝ) ^ (-γ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  /-- $(N+1)^{-\gamma}\le N^{-\gamma}$ for $N\ge1$ (`Real.rpow\_le\_rpow\_of\_nonpos`), and the
  coefficient $C_\gamma\,d\,A$ is nonnegative (Lemma \ref{lem:fejer-holder-card-mul-nonneg});
  apply the bound \ref{eq:F:fejer-holder-rate}. -/
  have h1 : ((N : ℝ) + 1) ^ (-γ) ≤ (N : ℝ) ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos hN' (by linarith) (by linarith)
  have h2 : 0 ≤ fejerMomentConst γ * ((Fintype.card ι : ℝ) * A) :=
    mul_nonneg (fejerMomentConst_pos hγ1).le hf.card_mul_nonneg
  calc ‖fejerCutoff ι N f - f‖
      ≤ fejerMomentConst γ * (Fintype.card ι : ℝ) * A * ((N : ℝ) + 1) ^ (-γ) :=
        norm_fejerCutoff_sub_le_of_isHolder N hγ0 hγ1 hf
    _ = fejerMomentConst γ * ((Fintype.card ι : ℝ) * A) * ((N : ℝ) + 1) ^ (-γ) := by ring
    _ ≤ fejerMomentConst γ * ((Fintype.card ι : ℝ) * A) * (N : ℝ) ^ (-γ) :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = fejerMomentConst γ * (Fintype.card ι : ℝ) * A * (N : ℝ) ^ (-γ) := by ring

/-- The Fejér approximation rate in "modulus" form: the hypothesis is a bound of the
translation differences, `|f (x + h) - f x| ≤ ω ‖h‖^γ`. -/
@[blueprint "lem:fejer-holder-rate-modulus"
  (title := /-- Fejér approximation rate, modulus form -/)
  (statement := /-- Let $0<\gamma<1$, $\omega\in\mathbb R$ and $f\in C(\mathbb T^d,\mathbb R)$
    with $|f(x+h)-f(x)|\le\omega\|h\|^\gamma$ for all $x,h\in\mathbb T^d$. Then for every
    $N\in\mathbb N$,
    \[
      \|P_Nf-f\|_\infty\le C_\gamma\,d\,\omega\,(N+1)^{-\gamma},
      \qquad C_\gamma=1+\frac1{2(1-\gamma)} .
    \] -/)]
theorem norm_fejerCutoff_sub_le_of_forall_abs_add_sub_le (N : ℕ) {γ ω : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) {f : C(UnitAddTorus ι, ℝ)}
    (hf : ∀ x h : UnitAddTorus ι, |f (x + h) - f x| ≤ ω * ‖h‖ ^ γ) :
    ‖fejerCutoff ι N f - f‖ ≤
      fejerMomentConst γ * (Fintype.card ι : ℝ) * ω * ((N : ℝ) + 1) ^ (-γ) := by
  /-- The hypothesis is the translation form of the H\"older condition
  (Lemma \ref{lem:torus-holder-add}); apply the bound \ref{eq:F:fejer-holder-rate}. -/
  exact norm_fejerCutoff_sub_le_of_isHolder N hγ0 hγ1 (isHolder_iff_add.2 hf)

end UnitAddTorus
