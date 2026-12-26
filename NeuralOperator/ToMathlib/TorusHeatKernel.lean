import Mathlib
import Architect

/-!
# The heat semigroup on `C(𝕋^d)` for the unit torus

General material (a candidate for Mathlib) on the heat semigroup on the space
`C(UnitAddTorus ι, ℝ)` of real continuous functions on the unit torus `(ℝ / ℤ)^ι`, with the sup
norm. It imports Mathlib only.

## Normalization

The paper works on `ℝ^d / (2πℤ)^d` with the characters `e_ξ(x) = (2π)^{-d/2} e^{i ξ·x}` and
`e^{tΔ} e_ξ = e^{-t|ξ|²} e_ξ`. Mathlib's multi-dimensional Fourier analysis lives on the unit
torus `UnitAddTorus ι = ι → ℝ / ℤ` with the characters `mFourier ξ (y) = e^{2πi ξ·y}`. Under the
change of variables `x = 2π y`, the paper's character `e_ξ` is a constant multiple of
`mFourier ξ`, and the paper's Laplacian `Δ_x` is `(2π)^{-2} Δ_y`. Therefore the paper's heat
semigroup, transported to the unit torus, is the Fourier multiplier

  `S(t) (mFourier ξ) = e^{-t|ξ|²} mFourier ξ`,  `|ξ|² = ∑ i, ξ_i²`,

that is `e^{tΔ_y / (4π²)}` (the multiplier of `e^{tΔ_y}` itself would be `e^{-4π² t|ξ|²}`). This
file uses the multiplier `heatMultiplier t ξ = e^{-t|ξ|²}`, so that the statements of Section 7
of the paper keep their form. No statement of the paper depends on the diffusion constant: the
contraction estimates only use `‖S(t)‖ ≤ 1`.

## Encoding

* `circleHeatKernel t x = ∑' n : ℤ, e^{-t n²} Re (fourier n x)` is the kernel on `ℝ / ℤ`
  (a Jacobi theta function; the series converges absolutely for `t > 0` and has the junk value
  of a non-summable `tsum` otherwise). By Poisson summation it is the periodized Gaussian
  (`circleHeatKernel_coe`), hence nonnegative.
* `heatKernel t x = ∏ i, circleHeatKernel t (x i)` is the kernel on the torus.
* `heatConv t f` is the convolution `x ↦ ∫ y, heatKernel t (x - y) * f y` as an element of
  `C(UnitAddTorus ι, ℝ)`; the definition is total (it is `0` if the function is not continuous;
  `heatConv_apply` says that for `t > 0` it is continuous).
* `heatSemigroup ι t : C(UnitAddTorus ι, ℝ) →L[ℝ] C(UnitAddTorus ι, ℝ)` is `heatConv t` for
  `t > 0` (the definition is total: `0` if `heatConv t` is not a bounded linear map;
  `heatSemigroup_apply` says that it is) and **the identity for `t ≤ 0`**. With this convention
  `‖heatSemigroup ι t‖ ≤ 1` for all real `t`, and `t ↦ heatSemigroup ι t f` is continuous on
  all of `ℝ`.
* The measure on `ℝ / ℤ` is the Haar measure of total mass `1` (`AddCircle.haarAddCircle`), and
  the measure on the torus is the product measure. As in
  `Mathlib.Analysis.Fourier.AddCircleMulti`, this is `volume` for the local `MeasureSpace`
  instance declared below; **a file that integrates over the torus against this measure must
  repeat the three local instances** (the global `MeasureSpace (AddCircle T)` instance is a
  different term, though it is equal to it for `T = 1`). A fourth local instance records that
  this measure is invariant under negation (used for the substitution `y ↦ x - y`).
* `mFourierRe ξ`, `mFourierIm ξ : C(UnitAddTorus ι, ℝ)` are the real characters
  `cos(2π ξ·x)`, `sin(2π ξ·x)`; their real span is dense.

## Main statements

* kernel: `hasSum_circleHeatKernel`, `circleHeatKernel_coe` (Poisson summation),
  `continuous_circleHeatKernel`, `circleHeatKernel_nonneg`, `integral_circleHeatKernel`,
  `fourierCoeff_circleHeatKernel`, and the same for `heatKernel`
  (`mFourierCoeff_heatKernel`, `hasSum_heatKernel`);
* operator: `heatSemigroup_apply` (well-definedness), `norm_heatSemigroup_le` (`L^∞`
  contraction), `continuous_heatSemigroup_apply` (strong continuity),
  `continuous_heatSemigroup_uncurry` (joint continuity), `mFourierCoeff_heatSemigroup` (the
  multiplier form), `heatSemigroup_mFourierRe`, `heatSemigroup_mFourierIm` (action on the
  characters), `heatSemigroup_add` (semigroup law; not used by the paper),
  `heatSemigroup_nonneg`, `heatSemigroup_const`.
-/

open MeasureTheory Set
open scoped NNReal

noncomputable section

/-- In this file the measure on `ℝ / ℤ` is normalised to have total mass 1, as in
`Mathlib.Analysis.Fourier.AddCircleMulti`. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The measure on `ℝ / ℤ` is a Haar measure. -/
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- The measure on `ℝ / ℤ` is a probability measure. -/
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The measure on `ℝ / ℤ` is invariant under negation (it is a regular Haar measure on an
abelian group). Used for the substitution `y ↦ x - y` in the convolution. -/
local instance : Measure.IsNegInvariant (volume : Measure UnitAddCircle) :=
  haveI : Measure.Regular (AddCircle.haarAddCircle (T := 1)) :=
    inferInstanceAs (Measure.Regular (Measure.addHaarMeasure ⊤))
  inferInstanceAs (Measure.IsNegInvariant (AddCircle.haarAddCircle (T := 1)))

namespace UnitAddTorus

variable {ι : Type*} [Fintype ι]

/-! ### The multiplier and the real characters -/

/-- The Fourier multiplier `e^{-t|ξ|²}` of the heat semigroup at the frequency `ξ ∈ ℤ^ι`. -/
@[blueprint "def:tm-heat-multiplier"
  (title := /-- Heat multiplier -/)
  (statement := /-- For $t\in\mathbb R$ and $\xi\in\mathbb Z^d$ the heat multiplier is
    $e^{-t|\xi|^2}$, $|\xi|^2=\sum_{i}\xi_i^2$. It is the multiplier of the heat semigroup
    $e^{t\Delta_{\mathbb T^d}}$ of the paper ($\mathbb T^d=\mathbb R^d/(2\pi\mathbb Z)^d$,
    $e^{t\Delta}e_\xi=e^{-t|\xi|^2}e_\xi$) in the coordinates $y=x/(2\pi)$ of the unit torus
    $(\mathbb R/\mathbb Z)^d$, where the characters are $y\mapsto e^{2\pi i\xi\cdot y}$. -/)]
def heatMultiplier (t : ℝ) (ξ : ι → ℤ) : ℝ :=
  Real.exp (-t * ∑ i, (ξ i : ℝ) ^ 2)

@[blueprint "def:tm-heat-multiplier"
  (statement := /-- (Positivity.) $e^{-t|\xi|^2}>0$. -/)]
theorem heatMultiplier_pos (t : ℝ) (ξ : ι → ℤ) : 0 < heatMultiplier t ξ :=
  Real.exp_pos _

@[simp, blueprint "def:tm-heat-multiplier"
  (statement := /-- (Time $0$.) For $t=0$ the multiplier is $1$. -/)]
theorem heatMultiplier_zero_left (ξ : ι → ℤ) : heatMultiplier 0 ξ = 1 := by
  simp [heatMultiplier]

@[simp, blueprint "def:tm-heat-multiplier"
  (statement := /-- (Frequency $0$.) For $\xi=0$ the multiplier is $1$. -/)]
theorem heatMultiplier_zero_right (t : ℝ) : heatMultiplier t (0 : ι → ℤ) = 1 := by
  simp [heatMultiplier]

@[blueprint "def:tm-heat-multiplier"
  (statement := /-- (Semigroup law.) $e^{-(s+t)|\xi|^2}=e^{-s|\xi|^2}e^{-t|\xi|^2}$. -/)]
theorem heatMultiplier_add (s t : ℝ) (ξ : ι → ℤ) :
    heatMultiplier (s + t) ξ = heatMultiplier s ξ * heatMultiplier t ξ := by
  rw [heatMultiplier, heatMultiplier, heatMultiplier, ← Real.exp_add]
  congr 1
  ring

@[blueprint "def:tm-heat-multiplier"
  (statement := /-- (Bound.) For $t\ge0$, $e^{-t|\xi|^2}\le1$. -/)]
theorem heatMultiplier_le_one {t : ℝ} (ht : 0 ≤ t) (ξ : ι → ℤ) : heatMultiplier t ξ ≤ 1 := by
  rw [heatMultiplier, Real.exp_le_one_iff]
  have h : 0 ≤ ∑ i, (ξ i : ℝ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith

@[blueprint "def:tm-heat-multiplier"
  (statement := /-- (Product form.) $e^{-t|\xi|^2}=\prod_{i=1}^de^{-t\xi_i^2}$. -/)]
theorem heatMultiplier_eq_prod (t : ℝ) (ξ : ι → ℤ) :
    heatMultiplier t ξ = ∏ i, Real.exp (-t * (ξ i : ℝ) ^ 2) := by
  rw [heatMultiplier, ← Real.exp_sum, Finset.mul_sum]

/-- The real character `x ↦ Re e^{2πi ξ·x} = cos(2π ξ·x)` on the unit torus. -/
@[blueprint "def:tm-mfourier-re"
  (statement := /-- For $\xi\in\mathbb Z^d$, the real characters of the unit torus are
    $c_\xi(x):=\operatorname{Re}e^{2\pi i\xi\cdot x}=\cos(2\pi\xi\cdot x)$ and
    $s_\xi(x):=\operatorname{Im}e^{2\pi i\xi\cdot x}=\sin(2\pi\xi\cdot x)$, as elements of
    $C(\mathbb T^d,\mathbb R)$. -/)]
def mFourierRe (ξ : ι → ℤ) : C(UnitAddTorus ι, ℝ) :=
  ⟨fun x => (mFourier ξ x).re, Complex.continuous_re.comp (mFourier ξ).continuous⟩

/-- The real character `x ↦ Im e^{2πi ξ·x} = sin(2π ξ·x)` on the unit torus. -/
@[blueprint "def:tm-mfourier-re"
  (statement := /-- (The sine character.)
    $s_\xi(x):=\operatorname{Im}e^{2\pi i\xi\cdot x}=\sin(2\pi\xi\cdot x)$. -/)]
def mFourierIm (ξ : ι → ℤ) : C(UnitAddTorus ι, ℝ) :=
  ⟨fun x => (mFourier ξ x).im, Complex.continuous_im.comp (mFourier ξ).continuous⟩

@[simp]
theorem mFourierRe_apply (ξ : ι → ℤ) (x : UnitAddTorus ι) :
    mFourierRe ξ x = (mFourier ξ x).re := rfl

@[simp]
theorem mFourierIm_apply (ξ : ι → ℤ) (x : UnitAddTorus ι) :
    mFourierIm ξ x = (mFourier ξ x).im := rfl

/-- The real trigonometric polynomials are dense in `C(UnitAddTorus ι, ℝ)`. -/
@[blueprint "lem:tm-real-trig-dense"
  (title := /-- Density of the real trigonometric polynomials -/)
  (statement := /-- The real linear span of the functions $c_\xi$, $s_\xi$
    ($\xi\in\mathbb Z^d$) is dense in $C(\mathbb T^d,\mathbb R)$ for the sup norm. -/)]
theorem span_mFourierRe_mFourierIm_closure_eq_top :
    (Submodule.span ℝ (Set.range (mFourierRe (ι := ι)) ∪ Set.range mFourierIm)).topologicalClosure
      = ⊤ := by
  set V : Submodule ℝ C(UnitAddTorus ι, ℝ) :=
    Submodule.span ℝ (Set.range (mFourierRe (ι := ι)) ∪ Set.range mFourierIm)
  /-- Step 1. Taking real and imaginary parts pointwise defines continuous $\mathbb R$-linear
  maps $R,J:C(\mathbb T^d,\mathbb C)\to C(\mathbb T^d,\mathbb R)$
  (`ContinuousLinearMap.compLeftContinuous` applied to `Complex.reCLM` and
  `Complex.imCLM`). -/
  let R : C(UnitAddTorus ι, ℂ) →L[ℝ] C(UnitAddTorus ι, ℝ) :=
    Complex.reCLM.compLeftContinuous ℝ (UnitAddTorus ι)
  let J : C(UnitAddTorus ι, ℂ) →L[ℝ] C(UnitAddTorus ι, ℝ) :=
    Complex.imCLM.compLeftContinuous ℝ (UnitAddTorus ι)
  have hRapp : ∀ (g : C(UnitAddTorus ι, ℂ)) (x : UnitAddTorus ι), R g x = (g x).re :=
    fun g x => rfl
  have hJapp : ∀ (g : C(UnitAddTorus ι, ℂ)) (x : UnitAddTorus ι), J g x = (g x).im :=
    fun g x => rfl
  /-- Step 2. For every complex trigonometric polynomial $g$ (an element of the complex span
  of the characters $e_\xi$) both $Rg$ and $Jg$ lie in the real span $V$ of the $c_\xi$,
  $s_\xi$. This is an induction on the span (`Submodule.span\_induction`): $Re_\xi=c_\xi$,
  $Je_\xi=s_\xi$, and for $a\in\mathbb C$,
  $R(ag)=\operatorname{Re}(a)\,Rg-\operatorname{Im}(a)\,Jg$ and
  $J(ag)=\operatorname{Re}(a)\,Jg+\operatorname{Im}(a)\,Rg$. -/
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (mFourier (d := ι))), R g ∈ V ∧ J g ∈ V := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨ξ, rfl⟩ := hg
      exact ⟨Submodule.subset_span (Or.inl ⟨ξ, rfl⟩), Submodule.subset_span (Or.inr ⟨ξ, rfl⟩)⟩
    | zero => exact ⟨by rw [map_zero]; exact V.zero_mem, by rw [map_zero]; exact V.zero_mem⟩
    | add g h _ _ hg hh =>
      exact ⟨by rw [map_add]; exact V.add_mem hg.1 hh.1,
        by rw [map_add]; exact V.add_mem hg.2 hh.2⟩
    | smul a g _ hg =>
      have h1 : R (a • g) = a.re • R g - a.im • J g := by
        ext x
        simp [hRapp, hJapp, Complex.mul_re]
      have h2 : J (a • g) = a.re • J g + a.im • R g := by
        ext x
        simp [hRapp, hJapp, Complex.mul_im]
      exact ⟨h1 ▸ V.sub_mem (V.smul_mem _ hg.1) (V.smul_mem _ hg.2),
        h2 ▸ V.add_mem (V.smul_mem _ hg.2) (V.smul_mem _ hg.1)⟩
  /-- Step 3. Let $f\in C(\mathbb T^d,\mathbb R)$ and let $F$ be $f$ regarded as a complex
  function, so that $RF=f$. By the complex Stone--Weierstrass theorem (Mathlib:
  `UnitAddTorus.span\_mFourier\_closure\_eq\_top`) $F$ lies in the closure of the complex
  span. Since $R$ is continuous and maps the complex span into $V$, $f=RF$ lies in the closure
  of $V$ (`map\_mem\_closure`). -/
  rw [Submodule.eq_top_iff']
  intro f
  let F : C(UnitAddTorus ι, ℂ) :=
    ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hF : F ∈ closure (Submodule.span ℂ (Set.range (mFourier (d := ι))) : Set _) := by
    rw [← Submodule.topologicalClosure_coe, span_mFourier_closure_eq_top]
    trivial
  have hRF : R F = f := by
    ext x
    simp [hRapp, F]
  rw [← hRF, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact map_mem_closure R.continuous hF fun g hg => (hspan g hg).1

/-- The real span of the real characters is dense in `C(UnitAddTorus ι, ℝ)` (as a set). -/
theorem dense_span_mFourierRe_mFourierIm :
    Dense (Submodule.span ℝ (Set.range (mFourierRe (ι := ι)) ∪ Set.range mFourierIm) :
      Set C(UnitAddTorus ι, ℝ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  exact span_mFourierRe_mFourierIm_closure_eq_top

/-- The characters of the circle are multiplicative in the argument:
`fourier n (x + y) = fourier n x * fourier n y`. -/
theorem fourier_apply_add (n : ℤ) (x y : UnitAddCircle) :
    AddCircle.fourier n (x + y) = AddCircle.fourier n x * AddCircle.fourier n y := by
  rw [AddCircle.fourier_apply, AddCircle.fourier_apply, AddCircle.fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul]

/-- The characters of the torus are multiplicative in the argument. -/
@[blueprint "lem:tm-mfourier-character"
  (title := /-- The characters are multiplicative -/)
  (statement := /-- For $\xi\in\mathbb Z^d$ and $x,y\in\mathbb T^d$ (unit torus), the character
    $e_\xi(x)=e^{2\pi i\xi\cdot x}$ satisfies $e_\xi(x+y)=e_\xi(x)e_\xi(y)$. -/)]
theorem mFourier_apply_add (ξ : ι → ℤ) (x y : UnitAddTorus ι) :
    mFourier ξ (x + y) = mFourier ξ x * mFourier ξ y := by
  /-- Factor by factor, from `AddCircle.toCircle\_add` (`Finset.prod\_mul\_distrib`). -/
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply_add,
    Finset.prod_mul_distrib]

/-- The value of a character of the torus at `-x`. -/
@[blueprint "lem:tm-mfourier-character"
  (statement := /-- (Negation.) $e_\xi(-x)=e_{-\xi}(x)$. -/)]
theorem mFourier_apply_neg (ξ : ι → ℤ) (x : UnitAddTorus ι) :
    mFourier ξ (-x) = mFourier (-ξ) x := by
  /-- Factor by factor: $n\cdot(-x_i)=(-n)\cdot x_i$. -/
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [AddCircle.fourier_apply, AddCircle.fourier_apply, smul_neg, neg_smul]

/-- The value of a character of the torus at `x - y`. -/
@[blueprint "lem:tm-mfourier-character"
  (statement := /-- (Subtraction.) $e_\xi(x-y)=e_\xi(x)e_{-\xi}(y)$. -/)]
theorem mFourier_apply_sub (ξ : ι → ℤ) (x y : UnitAddTorus ι) :
    mFourier ξ (x - y) = mFourier ξ x * mFourier (-ξ) y := by
  /-- From the two previous identities, with $x-y=x+(-y)$. -/
  rw [sub_eq_add_neg, mFourier_apply_add, mFourier_apply_neg]

/-- A continuous function on the torus is integrable (the torus is compact and the measure is
finite). -/
theorem integrable_of_continuous {E : Type*} [NormedAddCommGroup E] {g : UnitAddTorus ι → E}
    (hg : Continuous g) : Integrable g :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-! ### The kernel on the circle -/

/-- The heat kernel on the unit circle `ℝ / ℤ`: the theta series
`∑ n, e^{-t n²} cos(2π n x)`. For `t ≤ 0` the series is not summable and the value is `0`. -/
@[blueprint "def:tm-circle-heat-kernel"
  (title := /-- Heat kernel on the circle -/)
  (statement := /-- For $t>0$ the heat kernel on the unit circle $\mathbb R/\mathbb Z$ is
    \[
      \theta_t(x):=\sum_{n\in\mathbb Z}e^{-tn^2}e^{2\pi inx}
      =\sum_{n\in\mathbb Z}e^{-tn^2}\cos(2\pi nx).
    \]
    (In Lean the real series is the definition; for $t\le0$ it is not summable and the value
    is the junk value $0$.) -/)]
def circleHeatKernel (t : ℝ) (x : UnitAddCircle) : ℝ :=
  ∑' n : ℤ, Real.exp (-t * (n : ℝ) ^ 2) * (AddCircle.fourier n x).re

/-- `∑ n, e^{-t n²}` converges for `t > 0`. -/
@[blueprint "lem:tm-summable-gaussian-int"
  (statement := /-- For $t>0$, $\sum_{n\in\mathbb Z}e^{-tn^2}<\infty$. -/)]
theorem summable_exp_neg_mul_int_sq {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ => Real.exp (-t * (n : ℝ) ^ 2) := by
  /-- The terms of Mathlib's Jacobi theta series
  $\sum_n\exp(2\pi inz+\pi in^2\tau)$ at $z=0$, $\tau=it/\pi$ are $e^{-tn^2}$, and this series
  is summable because $\operatorname{Im}\tau=t/\pi>0$
  (`summable\_jacobiTheta₂\_term\_iff`); take norms (`norm\_jacobiTheta₂\_term`). -/
  have him : (Complex.I * ((t : ℂ) / Real.pi)).im = t / Real.pi := by simp
  have h : Summable (jacobiTheta₂_term · 0 (Complex.I * ((t : ℂ) / Real.pi))) := by
    rw [summable_jacobiTheta₂_term_iff, him]
    positivity
  refine h.norm.congr fun n => ?_
  rw [norm_jacobiTheta₂_term, him, Complex.zero_im]
  congr 1
  field_simp
  ring

/-- `|Re e^{2πi n x}| ≤ 1`. -/
theorem abs_re_fourier_le_one (n : ℤ) (x : UnitAddCircle) :
    |(AddCircle.fourier n x).re| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [AddCircle.fourier_apply, Circle.norm_coe]

/-- The series defining the circle heat kernel converges (absolutely) for `t > 0`. -/
@[blueprint "lem:tm-circle-heat-kernel-summable"
  (statement := /-- For $t>0$ and $x\in\mathbb R/\mathbb Z$ the series
    $\sum_{n}e^{-tn^2}\cos(2\pi nx)$ converges absolutely, with sum $\theta_t(x)$. -/)]
theorem hasSum_circleHeatKernel {t : ℝ} (ht : 0 < t) (x : UnitAddCircle) :
    HasSum (fun n : ℤ => Real.exp (-t * (n : ℝ) ^ 2) * (AddCircle.fourier n x).re)
      (circleHeatKernel t x) := by
  /-- $|\operatorname{Re}e^{2\pi inx}|\le1$, so the series is dominated by
  $\sum_n e^{-tn^2}$ (`Summable.of\_norm\_bounded`); then `Summable.hasSum`. -/
  refine (Summable.of_norm_bounded (summable_exp_neg_mul_int_sq ht) fun n => ?_).hasSum
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_re_fourier_le_one n x)

/-- The complex form of the series: `θ_t(x) = ∑ n, e^{-t n²} e^{2πi n x}`. -/
@[blueprint "lem:tm-circle-heat-kernel-complex"
  (statement := /-- For $t>0$ and $x\in\mathbb R/\mathbb Z$,
    $\theta_t(x)=\sum_{n\in\mathbb Z}e^{-tn^2}e^{2\pi inx}$ as a sum of complex numbers (the
    imaginary parts cancel by the symmetry $n\mapsto-n$). -/)]
theorem hasSum_circleHeatKernel_complex {t : ℝ} (ht : 0 < t) (x : UnitAddCircle) :
    HasSum (fun n : ℤ => (Real.exp (-t * (n : ℝ) ^ 2) : ℂ) * AddCircle.fourier n x)
      (circleHeatKernel t x : ℂ) := by
  /-- Step 1. The series of the imaginary parts
  $\sum_ne^{-tn^2}\operatorname{Im}e^{2\pi inx}$ converges absolutely (it is dominated by
  $\sum_ne^{-tn^2}$). -/
  have him : Summable fun n : ℤ =>
      Real.exp (-t * (n : ℝ) ^ 2) * (AddCircle.fourier n x).im := by
    refine Summable.of_norm_bounded (summable_exp_neg_mul_int_sq ht) fun n => ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    refine mul_le_of_le_one_right (Real.exp_pos _).le ((Complex.abs_im_le_norm _).trans ?_)
    rw [AddCircle.fourier_apply, Circle.norm_coe]
  /-- Step 2. Its sum $s$ is $0$: the reindexing $n\mapsto-n$ (a bijection of $\mathbb Z$,
  `Equiv.neg`, `Equiv.hasSum\_iff`) maps the $n$-th term to its negative, because
  $e^{2\pi i(-n)x}$ is the conjugate of $e^{2\pi inx}$; hence $s=-s$. -/
  have h0 : ∑' n : ℤ, Real.exp (-t * (n : ℝ) ^ 2) * (AddCircle.fourier n x).im = 0 := by
    have h1 := (Equiv.neg ℤ).hasSum_iff.mpr him.hasSum
    have h2 := him.hasSum.neg
    have h3 : (fun n : ℤ => Real.exp (-t * (n : ℝ) ^ 2) * (AddCircle.fourier n x).im) ∘
        (Equiv.neg ℤ) =
          fun n : ℤ => -(Real.exp (-t * (n : ℝ) ^ 2) * (AddCircle.fourier n x).im) := by
      funext n
      simp
    rw [h3] at h1
    have h4 := h1.unique h2
    linarith
  /-- Step 3. A complex series converges iff its real and imaginary parts do
  (`Complex.hasSum\_iff`); the real part is the series defining $\theta_t(x)$ and the
  imaginary part sums to $0$. -/
  rw [Complex.hasSum_iff]
  refine ⟨?_, ?_⟩
  · simp only [Complex.re_ofReal_mul, Complex.ofReal_re]
    exact hasSum_circleHeatKernel ht x
  · have := him.hasSum
    rw [h0] at this
    simp only [Complex.im_ofReal_mul, Complex.ofReal_im]
    exact this

/-- **Poisson summation**: the circle heat kernel is the periodized Gaussian. -/
@[blueprint "lem:tm-circle-heat-kernel-poisson"
  (title := /-- Poisson summation for the heat kernel -/)
  (statement := /-- For $t>0$ and $x\in\mathbb R$,
    \[
      \theta_t(x)=\sqrt{\frac{\pi}{t}}\sum_{k\in\mathbb Z}
        \exp\Bigl(-\frac{\pi^2(x+k)^2}{t}\Bigr).
    \] -/)]
theorem circleHeatKernel_coe {t : ℝ} (ht : 0 < t) (x : ℝ) :
    circleHeatKernel t (x : UnitAddCircle) =
      Real.sqrt (Real.pi / t) * ∑' k : ℤ, Real.exp (-(Real.pi ^ 2 * (x + k) ^ 2) / t) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have ha : 0 < ((t / Real.pi : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  /-- Step 1. By the complex form of the series and `AddCircle.fourier\_coe\_apply`,
  $\theta_t(x)=\sum_n\exp(-\pi an^2+2\pi bn)$ with $a=t/\pi$ and $b=ix$. -/
  have h3 : ∀ n : ℤ,
      (Real.exp (-t * (n : ℝ) ^ 2) : ℂ) * AddCircle.fourier n (x : UnitAddCircle) =
        Complex.exp (-Real.pi * ((t / Real.pi : ℝ) : ℂ) * n ^ 2 +
          2 * Real.pi * (Complex.I * x) * n) := by
    intro n
    rw [AddCircle.fourier_coe_apply, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
  have h1 : (circleHeatKernel t (x : UnitAddCircle) : ℂ) = ∑' n : ℤ,
      Complex.exp (-Real.pi * ((t / Real.pi : ℝ) : ℂ) * n ^ 2 +
        2 * Real.pi * (Complex.I * x) * n) := by
    rw [← (hasSum_circleHeatKernel_complex ht (x : UnitAddCircle)).tsum_eq]
    exact tsum_congr h3
  /-- Step 2. Jacobi's transformation formula, i.e. Poisson summation for the Gaussian
  (Mathlib: `Complex.tsum\_exp\_neg\_quadratic`):
  $\sum_n\exp(-\pi an^2+2\pi bn)=a^{-1/2}\sum_n\exp(-\pi(n+ib)^2/a)$. Here $ib=-x$ and
  $\pi/a=\pi^2/t$, so the $n$-th term on the right is the real number
  $\exp(-\pi^2(x-n)^2/t)$. -/
  have h2 := Complex.tsum_exp_neg_quadratic ha (Complex.I * x)
  have h4 : ∀ n : ℤ,
      Complex.exp (-Real.pi / ((t / Real.pi : ℝ) : ℂ) * (n + Complex.I * (Complex.I * x)) ^ 2) =
        ((Real.exp (-(Real.pi ^ 2 * (x + (-n : ℤ)) ^ 2) / t) : ℝ) : ℂ) := by
    intro n
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    rw [← mul_assoc, Complex.I_mul_I]
    field_simp
    ring
  /-- Step 3. The prefactor is $a^{-1/2}=\sqrt{\pi/t}$ (`Complex.ofReal\_cpow`,
  `Real.sqrt\_eq\_rpow`), and reindexing $n\mapsto-k$ (`Equiv.neg`, `Equiv.tsum\_eq`) turns
  the sum into $\sum_k\exp(-\pi^2(x+k)^2/t)$, the image of a real series
  (`Complex.ofReal\_tsum`). Conclude by the injectivity of $\mathbb R\to\mathbb C$. -/
  have h5 : (1 : ℂ) / ((t / Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (Real.pi / t) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ← inv_div t Real.pi, Real.inv_rpow (by positivity), one_div,
      Complex.ofReal_inv, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have h7 : ∑' n : ℤ,
      Complex.exp (-Real.pi / ((t / Real.pi : ℝ) : ℂ) * (n + Complex.I * (Complex.I * x)) ^ 2) =
        ((∑' k : ℤ, Real.exp (-(Real.pi ^ 2 * (x + k) ^ 2) / t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [h4 (Equiv.neg ℤ n), Equiv.neg_apply, neg_neg]
  apply Complex.ofReal_injective
  rw [h1, h2, h5, h7, Complex.ofReal_mul]

/-- The circle heat kernel is continuous for `t > 0`. -/
@[blueprint "lem:tm-circle-heat-kernel-continuous"
  (statement := /-- For $t>0$, $\theta_t$ is continuous on $\mathbb R/\mathbb Z$. -/)]
theorem continuous_circleHeatKernel {t : ℝ} (ht : 0 < t) :
    Continuous (circleHeatKernel t) := by
  /-- The terms are continuous and bounded by the summable sequence $e^{-tn^2}$
  (Weierstrass M-test; Mathlib: `continuous\_tsum`). -/
  refine continuous_tsum (fun n => ?_) (summable_exp_neg_mul_int_sq ht) fun n x => ?_
  · exact continuous_const.mul (Complex.continuous_re.comp (AddCircle.fourier n).continuous)
  · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_re_fourier_le_one n x)

/-- The circle heat kernel is nonnegative for `t > 0`. -/
@[blueprint "lem:tm-circle-heat-kernel-nonneg"
  (statement := /-- For $t>0$ and $x\in\mathbb R/\mathbb Z$, $\theta_t(x)\ge0$. -/)]
theorem circleHeatKernel_nonneg {t : ℝ} (ht : 0 < t) (x : UnitAddCircle) :
    0 ≤ circleHeatKernel t x := by
  /-- Write $x$ as the class of a real number (`QuotientAddGroup.mk\_surjective`); by Poisson
  summation $\theta_t(x)$ is $\sqrt{\pi/t}$ times a sum of exponentials (`tsum\_nonneg`). -/
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h := circleHeatKernel_coe ht y
  rw [show ((y : ℝ) : UnitAddCircle) = QuotientAddGroup.mk y from rfl] at h
  rw [h]
  exact mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun k => (Real.exp_pos _).le)

/-- The circle heat kernel is even. -/
@[blueprint "lem:tm-circle-heat-kernel-even"
  (statement := /-- For every real $t$ and $x\in\mathbb T$, $\theta_t(-x)=\theta_t(x)$. -/)]
theorem circleHeatKernel_neg (t : ℝ) (x : UnitAddCircle) :
    circleHeatKernel t (-x) = circleHeatKernel t x := by
  /-- Termwise: $e^{2\pi in(-x)}=e^{2\pi i(-n)x}$ is the conjugate of $e^{2\pi inx}$
  (`AddCircle.fourier\_neg`), with the same real part. -/
  unfold circleHeatKernel
  congr 1
  funext n
  have h : AddCircle.fourier n (-x) = AddCircle.fourier (-n) x := by
    rw [AddCircle.fourier_apply, AddCircle.fourier_apply, smul_neg, neg_smul]
  rw [h, AddCircle.fourier_neg, Complex.conj_re]

/-- The Fourier coefficients of the circle heat kernel are `e^{-t n²}`. -/
@[blueprint "lem:tm-circle-heat-kernel-coeff"
  (statement := /-- For $t>0$ and $n\in\mathbb Z$,
    $\widehat{\theta_t}(n)=\int_{\mathbb R/\mathbb Z}\theta_t(x)e^{-2\pi inx}\,dx=e^{-tn^2}$. -/)]
theorem fourierCoeff_circleHeatKernel {t : ℝ} (ht : 0 < t) (n : ℤ) :
    AddCircle.fourierCoeff (fun x : UnitAddCircle => (circleHeatKernel t x : ℂ)) n =
      (Real.exp (-t * (n : ℝ) ^ 2) : ℂ) := by
  /-- The complex form of the series is an absolutely convergent Fourier series with
  coefficients $c_n=e^{-tn^2}$, so the Fourier coefficients of its sum are the $c_n$
  (Mathlib: `AddCircle.fourierCoeff\_eq\_of\_hasSum\_of\_summable\_norm`). -/
  have h := AddCircle.fourierCoeff_eq_of_hasSum_of_summable_norm
    (f := fun x : UnitAddCircle => (circleHeatKernel t x : ℂ))
    (c := fun n : ℤ => (Real.exp (-t * (n : ℝ) ^ 2) : ℂ)) (fun x => ?_) ?_
  · exact congrFun h n
  · simpa [mul_comm] using hasSum_circleHeatKernel_complex ht x
  · refine (summable_exp_neg_mul_int_sq ht).congr fun n => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The circle heat kernel has integral `1` for `t > 0`. -/
@[blueprint "lem:tm-circle-heat-kernel-integral"
  (statement := /-- For $t>0$, $\int_{\mathbb R/\mathbb Z}\theta_t(x)\,dx=1$. -/)]
theorem integral_circleHeatKernel {t : ℝ} (ht : 0 < t) :
    ∫ x : UnitAddCircle, circleHeatKernel t x = 1 := by
  /-- This is the Fourier coefficient of $\theta_t$ at the frequency $0$, which is
  $e^{-t\cdot0^2}=1$; the integral of the complex-valued function is the image of the real
  integral (`integral\_complex\_ofReal`). -/
  have h := fourierCoeff_circleHeatKernel ht 0
  rw [AddCircle.fourierCoeff] at h
  simp only [neg_zero, AddCircle.fourier_zero, one_smul, Int.cast_zero] at h
  have h' : ∫ x : UnitAddCircle, (circleHeatKernel t x : ℂ) = 1 := by
    rw [show (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle from rfl, h]
    simp
  rw [integral_complex_ofReal] at h'
  exact_mod_cast h'

/-! ### The kernel on the torus -/

/-- The heat kernel on the unit torus: the product of the one-dimensional kernels. -/
@[blueprint "def:tm-torus-heat-kernel"
  (title := /-- Heat kernel on the torus -/)
  (statement := /-- For $t>0$ the heat kernel on the unit torus $(\mathbb R/\mathbb Z)^d$ is
    $p_t(x):=\prod_{i=1}^d\theta_t(x_i)
      =\sum_{\xi\in\mathbb Z^d}e^{-t|\xi|^2}e^{2\pi i\xi\cdot x}$. -/)]
def heatKernel (t : ℝ) (x : UnitAddTorus ι) : ℝ :=
  ∏ i, circleHeatKernel t (x i)

/-- The torus heat kernel is continuous for `t > 0`. -/
@[blueprint "lem:tm-torus-heat-kernel-continuous"
  (statement := /-- For $t>0$, $p_t$ is continuous on $\mathbb T^d$. -/)]
theorem continuous_heatKernel {t : ℝ} (ht : 0 < t) :
    Continuous (heatKernel (ι := ι) t) := by
  /-- A finite product of continuous functions of the coordinates
  (`continuous\_finsetProd`, `continuous\_apply`). -/
  unfold heatKernel
  exact continuous_finsetProd _ fun i _ =>
    (continuous_circleHeatKernel ht).comp (continuous_apply i)

/-- The torus heat kernel is nonnegative for `t > 0`. -/
@[blueprint "lem:tm-torus-heat-kernel-nonneg"
  (statement := /-- For $t>0$ and $x\in\mathbb T^d$, $p_t(x)\ge0$. -/)]
theorem heatKernel_nonneg {t : ℝ} (ht : 0 < t) (x : UnitAddTorus ι) :
    0 ≤ heatKernel t x := by
  /-- A product of nonnegative numbers (`Finset.prod\_nonneg`). -/
  exact Finset.prod_nonneg fun i _ => circleHeatKernel_nonneg ht (x i)

/-- The torus heat kernel is even. -/
@[blueprint "lem:tm-torus-heat-kernel-even"
  (statement := /-- For every real $t$ and $x\in\mathbb T^d$, $p_t(-x)=p_t(x)$. -/)]
theorem heatKernel_neg (t : ℝ) (x : UnitAddTorus ι) :
    heatKernel t (-x) = heatKernel t x := by
  /-- Factor by factor. -/
  simp [heatKernel, circleHeatKernel_neg]

/-- The torus heat kernel has integral `1` for `t > 0`. -/
@[blueprint "lem:tm-torus-heat-kernel-integral"
  (statement := /-- For $t>0$, $\int_{\mathbb T^d}p_t(x)\,dx=1$. -/)]
theorem integral_heatKernel {t : ℝ} (ht : 0 < t) :
    ∫ x : UnitAddTorus ι, heatKernel t x = 1 := by
  /-- The integral of a product of functions of the separate coordinates against a product
  measure is the product of the integrals (Mathlib:
  `MeasureTheory.integral\_fintype\_prod\_volume\_eq\_prod`), and each factor is $1$. -/
  unfold heatKernel
  rw [integral_fintype_prod_volume_eq_prod
    (fun (_ : ι) (y : UnitAddCircle) => circleHeatKernel t y)]
  simp [integral_circleHeatKernel ht]

/-- For every `x`, `y ↦ p_t(x - y)` has integral `1`. -/
@[blueprint "lem:tm-torus-heat-kernel-integral"
  (statement := /-- (Translated form.) For $t>0$ and $x\in\mathbb T^d$, $\int_{\mathbb
    T^d}p_t(x-y)\,dy=1$.
    -/)]
theorem integral_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : UnitAddTorus ι) :
    ∫ y : UnitAddTorus ι, heatKernel t (x - y) = 1 := by
  /-- The Haar measure is invariant under $y\mapsto x-y$
  (Mathlib: `MeasureTheory.integral\_sub\_left\_eq\_self`; the product measure is invariant
  under translations and under negation because each factor is). -/
  rw [integral_sub_left_eq_self (fun z => heatKernel t z) volume x]
  exact integral_heatKernel ht

/-- The Fourier coefficients of the torus heat kernel are the multipliers `e^{-t|ξ|²}`. -/
@[blueprint "lem:tm-torus-heat-kernel-coeff"
  (statement := /-- For $t>0$ and $\xi\in\mathbb Z^d$,
    $\widehat{p_t}(\xi)=\int_{\mathbb T^d}p_t(x)e^{-2\pi i\xi\cdot x}\,dx=e^{-t|\xi|^2}$. -/)]
theorem mFourierCoeff_heatKernel {t : ℝ} (ht : 0 < t) (ξ : ι → ℤ) :
    mFourierCoeff (fun x : UnitAddTorus ι => (heatKernel t x : ℂ)) ξ =
      (heatMultiplier t ξ : ℂ) := by
  /-- The integrand is $\prod_i e^{-2\pi i\xi_ix_i}\theta_t(x_i)$; by
  `MeasureTheory.integral\_fintype\_prod\_volume\_eq\_prod` the integral is
  $\prod_i\widehat{\theta_t}(\xi_i)=\prod_ie^{-t\xi_i^2}=e^{-t|\xi|^2}$. -/
  have h : ∀ x : UnitAddTorus ι, mFourier (-ξ) x • (heatKernel t x : ℂ) =
      ∏ i, (AddCircle.fourier (-ξ i) (x i) • (circleHeatKernel t (x i) : ℂ)) := by
    intro x
    simp [mFourier, heatKernel, Finset.prod_mul_distrib]
  rw [mFourierCoeff]
  simp_rw [h]
  rw [integral_fintype_prod_volume_eq_prod
    (fun (i : ι) (y : UnitAddCircle) => AddCircle.fourier (-ξ i) y • (circleHeatKernel t y : ℂ))]
  rw [heatMultiplier_eq_prod, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact fourierCoeff_circleHeatKernel ht (ξ i)

/-- A finite product of copies of a summable nonnegative family on `ℤ` is summable over
`ι → ℤ`. -/
@[blueprint "lem:tm-summable-prod"
  (statement := /-- If $a:\mathbb Z\to[0,\infty)$ is summable, then
    $\sum_{\xi\in\mathbb Z^d}\prod_{i=1}^da(\xi_i)<\infty$ (it is at most
    $(\sum_na(n))^d$). -/)]
theorem summable_prod_apply_of_nonneg {a : ℤ → ℝ} (ha : ∀ n, 0 ≤ a n) (hs : Summable a) :
    Summable fun ξ : ι → ℤ => ∏ i, a (ξ i) := by
  /-- The partial sums are bounded: a finite set $u\subset\mathbb Z^d$ is contained in a box
  $s^d$, $s\subset\mathbb Z$ finite (the set of all coordinates of the elements of $u$), and
  $\sum_{\xi\in s^d}\prod_ia(\xi_i)=\prod_i\sum_{n\in s}a(n)\le(\sum_na(n))^d$
  (`Finset.prod\_univ\_sum`, `summable\_of\_sum\_le`). -/
  classical
  refine summable_of_sum_le (c := (∑' n, a n) ^ Fintype.card ι)
    (fun ξ => Finset.prod_nonneg fun i _ => ha _) fun u => ?_
  let s : Finset ℤ := u.biUnion fun ξ => Finset.univ.image ξ
  have hsub : u ⊆ Fintype.piFinset fun _ : ι => s := by
    intro ξ hξ
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.2 ⟨ξ, hξ, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  calc ∑ ξ ∈ u, ∏ i, a (ξ i) ≤ ∑ ξ ∈ Fintype.piFinset fun _ : ι => s, ∏ i, a (ξ i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun ξ _ _ =>
          Finset.prod_nonneg fun i _ => ha _
    _ = ∏ _i : ι, ∑ n ∈ s, a n := (Finset.prod_univ_sum (fun _ => s) (fun _ n => a n)).symm
    _ = (∑ n ∈ s, a n) ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
    _ ≤ (∑' n, a n) ^ Fintype.card ι :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => ha n)
          (hs.sum_le_tsum s fun n _ => ha n) _

/-- The torus heat kernel as a Fourier series (the multiplier form of the kernel). Not used by
the main line: the Fourier coefficients follow from the product structure. -/
@[blueprint "lem:tm-torus-heat-kernel-series"
  (statement := /-- For $t>0$ and $x\in\mathbb T^d$,
    $p_t(x)=\sum_{\xi\in\mathbb Z^d}e^{-t|\xi|^2}e^{2\pi i\xi\cdot x}$, with absolute
    convergence. -/)]
theorem hasSum_heatKernel {t : ℝ} (ht : 0 < t) (x : UnitAddTorus ι) :
    HasSum (fun ξ : ι → ℤ => (heatMultiplier t ξ : ℂ) * mFourier ξ x) (heatKernel t x : ℂ) := by
  /-- Step 1. The coefficients $e^{-t|\xi|^2}=\prod_ie^{-t\xi_i^2}$ are summable over
  $\mathbb Z^d$ (a finite product of copies of the summable nonnegative family $e^{-tn^2}$;
  previous lemma), and they are the Fourier coefficients of $p_t$. -/
  let F : C(UnitAddTorus ι, ℂ) :=
    ⟨fun x => (heatKernel t x : ℂ), Complex.continuous_ofReal.comp (continuous_heatKernel ht)⟩
  have hcoeff : mFourierCoeff F = fun ξ => (heatMultiplier t ξ : ℂ) :=
    funext fun ξ => mFourierCoeff_heatKernel ht ξ
  have hsum : Summable (mFourierCoeff F) := by
    rw [hcoeff]
    have h := summable_prod_apply_of_nonneg (ι := ι) (fun n => (Real.exp_pos _).le)
      (summable_exp_neg_mul_int_sq ht)
    simp_rw [← heatMultiplier_eq_prod] at h
    exact_mod_cast h
  /-- Step 2. The function $x\mapsto p_t(x)$ is continuous with summable Fourier
  coefficients, so its Fourier series converges to it pointwise (Mathlib:
  `UnitAddTorus.hasSum\_mFourier\_series\_apply\_of\_summable`). -/
  have h := hasSum_mFourier_series_apply_of_summable hsum x
  rw [hcoeff] at h
  exact h

/-! ### The operator -/

/-- Convolution with the heat kernel, as a continuous function. The definition is total: it
is `0` if the convolution is not continuous (see `heatConv_apply`). -/
@[blueprint "def:tm-heat-conv"
  (statement := /-- For $t>0$ and $f\in C(\mathbb T^d,\mathbb R)$ the convolution with the
    heat kernel is $(p_t*f)(x):=\int_{\mathbb T^d}p_t(x-y)f(y)\,dy$, a continuous function on
    $\mathbb T^d$. -/)]
def heatConv (t : ℝ) (f : C(UnitAddTorus ι, ℝ)) : C(UnitAddTorus ι, ℝ) :=
  open Classical in
  if h : Continuous (fun x : UnitAddTorus ι => ∫ y, heatKernel t (x - y) * f y) then ⟨_, h⟩
  else 0

/-- The heat semigroup on `C(UnitAddTorus ι, ℝ)`: convolution with the heat kernel for
`t > 0`, the identity for `t ≤ 0`. The definition is total: for `t > 0` it is `0` if the
convolution is not a bounded linear map (see `heatSemigroup_apply`). -/
@[blueprint "def:tm-heat-semigroup"
  (title := /-- Heat semigroup on the torus -/)
  (statement := /-- The heat semigroup on $C(\mathbb T^d,\mathbb R)$ (unit torus) is
    $S(t)f:=p_t*f$ for $t>0$ and $S(0):=\mathrm{id}$. It is the Fourier multiplier
    $S(t)e_\xi=e^{-t|\xi|^2}e_\xi$, i.e. the heat semigroup $e^{t\Delta_{\mathbb T^d}}$ of the
    paper in the coordinates of the unit torus. (In Lean $S(t):=\mathrm{id}$ also for
    $t<0$.) -/)]
def heatSemigroup (ι : Type*) [Fintype ι] (t : ℝ) :
    C(UnitAddTorus ι, ℝ) →L[ℝ] C(UnitAddTorus ι, ℝ) :=
  open Classical in
  if 0 < t then
    if h : IsBoundedLinearMap ℝ (heatConv (ι := ι) t) then h.toContinuousLinearMap else 0
  else ContinuousLinearMap.id ℝ _

/-- For `t ≤ 0` the heat semigroup is the identity (by definition). -/
@[blueprint "def:tm-heat-semigroup"
  (statement := /-- (Nonpositive times.) For $t\le0$, $S(t)=\mathrm{id}$ by definition. -/)]
theorem heatSemigroup_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    heatSemigroup ι t = ContinuousLinearMap.id ℝ _ := by
  rw [heatSemigroup, ite_eq_right (not_lt.2 ht)]

@[simp, blueprint "def:tm-heat-semigroup"
  (statement := /-- (Initial value.) $S(0)=\mathrm{id}$. -/)]
theorem heatSemigroup_zero : heatSemigroup ι 0 = ContinuousLinearMap.id ℝ _ :=
  heatSemigroup_of_nonpos le_rfl

/-- For `t > 0` the integrand `(x, y) ↦ p_t(x - y) f(y)` of the convolution is jointly
continuous. -/
theorem continuous_heatKernel_sub_mul {t : ℝ} (ht : 0 < t) (f : C(UnitAddTorus ι, ℝ)) :
    Continuous (Function.uncurry fun x y : UnitAddTorus ι => heatKernel t (x - y) * f y) :=
  ((continuous_heatKernel ht).comp (continuous_fst.sub continuous_snd)).mul
    (f.continuous.comp continuous_snd)

/-- For `t > 0` and every `x`, the integrand `y ↦ p_t(x - y) f(y)` of the convolution is
integrable. -/
theorem integrable_heatKernel_sub_mul {t : ℝ} (ht : 0 < t) (f : C(UnitAddTorus ι, ℝ))
    (x : UnitAddTorus ι) : Integrable fun y : UnitAddTorus ι => heatKernel t (x - y) * f y :=
  integrable_of_continuous
    (((continuous_heatKernel ht).comp (continuous_const.sub continuous_id)).mul f.continuous)

/-- For `t > 0` the convolution with the heat kernel is a continuous function. -/
@[blueprint "lem:tm-heat-conv-continuous"
  (statement := /-- For $t>0$ and $f\in C(\mathbb T^d,\mathbb R)$, the function
    $x\mapsto\int_{\mathbb T^d}p_t(x-y)f(y)\,dy$ is continuous. -/)]
theorem continuous_integral_heatKernel_mul {t : ℝ} (ht : 0 < t) (f : C(UnitAddTorus ι, ℝ)) :
    Continuous fun x : UnitAddTorus ι => ∫ y, heatKernel t (x - y) * f y := by
  /-- The integrand $(x,y)\mapsto p_t(x-y)f(y)$ is jointly continuous on
  $\mathbb T^d\times\mathbb T^d$, the torus is compact and the measure is finite (Mathlib:
  `continuous\_parametric\_integral\_of\_continuous` on the compact set `univ`). -/
  have h := continuous_parametric_integral_of_continuous
    (μ := (volume : Measure (UnitAddTorus ι))) (continuous_heatKernel_sub_mul ht f)
    isCompact_univ
  simpa using h

/-- For `t > 0`, `heatConv t f` is the convolution with the heat kernel. -/
@[blueprint "lem:tm-heat-conv-continuous"
  (statement := /-- (Formula.) For $t>0$, the total definition of the convolution is
    $(p_t*f)(x)=\int_{\mathbb T^d}p_t(x-y)f(y)\,dy$ for every $x\in\mathbb T^d$. -/)]
theorem heatConv_apply {t : ℝ} (ht : 0 < t) (f : C(UnitAddTorus ι, ℝ)) (x : UnitAddTorus ι) :
    heatConv t f x = ∫ y, heatKernel t (x - y) * f y := by
  /-- Unfold the definition (`dite\_eq\_left`) with the continuity of the convolution. -/
  rw [heatConv, dite_eq_left (continuous_integral_heatKernel_mul ht f)]
  rfl

/-- For `t > 0`, `|p_t * f| ≤ ‖f‖` pointwise. -/
@[blueprint "lem:tm-heat-conv-bound"
  (statement := /-- For $t>0$, $f\in C(\mathbb T^d,\mathbb R)$ and $x\in\mathbb T^d$,
    $|(p_t*f)(x)|\le\|f\|_\infty$. -/)]
theorem abs_heatConv_apply_le {t : ℝ} (ht : 0 < t) (f : C(UnitAddTorus ι, ℝ))
    (x : UnitAddTorus ι) : |heatConv t f x| ≤ ‖f‖ := by
  /-- Since $p_t\ge0$ and $\int p_t(x-y)\,dy=1$,
  $|\int p_t(x-y)f(y)\,dy|\le\int p_t(x-y)|f(y)|\,dy\le\|f\|_\infty\int p_t(x-y)\,dy
    =\|f\|_\infty$
  (`MeasureTheory.norm\_integral\_le\_integral\_norm`, `integral\_mono\_of\_nonneg`,
  `ContinuousMap.norm\_coe\_le\_norm`, `integral\_mul\_const`). -/
  rw [heatConv_apply ht]
  have hint : Integrable fun y : UnitAddTorus ι => heatKernel t (x - y) :=
    integrable_of_continuous ((continuous_heatKernel ht).comp (continuous_const.sub continuous_id))
  calc |∫ y, heatKernel t (x - y) * f y| = ‖∫ y, heatKernel t (x - y) * f y‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖heatKernel t (x - y) * f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, heatKernel t (x - y) * ‖f‖ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) (hint.mul_const _)
          (ae_of_all _ fun y => ?_)
        simp only
        rw [norm_mul, Real.norm_of_nonneg (heatKernel_nonneg ht _)]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm y) (heatKernel_nonneg ht _)
    _ = ‖f‖ := by rw [integral_mul_const, integral_heatKernel_sub ht, one_mul]

/-- For `t > 0`, convolution with the heat kernel is a bounded linear map of
`C(UnitAddTorus ι, ℝ)`. -/
@[blueprint "lem:tm-heat-conv-linear"
  (statement := /-- For $t>0$, $f\mapsto p_t*f$ is a bounded linear operator on
    $C(\mathbb T^d,\mathbb R)$. -/)]
theorem isBoundedLinearMap_heatConv {t : ℝ} (ht : 0 < t) :
    IsBoundedLinearMap ℝ (heatConv (ι := ι) t) := by
  /-- Step 1 (linearity). Through `ContinuousMap.ext` and the formula for `heatConv`:
  `integral\_add` and `integral\_const\_mul` (the integrands are continuous on a compact
  space, hence integrable for the finite measure). -/
  have hadd : ∀ f g : C(UnitAddTorus ι, ℝ), heatConv t (f + g) = heatConv t f + heatConv t g := by
    intro f g
    ext x
    change heatConv t (f + g) x = heatConv t f x + heatConv t g x
    rw [heatConv_apply ht, heatConv_apply ht, heatConv_apply ht,
      ← integral_add (integrable_heatKernel_sub_mul ht f x)
        (integrable_heatKernel_sub_mul ht g x)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change heatKernel t (x - y) * (f y + g y) =
      heatKernel t (x - y) * f y + heatKernel t (x - y) * g y
    ring
  have hsmul : ∀ (c : ℝ) (f : C(UnitAddTorus ι, ℝ)), heatConv t (c • f) = c • heatConv t f := by
    intro c f
    ext x
    change heatConv t (c • f) x = c * heatConv t f x
    rw [heatConv_apply ht, heatConv_apply ht, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change heatKernel t (x - y) * (c * f y) = c * (heatKernel t (x - y) * f y)
    ring
  /-- Step 2 (bound). $\|p_t*f\|_\infty\le\|f\|_\infty$ by the pointwise bound
  (`ContinuousMap.norm\_le`), so the constant $1$ works. -/
  have hbound : ∀ f : C(UnitAddTorus ι, ℝ), ‖heatConv t f‖ ≤ 1 * ‖f‖ := by
    intro f
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
    exact fun x => abs_heatConv_apply_le ht f x
  exact { map_add := hadd, map_smul := hsmul, bound := ⟨1, one_pos, hbound⟩ }

/-- For `t > 0` the heat semigroup is the convolution `heatConv t`. -/
theorem heatSemigroup_eq_heatConv {t : ℝ} (ht : 0 < t) (f : C(UnitAddTorus ι, ℝ)) :
    heatSemigroup ι t f = heatConv t f := by
  rw [heatSemigroup, ite_eq_left ht, dite_eq_left (isBoundedLinearMap_heatConv ht)]
  rfl

/-- **Well-definedness of the heat semigroup**: for `t > 0` it is the convolution with the
heat kernel. -/
@[blueprint "lem:tm-heat-semigroup-apply"
  (title := /-- The heat semigroup is a convolution -/)
  (statement := /-- For $t>0$, $f\in C(\mathbb T^d,\mathbb R)$ and $x\in\mathbb T^d$,
    $(S(t)f)(x)=\int_{\mathbb T^d}p_t(x-y)f(y)\,dy$. -/)]
theorem heatSemigroup_apply {t : ℝ} (ht : 0 < t) (f : C(UnitAddTorus ι, ℝ))
    (x : UnitAddTorus ι) :
    heatSemigroup ι t f x = ∫ y, heatKernel t (x - y) * f y := by
  /-- Unfold the definition (`ite\_eq\_left`, `dite\_eq\_left`) with the bounded linearity of the
  convolution, then use the formula for `heatConv`. -/
  rw [heatSemigroup_eq_heatConv ht, heatConv_apply ht]

/-- **`L^∞` contraction**: `‖S(t)‖ ≤ 1` for every real `t`. -/
@[blueprint "lem:tm-heat-semigroup-contraction"
  (title := /-- The heat semigroup is a contraction for the sup norm -/)
  (statement := /-- For every $t\ge0$, $\|S(t)\|_{C(\mathbb T^d)\to C(\mathbb T^d)}\le1$:
    \[
      \sup_{t>0}\|e^{t\Delta_{\mathbb T^d}}\|_{L^\infty(\mathbb T^d)\to L^\infty(\mathbb T^d)}
      \le1 .
    \]
    (In Lean, for every real $t$, since $S(t)=\mathrm{id}$ for $t\le0$.) -/)]
theorem norm_heatSemigroup_le (t : ℝ) : ‖heatSemigroup ι t‖ ≤ 1 := by
  /-- For $t\le0$, $S(t)=\mathrm{id}$ (`ContinuousLinearMap.norm\_id\_le`). For $t>0$ use
  `ContinuousLinearMap.opNorm\_le\_bound` and the pointwise bound
  $|(p_t*f)(x)|\le\|f\|_\infty$ (`ContinuousMap.norm\_le`). -/
  rcases le_or_gt t 0 with ht | ht
  · rw [heatSemigroup_of_nonpos ht]
    exact ContinuousLinearMap.norm_id_le
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _), heatSemigroup_eq_heatConv ht]
    exact fun x => abs_heatConv_apply_le ht f x

/-- `‖S(t) f‖ ≤ ‖f‖` for every real `t`. -/
@[blueprint "lem:tm-heat-semigroup-contraction"
  (statement := /-- (Pointwise form.) $\|S(t)f\|_\infty\le\|f\|_\infty$ for every real $t$
    and $f\in C(\mathbb T^d,\mathbb R)$. -/)]
theorem norm_heatSemigroup_apply_le (t : ℝ) (f : C(UnitAddTorus ι, ℝ)) :
    ‖heatSemigroup ι t f‖ ≤ ‖f‖ := by
  /-- `ContinuousLinearMap.le\_of\_opNorm\_le` with $\|S(t)\|\le1$. -/
  simpa using (heatSemigroup ι t).le_of_opNorm_le (norm_heatSemigroup_le t) f

/-- Convolution of the heat kernel with a complex character:
`∫ p_t(x - y) e_ξ(y) dy = e^{-t|ξ|²} e_ξ(x)`. -/
@[blueprint "lem:tm-heat-kernel-conv-character"
  (title := /-- Convolution of the heat kernel with a character -/)
  (statement := /-- For $t>0$, $\xi\in\mathbb Z^d$ and $x\in\mathbb T^d$,
    $\int_{\mathbb T^d}p_t(x-y)e_\xi(y)\,dy=e^{-t|\xi|^2}e_\xi(x)$, where
    $e_\xi(y)=e^{2\pi i\xi\cdot y}$. -/)]
theorem integral_heatKernel_sub_mul_mFourier {t : ℝ} (ht : 0 < t) (ξ : ι → ℤ)
    (x : UnitAddTorus ι) :
    ∫ y, (heatKernel t (x - y) : ℂ) * mFourier ξ y = (heatMultiplier t ξ : ℂ) * mFourier ξ x := by
  /-- Step 1. Substitute $z=x-y$ (`MeasureTheory.integral\_sub\_left\_eq\_self`): the integral
  is $\int p_t(z)e_\xi(x-z)\,dz$. -/
  have h := integral_sub_left_eq_self
    (fun z : UnitAddTorus ι => (heatKernel t z : ℂ) * mFourier ξ (x - z)) volume x
  simp only [sub_sub_cancel] at h
  rw [h]
  /-- Step 2. Since $e_\xi(x-z)=e_\xi(x)e_{-\xi}(z)$, this is
  $e_\xi(x)\int e_{-\xi}(z)p_t(z)\,dz=e_\xi(x)\widehat{p_t}(\xi)=e^{-t|\xi|^2}e_\xi(x)$. -/
  have h2 : ∀ z : UnitAddTorus ι, (heatKernel t z : ℂ) * mFourier ξ (x - z) =
      mFourier ξ x * (mFourier (-ξ) z • (heatKernel t z : ℂ)) := by
    intro z
    rw [mFourier_apply_sub, smul_eq_mul]
    ring
  have h3 := mFourierCoeff_heatKernel (ι := ι) ht ξ
  rw [mFourierCoeff] at h3
  simp_rw [h2]
  rw [integral_const_mul, h3, mul_comm]

/-- **The multiplier form of the heat semigroup**: the Fourier coefficients of `S(t) f` are
`e^{-t|ξ|²}` times those of `f`, for `t ≥ 0`. -/
@[blueprint "lem:tm-heat-semigroup-multiplier"
  (title := /-- The heat semigroup is a Fourier multiplier -/)
  (statement := /-- For $t\ge0$, $f\in C(\mathbb T^d,\mathbb R)$ and $\xi\in\mathbb Z^d$,
    $\widehat{S(t)f}(\xi)=e^{-t|\xi|^2}\widehat f(\xi)$; that is,
    $e^{t\Delta_{\mathbb T^d}}f=\sum_{\xi\in\mathbb Z^d}e^{-t|\xi|^2}\widehat f(\xi)e_\xi$. -/)]
theorem mFourierCoeff_heatSemigroup {t : ℝ} (ht : 0 ≤ t) (f : C(UnitAddTorus ι, ℝ))
    (ξ : ι → ℤ) :
    mFourierCoeff (fun x : UnitAddTorus ι => (heatSemigroup ι t f x : ℂ)) ξ =
      (heatMultiplier t ξ : ℂ) * mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ := by
  /-- Step 1. For $t=0$, $S(0)=\mathrm{id}$ and the multiplier is $1$. -/
  rcases ht.eq_or_lt with rfl | ht
  · simp
  rw [mFourierCoeff, mFourierCoeff]
  /-- Step 2. For $t>0$, by Fubini (`MeasureTheory.integral\_integral\_swap`; the integrand is
  continuous on the compact space $\mathbb T^d\times\mathbb T^d$),
  $\int e_{-\xi}(x)\int p_t(x-y)f(y)\,dy\,dx
    =\int\int e_{-\xi}(x)p_t(x-y)f(y)\,dx\,dy$. -/
  have h1 : ∀ x : UnitAddTorus ι, mFourier (-ξ) x • ((heatSemigroup ι t f x : ℝ) : ℂ) =
      ∫ y, mFourier (-ξ) x * ((heatKernel t (x - y) : ℂ) * (f y : ℂ)) := by
    intro x
    rw [heatSemigroup_apply ht, ← integral_complex_ofReal, smul_eq_mul, ← integral_const_mul]
    simp only [Complex.ofReal_mul]
  have hcont : Continuous (Function.uncurry fun x y : UnitAddTorus ι =>
      mFourier (-ξ) x * ((heatKernel t (x - y) : ℂ) * (f y : ℂ))) :=
    ((mFourier (-ξ)).continuous.comp continuous_fst).mul
      ((Complex.continuous_ofReal.comp
        ((continuous_heatKernel ht).comp (continuous_fst.sub continuous_snd))).mul
        (Complex.continuous_ofReal.comp (f.continuous.comp continuous_snd)))
  have hint : Integrable (Function.uncurry fun x y : UnitAddTorus ι =>
      mFourier (-ξ) x * ((heatKernel t (x - y) : ℂ) * (f y : ℂ))) (volume.prod volume) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  /-- Step 3. For fixed $y$, using $e_{-\xi}(x)=e_{-\xi}(x-y)e_{-\xi}(y)$ and the translation
  invariance of the measure (`MeasureTheory.integral\_sub\_right\_eq\_self`), the inner
  integral is $e_{-\xi}(y)f(y)\int e_{-\xi}(z)p_t(z)\,dz=e^{-t|\xi|^2}e_{-\xi}(y)f(y)$ by the
  Fourier coefficients of the kernel. Integrate in $y$. -/
  have h3 := mFourierCoeff_heatKernel (ι := ι) ht ξ
  rw [mFourierCoeff] at h3
  have h2 : ∀ y : UnitAddTorus ι,
      ∫ x, mFourier (-ξ) x * ((heatKernel t (x - y) : ℂ) * (f y : ℂ)) =
        (heatMultiplier t ξ : ℂ) * (mFourier (-ξ) y • (f y : ℂ)) := by
    intro y
    have h4 := integral_sub_right_eq_self (μ := volume) (fun z : UnitAddTorus ι =>
      (mFourier (-ξ) y * (f y : ℂ)) * (mFourier (-ξ) z • (heatKernel t z : ℂ))) y
    have h6 : ∫ z : UnitAddTorus ι,
        (mFourier (-ξ) y * (f y : ℂ)) * (mFourier (-ξ) z • (heatKernel t z : ℂ)) =
        (mFourier (-ξ) y * (f y : ℂ)) * (heatMultiplier t ξ : ℂ) := by
      rw [integral_const_mul, h3]
    rw [smul_eq_mul, mul_comm, ← h6, ← h4]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h5 : mFourier (-ξ) x = mFourier (-ξ) (x - y) * mFourier (-ξ) y := by
      rw [← mFourier_apply_add, sub_add_cancel]
    simp only [smul_eq_mul]
    rw [h5]
    ring
  simp_rw [h1]
  rw [integral_integral_swap hint]
  simp_rw [h2]
  rw [integral_const_mul]

/-- Action on the real characters: `S(t) c_ξ = e^{-t|ξ|²} c_ξ` for `t ≥ 0`. -/
@[blueprint "lem:tm-heat-semigroup-characters"
  (title := /-- Action of the heat semigroup on the characters -/)
  (statement := /-- For $t\ge0$ and $\xi\in\mathbb Z^d$,
    $S(t)c_\xi=e^{-t|\xi|^2}c_\xi$ and $S(t)s_\xi=e^{-t|\xi|^2}s_\xi$; equivalently
    $S(t)e_\xi=e^{-t|\xi|^2}e_\xi$ for the complex characters. -/)]
theorem heatSemigroup_mFourierRe {t : ℝ} (ht : 0 ≤ t) (ξ : ι → ℤ) :
    heatSemigroup ι t (mFourierRe ξ) = heatMultiplier t ξ • mFourierRe ξ := by
  /-- Step 1. For $t=0$ both sides are $c_\xi$. -/
  rcases ht.eq_or_lt with rfl | ht
  · simp
  /-- Step 2. For $t>0$ and $x\in\mathbb T^d$, taking real parts commutes with the integral
  (`ContinuousLinearMap.integral\_comp\_comm` for `Complex.reCLM`; the integrand is continuous,
  hence integrable), so
  $\int p_t(x-y)c_\xi(y)\,dy=\operatorname{Re}\int p_t(x-y)e_\xi(y)\,dy
    =\operatorname{Re}\bigl(e^{-t|\xi|^2}e_\xi(x)\bigr)=e^{-t|\xi|^2}c_\xi(x)$
  by the convolution of the kernel with a character; the multiplier is real. -/
  ext x
  have hint : Integrable fun y : UnitAddTorus ι => (heatKernel t (x - y) : ℂ) * mFourier ξ y :=
    integrable_of_continuous ((Complex.continuous_ofReal.comp
      ((continuous_heatKernel ht).comp (continuous_const.sub continuous_id))).mul
      (mFourier ξ).continuous)
  have h1 : ∫ y, heatKernel t (x - y) * mFourierRe ξ y =
      (∫ y, (heatKernel t (x - y) : ℂ) * mFourier ξ y).re := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul, mFourierRe_apply]
  rw [heatSemigroup_apply ht, h1, integral_heatKernel_sub_mul_mFourier ht, Complex.re_ofReal_mul]
  rfl

/-- Action on the real characters: `S(t) s_ξ = e^{-t|ξ|²} s_ξ` for `t ≥ 0`. -/
@[blueprint "lem:tm-heat-semigroup-characters"
  (statement := /-- (The sine characters.) For $t\ge0$ and $\xi\in\mathbb Z^d$,
    $S(t)s_\xi=e^{-t|\xi|^2}s_\xi$. -/)]
theorem heatSemigroup_mFourierIm {t : ℝ} (ht : 0 ≤ t) (ξ : ι → ℤ) :
    heatSemigroup ι t (mFourierIm ξ) = heatMultiplier t ξ • mFourierIm ξ := by
  /-- As for $c_\xi$, taking imaginary parts (`Complex.imCLM`): for $t=0$ both sides are
  $s_\xi$, and for $t>0$,
  $\int p_t(x-y)s_\xi(y)\,dy=\operatorname{Im}\bigl(e^{-t|\xi|^2}e_\xi(x)\bigr)
    =e^{-t|\xi|^2}s_\xi(x)$. -/
  rcases ht.eq_or_lt with rfl | ht
  · simp
  ext x
  have hint : Integrable fun y : UnitAddTorus ι => (heatKernel t (x - y) : ℂ) * mFourier ξ y :=
    integrable_of_continuous ((Complex.continuous_ofReal.comp
      ((continuous_heatKernel ht).comp (continuous_const.sub continuous_id))).mul
      (mFourier ξ).continuous)
  have h1 : ∫ y, heatKernel t (x - y) * mFourierIm ξ y =
      (∫ y, (heatKernel t (x - y) : ℂ) * mFourier ξ y).im := by
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
    simp only [Complex.imCLM_apply, Complex.im_ofReal_mul, mFourierIm_apply]
  rw [heatSemigroup_apply ht, h1, integral_heatKernel_sub_mul_mFourier ht, Complex.im_ofReal_mul]
  rfl

/-- For every real `t`, `S(t)` acts on `c_ξ` by the scalar `e^{-max(t,0)|ξ|²}`. -/
theorem heatSemigroup_mFourierRe_max (t : ℝ) (ξ : ι → ℤ) :
    heatSemigroup ι t (mFourierRe ξ) = heatMultiplier (max t 0) ξ • mFourierRe ξ := by
  rcases le_or_gt t 0 with ht | ht
  · rw [heatSemigroup_of_nonpos ht, max_eq_right ht]
    simp
  · rw [max_eq_left ht.le, heatSemigroup_mFourierRe ht.le]

/-- For every real `t`, `S(t)` acts on `s_ξ` by the scalar `e^{-max(t,0)|ξ|²}`. -/
theorem heatSemigroup_mFourierIm_max (t : ℝ) (ξ : ι → ℤ) :
    heatSemigroup ι t (mFourierIm ξ) = heatMultiplier (max t 0) ξ • mFourierIm ξ := by
  rcases le_or_gt t 0 with ht | ht
  · rw [heatSemigroup_of_nonpos ht, max_eq_right ht]
    simp
  · rw [max_eq_left ht.le, heatSemigroup_mFourierIm ht.le]

/-- The scalar `e^{-max(t,0)|ξ|²}` is continuous in `t`. -/
theorem continuous_heatMultiplier_max (ξ : ι → ℤ) :
    Continuous fun t : ℝ => heatMultiplier (max t 0) ξ := by
  unfold heatMultiplier
  fun_prop

/-- **Strong continuity**: for every `f`, `t ↦ S(t) f` is continuous on `ℝ` for the sup norm
(in particular on `[0, ∞)`, and at `t = 0`: `S(t) f → f` uniformly as `t ↓ 0`). -/
@[blueprint "lem:tm-heat-semigroup-strongly-continuous"
  (title := /-- Strong continuity of the heat semigroup -/)
  (statement := /-- For every $f\in C(\mathbb T^d,\mathbb R)$ the map $t\mapsto S(t)f$ is
    continuous from $[0,\infty)$ to $C(\mathbb T^d,\mathbb R)$ with the sup norm; in
    particular $\|S(t)f-f\|_\infty\to0$ as $t\downarrow0$. (In Lean: continuous on
    $\mathbb R$, with $S(t)=\mathrm{id}$ for $t\le0$.) -/)]
theorem continuous_heatSemigroup_apply (f : C(UnitAddTorus ι, ℝ)) :
    Continuous fun t : ℝ => heatSemigroup ι t f := by
  /-- Step 1 (trigonometric polynomials). For a real character $e\in\{c_\xi,s_\xi\}$ and every
  real $t$, $S(t)e=e^{-\max(t,0)|\xi|^2}e$ (for $t\le0$, $S(t)=\mathrm{id}$), which is
  continuous in $t$. By linearity $t\mapsto S(t)p$ is continuous for every $p$ in the real
  span of the characters (`Submodule.span\_induction`). -/
  have hspan : ∀ p ∈ Submodule.span ℝ (Set.range (mFourierRe (ι := ι)) ∪ Set.range mFourierIm),
      Continuous fun t : ℝ => heatSemigroup ι t p := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      rcases hp with ⟨ξ, rfl⟩ | ⟨ξ, rfl⟩
      · simp_rw [heatSemigroup_mFourierRe_max]
        exact (continuous_heatMultiplier_max ξ).smul continuous_const
      · simp_rw [heatSemigroup_mFourierIm_max]
        exact (continuous_heatMultiplier_max ξ).smul continuous_const
    | zero =>
      simp_rw [map_zero]
      exact continuous_const
    | add p q _ _ hp hq =>
      simp_rw [map_add]
      exact hp.add hq
    | smul c p _ hp =>
      simp_rw [map_smul]
      exact hp.const_smul c
  /-- Step 2 (density). The span is dense and $\|S(t)\|\le1$ for every $t$, so for $p$ in the
  span with $\|f-p\|<\varepsilon$, $\sup_t\|S(t)f-S(t)p\|\le\|f-p\|<\varepsilon$:
  $t\mapsto S(t)f$ is a uniform limit of continuous functions, hence continuous
  (`continuous\_of\_uniform\_approx\_of\_continuous`). -/
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨p, hp, hfp⟩ := Metric.mem_closure_iff.1 (dense_span_mFourierRe_mFourierIm f) ε hε
  refine ⟨fun t => heatSemigroup ι t p, hspan p hp, fun t => hεu ?_⟩
  rw [dist_eq_norm, ← map_sub]
  exact (norm_heatSemigroup_apply_le t _).trans_lt (by rwa [← dist_eq_norm])

/-- **Joint continuity**: `(t, f) ↦ S(t) f` is continuous on `ℝ × C(𝕋^d)`. -/
@[blueprint "lem:tm-heat-semigroup-jointly-continuous"
  (title := /-- Joint continuity of the heat semigroup -/)
  (statement := /-- The map $(t,f)\mapsto S(t)f$ is continuous from
    $[0,\infty)\times C(\mathbb T^d,\mathbb R)$ to $C(\mathbb T^d,\mathbb R)$. -/)]
theorem continuous_heatSemigroup_uncurry :
    Continuous fun p : ℝ × C(UnitAddTorus ι, ℝ) => heatSemigroup ι p.1 p.2 := by
  /-- Step 1. Fix $(t_0,f_0)$. Since $\|S(t)\|\le1$,
  $\|S(t)f-S(t_0)f_0\|\le\|S(t)(f-f_0)\|+\|S(t)f_0-S(t_0)f_0\|
    \le\|f-f_0\|+\|S(t)f_0-S(t_0)f_0\|$. -/
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, f₀⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hbound : ∀ p : ℝ × C(UnitAddTorus ι, ℝ),
      dist (heatSemigroup ι p.1 p.2) (heatSemigroup ι t₀ f₀) ≤
        dist p.2 f₀ + dist (heatSemigroup ι p.1 f₀) (heatSemigroup ι t₀ f₀) := by
    intro p
    refine (dist_triangle _ (heatSemigroup ι p.1 f₀) _).trans (add_le_add ?_ le_rfl)
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact norm_heatSemigroup_apply_le _ _
  /-- Step 2. The right-hand side is a continuous function of $(t,f)$ by strong continuity,
  and it vanishes at $(t_0,f_0)$; conclude by comparison (`squeeze\_zero`). -/
  have hc : Continuous fun p : ℝ × C(UnitAddTorus ι, ℝ) =>
      dist p.2 f₀ + dist (heatSemigroup ι p.1 f₀) (heatSemigroup ι t₀ f₀) :=
    (continuous_snd.dist continuous_const).add
      (((continuous_heatSemigroup_apply f₀).comp continuous_fst).dist continuous_const)
  have hlim : Filter.Tendsto (fun p : ℝ × C(UnitAddTorus ι, ℝ) =>
      dist p.2 f₀ + dist (heatSemigroup ι p.1 f₀) (heatSemigroup ι t₀ f₀))
      (nhds (t₀, f₀)) (nhds 0) := by
    have h := hc.tendsto (t₀, f₀)
    simpa using h
  exact squeeze_zero (fun p => dist_nonneg) hbound hlim

/-- **Semigroup law** (not used by the paper's proofs): `S(s + t) = S(s) S(t)` for
`s, t ≥ 0`. -/
@[blueprint "lem:tm-heat-semigroup-law"
  (title := /-- Semigroup law -/)
  (statement := /-- For $s,t\ge0$, $S(s+t)=S(s)S(t)$. -/)]
theorem heatSemigroup_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    heatSemigroup ι (s + t) = (heatSemigroup ι s).comp (heatSemigroup ι t) := by
  /-- Both sides are continuous linear maps that agree on the real characters, where they act
  by $e^{-(s+t)|\xi|^2}=e^{-s|\xi|^2}e^{-t|\xi|^2}$; the characters span a dense subspace
  (`ContinuousLinearMap.ext\_on` with the density of the span). -/
  refine ContinuousLinearMap.ext_on dense_span_mFourierRe_mFourierIm ?_
  rintro p (⟨ξ, rfl⟩ | ⟨ξ, rfl⟩)
  · rw [ContinuousLinearMap.comp_apply, heatSemigroup_mFourierRe ht, map_smul,
      heatSemigroup_mFourierRe hs, heatSemigroup_mFourierRe (add_nonneg hs ht),
      heatMultiplier_add, smul_smul, mul_comm]
  · rw [ContinuousLinearMap.comp_apply, heatSemigroup_mFourierIm ht, map_smul,
      heatSemigroup_mFourierIm hs, heatSemigroup_mFourierIm (add_nonneg hs ht),
      heatMultiplier_add, smul_smul, mul_comm]

/-- **Positivity**: `S(t)` maps nonnegative functions to nonnegative functions. -/
@[blueprint "lem:tm-heat-semigroup-positive"
  (title := /-- Positivity of the heat semigroup -/)
  (statement := /-- If $f\ge0$ then $S(t)f\ge0$, for every $t\ge0$. -/)]
theorem heatSemigroup_nonneg (t : ℝ) {f : C(UnitAddTorus ι, ℝ)} (hf : ∀ x, 0 ≤ f x)
    (x : UnitAddTorus ι) : 0 ≤ heatSemigroup ι t f x := by
  /-- For $t\le0$ the operator is the identity; for $t>0$ the integrand $p_t(x-y)f(y)$ is
  nonnegative (`integral\_nonneg`). -/
  rcases le_or_gt t 0 with ht | ht
  · rw [heatSemigroup_of_nonpos ht]
    exact hf x
  · rw [heatSemigroup_apply ht]
    exact integral_nonneg fun y => mul_nonneg (heatKernel_nonneg ht _) (hf y)

/-- `S(t)` fixes the constants. -/
@[blueprint "lem:tm-heat-semigroup-const"
  (statement := /-- For every $t\ge0$ and $c\in\mathbb R$, $S(t)c=c$. -/)]
theorem heatSemigroup_const (t : ℝ) (c : ℝ) :
    heatSemigroup ι t (ContinuousMap.const _ c) = ContinuousMap.const _ c := by
  /-- For $t\le0$ the operator is the identity. For $t>0$, $\int p_t(x-y)c\,dy=c$ because the
  kernel has integral $1$ (`integral\_mul\_const`). -/
  rcases le_or_gt t 0 with ht | ht
  · rw [heatSemigroup_of_nonpos ht]
    rfl
  · ext x
    rw [heatSemigroup_apply ht]
    simp only [ContinuousMap.const_apply]
    rw [integral_mul_const, integral_heatKernel_sub ht, one_mul]

end UnitAddTorus
