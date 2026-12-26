import Mathlib
import Architect
import NeuralOperator.ToMathlib.TorusHeatKernel
import NeuralOperator.ToMathlib.TorusHolder

/-!
# Sobolev balls of continuous functions on the unit torus

General material (a candidate for Mathlib, which has no Sobolev space on the torus): the
Sobolev ball `{f : ‖f‖_{H^s} ≤ R₀}` of real continuous functions on the unit torus
`UnitAddTorus ι = (ℝ / ℤ)^ι`, for `s > d / 2` (`d = Fintype.card ι`), as a subset of
`C(UnitAddTorus ι, ℝ)` with the sup norm, and the Sobolev embeddings into the bounded, the
Hölder and (compactly) the continuous functions. It imports Mathlib, the heat-semigroup module
(for the summability of products over `ℤ^ι` and for the multiplier form of the heat semigroup)
and the Hölder module.

## Normalization

The paper works on `ℝ^d / (2πℤ)^d` with the orthonormal characters
`e_ξ(x) = (2π)^{-d/2} e^{i ξ·x}` and the coefficients `f̂(ξ) = ⟨f, e_ξ⟩`; it takes the initial
data in `U_0 = {u_0 ∈ H^{s_0}(𝕋^d) : ‖u_0‖_{H^{s_0}} ≤ R_0}`, `s_0 > d / 2`, and does not write
out the norm. With the standard definition `‖f‖²_{H^s} = ∑_ξ (1 + |ξ|²)^s |⟨f, e_ξ⟩|²` and the
coordinates `y = x / (2π)` of the unit torus, `⟨f, e_ξ⟩ = (2π)^{d/2} c_ξ`, where
`c_ξ = ∫ f(2πy) e^{-2πi ξ·y} dy` is Mathlib's `mFourierCoeff` for the Haar probability measure.
Hence

  `‖f‖_{H^s}` (paper) `= (2π)^{d/2} (∑_ξ (1 + |ξ|²)^s |c_ξ|²)^{1/2}`,

and the paper's ball of radius `R_0` is `sobolevBall s ((2π)^{-d/2} R_0)` of this file. The
weight `(1 + |ξ|²)^s` is the same in both coordinates (as the heat multiplier `e^{-t|ξ|²}` of
the heat-semigroup module): `|ξ|²` is the eigenvalue of the paper's `-Δ` on `e_ξ`. Any other
standard definition of the `H^s` norm is equivalent to this one, and the constants of the
embeddings below absorb the change. The Hölder seminorm is the one of the unit torus (see the
Hölder module): a seminorm of the paper's torus changes by the factor `(2π)^γ`.

## Encoding

* `sobolevWeight s ξ = (1 + |ξ|²)^s` (a real power of a number `≥ 1`: no junk value).
* The Fourier coefficients of `f : C(UnitAddTorus ι, ℝ)` are Mathlib's
  `mFourierCoeff (fun x => (f x : ℂ)) ξ` (the complexified function), as in the heat-semigroup
  and the Fejér modules.
* `sobolevEnergy s f : ℝ≥0∞` is `∑_ξ (1 + |ξ|²)^s |c_ξ|²`, the square of the `H^s` norm, **as an
  extended nonnegative number**: it is `∞` exactly when the series diverges, so that no junk
  value of a real `tsum` can make a function of infinite norm a member of a ball.
* `sobolevBall s R₀ = {f | 0 ≤ R₀ ∧ sobolevEnergy s f ≤ R₀²}`: this is `‖f‖_{H^s} ≤ R₀`, the
  empty set for `R₀ < 0`. `mem_sobolevBall_iff` is the real form (summability and a bound of
  the real sum). The elements are continuous functions: for `s > d / 2` every element of
  `H^s(𝕋^d)` has a continuous representative, so that nothing is lost.
* `sobolevSupConst ι s = (∑_ξ (1 + |ξ|²)^{-s})^{1/2}` and
  `sobolevHolderConst ι s γ = 2 (π √d)^γ sobolevSupConst ι (s - γ)` are the constants of the
  embeddings (the junk value `0` of a divergent sum cannot occur under the hypotheses
  `s > d / 2`, `s - γ > d / 2` of the statements).

## Main statements

* `summable_sobolevWeight_neg`: `∑_{ξ ∈ ℤ^d} (1 + |ξ|²)^{-σ} < ∞` for `σ > d / 2`;
* `summable_norm_mFourierCoeff_of_mem_sobolevBall`, `hasSum_mFourier_of_mem_sobolevBall`:
  absolute summability of the Fourier coefficients and convergence of the Fourier series;
* `norm_le_of_mem_sobolevBall`: `‖f‖_∞ ≤ sobolevSupConst ι s * R₀` (`H^s ⊂ C`);
* `isHolder_of_mem_sobolevBall`: `[f]_{C^{0,γ}} ≤ sobolevHolderConst ι s γ * R₀` for
  `0 < γ ≤ 1`, `γ < s - d / 2` (`H^s ⊂ C^{0,γ}`);
* `isClosed_sobolevBall`, `isCompact_sobolevBall`: the ball is compact in `C(𝕋^d)` for
  `s > d / 2` (the compact embedding, by Arzelà-Ascoli);
* `convex_sobolevBall`, `neg_mem_sobolevBall`, `zero_mem_sobolevBall`, `sobolevBall_mono`,
  `sobolevBall_anti`;
* checks of the definitions: `sobolevEnergy_zero` (Parseval: the order `0` is `L²` of the Haar
  probability measure), `sobolevEnergy_const`, `const_mem_sobolevBall` (the balls of positive
  radius contain nonzero functions);
* `sobolevEnergy_le_of_norm_mFourierCoeff_le`, `heatSemigroup_mem_sobolevBall`: Fourier
  multipliers of modulus `≤ 1`, in particular the heat semigroup, map the ball into itself.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

/-- In this file the measure on `ℝ / ℤ` is normalised to have total mass 1, as in
`Mathlib.Analysis.Fourier.AddCircleMulti`. (The local instances have explicit names: an
anonymous `local instance` gets a generated name that depends on the imports only, and two
modules with the same imports would then declare the same constant.) -/
local instance UnitAddTorus.Sobolev.instMeasureSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

/-- The measure on `ℝ / ℤ` is a Haar measure. -/
local instance UnitAddTorus.Sobolev.instIsAddHaarMeasure :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- The measure on `ℝ / ℤ` is a probability measure. -/
local instance UnitAddTorus.Sobolev.instIsProbabilityMeasure :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace UnitAddTorus

variable {ι : Type*} [Fintype ι]

/-! ### The Sobolev weight -/

/-- The Sobolev weight `(1 + |ξ|²)^s` at the frequency `ξ ∈ ℤ^ι`. -/
@[blueprint "def:torus-sobolev-weight"
  (title := /-- Sobolev weight -/)
  (statement := /-- For $s\in\mathbb R$ and $\xi\in\mathbb Z^d$ the Sobolev weight is
    $\langle\xi\rangle^{2s}:=(1+|\xi|^2)^s$, $|\xi|^2=\sum_i\xi_i^2$. -/)]
def sobolevWeight (s : ℝ) (ξ : ι → ℤ) : ℝ :=
  (1 + ∑ i, (ξ i : ℝ) ^ 2) ^ s

/-- The base `1 + |ξ|²` of the Sobolev weight is at least `1`. -/
theorem one_le_one_add_sum_sq (ξ : ι → ℤ) : 1 ≤ 1 + ∑ i, (ξ i : ℝ) ^ 2 :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem sobolevWeight_pos (s : ℝ) (ξ : ι → ℤ) : 0 < sobolevWeight s ξ :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (one_le_one_add_sum_sq ξ)) s

theorem sobolevWeight_nonneg (s : ℝ) (ξ : ι → ℤ) : 0 ≤ sobolevWeight s ξ :=
  (sobolevWeight_pos s ξ).le

@[simp]
theorem sobolevWeight_zero (ξ : ι → ℤ) : sobolevWeight 0 ξ = 1 := by
  simp [sobolevWeight]

theorem sobolevWeight_add (s t : ℝ) (ξ : ι → ℤ) :
    sobolevWeight (s + t) ξ = sobolevWeight s ξ * sobolevWeight t ξ :=
  Real.rpow_add (lt_of_lt_of_le one_pos (one_le_one_add_sum_sq ξ)) s t

theorem sobolevWeight_sq (s : ℝ) (ξ : ι → ℤ) :
    sobolevWeight s ξ ^ 2 = sobolevWeight (2 * s) ξ := by
  rw [two_mul, sobolevWeight_add, sq]

/-- The Sobolev weight is nondecreasing in the order `s`. -/
theorem sobolevWeight_le_sobolevWeight {s t : ℝ} (hst : s ≤ t) (ξ : ι → ℤ) :
    sobolevWeight s ξ ≤ sobolevWeight t ξ :=
  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_sum_sq ξ) hst

theorem one_le_sobolevWeight {s : ℝ} (hs : 0 ≤ s) (ξ : ι → ℤ) : 1 ≤ sobolevWeight s ξ :=
  Real.one_le_rpow (one_le_one_add_sum_sq ξ) hs

/-- `∑_{n ∈ ℤ} (1 + n²)^{-p} < ∞` for `p > 1 / 2`. -/
@[blueprint "lem:torus-sobolev-weight-summable-one"
  (title := /-- Summability in one variable -/)
  (statement := /-- For $p>1/2$, $\sum_{n\in\mathbb Z}(1+n^2)^{-p}<\infty$. -/)]
theorem summable_one_add_int_sq_rpow_neg {p : ℝ} (hp : 1 / 2 < p) :
    Summable fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ (-p) := by
  /-- For $n\ne0$, $(1+n^2)^{-p}\le(n^2)^{-p}=|n|^{-2p}$ because the exponent is negative, and
  $\sum_{n\in\mathbb Z}|n|^{-2p}<\infty$ for $2p>1$ (Mathlib:
  `Real.summable\_abs\_int\_rpow`); the single term $n=0$ does not matter
  (`Summable.of\_norm\_bounded\_eventually`). -/
  have h2p : 1 < 2 * p := by linarith
  refine Summable.of_norm_bounded_eventually (Real.summable_abs_int_rpow h2p) ?_
  have hfin : ({0} : Set ℤ).Finite := Set.finite_singleton 0
  filter_upwards [hfin.compl_mem_cofinite] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h
    exact hn (by simpa using h)
  have hpos : 0 < (n : ℝ) ^ 2 := by positivity
  have h1 : |(n : ℝ)| ^ (-(2 * p)) = ((n : ℝ) ^ 2) ^ (-p) := by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    push_cast
    ring
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), h1]
  exact Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)

/-- `∑_{ξ ∈ ℤ^d} (1 + |ξ|²)^{-σ} < ∞` for `σ > d / 2`. -/
@[blueprint "lem:torus-sobolev-weight-summable"
  (title := /-- Summability of the negative Sobolev weights -/)
  (statement := /-- For $\sigma>d/2$,
    \[
      \sum_{\xi\in\mathbb Z^d}(1+|\xi|^2)^{-\sigma}<\infty .
    \] -/)]
theorem summable_sobolevWeight_neg {σ : ℝ} (hσ : (Fintype.card ι : ℝ) / 2 < σ) :
    Summable fun ξ : ι → ℤ => sobolevWeight (-σ) ξ := by
  /-- Step 1. If $d=0$ the index set $\mathbb Z^0$ is a single point and there is nothing to
  prove. -/
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Summable.of_finite
  /-- Step 2. Let $d\ge1$ and $p:=\sigma/d>1/2$. Each factor satisfies
  $1+\xi_i^2\le1+|\xi|^2$, so $\prod_i(1+\xi_i^2)\le(1+|\xi|^2)^d$ and, the exponent $-p$ being
  negative,
  $(1+|\xi|^2)^{-\sigma}=\bigl((1+|\xi|^2)^d\bigr)^{-p}\le\prod_i(1+\xi_i^2)^{-p}$. -/
  have hd : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  set p : ℝ := σ / Fintype.card ι with hp
  have hp2 : 1 / 2 < p := by
    rw [hp, lt_div_iff₀ hd]
    linarith
  have hbound : ∀ ξ : ι → ℤ,
      sobolevWeight (-σ) ξ ≤ ∏ i, (1 + (ξ i : ℝ) ^ 2) ^ (-p) := by
    intro ξ
    have h1 : ∏ i, (1 + (ξ i : ℝ) ^ 2) ≤ (1 + ∑ i, (ξ i : ℝ) ^ 2) ^ Fintype.card ι := by
      rw [← Finset.card_univ, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
      have := Finset.single_le_sum (f := fun i => (ξ i : ℝ) ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
      linarith
    have h2 : 0 < ∏ i, (1 + (ξ i : ℝ) ^ 2) := Finset.prod_pos fun i _ => by positivity
    have h3 : sobolevWeight (-σ) ξ = ((1 + ∑ i, (ξ i : ℝ) ^ 2) ^ Fintype.card ι) ^ (-p) := by
      rw [sobolevWeight, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      rw [hp]
      field_simp
    rw [h3, Real.finsetProd_rpow _ _ fun i _ => by positivity]
    exact Real.rpow_le_rpow_of_nonpos h2 h1 (by linarith)
  /-- Step 3. The family $n\mapsto(1+n^2)^{-p}$ is summable over $\mathbb Z$ since $p>1/2$
  (previous lemma), hence the product family $\xi\mapsto\prod_i(1+\xi_i^2)^{-p}$ is summable
  over $\mathbb Z^d$ (`summable\_prod\_apply\_of\_nonneg`); conclude by comparison. -/
  exact Summable.of_nonneg_of_le (fun ξ => sobolevWeight_nonneg _ ξ) hbound
    (summable_prod_apply_of_nonneg (a := fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ (-p))
      (fun n => Real.rpow_nonneg (by positivity) _) (summable_one_add_int_sq_rpow_neg hp2))

/-! ### Fourier coefficients of a real continuous function -/

/-- The characters have modulus one at every point. -/
theorem norm_mFourier_apply (ξ : ι → ℤ) (x : UnitAddTorus ι) : ‖mFourier ξ x‖ = 1 := by
  simp only [mFourier, AddCircle.fourier_apply, ContinuousMap.coe_mk, norm_prod, Circle.norm_coe,
    Finset.prod_const_one]

/-- The Fourier coefficients are `1`-Lipschitz in the function, for the sup norm. -/
@[blueprint "lem:torus-sobolev-coeff-lipschitz"
  (title := /-- The Fourier coefficients are continuous in the function -/)
  (statement := /-- For $f,g\in C(\mathbb T^d,\mathbb R)$ and $\xi\in\mathbb Z^d$,
    $|\widehat f(\xi)-\widehat g(\xi)|\le\|f-g\|_\infty$, where
    $\widehat f(\xi)=\int_{\mathbb T^d}f(x)e^{-2\pi i\xi\cdot x}\,dx$ (unit torus, Haar
    probability measure). In particular $f\mapsto\widehat f(\xi)$ is continuous on
    $C(\mathbb T^d,\mathbb R)$ and $|\widehat f(\xi)|\le\|f\|_\infty$. -/)]
theorem norm_mFourierCoeff_sub_le (f g : C(UnitAddTorus ι, ℝ)) (ξ : ι → ℤ) :
    ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ -
      mFourierCoeff (fun x : UnitAddTorus ι => (g x : ℂ)) ξ‖ ≤ ‖f - g‖ := by
  /-- The difference is $\int e_{-\xi}(x)\,(f(x)-g(x))\,dx$ (`integral\_sub`; continuous
  functions on the compact torus are integrable); the integrand has modulus
  $|f(x)-g(x)|\le\|f-g\|_\infty$ and the measure has total mass $1$
  (`norm\_integral\_le\_of\_norm\_le\_const`). -/
  have hf : Integrable fun x : UnitAddTorus ι => mFourier (-ξ) x • (f x : ℂ) :=
    integrable_of_continuous
      ((mFourier (-ξ)).continuous.smul (Complex.continuous_ofReal.comp f.continuous))
  have hg : Integrable fun x : UnitAddTorus ι => mFourier (-ξ) x • (g x : ℂ) :=
    integrable_of_continuous
      ((mFourier (-ξ)).continuous.smul (Complex.continuous_ofReal.comp g.continuous))
  rw [mFourierCoeff, mFourierCoeff, ← integral_sub hf hg]
  refine (norm_integral_le_of_norm_le_const (C := ‖f - g‖) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [← smul_sub, norm_smul, norm_mFourier_apply, one_mul, ← Complex.ofReal_sub,
      Complex.norm_real]
    exact (f - g).norm_coe_le_norm x
  · simp

/-- `|f̂(ξ)| ≤ ‖f‖_∞`. -/
theorem norm_mFourierCoeff_le (f : C(UnitAddTorus ι, ℝ)) (ξ : ι → ℤ) :
    ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖ ≤ ‖f‖ := by
  have h := norm_mFourierCoeff_sub_le f 0 ξ
  have h0 : mFourierCoeff (fun x : UnitAddTorus ι => (((0 : C(UnitAddTorus ι, ℝ)) x : ℝ) : ℂ)) ξ
      = 0 := by
    simp [mFourierCoeff]
  rwa [h0, sub_zero, sub_zero] at h

/-- The Fourier coefficient at a fixed frequency is a continuous function of `f`. -/
theorem continuous_mFourierCoeff (ξ : ι → ℤ) :
    Continuous fun f : C(UnitAddTorus ι, ℝ) =>
      mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  exact norm_mFourierCoeff_sub_le f g ξ

/-- The Fourier coefficients of a real linear combination. -/
theorem mFourierCoeff_add_smul (a b : ℝ) (f g : C(UnitAddTorus ι, ℝ)) (ξ : ι → ℤ) :
    mFourierCoeff (fun x : UnitAddTorus ι => ((a • f + b • g) x : ℂ)) ξ =
      (a : ℂ) * mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ +
        (b : ℂ) * mFourierCoeff (fun x : UnitAddTorus ι => (g x : ℂ)) ξ := by
  have hf : Integrable fun x : UnitAddTorus ι => (a : ℂ) * (mFourier (-ξ) x • (f x : ℂ)) :=
    integrable_of_continuous (continuous_const.mul
      ((mFourier (-ξ)).continuous.smul (Complex.continuous_ofReal.comp f.continuous)))
  have hg : Integrable fun x : UnitAddTorus ι => (b : ℂ) * (mFourier (-ξ) x • (g x : ℂ)) :=
    integrable_of_continuous (continuous_const.mul
      ((mFourier (-ξ)).continuous.smul (Complex.continuous_ofReal.comp g.continuous)))
  rw [mFourierCoeff, mFourierCoeff, mFourierCoeff, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hf hg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [add_apply, smul_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_mul]
  ring

/-! ### The Sobolev energy and the Sobolev ball -/

/-- The Sobolev energy `∑_ξ (1 + |ξ|²)^s |f̂(ξ)|²` (the square of the `H^s` norm) of a real
continuous function on the unit torus, as an extended nonnegative number: `∞` if the series
diverges. -/
@[blueprint "def:torus-sobolev-energy"
  (title := /-- Sobolev energy -/)
  (statement := /-- For $s\in\mathbb R$ and $f\in C(\mathbb T^d,\mathbb R)$ (unit torus
    $(\mathbb R/\mathbb Z)^d$) the Sobolev energy is
    \[
      \|f\|_{H^s}^2:=\sum_{\xi\in\mathbb Z^d}(1+|\xi|^2)^s|\widehat f(\xi)|^2\in[0,\infty],
      \qquad\widehat f(\xi)=\int_{\mathbb T^d}f(x)e^{-2\pi i\xi\cdot x}\,dx .
    \]
    For the paper's torus $\mathbb R^d/(2\pi\mathbb Z)^d$ with the orthonormal characters
    $e_\xi(x)=(2\pi)^{-d/2}e^{i\xi\cdot x}$ and
    $\|f\|_{H^s}^2=\sum_\xi(1+|\xi|^2)^s|\langle f,e_\xi\rangle|^2$, the paper's energy is
    $(2\pi)^d$ times this one, in the coordinates $y=x/(2\pi)$.
    \emph{Formalization.} The value is an extended nonnegative number (a sum in
    $[0,\infty]$), so that a divergent series has the value $\infty$. -/)]
def sobolevEnergy (s : ℝ) (f : C(UnitAddTorus ι, ℝ)) : ℝ≥0∞ :=
  ∑' ξ : ι → ℤ, ENNReal.ofReal
    (sobolevWeight s ξ * ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖ ^ 2)

/-- The Sobolev ball `{f ∈ C(𝕋^d) : ‖f‖_{H^s} ≤ R₀}` (empty for `R₀ < 0`). -/
@[blueprint "def:torus-sobolev-ball"
  (title := /-- Sobolev ball -/)
  (statement := /-- For $s,R_0\in\mathbb R$ the Sobolev ball is
    \[
      \{f\in C(\mathbb T^d,\mathbb R):\|f\|_{H^s}\le R_0\}
      =\Bigl\{f:\ R_0\ge0,\ \sum_{\xi\in\mathbb Z^d}(1+|\xi|^2)^s|\widehat f(\xi)|^2\le R_0^2
        \Bigr\}.
    \]
    It is the set $U_0=\{u_0\in H^{s_0}(\mathbb T^d):\|u_0\|_{H^{s_0}}\le R_0\}$ of the paper
    for $s=s_0>d/2$ (every element of $H^{s_0}$ then has a continuous representative), with the
    radius $(2\pi)^{-d/2}R_0$ in the normalization of the unit torus.
    \emph{Formalization.} The sum is taken in $[0,\infty]$; the set is empty for $R_0<0$. -/)]
def sobolevBall (s R₀ : ℝ) : Set C(UnitAddTorus ι, ℝ) :=
  {f | 0 ≤ R₀ ∧ sobolevEnergy s f ≤ ENNReal.ofReal (R₀ ^ 2)}

/-- The real form of a bound of the Sobolev energy: the series converges and its sum is
bounded. -/
theorem sobolevEnergy_le_ofReal_iff {s c : ℝ} (hc : 0 ≤ c) {f : C(UnitAddTorus ι, ℝ)} :
    sobolevEnergy s f ≤ ENNReal.ofReal c ↔
      (Summable fun ξ : ι → ℤ =>
        sobolevWeight s ξ * ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖ ^ 2) ∧
      ∑' ξ : ι → ℤ,
        sobolevWeight s ξ * ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖ ^ 2 ≤ c := by
  have hnn : ∀ ξ : ι → ℤ,
      0 ≤ sobolevWeight s ξ * ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖ ^ 2 :=
    fun ξ => mul_nonneg (sobolevWeight_nonneg s ξ) (sq_nonneg _)
  constructor
  · intro h
    have hsum : Summable fun ξ : ι → ℤ =>
        sobolevWeight s ξ * ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖ ^ 2 := by
      have h1 := ENNReal.summable_toReal (lt_of_le_of_lt h ENNReal.ofReal_lt_top).ne
      refine h1.congr fun ξ => ?_
      rw [ENNReal.toReal_ofReal (hnn ξ)]
    refine ⟨hsum, ?_⟩
    rw [sobolevEnergy, ← ENNReal.ofReal_tsum_of_nonneg hnn hsum] at h
    exact (ENNReal.ofReal_le_ofReal_iff hc).1 h
  · rintro ⟨hsum, hle⟩
    rw [sobolevEnergy, ← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    exact ENNReal.ofReal_le_ofReal hle

/-- Membership in the Sobolev ball in real terms: `R₀ ≥ 0`, the series
`∑_ξ (1 + |ξ|²)^s |f̂(ξ)|²` converges, and its sum is at most `R₀²`. -/
@[blueprint "lem:torus-sobolev-ball-mem"
  (title := /-- Membership in the Sobolev ball -/)
  (statement := /-- A function $f\in C(\mathbb T^d,\mathbb R)$ belongs to the Sobolev ball of
    order $s$ and radius $R_0$ if and only if $R_0\ge0$, the series
    $\sum_{\xi}(1+|\xi|^2)^s|\widehat f(\xi)|^2$ of real numbers converges, and its sum is at
    most $R_0^2$. -/)]
theorem mem_sobolevBall_iff {s R₀ : ℝ} {f : C(UnitAddTorus ι, ℝ)} :
    f ∈ sobolevBall s R₀ ↔ 0 ≤ R₀ ∧
      (Summable fun ξ : ι → ℤ =>
        sobolevWeight s ξ * ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖ ^ 2) ∧
      ∑' ξ : ι → ℤ,
        sobolevWeight s ξ * ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖ ^ 2
          ≤ R₀ ^ 2 := by
  /-- A sum of nonnegative reals taken in $[0,\infty]$ is finite if and only if the real series
  converges, and then both sums agree (`ENNReal.summable\_toReal`,
  `ENNReal.ofReal\_tsum\_of\_nonneg`). -/
  rw [sobolevBall, Set.mem_ofPred_eq, sobolevEnergy_le_ofReal_iff (sq_nonneg R₀)]

theorem nonneg_of_mem_sobolevBall {s R₀ : ℝ} {f : C(UnitAddTorus ι, ℝ)}
    (hf : f ∈ sobolevBall s R₀) : 0 ≤ R₀ :=
  hf.1

/-- The zero function belongs to every Sobolev ball of nonnegative radius. -/
theorem zero_mem_sobolevBall (s : ℝ) {R₀ : ℝ} (hR : 0 ≤ R₀) :
    (0 : C(UnitAddTorus ι, ℝ)) ∈ sobolevBall (ι := ι) s R₀ := by
  refine ⟨hR, ?_⟩
  have h0 : ∀ ξ : ι → ℤ, mFourierCoeff (fun _ : UnitAddTorus ι => (0 : ℂ)) ξ = 0 :=
    fun ξ => by simp [mFourierCoeff]
  simp [sobolevEnergy, h0]

/-- The Sobolev ball is nondecreasing in the radius. -/
@[blueprint "lem:torus-sobolev-ball-mono"
  (title := /-- Monotonicity in the radius -/)
  (statement := /-- For $R_0\le R_1$ the Sobolev ball of order $s$ and radius $R_0$ is
    contained in the one of radius $R_1$. -/)]
theorem sobolevBall_mono (s : ℝ) {R₀ R₁ : ℝ} (h : R₀ ≤ R₁) :
    sobolevBall (ι := ι) s R₀ ⊆ sobolevBall s R₁ := fun _ hf =>
  ⟨hf.1.trans h, hf.2.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hf.1 h 2))⟩

/-- The Sobolev energy is nondecreasing in the order `s`. -/
theorem sobolevEnergy_mono {s t : ℝ} (hst : s ≤ t) (f : C(UnitAddTorus ι, ℝ)) :
    sobolevEnergy s f ≤ sobolevEnergy t f :=
  tsum_le_tsum fun ξ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (sobolevWeight_le_sobolevWeight hst ξ) (sq_nonneg _))

/-- The Sobolev ball is nonincreasing in the order `s`. -/
@[blueprint "lem:torus-sobolev-ball-anti"
  (title := /-- Monotonicity in the order -/)
  (statement := /-- For $s\le t$, $\|f\|_{H^s}\le\|f\|_{H^t}$ (the weights
    $(1+|\xi|^2)^s$ are nondecreasing in $s$); hence the Sobolev ball of order $t$ and radius
    $R_0$ is contained in the one of order $s$ and the same radius. -/)]
theorem sobolevBall_anti {s t : ℝ} (hst : s ≤ t) (R₀ : ℝ) :
    sobolevBall (ι := ι) t R₀ ⊆ sobolevBall s R₀ := fun f hf =>
  ⟨hf.1, (sobolevEnergy_mono hst f).trans hf.2⟩

/-- A function whose Fourier coefficients are dominated in modulus by those of `f` has a
smaller Sobolev energy: Fourier multipliers of modulus at most one do not increase the
energy. -/
@[blueprint "lem:torus-sobolev-multiplier"
  (title := /-- Multipliers of modulus at most one -/)
  (statement := /-- If $f,g\in C(\mathbb T^d,\mathbb R)$ satisfy
    $|\widehat g(\xi)|\le|\widehat f(\xi)|$ for all $\xi\in\mathbb Z^d$, then
    $\|g\|_{H^s}\le\|f\|_{H^s}$ for every $s$; in particular $g$ belongs to every Sobolev ball
    that contains $f$. -/)]
theorem sobolevEnergy_le_of_norm_mFourierCoeff_le (s : ℝ) {f g : C(UnitAddTorus ι, ℝ)}
    (h : ∀ ξ : ι → ℤ, ‖mFourierCoeff (fun x : UnitAddTorus ι => (g x : ℂ)) ξ‖ ≤
      ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖) :
    sobolevEnergy s g ≤ sobolevEnergy s f := by
  /-- Termwise comparison of the two sums in $[0,\infty]$ (`tsum\_le\_tsum`). -/
  exact tsum_le_tsum fun ξ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h ξ) 2)
      (sobolevWeight_nonneg s ξ))

theorem mem_sobolevBall_of_norm_mFourierCoeff_le {s R₀ : ℝ} {f g : C(UnitAddTorus ι, ℝ)}
    (hf : f ∈ sobolevBall s R₀)
    (h : ∀ ξ : ι → ℤ, ‖mFourierCoeff (fun x : UnitAddTorus ι => (g x : ℂ)) ξ‖ ≤
      ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖) :
    g ∈ sobolevBall s R₀ :=
  ⟨hf.1, (sobolevEnergy_le_of_norm_mFourierCoeff_le s h).trans hf.2⟩

/-- The Sobolev ball is symmetric: it contains `-f` with `f`. -/
@[blueprint "lem:torus-sobolev-ball-symmetric"
  (title := /-- The Sobolev ball is symmetric -/)
  (statement := /-- If $f$ belongs to the Sobolev ball of order $s$ and radius $R_0$, then so
    does $-f$ (and the ball contains $0$ when $R_0\ge0$). -/)]
theorem neg_mem_sobolevBall {s R₀ : ℝ} {f : C(UnitAddTorus ι, ℝ)} (hf : f ∈ sobolevBall s R₀) :
    -f ∈ sobolevBall s R₀ := by
  /-- $\widehat{-f}(\xi)=-\widehat f(\xi)$ has the same modulus as $\widehat f(\xi)$. -/
  refine mem_sobolevBall_of_norm_mFourierCoeff_le hf fun ξ => le_of_eq ?_
  have h := mFourierCoeff_add_smul (-1) 0 f f ξ
  have h1 : (-1 : ℝ) • f + (0 : ℝ) • f = -f := by simp
  rw [h1] at h
  rw [h]
  simp

/-- The heat semigroup maps every Sobolev ball into itself. -/
@[blueprint "lem:torus-sobolev-heat"
  (title := /-- The heat semigroup preserves Sobolev balls -/)
  (statement := /-- For $t\ge0$, $s,R_0\in\mathbb R$ and $f$ in the Sobolev ball of order $s$
    and radius $R_0$, the function $S(t)f=e^{t\Delta_{\mathbb T^d}}f$ belongs to the same ball:
    $\|S(t)f\|_{H^s}\le\|f\|_{H^s}$. (In Lean for every real $t$, since $S(t)=\mathrm{id}$ for
    $t\le0$.) -/)]
theorem heatSemigroup_mem_sobolevBall {s R₀ : ℝ} (t : ℝ) {f : C(UnitAddTorus ι, ℝ)}
    (hf : f ∈ sobolevBall s R₀) : heatSemigroup ι t f ∈ sobolevBall s R₀ := by
  /-- For $t\le0$ the operator is the identity. For $t\ge0$,
  $\widehat{S(t)f}(\xi)=e^{-t|\xi|^2}\widehat f(\xi)$ with $0<e^{-t|\xi|^2}\le1$, so the
  coefficients are dominated by those of $f$. -/
  rcases le_or_gt t 0 with ht | ht
  · rwa [heatSemigroup_of_nonpos ht]
  · refine mem_sobolevBall_of_norm_mFourierCoeff_le hf fun ξ => ?_
    rw [mFourierCoeff_heatSemigroup ht.le, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (heatMultiplier_pos t ξ).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (heatMultiplier_le_one ht.le ξ)

/-! ### Two checks of the definitions: constants and the order zero -/

/-- The Fourier coefficients of a constant function: `c` at the frequency `0` and `0`
elsewhere. -/
@[blueprint "lem:torus-sobolev-coeff-const"
  (title := /-- Fourier coefficients of a constant -/)
  (statement := /-- For $c\in\mathbb R$ and $\xi\in\mathbb Z^d$, the Fourier coefficient of
    the constant function $c$ on the unit torus is $\widehat c(0)=c$ and $\widehat c(\xi)=0$
    for $\xi\ne0$. -/)]
theorem mFourierCoeff_const (c : ℝ) (ξ : ι → ℤ) :
    mFourierCoeff
        (fun x : UnitAddTorus ι => ((ContinuousMap.const (UnitAddTorus ι) c x : ℝ) : ℂ)) ξ =
      if ξ = 0 then (c : ℂ) else 0 := by
  /-- Step 1. For $\xi=0$ the character is $1$ and the measure has total mass $1$. -/
  have h0 : mFourierCoeff
      (fun x : UnitAddTorus ι => ((ContinuousMap.const (UnitAddTorus ι) c x : ℝ) : ℂ)) 0 = c := by
    simp [mFourierCoeff, mFourier_zero]
  /-- Step 2. For $\xi\ne0$ use the heat semigroup: $S(1)c=c$ and
  $\widehat{S(1)c}(\xi)=e^{-|\xi|^2}\widehat c(\xi)$, so
  $(1-e^{-|\xi|^2})\widehat c(\xi)=0$ with $e^{-|\xi|^2}<1$. -/
  have hne0 : ξ ≠ 0 → mFourierCoeff
      (fun x : UnitAddTorus ι => ((ContinuousMap.const (UnitAddTorus ι) c x : ℝ) : ℂ)) ξ = 0 := by
    intro hξ
    have h := mFourierCoeff_heatSemigroup (ι := ι) (t := 1) zero_le_one
      (ContinuousMap.const (UnitAddTorus ι) c) ξ
    rw [heatSemigroup_const] at h
    have hlt : heatMultiplier 1 ξ < 1 := by
      rw [heatMultiplier, Real.exp_lt_one_iff]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hξ
      have hi' : (0 : ℝ) < (ξ i : ℝ) ^ 2 := by
        have : (ξ i : ℝ) ≠ 0 := by exact_mod_cast hi
        positivity
      have := Finset.single_le_sum (f := fun i => (ξ i : ℝ) ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
      linarith
    have hne : (1 : ℂ) - (heatMultiplier 1 ξ : ℂ) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast hlt.ne'
    refine (mul_eq_zero.1 ?_).resolve_left hne
    rw [sub_mul, one_mul, sub_eq_zero]
    exact h
  split_ifs with hξ
  · rw [hξ]
    exact h0
  · exact hne0 hξ

/-- The Sobolev energy of a constant function is its square, for every order. -/
@[blueprint "lem:torus-sobolev-const"
  (title := /-- Sobolev norm of a constant -/)
  (statement := /-- For all $s,c\in\mathbb R$, the constant function $c$ on the unit torus has
    $\|c\|_{H^s}^2=c^2$; hence it belongs to the Sobolev ball of order $s$ and radius $|c|$.
    In particular the Sobolev balls of positive radius contain nonzero functions. -/)]
theorem sobolevEnergy_const (s c : ℝ) :
    sobolevEnergy (ι := ι) s (ContinuousMap.const _ c) = ENNReal.ofReal (c ^ 2) := by
  /-- Only the term $\xi=0$ of the series is nonzero (`tsum\_eq\_single`), and the weight at
  $\xi=0$ is $1$. -/
  rw [sobolevEnergy, tsum_eq_single (0 : ι → ℤ)]
  · rw [mFourierCoeff_const, ite_eq_left rfl]
    simp [sobolevWeight]
  · intro ξ hξ
    rw [mFourierCoeff_const, ite_eq_right hξ]
    simp

/-- A constant function `c` belongs to the Sobolev ball of radius `|c|`, for every order. -/
theorem const_mem_sobolevBall (s c : ℝ) :
    ContinuousMap.const _ c ∈ sobolevBall (ι := ι) s |c| := by
  refine ⟨abs_nonneg c, ?_⟩
  rw [sobolevEnergy_const, sq_abs]

/-- **Parseval**: the Sobolev energy of order `0` is the squared `L²` norm for the Haar
probability measure of the unit torus. -/
@[blueprint "lem:torus-sobolev-parseval"
  (title := /-- The order zero is $L^2$ -/)
  (statement := /-- For every $f\in C(\mathbb T^d,\mathbb R)$ (unit torus, Haar probability
    measure),
    \[
      \|f\|_{H^0}^2=\sum_{\xi\in\mathbb Z^d}|\widehat f(\xi)|^2=\int_{\mathbb T^d}f(x)^2\,dx .
    \]
    This fixes the normalization of the Sobolev energy: for the paper's torus
    $\mathbb R^d/(2\pi\mathbb Z)^d$ with the Lebesgue measure, the squared $L^2$ norm is
    $(2\pi)^d$ times this one. -/)]
theorem sobolevEnergy_zero (f : C(UnitAddTorus ι, ℝ)) :
    sobolevEnergy 0 f = ENNReal.ofReal (∫ x, f x ^ 2) := by
  /-- Parseval's identity for the complexified function, as an element of $L^2$ (Mathlib:
  `UnitAddTorus.hasSum\_sq\_mFourierCoeff`, with `UnitAddTorus.mFourierCoeff\_toLp` and
  `ContinuousMap.coeFn\_toLp`); the weight of order $0$ is $1$, and a convergent series of
  nonnegative reals has the same sum in $[0,\infty]$. -/
  let F : C(UnitAddTorus ι, ℂ) :=
    ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have h := hasSum_sq_mFourierCoeff (ContinuousMap.toLp 2 volume ℂ F)
  simp only [mFourierCoeff_toLp] at h
  have hint : ∫ t, ‖(ContinuousMap.toLp 2 volume ℂ F) t‖ ^ 2 = ∫ x, f x ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) volume (𝕜 := ℂ) F] with x hx
    rw [hx]
    simp [F]
  rw [hint] at h
  have h' : HasSum (fun ξ : ι → ℤ =>
      ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖ ^ 2) (∫ x, f x ^ 2) := h
  rw [sobolevEnergy]
  simp only [sobolevWeight_zero, one_mul]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h'.summable, h'.tsum_eq]

/-- The Sobolev ball is convex. -/
@[blueprint "lem:torus-sobolev-convex"
  (title := /-- The Sobolev ball is convex -/)
  (statement := /-- For all $s,R_0\in\mathbb R$ the Sobolev ball of order $s$ and radius $R_0$
    is a convex subset of $C(\mathbb T^d,\mathbb R)$. -/)]
theorem convex_sobolevBall (s R₀ : ℝ) : Convex ℝ (sobolevBall (ι := ι) s R₀) := by
  intro f hf g hg a b ha hb hab
  refine ⟨hf.1, ?_⟩
  /-- For $a,b\ge0$, $a+b=1$: $\widehat{af+bg}=a\widehat f+b\widehat g$ and, by the convexity
  of $z\mapsto|z|^2$, $|a\widehat f+b\widehat g|^2\le a|\widehat f|^2+b|\widehat g|^2$. Summing
  with the weights in $[0,\infty]$ gives
  $\|af+bg\|_{H^s}^2\le a\|f\|_{H^s}^2+b\|g\|_{H^s}^2\le(a+b)R_0^2=R_0^2$. -/
  have hterm : ∀ ξ : ι → ℤ,
      ENNReal.ofReal (sobolevWeight s ξ *
        ‖mFourierCoeff (fun x : UnitAddTorus ι => ((a • f + b • g) x : ℂ)) ξ‖ ^ 2) ≤
      ENNReal.ofReal a * ENNReal.ofReal (sobolevWeight s ξ *
        ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖ ^ 2) +
      ENNReal.ofReal b * ENNReal.ofReal (sobolevWeight s ξ *
        ‖mFourierCoeff (fun x : UnitAddTorus ι => (g x : ℂ)) ξ‖ ^ 2) := by
    intro ξ
    have hw := sobolevWeight_nonneg s ξ
    set u := mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ
    set v := mFourierCoeff (fun x : UnitAddTorus ι => (g x : ℂ)) ξ
    rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_add (by positivity) (by positivity), mFourierCoeff_add_smul]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖(a : ℂ) * u + (b : ℂ) * v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb]
    have h2 : (a * ‖u‖ + b * ‖v‖) ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      nlinarith [mul_nonneg ha hb, sq_nonneg (‖u‖ - ‖v‖)]
    have h3 : ‖(a : ℂ) * u + (b : ℂ) * v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    calc sobolevWeight s ξ * ‖(a : ℂ) * u + (b : ℂ) * v‖ ^ 2
        ≤ sobolevWeight s ξ * (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left h3 hw
      _ = a * (sobolevWeight s ξ * ‖u‖ ^ 2) + b * (sobolevWeight s ξ * ‖v‖ ^ 2) := by ring
  calc sobolevEnergy s (a • f + b • g)
      ≤ ENNReal.ofReal a * sobolevEnergy s f + ENNReal.ofReal b * sobolevEnergy s g := by
        rw [sobolevEnergy, sobolevEnergy, sobolevEnergy, ← ENNReal.tsum_mul_left,
          ← ENNReal.tsum_mul_left, ← tsum_add]
        exact tsum_le_tsum hterm
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal (R₀ ^ 2) + ENNReal.ofReal b * ENNReal.ofReal (R₀ ^ 2) :=
        add_le_add (mul_le_mul_right hf.2 _) (mul_le_mul_right hg.2 _)
    _ = ENNReal.ofReal (R₀ ^ 2) := by
        rw [← add_mul, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]

/-! ### The embedding into the bounded functions -/

/-- **Cauchy-Schwarz for series** of nonnegative terms, with square roots: if `∑ a²` and `∑ b²`
converge, then `∑ a b` converges and `∑ a b ≤ √(∑ a²) √(∑ b²)`. -/
@[blueprint "lem:torus-sobolev-cauchy-schwarz"
  (title := /-- Cauchy--Schwarz inequality for series -/)
  (statement := /-- Let $a,b:I\to[0,\infty)$ with $\sum_ia_i^2<\infty$ and
    $\sum_ib_i^2<\infty$. Then $\sum_ia_ib_i$ converges and
    $\sum_ia_ib_i\le(\sum_ia_i^2)^{1/2}(\sum_ib_i^2)^{1/2}$. -/)]
theorem _root_.Real.summable_mul_and_tsum_mul_le_sqrt_mul_sqrt {α : Type*} {a b : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hA : Summable fun i => a i ^ 2)
    (hB : Summable fun i => b i ^ 2) :
    (Summable fun i => a i * b i) ∧
      ∑' i, a i * b i ≤ √(∑' i, a i ^ 2) * √(∑' i, b i ^ 2) := by
  /-- H\"older's inequality for series with $p=q=2$ (Mathlib:
  `Real.summable\_and\_inner\_le\_Lp\_mul\_Lq\_tsum\_of\_nonneg`), with $x^{1/2}=\sqrt x$. -/
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    ha hb (by simpa using hA) (by simpa using hB)
  simpa [Real.sqrt_eq_rpow] using h

/-- The constant of the Sobolev embedding `H^s ⊂ C`:
`sobolevSupConst ι s = (∑_ξ (1 + |ξ|²)^{-s})^{1/2}`. -/
@[blueprint "def:torus-sobolev-sup-const"
  (title := /-- Constant of the Sobolev embedding into $C(\mathbb T^d)$ -/)
  (statement := /-- For $s>d/2$,
    \[
      C_{\infty}(d,s):=\Bigl(\sum_{\xi\in\mathbb Z^d}(1+|\xi|^2)^{-s}\Bigr)^{1/2}<\infty .
    \]
    (In Lean the definition is total; for $s\le d/2$ the series diverges and the value is the
    junk value $0$.) -/)]
def sobolevSupConst (ι : Type*) [Fintype ι] (s : ℝ) : ℝ :=
  √(∑' ξ : ι → ℤ, sobolevWeight (-s) ξ)

theorem sobolevSupConst_nonneg (s : ℝ) : 0 ≤ sobolevSupConst ι s :=
  Real.sqrt_nonneg _

/-- For `s > d / 2` the constant is at least `1` (the term `ξ = 0` of the series is `1`). -/
theorem one_le_sobolevSupConst {s : ℝ} (hs : (Fintype.card ι : ℝ) / 2 < s) :
    1 ≤ sobolevSupConst ι s := by
  rw [sobolevSupConst, Real.one_le_sqrt]
  have h := (summable_sobolevWeight_neg hs).le_tsum (0 : ι → ℤ)
    fun ξ _ => sobolevWeight_nonneg _ ξ
  simpa [sobolevWeight] using h

/-- The weighted `ℓ¹` bound behind the Sobolev embeddings: for `f` in the Sobolev ball of order
`s` and `s - r > d / 2`, `∑_ξ (1 + |ξ|²)^{r/2} |f̂(ξ)| ≤ sobolevSupConst ι (s - r) * R₀`. -/
@[blueprint "lem:torus-sobolev-weighted-l1"
  (title := /-- Weighted $\ell^1$ bound of the Fourier coefficients -/)
  (statement := /-- Let $s,r\in\mathbb R$ with $s-r>d/2$ and let $f$ be in the Sobolev ball of
    order $s$ and radius $R_0$. Then the series
    $\sum_{\xi\in\mathbb Z^d}(1+|\xi|^2)^{r/2}|\widehat f(\xi)|$ converges and
    \[
      \sum_{\xi\in\mathbb Z^d}(1+|\xi|^2)^{r/2}|\widehat f(\xi)|\le C_\infty(d,s-r)\,R_0 .
    \] -/)]
theorem summable_sobolevWeight_mul_norm_mFourierCoeff {s r R₀ : ℝ}
    (hsr : (Fintype.card ι : ℝ) / 2 < s - r) {f : C(UnitAddTorus ι, ℝ)}
    (hf : f ∈ sobolevBall s R₀) :
    (Summable fun ξ : ι → ℤ => sobolevWeight (r / 2) ξ *
        ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖) ∧
      ∑' ξ : ι → ℤ, sobolevWeight (r / 2) ξ *
        ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖ ≤
          sobolevSupConst ι (s - r) * R₀ := by
  obtain ⟨hR, hsum, hle⟩ := mem_sobolevBall_iff.1 hf
  /-- Step 1. Write
  $(1+|\xi|^2)^{r/2}|\widehat f(\xi)|=a_\xi b_\xi$ with
  $a_\xi:=(1+|\xi|^2)^{-(s-r)/2}$ and $b_\xi:=(1+|\xi|^2)^{s/2}|\widehat f(\xi)|$. Then
  $\sum_\xi a_\xi^2=\sum_\xi(1+|\xi|^2)^{-(s-r)}<\infty$ since $s-r>d/2$, and
  $\sum_\xi b_\xi^2=\sum_\xi(1+|\xi|^2)^s|\widehat f(\xi)|^2\le R_0^2$. -/
  have hA2 : ∀ ξ : ι → ℤ, sobolevWeight (-(s - r) / 2) ξ ^ 2 = sobolevWeight (-(s - r)) ξ := by
    intro ξ
    rw [sobolevWeight_sq]
    congr 1
    ring
  have hB2 : ∀ ξ : ι → ℤ,
      (sobolevWeight (s / 2) ξ * ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖) ^ 2 =
        sobolevWeight s ξ * ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖ ^ 2 := by
    intro ξ
    rw [mul_pow, sobolevWeight_sq]
    congr 2
    ring
  have hprod : ∀ ξ : ι → ℤ, sobolevWeight (-(s - r) / 2) ξ *
      (sobolevWeight (s / 2) ξ * ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖) =
        sobolevWeight (r / 2) ξ * ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖ := by
    intro ξ
    rw [← mul_assoc, ← sobolevWeight_add]
    congr 2
    ring
  have hA : Summable fun ξ : ι → ℤ => sobolevWeight (-(s - r) / 2) ξ ^ 2 :=
    (summable_sobolevWeight_neg hsr).congr fun ξ => (hA2 ξ).symm
  have hB : Summable fun ξ : ι → ℤ =>
      (sobolevWeight (s / 2) ξ * ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖) ^ 2 :=
    hsum.congr fun ξ => (hB2 ξ).symm
  /-- Step 2. By the Cauchy--Schwarz inequality for series (previous lemma) the series
  $\sum_\xi a_\xi b_\xi$ converges and is at most
  $(\sum_\xi a_\xi^2)^{1/2}(\sum_\xi b_\xi^2)^{1/2}\le C_\infty(d,s-r)\,R_0$. -/
  obtain ⟨h1, h2⟩ := Real.summable_mul_and_tsum_mul_le_sqrt_mul_sqrt
    (a := fun ξ : ι → ℤ => sobolevWeight (-(s - r) / 2) ξ)
    (b := fun ξ : ι → ℤ =>
      sobolevWeight (s / 2) ξ * ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖)
    (fun ξ => sobolevWeight_nonneg _ ξ)
    (fun ξ => mul_nonneg (sobolevWeight_nonneg _ ξ) (norm_nonneg _)) hA hB
  simp_rw [hprod] at h1 h2
  simp_rw [hA2, hB2] at h2
  refine ⟨h1, h2.trans ?_⟩
  rw [sobolevSupConst]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  calc √(∑' ξ : ι → ℤ,
        sobolevWeight s ξ * ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖ ^ 2)
      ≤ √(R₀ ^ 2) := Real.sqrt_le_sqrt hle
    _ = R₀ := Real.sqrt_sq hR

/-- For `s > d / 2` the Fourier coefficients of a function of the Sobolev ball are absolutely
summable. -/
@[blueprint "lem:torus-sobolev-coeff-summable"
  (title := /-- Absolute summability of the Fourier coefficients -/)
  (statement := /-- Let $s>d/2$ and let $f$ be in the Sobolev ball of order $s$ and radius
    $R_0$. Then $\sum_{\xi\in\mathbb Z^d}|\widehat f(\xi)|\le C_\infty(d,s)\,R_0<\infty$. -/)]
theorem summable_norm_mFourierCoeff_of_mem_sobolevBall {s R₀ : ℝ}
    (hs : (Fintype.card ι : ℝ) / 2 < s) {f : C(UnitAddTorus ι, ℝ)} (hf : f ∈ sobolevBall s R₀) :
    Summable fun ξ : ι → ℤ => ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖ := by
  /-- The weighted $\ell^1$ bound with $r=0$. -/
  have h := (summable_sobolevWeight_mul_norm_mFourierCoeff (r := 0) (by simpa using hs) hf).1
  simpa using h

/-- The `ℓ¹` norm of the Fourier coefficients of a function of the Sobolev ball. -/
theorem tsum_norm_mFourierCoeff_le_of_mem_sobolevBall {s R₀ : ℝ}
    (hs : (Fintype.card ι : ℝ) / 2 < s) {f : C(UnitAddTorus ι, ℝ)} (hf : f ∈ sobolevBall s R₀) :
    ∑' ξ : ι → ℤ, ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖ ≤
      sobolevSupConst ι s * R₀ := by
  have h := (summable_sobolevWeight_mul_norm_mFourierCoeff (r := 0) (by simpa using hs) hf).2
  simpa using h

/-- For `s > d / 2` the Fourier series of a function of the Sobolev ball converges to it at
every point (absolutely and uniformly). -/
@[blueprint "lem:torus-sobolev-fourier-series"
  (title := /-- Convergence of the Fourier series -/)
  (statement := /-- Let $s>d/2$ and let $f$ be in the Sobolev ball of order $s$ and radius
    $R_0$. Then for every $x\in\mathbb T^d$,
    $f(x)=\sum_{\xi\in\mathbb Z^d}\widehat f(\xi)e^{2\pi i\xi\cdot x}$, with absolute
    convergence. -/)]
theorem hasSum_mFourier_of_mem_sobolevBall {s R₀ : ℝ} (hs : (Fintype.card ι : ℝ) / 2 < s)
    {f : C(UnitAddTorus ι, ℝ)} (hf : f ∈ sobolevBall s R₀) (x : UnitAddTorus ι) :
    HasSum (fun ξ : ι → ℤ =>
      mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ * mFourier ξ x) (f x : ℂ) := by
  /-- The complexified function is continuous with absolutely summable Fourier coefficients
  (previous lemma), so its Fourier series converges to it pointwise (Mathlib:
  `UnitAddTorus.hasSum\_mFourier\_series\_apply\_of\_summable`). -/
  let F : C(UnitAddTorus ι, ℂ) :=
    ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hsum : Summable (mFourierCoeff F) :=
    (summable_norm_mFourierCoeff_of_mem_sobolevBall hs hf).of_norm
  exact hasSum_mFourier_series_apply_of_summable hsum x

/-- **The Sobolev embedding `H^s ⊂ C`** on the torus, `s > d / 2`:
`‖f‖_∞ ≤ sobolevSupConst ι s * R₀` on the Sobolev ball of radius `R₀`. -/
@[blueprint "lem:torus-sobolev-sup"
  (title := /-- Sobolev embedding into the continuous functions -/)
  (statement := /-- Let $s>d/2$ and let $f$ be in the Sobolev ball of order $s$ and radius
    $R_0$. Then
    \[
      \|f\|_{L^\infty(\mathbb T^d)}\le C_\infty(d,s)\,R_0,\qquad
      C_\infty(d,s)=\Bigl(\sum_{\xi\in\mathbb Z^d}(1+|\xi|^2)^{-s}\Bigr)^{1/2}.
    \]
    In particular the Sobolev ball of radius $R_0$ is contained in the ball $U_{0,R}$ of
    $C(\mathbb T^d)$ as soon as $C_\infty(d,s)R_0\le R$: this is the choice of $R_0$ ``so that
    the inclusion holds by the Sobolev embedding''. -/)]
theorem norm_le_of_mem_sobolevBall {s R₀ : ℝ} (hs : (Fintype.card ι : ℝ) / 2 < s)
    {f : C(UnitAddTorus ι, ℝ)} (hf : f ∈ sobolevBall s R₀) :
    ‖f‖ ≤ sobolevSupConst ι s * R₀ := by
  /-- For every $x$, $|f(x)|=|\sum_\xi\widehat f(\xi)e^{2\pi i\xi\cdot x}|
    \le\sum_\xi|\widehat f(\xi)|\le C_\infty(d,s)R_0$, since the characters have modulus one
  (`HasSum.norm\_le\_of\_bounded`); take the supremum over $x$ (`ContinuousMap.norm\_le`). -/
  rw [ContinuousMap.norm_le _ (mul_nonneg (sobolevSupConst_nonneg s) hf.1)]
  intro x
  have h := (hasSum_mFourier_of_mem_sobolevBall hs hf x).norm_le_of_bounded
    (summable_norm_mFourierCoeff_of_mem_sobolevBall hs hf).hasSum
    (fun ξ => by rw [norm_mul, norm_mFourier_apply, mul_one])
  rw [Complex.norm_real] at h
  exact h.trans (tsum_norm_mFourierCoeff_le_of_mem_sobolevBall hs hf)

/-- The Sobolev ball is contained in a ball of `C(𝕋^d)` for the sup norm. -/
theorem sobolevBall_subset_closedBall {s R₀ : ℝ} (hs : (Fintype.card ι : ℝ) / 2 < s) :
    sobolevBall (ι := ι) s R₀ ⊆ Metric.closedBall 0 (sobolevSupConst ι s * R₀) := fun _ hf =>
  mem_closedBall_zero_iff.2 (norm_le_of_mem_sobolevBall hs hf)

/-! ### The embedding into the Hölder functions -/

/-- Every point of the circle `ℝ / ℤ` has a real representative whose absolute value is the
norm of the point. -/
@[blueprint "lem:torus-sobolev-circle-representative"
  (title := /-- Representatives of minimal absolute value -/)
  (statement := /-- Every $t\in\mathbb R/\mathbb Z$ is the class of a real number $r$ with
    $|r|=\|t\|$, the distance of the representatives of $t$ to $\mathbb Z$. -/)]
theorem _root_.UnitAddCircle.exists_coe_eq_and_abs_eq_norm (t : UnitAddCircle) :
    ∃ r : ℝ, (r : UnitAddCircle) = t ∧ |r| = ‖t‖ := by
  /-- If $t$ is the class of $y$, take $r:=y-\operatorname{round}(y)$: it represents $t$ and
  $\|t\|=|y-\operatorname{round}(y)|$ (Mathlib: `UnitAddCircle.norm\_eq`). -/
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective t
  refine ⟨y - round y, ?_, ?_⟩
  · rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨round y, by simp⟩
  · exact (UnitAddCircle.norm_eq (x := y)).symm

/-- The Lipschitz bound of a character at the origin:
`|e^{2πi ξ·h} - 1| ≤ 2π (∑_i |ξ_i|) ‖h‖`. -/
@[blueprint "lem:torus-sobolev-character-lipschitz"
  (title := /-- Lipschitz bound of the characters -/)
  (statement := /-- For $\xi\in\mathbb Z^d$ and $h\in\mathbb T^d$ (unit torus,
    $\|h\|=\max_i\|h_i\|$),
    $\bigl|e^{2\pi i\xi\cdot h}-1\bigr|\le2\pi\sum_i|\xi_i|\,\|h\|$. -/)]
theorem norm_mFourier_sub_one_le (ξ : ι → ℤ) (h : UnitAddTorus ι) :
    ‖mFourier ξ h - 1‖ ≤ 2 * Real.pi * (∑ i, |(ξ i : ℝ)|) * ‖h‖ := by
  /-- Step 1. Choose representatives $r_i\in\mathbb R$ of the coordinates $h_i$ with
  $|r_i|=\|h_i\|$. Then $e_\xi(h)=\prod_ie^{2\pi i\xi_ir_i}=e^{i\theta}$ with
  $\theta:=2\pi\sum_i\xi_ir_i\in\mathbb R$ (`AddCircle.fourier\_coe\_apply`,
  `Complex.exp\_sum`). -/
  choose r hr hrn using fun i => UnitAddCircle.exists_coe_eq_and_abs_eq_norm (h i)
  have hfac : ∀ i, AddCircle.fourier (ξ i) (h i) =
      Complex.exp (2 * Real.pi * Complex.I * (ξ i) * (r i)) := by
    intro i
    rw [← hr i, AddCircle.fourier_coe_apply]
    simp
  have hexp : mFourier ξ h =
      Complex.exp (Complex.I * ((2 * Real.pi * ∑ i, (ξ i : ℝ) * r i : ℝ) : ℂ)) := by
    simp only [mFourier, ContinuousMap.coe_mk, hfac]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  /-- Step 2. $|e^{i\theta}-1|\le|\theta|$ (Mathlib:
  `Real.norm\_exp\_I\_mul\_ofReal\_sub\_one\_le`) and
  $|\theta|\le2\pi\sum_i|\xi_i|\,|r_i|=2\pi\sum_i|\xi_i|\,\|h_i\|
    \le2\pi\sum_i|\xi_i|\,\|h\|$. -/
  rw [hexp]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2pi, mul_assoc (2 * Real.pi)]
  refine mul_le_mul_of_nonneg_left ?_ h2pi
  calc |∑ i, (ξ i : ℝ) * r i| ≤ ∑ i, |(ξ i : ℝ) * r i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |(ξ i : ℝ)| * ‖h i‖ := by simp_rw [abs_mul, hrn]
    _ ≤ ∑ i, |(ξ i : ℝ)| * ‖h‖ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (norm_le_pi_norm h i) (abs_nonneg _)
    _ = (∑ i, |(ξ i : ℝ)|) * ‖h‖ := (Finset.sum_mul _ _ _).symm

/-- The Hölder bound of a character: for `0 < γ ≤ 1`,
`|e^{2πi ξ·x} - e^{2πi ξ·y}| ≤ 2 (π ∑_i |ξ_i|)^γ ‖x - y‖^γ`. -/
@[blueprint "lem:torus-sobolev-character-holder"
  (title := /-- H\"older bound of the characters -/)
  (statement := /-- For $0<\gamma\le1$, $\xi\in\mathbb Z^d$ and $x,y\in\mathbb T^d$ (unit
    torus, $\|x\|=\max_i\|x_i\|$),
    \[
      \bigl|e^{2\pi i\xi\cdot x}-e^{2\pi i\xi\cdot y}\bigr|
      \le\min\Bigl\{2,\ 2\pi\sum_i|\xi_i|\,\|x-y\|\Bigr\}
      \le2\Bigl(\pi\sum_i|\xi_i|\Bigr)^\gamma\|x-y\|^\gamma .
    \] -/)]
theorem norm_mFourier_sub_le_rpow {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (ξ : ι → ℤ)
    (x y : UnitAddTorus ι) :
    ‖mFourier ξ x - mFourier ξ y‖ ≤
      2 * (Real.pi * ∑ i, |(ξ i : ℝ)|) ^ γ * ‖x - y‖ ^ γ := by
  /-- Step 1. Since the characters are multiplicative and of modulus one,
  $|e_\xi(x)-e_\xi(y)|=|e_\xi(x-y)-1|$. -/
  have h1 : mFourier ξ x - mFourier ξ y = mFourier ξ y * (mFourier ξ (x - y) - 1) := by
    rw [mul_sub, mul_one, ← mFourier_apply_add, add_sub_cancel]
  rw [h1, norm_mul, norm_mFourier_apply, one_mul]
  /-- Step 2. With $h:=x-y$: $|e_\xi(h)-1|\le2\pi\sum_i|\xi_i|\,\|h\|$ by the Lipschitz
  bound of the characters (previous lemma), and $|e_\xi(h)-1|\le2$. -/
  set b : ℝ := Real.pi * (∑ i, |(ξ i : ℝ)|) * ‖x - y‖ with hb
  have hb0 : 0 ≤ b := by
    have : 0 ≤ ∑ i, |(ξ i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
    positivity
  have h2 : ‖mFourier ξ (x - y) - 1‖ ≤ 2 * b := by
    have := norm_mFourier_sub_one_le ξ (x - y)
    rw [hb]
    linarith
  have h3 : ‖mFourier ξ (x - y) - 1‖ ≤ 2 * 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mFourier_apply, norm_one]
    norm_num
  /-- Step 3. With $b:=\pi\sum_i|\xi_i|\,\|h\|\ge0$: $\min\{1,b\}\le b^\gamma$ for
  $0<\gamma\le1$ (if $b\le1$ then $b=b^1\le b^\gamma$, otherwise $1\le b^\gamma$), hence
  $|e_\xi(h)-1|\le2\min\{1,b\}\le2b^\gamma=2(\pi\sum_i|\xi_i|)^\gamma\|h\|^\gamma$. -/
  have h4 : min 1 b ≤ b ^ γ := by
    rcases le_total b 1 with hb1 | hb1
    · rw [min_eq_right hb1]
      exact (Real.rpow_one b).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_ge' hb0 hb1 hγ0.le hγ1)
    · rw [min_eq_left hb1]
      exact Real.one_le_rpow hb1 hγ0.le
  have hK : 0 ≤ Real.pi * ∑ i, |(ξ i : ℝ)| :=
    mul_nonneg Real.pi_pos.le (Finset.sum_nonneg fun i _ => abs_nonneg _)
  calc ‖mFourier ξ (x - y) - 1‖ ≤ 2 * min 1 b := by
        rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        exact le_min h3 h2
    _ ≤ 2 * b ^ γ := mul_le_mul_of_nonneg_left h4 (by norm_num)
    _ = 2 * (Real.pi * ∑ i, |(ξ i : ℝ)|) ^ γ * ‖x - y‖ ^ γ := by
        rw [hb, Real.mul_rpow hK (norm_nonneg _), mul_assoc]

/-- `∑_i |ξ_i| ≤ √d (1 + |ξ|²)^{1/2}`. -/
theorem sum_abs_le_sqrt_card_mul_sobolevWeight (ξ : ι → ℤ) :
    ∑ i, |(ξ i : ℝ)| ≤ √(Fintype.card ι) * sobolevWeight (1 / 2) ξ := by
  rw [sobolevWeight, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |(ξ i : ℝ)|)
  simp only [sq_abs, Finset.card_univ] at h
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  nlinarith

/-- The constant of the Sobolev embedding `H^s ⊂ C^{0,γ}`:
`sobolevHolderConst ι s γ = 2 (π √d)^γ (∑_ξ (1 + |ξ|²)^{-(s-γ)})^{1/2}`. -/
@[blueprint "def:torus-sobolev-holder-const"
  (title := /-- Constant of the Sobolev embedding into the H\"older functions -/)
  (statement := /-- For $0<\gamma<s-d/2$,
    \[
      C_{\gamma,d,s}:=2\,(\pi\sqrt d)^\gamma\,C_\infty(d,s-\gamma)
      =2\,(\pi\sqrt d)^\gamma\Bigl(\sum_{\xi\in\mathbb Z^d}(1+|\xi|^2)^{-(s-\gamma)}\Bigr)^{1/2}
      <\infty .
    \]
    It is the constant $C_{\gamma,d,s_0}$ of the Sobolev embedding in the proof of
    \texttt{prop:F:fourier-rate}, for the H\"older seminorm and the $H^s$ norm of the unit
    torus. -/)]
def sobolevHolderConst (ι : Type*) [Fintype ι] (s γ : ℝ) : ℝ :=
  2 * (Real.pi * √(Fintype.card ι)) ^ γ * sobolevSupConst ι (s - γ)

theorem sobolevHolderConst_nonneg (s γ : ℝ) : 0 ≤ sobolevHolderConst ι s γ :=
  mul_nonneg (mul_nonneg (by norm_num)
    (Real.rpow_nonneg (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)) _))
    (sobolevSupConst_nonneg _)

/-- **The Sobolev embedding `H^s ⊂ C^{0,γ}`** on the torus, `0 < γ ≤ 1`, `γ < s - d / 2`:
a function of the Sobolev ball of radius `R₀` is `γ`-Hölder with constant
`sobolevHolderConst ι s γ * R₀`. -/
@[blueprint "lem:torus-sobolev-holder"
  (title := /-- Sobolev embedding into the H\"older functions -/)
  (statement := /-- Let $0<\gamma\le1$, $\gamma<s-d/2$, and let $f$ be in the Sobolev ball of
    order $s$ and radius $R_0$ of the unit torus. Then $f$ is $\gamma$-H\"older with constant
    $C_{\gamma,d,s}R_0$:
    \[
      |f(x)-f(y)|\le C_{\gamma,d,s}\,R_0\,\|x-y\|^\gamma\qquad(x,y\in\mathbb T^d),
      \qquad C_{\gamma,d,s}=2(\pi\sqrt d)^\gamma
        \Bigl(\sum_{\xi\in\mathbb Z^d}(1+|\xi|^2)^{-(s-\gamma)}\Bigr)^{1/2}.
    \]
    This is the inequality $[u_0]_{C^{0,\gamma}}\le C_{\gamma,d,s_0}\|u_0\|_{H^{s_0}}$ used in
    the proof of \texttt{prop:F:fourier-rate} (there for $0<\gamma<\min\{s_0-d/2,1\}$).
    \emph{Formalization.} Unit torus $(\mathbb R/\mathbb Z)^d$ with the sup norm
    $\|x\|=\max_i\|x_i\|$; the $H^s$ norm is the one of the Sobolev energy above; the constant
    is explicit; $\gamma=1$ is allowed when $s>d/2+1$. -/)]
theorem isHolder_of_mem_sobolevBall {s γ R₀ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hγs : γ < s - (Fintype.card ι : ℝ) / 2) {f : C(UnitAddTorus ι, ℝ)}
    (hf : f ∈ sobolevBall s R₀) : IsHolder (sobolevHolderConst ι s γ * R₀) γ f := by
  intro x y
  have hs : (Fintype.card ι : ℝ) / 2 < s := by linarith
  have hsγ : (Fintype.card ι : ℝ) / 2 < s - γ := by linarith
  /-- Step 1. Since $s>d/2$, the Fourier series of $f$ converges absolutely at $x$ and at $y$,
  so $f(x)-f(y)=\sum_\xi\widehat f(\xi)\,(e_\xi(x)-e_\xi(y))$,
  $e_\xi(x)=e^{2\pi i\xi\cdot x}$. -/
  have hdiff := (hasSum_mFourier_of_mem_sobolevBall hs hf x).sub
    (hasSum_mFourier_of_mem_sobolevBall hs hf y)
  /-- Step 2. By the H\"older bound of the characters and
  $\sum_i|\xi_i|\le\sqrt d\,|\xi|\le\sqrt d\,(1+|\xi|^2)^{1/2}$,
  \[
    |\widehat f(\xi)|\,|e_\xi(x)-e_\xi(y)|
    \le2(\pi\sqrt d)^\gamma\|x-y\|^\gamma\,(1+|\xi|^2)^{\gamma/2}|\widehat f(\xi)| .
  \] -/
  set c : ℝ := 2 * (Real.pi * √(Fintype.card ι)) ^ γ * ‖x - y‖ ^ γ with hc
  have hc0 : 0 ≤ c := by positivity
  have hterm : ∀ ξ : ι → ℤ,
      ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ * mFourier ξ x -
        mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ * mFourier ξ y‖ ≤
      c * (sobolevWeight (γ / 2) ξ *
        ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖) := by
    intro ξ
    rw [← mul_sub, norm_mul]
    have h1 := norm_mFourier_sub_le_rpow hγ0 hγ1 ξ x y
    have hK : 0 ≤ Real.pi * ∑ i, |(ξ i : ℝ)| :=
      mul_nonneg Real.pi_pos.le (Finset.sum_nonneg fun i _ => abs_nonneg _)
    have h2 : (Real.pi * ∑ i, |(ξ i : ℝ)|) ^ γ ≤
        (Real.pi * √(Fintype.card ι)) ^ γ * sobolevWeight (γ / 2) ξ := by
      calc (Real.pi * ∑ i, |(ξ i : ℝ)|) ^ γ
          ≤ (Real.pi * (√(Fintype.card ι) * sobolevWeight (1 / 2) ξ)) ^ γ :=
            Real.rpow_le_rpow hK (mul_le_mul_of_nonneg_left
              (sum_abs_le_sqrt_card_mul_sobolevWeight ξ) Real.pi_pos.le) hγ0.le
        _ = (Real.pi * √(Fintype.card ι)) ^ γ * sobolevWeight (γ / 2) ξ := by
            rw [← mul_assoc, Real.mul_rpow (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))
              (sobolevWeight_nonneg _ _)]
            congr 1
            rw [sobolevWeight, sobolevWeight, ← Real.rpow_mul
              (le_trans zero_le_one (one_le_one_add_sum_sq ξ))]
            congr 1
            ring
    have h3 : ‖mFourier ξ x - mFourier ξ y‖ ≤
        2 * ((Real.pi * √(Fintype.card ι)) ^ γ * sobolevWeight (γ / 2) ξ) * ‖x - y‖ ^ γ :=
      h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num))
        (Real.rpow_nonneg (norm_nonneg _) _))
    calc ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖ * ‖mFourier ξ x - mFourier ξ y‖
        ≤ ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖ *
          (2 * ((Real.pi * √(Fintype.card ι)) ^ γ * sobolevWeight (γ / 2) ξ) * ‖x - y‖ ^ γ) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = c * (sobolevWeight (γ / 2) ξ *
          ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖) := by
          rw [hc]
          ring
  /-- Step 3. Sum over $\xi$: by the weighted $\ell^1$ bound with $r=\gamma$ (here
  $s-\gamma>d/2$),
  $\sum_\xi(1+|\xi|^2)^{\gamma/2}|\widehat f(\xi)|\le C_\infty(d,s-\gamma)R_0$, hence
  $|f(x)-f(y)|\le2(\pi\sqrt d)^\gamma C_\infty(d,s-\gamma)R_0\|x-y\|^\gamma$
  (`HasSum.norm\_le\_of\_bounded`). -/
  obtain ⟨hsum, hle⟩ := summable_sobolevWeight_mul_norm_mFourierCoeff hsγ hf
  have hmain := hdiff.norm_le_of_bounded (hsum.hasSum.mul_left c) hterm
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hmain
  calc |f x - f y| ≤ c * ∑' ξ : ι → ℤ, sobolevWeight (γ / 2) ξ *
        ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖ := hmain
    _ ≤ c * (sobolevSupConst ι (s - γ) * R₀) := mul_le_mul_of_nonneg_left hle hc0
    _ = sobolevHolderConst ι s γ * R₀ * ‖x - y‖ ^ γ := by
        rw [hc, sobolevHolderConst]
        ring

/-! ### Compactness -/

/-- The Sobolev energy is lower semicontinuous for the sup norm. -/
@[blueprint "lem:torus-sobolev-energy-lsc"
  (title := /-- Lower semicontinuity of the Sobolev energy -/)
  (statement := /-- For every $s\in\mathbb R$ the map
    $f\mapsto\|f\|_{H^s}^2\in[0,\infty]$ is lower semicontinuous on $C(\mathbb T^d,\mathbb R)$
    with the sup norm. -/)]
theorem lowerSemicontinuous_sobolevEnergy (s : ℝ) :
    LowerSemicontinuous (sobolevEnergy (ι := ι) s) := by
  /-- Each term $f\mapsto(1+|\xi|^2)^s|\widehat f(\xi)|^2$ is continuous, because
  $f\mapsto\widehat f(\xi)$ is; a sum in $[0,\infty]$ of lower semicontinuous functions is
  lower semicontinuous (Fatou's lemma for series; Mathlib: `lowerSemicontinuous\_tsum`). -/
  have h : LowerSemicontinuous fun f : C(UnitAddTorus ι, ℝ) => ∑' ξ : ι → ℤ, ENNReal.ofReal
      (sobolevWeight s ξ * ‖mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ‖ ^ 2) :=
    lowerSemicontinuous_tsum fun ξ => Continuous.lowerSemicontinuous
      (ENNReal.continuous_ofReal.comp
        (continuous_const.mul ((continuous_norm.comp (continuous_mFourierCoeff ξ)).pow 2)))
  exact h

/-- The Sobolev ball is closed in `C(𝕋^d)` for the sup norm. -/
@[blueprint "lem:torus-sobolev-closed"
  (title := /-- The Sobolev ball is closed -/)
  (statement := /-- For all $s,R_0\in\mathbb R$ the Sobolev ball of order $s$ and radius $R_0$
    is a closed subset of $C(\mathbb T^d,\mathbb R)$ for the sup norm. -/)]
theorem isClosed_sobolevBall (s R₀ : ℝ) : IsClosed (sobolevBall (ι := ι) s R₀) := by
  /-- For $R_0<0$ the ball is empty. For $R_0\ge0$ it is a sublevel set of the lower
  semicontinuous Sobolev energy (`LowerSemicontinuous.isClosed\_preimage`). -/
  rcases lt_or_ge R₀ 0 with hR | hR
  · have h : sobolevBall (ι := ι) s R₀ = ∅ :=
      Set.eq_empty_of_forall_notMem fun f hf => (not_le.2 hR) hf.1
    rw [h]
    exact isClosed_empty
  · have h : sobolevBall (ι := ι) s R₀ =
        sobolevEnergy s ⁻¹' Set.Iic (ENNReal.ofReal (R₀ ^ 2)) := by
      ext f
      exact ⟨fun hf => hf.2, fun hf => ⟨hR, hf⟩⟩
    rw [h]
    exact (lowerSemicontinuous_sobolevEnergy s).isClosed_preimage _

/-- **The compact Sobolev embedding** on the torus: for `s > d / 2` the Sobolev ball is a
compact subset of `C(𝕋^d)` for the sup norm. -/
@[blueprint "lem:torus-sobolev-compact"
  (title := /-- Compactness of the Sobolev ball in $C(\mathbb T^d)$ -/)
  (statement := /-- Let $s>d/2$ and $R_0\in\mathbb R$. The Sobolev ball
    $U_0=\{u_0\in H^{s}(\mathbb T^d):\|u_0\|_{H^{s}}\le R_0\}$ is a compact subset of
    $C(\mathbb T^d)$ for the sup norm: ``since $s_0>d/2$, the Sobolev embedding is compact in
    the sense that $U_0\Subset C(\mathbb T^d)$''. \emph{Formalization.} The statement is the
    compactness of the ball itself, which is closed in $C(\mathbb T^d)$. -/)]
theorem isCompact_sobolevBall {s : ℝ} (hs : (Fintype.card ι : ℝ) / 2 < s) (R₀ : ℝ) :
    IsCompact (sobolevBall (ι := ι) s R₀) := by
  /-- Step 1. Fix an admissible H\"older exponent
  $\gamma:=\min\{1,(s-d/2)/2\}$: $0<\gamma\le1$ and $\gamma<s-d/2$. -/
  set γ : ℝ := min 1 ((s - (Fintype.card ι : ℝ) / 2) / 2) with hγ
  have hγ0 : 0 < γ := lt_min one_pos (by linarith)
  have hγ1 : γ ≤ 1 := min_le_left _ _
  have hγs : γ < s - (Fintype.card ι : ℝ) / 2 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  /-- Step 2. The ball is closed (lower semicontinuity of the energy), uniformly bounded
  ($\|f\|_\infty\le C_\infty(d,s)R_0$) and equicontinuous: all its elements share the modulus
  of continuity $t\mapsto C_{\gamma,d,s}R_0t^\gamma$ by the embedding into the H\"older
  functions. By the Arzel\`a--Ascoli theorem (Mathlib:
  `BoundedContinuousFunction.arzela\_ascoli₂`, through the isometry between $C(\mathbb T^d)$
  and the bounded continuous functions on the compact torus) it is compact. -/
  let e := ContinuousMap.isometryEquivBoundedOfCompact (UnitAddTorus ι) ℝ
  have hcl : IsClosed (e '' sobolevBall s R₀) :=
    e.toHomeomorph.isClosed_image.2 (isClosed_sobolevBall s R₀)
  have hcomp : IsCompact (e '' sobolevBall s R₀) := by
    refine BoundedContinuousFunction.arzela_ascoli₂
      (Metric.closedBall (0 : ℝ) (sobolevSupConst ι s * R₀)) (isCompact_closedBall _ _) _ hcl
      ?_ ?_
    · rintro g x ⟨f, hf, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact (f.norm_coe_le_norm x).trans (norm_le_of_mem_sobolevBall hs hf)
    · refine Metric.equicontinuous_of_continuity_modulus
        (fun t => sobolevHolderConst ι s γ * R₀ * t ^ γ) ?_ _ ?_
      · have h : ContinuousAt (fun t : ℝ => sobolevHolderConst ι s γ * R₀ * t ^ γ) 0 :=
          continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hγ0.le))
        have h0 := h.tendsto
        rwa [Real.zero_rpow hγ0.ne', mul_zero] at h0
      · rintro x y ⟨g, f, hf, rfl⟩
        rw [dist_eq_norm x y, Real.dist_eq]
        exact isHolder_of_mem_sobolevBall hγ0 hγ1 hγs hf x y
  exact e.toHomeomorph.isCompact_image.1 hcomp

end UnitAddTorus
