import Mathlib
import Architect
import NeuralOperator.ToMathlib.DuhamelOperator
import NeuralOperator.ToMathlib.FejerHolder
import NeuralOperator.ToMathlib.TorusHeatSmoothing

/-!
# Hölder balls on the unit torus: compactness and stability

General material (a candidate for Mathlib) on the Hölder condition
`UnitAddTorus.IsHolder A γ f` (`|f x - f y| ≤ A ‖x - y‖^γ` for the sup norm of the unit torus
`(ℝ / ℤ)^ι`, `NeuralOperator/ToMathlib/TorusHolder.lean`). It is independent of the modules of
the paper.

## Contents

* **Algebra of the condition**: `isHolder_zero`, `IsHolder.add`, `IsHolder.of_abs_sub_le`
  (a function whose increments are dominated by those of a Hölder function is Hölder with the
  same constant), `IsHolder.clip` (the pointwise clipping `x ↦ max a (min (f x) b)` does not
  increase the Hölder constant).
* **Hölder balls**: `holderBall R B γ = {f : ‖f‖_∞ ≤ R, |f x - f y| ≤ B ‖x - y‖^γ}` is closed
  in `C(𝕋^d)` (`isClosed_holderBall`) and, for `γ > 0`, compact (`isCompact_holderBall`,
  Arzelà–Ascoli).
* **Fejér averaging** does not increase the Hölder constant (`IsHolder.fejerCutoff`): the
  Fejér operator `P_N` is the convolution with a nonnegative kernel of mass `1`.
* **Integrals**: if `G(τ)` is `γ`-Hölder with constant `c(τ)` for almost every `τ ∈ (a, b]`
  and `c` is integrable, then the Bochner integral `∫_a^b G(τ) dτ ∈ C(𝕋^d)` is `γ`-Hölder with
  constant `∫_a^b c(τ) dτ` (`isHolder_intervalIntegral`).
* **The Duhamel term of the heat semigroup** (`isHolder_duhamelIntegral_heatSemigroup`): for a
  continuous `g : [0, T] → C(𝕋^d)` with `‖g(τ)‖_∞ ≤ Γ` on `[0, t]` and `0 < γ ≤ 1`,
  `∫₀ᵗ S(t - τ) g(τ) dτ` is `γ`-Hölder with constant
  `C^{heat}_{γ,d} Γ ∫₀ᵗ (t - τ)^{-γ/2} dτ = C^{heat}_{γ,d} Γ t^{1-γ/2} / (1 - γ/2)`: the
  weight `(t - τ)^{-γ/2}` is integrable because `γ < 2`. With the initial term
  (`isHolder_heatSemigroup_add_duhamelIntegral`): for `t > 0`,
  `S(t) f + ∫₀ᵗ S(t - τ) g(τ) dτ` is `γ`-Hölder with constant
  `C^{heat}_{γ,d} (t^{-γ/2} ‖f‖_∞ + Γ t^{1-γ/2} / (1 - γ/2))`.
* **The Fejér operator commutes with the Duhamel integral**
  (`fejerCutoff_duhamelIntegral_heatSemigroup`): `P_N ∫₀ᵗ S(t - τ) g(τ) dτ =
  ∫₀ᵗ P_N S(t - τ) g(τ) dτ`, so the truncated Duhamel term has the same Hölder constant
  (`isHolder_fejerCutoff_heatSemigroup_add_duhamelIntegral`).

## Normalization

The unit torus has total measure `1` and the distance is the sup-norm distance of
`(ℝ / ℤ)^ι`. In the coordinates of `ℝ^d / (2πℤ)^d` with the Euclidean distance a Hölder
seminorm changes by a fixed factor (between `(2π)^γ` and `(2π√d)^γ`), which only changes the
constants.

## Junk values

The Bochner integral of a non-integrable function is `0`: the integral lemma has the
interval-integrability of `G` and of `c` as hypotheses, and in the Duhamel lemmas the integrand
is continuous on `[0, t]` (hypothesis `ContinuousOn g (Icc 0 T)`), so every integral that
occurs is a genuine one. The real power `t ^ (-γ / 2)` at `t = 0` is `0` in Lean; the statement
with the initial term assumes `0 < t`.
-/

open MeasureTheory Set Filter
open scoped NNReal Topology

noncomputable section

/-- In this file the measure on `ℝ / ℤ` is normalised to have total mass 1, as in
`Mathlib.Analysis.Fourier.AddCircleMulti`. (The four local instances have explicit names: an
anonymous `local instance` gets a generated name that depends on the imports only, and two
modules with the same imports would then declare the same constant.) -/
local instance UnitAddTorus.HolderCompact.instMeasureSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

/-- The measure on `ℝ / ℤ` is a Haar measure. -/
local instance UnitAddTorus.HolderCompact.instIsAddHaarMeasure :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- The measure on `ℝ / ℤ` is a probability measure. -/
local instance UnitAddTorus.HolderCompact.instIsProbabilityMeasure :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The measure on `ℝ / ℤ` is invariant under negation (it is a regular Haar measure on an
abelian group). Used for the substitution `y ↦ x - y` in the convolution. -/
local instance UnitAddTorus.HolderCompact.instIsNegInvariant :
    Measure.IsNegInvariant (volume : Measure UnitAddCircle) :=
  haveI : Measure.Regular (AddCircle.haarAddCircle (T := 1)) :=
    inferInstanceAs (Measure.Regular (Measure.addHaarMeasure ⊤))
  inferInstanceAs (Measure.IsNegInvariant (AddCircle.haarAddCircle (T := 1)))

namespace UnitAddTorus

variable {ι : Type*} [Fintype ι]

/-! ### Algebra of the Hölder condition -/

/-- The zero function is Hölder with every nonnegative constant. -/
@[blueprint "lem:torus-holder-zero"
  (title := /-- The zero function is H\"older -/)
  (statement := /-- For $A\ge0$ and $\gamma\in\mathbb R$, the zero function on $\mathbb T^d$ is
    $\gamma$-H\"older with constant $A$. -/)]
theorem isHolder_zero {A : ℝ} (hA : 0 ≤ A) (γ : ℝ) :
    IsHolder A γ (0 : C(UnitAddTorus ι, ℝ)) := by
  intro x y
  rw [zero_apply, zero_apply, sub_self, abs_zero]
  exact mul_nonneg hA (Real.rpow_nonneg (norm_nonneg _) _)

/-- The sum of two Hölder functions is Hölder with the sum of the constants. -/
@[blueprint "lem:torus-holder-sum"
  (title := /-- Sum of H\"older functions -/)
  (statement := /-- If $f,g\in C(\mathbb T^d)$ are $\gamma$-H\"older with constants $A$ and
    $B$, then $f+g$ is $\gamma$-H\"older with constant $A+B$:
    $[f+g]_{C^{0,\gamma}}\le[f]_{C^{0,\gamma}}+[g]_{C^{0,\gamma}}$. -/)]
theorem IsHolder.add {A B γ : ℝ} {f g : C(UnitAddTorus ι, ℝ)} (hf : IsHolder A γ f)
    (hg : IsHolder B γ g) : IsHolder (A + B) γ (f + g) := by
  intro x y
  calc |(f + g) x - (f + g) y| = |(f x - f y) + (g x - g y)| := by
        rw [add_apply, add_apply, add_sub_add_comm]
    _ ≤ |f x - f y| + |g x - g y| := abs_add_le _ _
    _ ≤ A * ‖x - y‖ ^ γ + B * ‖x - y‖ ^ γ := add_le_add (hf x y) (hg x y)
    _ = (A + B) * ‖x - y‖ ^ γ := (add_mul _ _ _).symm

/-- A function whose increments are dominated by those of a Hölder function is Hölder with the
same constant. -/
@[blueprint "lem:torus-holder-dominated"
  (title := /-- Dominated increments -/)
  (statement := /-- Let $f\in C(\mathbb T^d)$ be $\gamma$-H\"older with constant $A$ and let
    $g\in C(\mathbb T^d)$ satisfy $|g(x)-g(y)|\le|f(x)-f(y)|$ for all $x,y$. Then $g$ is
    $\gamma$-H\"older with constant $A$. -/)]
theorem IsHolder.of_abs_sub_le {A γ : ℝ} {f g : C(UnitAddTorus ι, ℝ)} (hf : IsHolder A γ f)
    (hg : ∀ x y : UnitAddTorus ι, |g x - g y| ≤ |f x - f y|) : IsHolder A γ g :=
  fun x y => (hg x y).trans (hf x y)

/-- The clipping `s ↦ max a (min s b)` of the real line is nonexpansive. -/
@[blueprint "lem:torus-holder-clip-real"
  (title := /-- The clipping of the real line is nonexpansive -/)
  (statement := /-- For all real $a,b,s,t$,
    $|\max\{a,\min\{s,b\}\}-\max\{a,\min\{t,b\}\}|\le|s-t|$. -/)]
theorem abs_max_min_sub_max_min_le (a b s t : ℝ) :
    |max a (min s b) - max a (min t b)| ≤ |s - t| := by
  /-- $s\mapsto\min\{s,b\}$ and $s\mapsto\max\{a,s\}$ are $1$-Lipschitz
  (`LipschitzWith.min\_const`, `LipschitzWith.const\_max`). -/
  have h := ((LipschitzWith.id.min_const b).const_max a).dist_le_mul s t
  rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h

/-- **Pointwise clipping does not increase the Hölder constant**: if `f` is `γ`-Hölder with
constant `A` and `g(x) = max a (min (f x) b)`, then `g` is `γ`-Hölder with constant `A`. -/
@[blueprint "lem:torus-holder-clip"
  (title := /-- Pointwise clipping does not increase the H\"older seminorm -/)
  (statement := /-- Let $a,b\in\mathbb R$, let $f\in C(\mathbb T^d)$ be $\gamma$-H\"older with
    constant $A$ and let $g\in C(\mathbb T^d)$ be its pointwise clipping,
    $g(x)=\max\{a,\min\{f(x),b\}\}$. Then $g$ is $\gamma$-H\"older with constant $A$:
    $[\mathcal P_Rf]_{C^{0,\gamma}}\le[f]_{C^{0,\gamma}}$ for the clipping
    $\mathcal P_R$ to $[-R,R]$. -/)]
theorem IsHolder.clip {A γ a b : ℝ} {f g : C(UnitAddTorus ι, ℝ)} (hf : IsHolder A γ f)
    (hg : ∀ x : UnitAddTorus ι, g x = max a (min (f x) b)) : IsHolder A γ g := by
  /-- The clipping of the real line is nonexpansive
  (Lemma \ref{lem:torus-holder-clip-real}), so $|g(x)-g(y)|\le|f(x)-f(y)|$; apply
  Lemma \ref{lem:torus-holder-dominated}. -/
  refine hf.of_abs_sub_le fun x y => ?_
  rw [hg x, hg y]
  exact abs_max_min_sub_max_min_le a b (f x) (f y)

/-! ### Hölder balls -/

/-- The set of the `γ`-Hölder functions with constant `A` is closed in `C(𝕋^d)`. -/
@[blueprint "lem:torus-holder-closed"
  (title := /-- The H\"older condition is closed -/)
  (statement := /-- For all real $A$ and $\gamma$, the set of the functions
    $f\in C(\mathbb T^d,\mathbb R)$ with $|f(x)-f(y)|\le A\|x-y\|^\gamma$ for all $x,y$ is
    closed for the sup norm. -/)]
theorem isClosed_setOf_isHolder (A γ : ℝ) :
    IsClosed {f : C(UnitAddTorus ι, ℝ) | IsHolder A γ f} := by
  /-- It is the intersection over $x,y$ of the sets $\{f:|f(x)-f(y)|\le A\|x-y\|^\gamma\}$,
  which are closed because the point evaluations are continuous. -/
  have h : {f : C(UnitAddTorus ι, ℝ) | IsHolder A γ f} =
      ⋂ x : UnitAddTorus ι, ⋂ y : UnitAddTorus ι,
        {f : C(UnitAddTorus ι, ℝ) | |f x - f y| ≤ A * ‖x - y‖ ^ γ} := by
    ext f
    simp only [mem_ofPred_eq, mem_iInter]
    exact Iff.rfl
  rw [h]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_le
    (continuous_abs.comp ((continuous_eval_const x).sub (continuous_eval_const y)))
    continuous_const

/-- The Hölder ball `{f ∈ C(𝕋^d) : ‖f‖_∞ ≤ R, |f x - f y| ≤ B ‖x - y‖^γ}`. -/
@[blueprint "def:torus-holder-ball"
  (title := /-- H\"older ball -/)
  (statement := /-- For real $R$, $B$ and $\gamma$, the \emph{H\"older ball} is
    \[
      \{f\in C(\mathbb T^d,\mathbb R):\|f\|_{L^\infty}\le R,\ [f]_{C^{0,\gamma}}\le B\}
      =\{f:\|f\|_\infty\le R,\ |f(x)-f(y)|\le B\|x-y\|^\gamma\ (x,y\in\mathbb T^d)\} .
    \]
    \emph{Formalization.} Unit torus $(\mathbb R/\mathbb Z)^d$ with the sup-norm distance
    $\|x-y\|=\max_i\|x_i-y_i\|$; the definition is made for all real $R$, $B$, $\gamma$ (for
    $d\ge1$ the set is empty if $R<0$ or $B<0$). -/)]
def holderBall (R B γ : ℝ) : Set C(UnitAddTorus ι, ℝ) :=
  {f | ‖f‖ ≤ R ∧ IsHolder B γ f}

@[blueprint "def:torus-holder-ball"
  (statement := /-- (Membership.) $f$ belongs to the H\"older ball if and only if
    $\|f\|_\infty\le R$ and $f$ is $\gamma$-H\"older with constant $B$. -/)]
theorem mem_holderBall_iff {R B γ : ℝ} {f : C(UnitAddTorus ι, ℝ)} :
    f ∈ holderBall R B γ ↔ ‖f‖ ≤ R ∧ IsHolder B γ f := Iff.rfl

/-- The Hölder ball is monotone in the two radii. -/
@[blueprint "lem:torus-holder-ball-mono"
  (title := /-- Monotonicity of the H\"older ball -/)
  (statement := /-- If $R\le R'$ and $B\le B'$, the H\"older ball of radii $(R,B)$ is
    contained in the one of radii $(R',B')$ (same exponent $\gamma$). -/)]
theorem holderBall_mono {R R' B B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') (γ : ℝ) :
    holderBall (ι := ι) R B γ ⊆ holderBall R' B' γ :=
  fun _ hf => ⟨hf.1.trans hR, hf.2.mono hB⟩

/-- The Hölder ball is closed in `C(𝕋^d)` for the sup norm. -/
@[blueprint "lem:torus-holder-ball-closed"
  (title := /-- The H\"older ball is closed -/)
  (statement := /-- For all real $R$, $B$, $\gamma$ the H\"older ball
    $\{f:\|f\|_\infty\le R,\ [f]_{C^{0,\gamma}}\le B\}$ is a closed subset of
    $C(\mathbb T^d,\mathbb R)$ for the sup norm. -/)]
theorem isClosed_holderBall (R B γ : ℝ) : IsClosed (holderBall (ι := ι) R B γ) := by
  /-- It is the intersection of the closed ball of radius $R$ and of the closed set of
  Lemma \ref{lem:torus-holder-closed}. -/
  have h : holderBall (ι := ι) R B γ =
      Metric.closedBall 0 R ∩ {f : C(UnitAddTorus ι, ℝ) | IsHolder B γ f} := by
    ext f
    rw [mem_inter_iff, mem_closedBall_zero_iff]
    exact Iff.rfl
  rw [h]
  exact Metric.isClosed_closedBall.inter (isClosed_setOf_isHolder B γ)

/-- **Compactness of the Hölder ball** (Arzelà–Ascoli): for `γ > 0` the Hölder ball is a
compact subset of `C(𝕋^d)` for the sup norm. -/
@[blueprint "lem:torus-holder-ball-compact"
  (title := /-- Compactness of the H\"older ball in $C(\mathbb T^d)$ -/)
  (statement := /-- Let $\gamma>0$ and $R,B\in\mathbb R$. The H\"older ball
    \[
      \{f\in C(\mathbb T^d):\|f\|_{L^\infty}\le R,\ [f]_{C^{0,\gamma}}\le B\}
    \]
    is closed and compact in $C(\mathbb T^d)$ for the sup norm, by the Arzel\`a--Ascoli
    theorem. -/)]
theorem isCompact_holderBall {γ : ℝ} (hγ : 0 < γ) (R B : ℝ) :
    IsCompact (holderBall (ι := ι) R B γ) := by
  /-- The ball is closed (Lemma \ref{lem:torus-holder-ball-closed}), uniformly bounded by $R$
  and equicontinuous: all its elements share the modulus of continuity
  $t\mapsto Bt^\gamma$, which tends to $0$ at $0$ because $\gamma>0$. By the
  Arzel\`a--Ascoli theorem (Mathlib: `BoundedContinuousFunction.arzela\_ascoli₂`, through the
  isometry between $C(\mathbb T^d)$ and the bounded continuous functions on the compact
  torus) it is compact. -/
  let e := ContinuousMap.isometryEquivBoundedOfCompact (UnitAddTorus ι) ℝ
  have hcl : IsClosed (e '' holderBall R B γ) :=
    e.toHomeomorph.isClosed_image.2 (isClosed_holderBall R B γ)
  have hcomp : IsCompact (e '' holderBall R B γ) := by
    refine BoundedContinuousFunction.arzela_ascoli₂
      (Metric.closedBall (0 : ℝ) R) (isCompact_closedBall _ _) _ hcl ?_ ?_
    · rintro g x ⟨f, hf, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact (f.norm_coe_le_norm x).trans hf.1
    · refine Metric.equicontinuous_of_continuity_modulus (fun t => B * t ^ γ) ?_ _ ?_
      · have h : ContinuousAt (fun t : ℝ => B * t ^ γ) 0 :=
          continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hγ.le))
        have h0 := h.tendsto
        rwa [Real.zero_rpow hγ.ne', mul_zero] at h0
      · rintro x y ⟨g, f, hf, rfl⟩
        rw [dist_eq_norm x y, Real.dist_eq]
        exact hf.2 x y
  exact e.toHomeomorph.isCompact_image.1 hcomp

/-! ### Fejér averaging -/

/-- **The Fejér operator does not increase the Hölder seminorm**: if `f` is `γ`-Hölder with
constant `A`, so is `P_N f`, for every `N`. No sign condition on `A` or `γ` is needed. -/
@[blueprint "lem:torus-holder-fejer"
  (title := /-- Fej\'er averaging does not increase the H\"older seminorm -/)
  (statement := /-- If $f\in C(\mathbb T^d,\mathbb R)$ is $\gamma$-H\"older with constant $A$,
    then so is $P_Nf$ for every $N\in\mathbb N$:
    $[P_Nf]_{C^{0,\gamma}}\le[f]_{C^{0,\gamma}}$.

    \emph{Formalization.} Unit torus, H\"older condition for the sup norm of the torus
    (`IsHolder`), all real $A$ and $\gamma$. -/)]
theorem IsHolder.fejerCutoff {A γ : ℝ} {f : C(UnitAddTorus ι, ℝ)} (hf : IsHolder A γ f)
    (N : ℕ) : IsHolder A γ (UnitAddTorus.fejerCutoff ι N f) := by
  intro x y
  have hc := continuous_fejerKernel (ι := ι) N
  /-- Step 1. By the convolution form of $P_N$
  (Lemma \ref{lem:tm-fejer-cutoff-convolution}) and the substitution $z=x-y'$
  (`integral\_sub\_left\_eq\_self`), $(P_Nf)(x)=\int K_N(z)f(x-z)\,dz$: $P_Nf$ is an average
  of translates of $f$. -/
  have e : ∀ x : UnitAddTorus ι,
      UnitAddTorus.fejerCutoff ι N f x = ∫ z, fejerKernel N z * f (x - z) := by
    intro x
    rw [fejerCutoff_apply_eq_integral,
      ← integral_sub_left_eq_self (fun z : UnitAddTorus ι => fejerKernel N z * f (x - z)) volume x]
    simp only [sub_sub_cancel]
  have hI : ∀ x : UnitAddTorus ι,
      Integrable fun z : UnitAddTorus ι => fejerKernel N z * f (x - z) :=
    fun x => integrable_of_continuous (by fun_prop)
  /-- Step 2. Since $K_N\ge0$, $\int K_N=1$ and $(x-z)-(y-z)=x-y$,
  \[
    |(P_Nf)(x)-(P_Nf)(y)|\le\int K_N(z)\,|f(x-z)-f(y-z)|\,dz
    \le\int K_N(z)\,A\|x-y\|^\gamma\,dz=A\|x-y\|^\gamma .
  \] -/
  rw [e x, e y, ← integral_sub (hI x) (hI y)]
  calc |∫ z : UnitAddTorus ι, (fejerKernel N z * f (x - z) - fejerKernel N z * f (y - z))|
      ≤ ∫ z : UnitAddTorus ι, |fejerKernel N z * f (x - z) - fejerKernel N z * f (y - z)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z : UnitAddTorus ι, fejerKernel N z * (A * ‖x - y‖ ^ γ) :=
        integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _)
          ((integrable_of_continuous hc).mul_const _) (ae_of_all _ fun z => by
            simp only
            rw [← mul_sub, abs_mul, abs_of_nonneg (fejerKernel_nonneg N z)]
            refine mul_le_mul_of_nonneg_left ?_ (fejerKernel_nonneg N z)
            have h1 := hf (x - z) (y - z)
            rwa [sub_sub_sub_cancel_right] at h1)
    _ = A * ‖x - y‖ ^ γ := by rw [integral_mul_const, integral_fejerKernel, one_mul]

/-! ### Integrals of Hölder functions -/

/-- **Hölder constant of an integral**: if `G(τ)` is `γ`-Hölder with constant `c(τ)` for almost
every `τ ∈ (a, b]`, and `G` and `c` are integrable on `[a, b]`, then the Bochner integral
`∫_a^b G(τ) dτ` is `γ`-Hölder with constant `∫_a^b c(τ) dτ`. -/
@[blueprint "lem:torus-holder-integral"
  (title := /-- H\"older constant of an integral -/)
  (statement := /-- Let $a\le b$, $\gamma\in\mathbb R$, let
    $G:\mathbb R\to C(\mathbb T^d,\mathbb R)$ be Bochner integrable on $[a,b]$ and
    $c:\mathbb R\to\mathbb R$ integrable on $[a,b]$, and assume that $G(\tau)$ is
    $\gamma$-H\"older with constant $c(\tau)$ for almost every $\tau\in(a,b]$. Then the
    function $x\mapsto\int_a^bG(\tau)(x)\,d\tau$, which is the Bochner integral
    $\int_a^bG(\tau)\,d\tau\in C(\mathbb T^d)$, is $\gamma$-H\"older with constant
    $\int_a^bc(\tau)\,d\tau$:
    \[
      \Bigl[\int_a^bG(\tau)\,d\tau\Bigr]_{C^{0,\gamma}}
      \le\int_a^b[G(\tau)]_{C^{0,\gamma}}\,d\tau .
    \] -/)]
theorem isHolder_intervalIntegral {a b : ℝ} (hab : a ≤ b) {γ : ℝ}
    {G : ℝ → C(UnitAddTorus ι, ℝ)} {c : ℝ → ℝ} (hG : IntervalIntegrable G volume a b)
    (hc : IntervalIntegrable c volume a b)
    (h : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Ioc a b → IsHolder (c τ) γ (G τ)) :
    IsHolder (∫ τ in a..b, c τ) γ (∫ τ in a..b, G τ) := by
  intro x y
  /-- Step 1. The map $f\mapsto f(x)-f(y)$ is a continuous linear functional on
  $C(\mathbb T^d)$, so it commutes with the Bochner integral
  (`ContinuousLinearMap.intervalIntegral\_comp\_comm`):
  $\bigl(\int_a^bG\bigr)(x)-\bigl(\int_a^bG\bigr)(y)
    =\int_a^b\bigl(G(\tau)(x)-G(\tau)(y)\bigr)\,d\tau$. -/
  set Λ : C(UnitAddTorus ι, ℝ) →L[ℝ] ℝ :=
    ContinuousMap.evalCLM ℝ x - ContinuousMap.evalCLM ℝ y with hΛ
  have e1 : (∫ τ in a..b, G τ) x - (∫ τ in a..b, G τ) y = ∫ τ in a..b, Λ (G τ) :=
    (Λ.intervalIntegral_comp_comm hG).symm
  /-- Step 2. For almost every $\tau\in(a,b]$,
  $|G(\tau)(x)-G(\tau)(y)|\le c(\tau)\|x-y\|^\gamma$, and the right-hand side is integrable;
  integrate (`intervalIntegral.norm\_integral\_le\_of\_norm\_le`). -/
  have hae : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Ioc a b → ‖Λ (G τ)‖ ≤ c τ * ‖x - y‖ ^ γ := by
    filter_upwards [h] with τ hτ hτ'
    rw [Real.norm_eq_abs]
    exact hτ hτ' x y
  have h3 := intervalIntegral.norm_integral_le_of_norm_le hab hae (hc.mul_const _)
  rw [intervalIntegral.integral_mul_const, Real.norm_eq_abs] at h3
  rw [e1]
  exact h3

/-! ### The Duhamel term of the heat semigroup -/

/-- **Hölder smoothing of the Duhamel term**: for a continuous `g : [0, T] → C(𝕋^d)` with
`‖g(τ)‖ ≤ Γ` on `[0, t]`, `0 ≤ t ≤ T` and `0 < γ ≤ 1`, the Duhamel integral
`∫₀ᵗ S(t - τ) g(τ) dτ` of the heat semigroup is `γ`-Hölder with constant
`C^{heat}_{γ,d} Γ t^{1-γ/2} / (1 - γ/2)`. -/
@[blueprint "lem:torus-holder-duhamel"
  (title := /-- H\"older smoothing of the Duhamel term -/)
  (statement := /-- Let $0<\gamma\le1$, $0\le t\le T$, and let
    $g:[0,T]\to C(\mathbb T^d)$ be continuous with $\|g(\tau)\|_{L^\infty}\le\Gamma$ for
    $\tau\in[0,t]$. Then
    $\mathcal K[g](t)=\int_0^te^{(t-\tau)\Delta_{\mathbb T^d}}g(\tau)\,d\tau$ satisfies
    \[
      [\mathcal K[g](t)]_{C^{0,\gamma}}
      \le C^{\rm heat}_{\gamma,d}\,\Gamma\int_0^t(t-\tau)^{-\gamma/2}\,d\tau
      =C^{\rm heat}_{\gamma,d}\,\Gamma\,\frac{t^{1-\gamma/2}}{1-\gamma/2},
      \qquad C^{\rm heat}_{\gamma,d}=2d\,\pi^{\gamma/2}.
    \]
    The weight $(t-\tau)^{-\gamma/2}$ is singular at $\tau=t$ and integrable because
    $\gamma<2$.

    \emph{Formalization.} Unit torus and the H\"older condition for its sup-norm distance;
    $g$ is a function on $\mathbb R$, continuous on $[0,T]$; $\gamma=1$ is allowed. -/)]
theorem isHolder_duhamelIntegral_heatSemigroup {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {T t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) {g : ℝ → C(UnitAddTorus ι, ℝ)}
    (hg : ContinuousOn g (Icc (0 : ℝ) T)) {Γ : ℝ} (hΓ : ∀ τ ∈ Icc (0 : ℝ) t, ‖g τ‖ ≤ Γ) :
    IsHolder (heatHolderConst ι γ * Γ * (t ^ (1 - γ / 2) / (1 - γ / 2))) γ
      (Duhamel.duhamelIntegral (heatSemigroup ι) g t) := by
  have hC := heatHolderConst_nonneg ι γ
  /-- Step 1. The integrand $\tau\mapsto S(t-\tau)g(\tau)$ is continuous on $[0,t]$
  (Lemma \ref{lem:tm-duhamel-integrand}; the heat semigroup is bounded by $1$ and strongly
  continuous), hence integrable. -/
  have hS : Duhamel.IsBoundedStronglyContinuous (heatSemigroup ι) T 1 :=
    Duhamel.IsBoundedStronglyContinuous.of_continuous
      (fun s => (norm_heatSemigroup_le s).trans_eq NNReal.coe_one.symm)
      continuous_heatSemigroup_apply T
  have hi : IntervalIntegrable (fun τ => heatSemigroup ι (t - τ) (g τ)) volume 0 t :=
    ((Duhamel.continuousOn_duhamel_integrand hS hg ht).mono
      (uIcc_of_le ht.1).subset).intervalIntegrable
  /-- Step 2. The weight $\tau\mapsto(t-\tau)^{-\gamma/2}$ is integrable on $[0,t]$ because
  $-\gamma/2>-1$ (`intervalIntegral.intervalIntegrable\_rpow'` and the substitution
  $x=t-\tau$), and $\int_0^t(t-\tau)^{-\gamma/2}\,d\tau=t^{1-\gamma/2}/(1-\gamma/2)$
  (`integral\_rpow`). -/
  have ha : (-1 : ℝ) < -γ / 2 := by linarith
  have hw0 : IntervalIntegrable (fun τ : ℝ => (t - τ) ^ (-γ / 2)) volume 0 t := by
    have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) ha).comp_sub_left t
    simpa using h1.symm
  have hw : IntervalIntegrable (fun τ : ℝ => heatHolderConst ι γ * Γ * (t - τ) ^ (-γ / 2))
      volume 0 t := hw0.const_mul _
  have hint : ∫ τ in (0 : ℝ)..t, heatHolderConst ι γ * Γ * (t - τ) ^ (-γ / 2) =
      heatHolderConst ι γ * Γ * (t ^ (1 - γ / 2) / (1 - γ / 2)) := by
    have e2 : -γ / 2 + 1 = 1 - γ / 2 := by ring
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-γ / 2)) t, sub_self, sub_zero,
      integral_rpow (Or.inl ha), Real.zero_rpow (by linarith), sub_zero, e2]
  /-- Step 3. For $0<\tau<t$, by the H\"older smoothing estimate of the heat semigroup
  (Lemma \ref{lem:torus-heat-holder-smoothing}) with $s=t-\tau>0$, $S(t-\tau)g(\tau)$ is
  $\gamma$-H\"older with constant
  $C^{\rm heat}_{\gamma,d}(t-\tau)^{-\gamma/2}\|g(\tau)\|
    \le C^{\rm heat}_{\gamma,d}\,\Gamma\,(t-\tau)^{-\gamma/2}$. This holds for almost every
  $\tau\in(0,t]$ (all $\tau\ne t$). -/
  have hae : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Ioc (0 : ℝ) t →
      IsHolder (heatHolderConst ι γ * Γ * (t - τ) ^ (-γ / 2)) γ
        (heatSemigroup ι (t - τ) (g τ)) := by
    have hne : ∀ᵐ τ ∂(volume : Measure ℝ), τ ≠ t := compl_mem_ae_iff.2 (measure_singleton t)
    filter_upwards [hne] with τ hτ hτ'
    have hpos : 0 < t - τ := sub_pos.2 (lt_of_le_of_ne hτ'.2 hτ)
    refine (isHolder_heatSemigroup hpos hγ0 hγ1 (g τ)).mono ?_
    have h2 : (t - τ) ^ (-γ / 2) * ‖g τ‖ ≤ (t - τ) ^ (-γ / 2) * Γ :=
      mul_le_mul_of_nonneg_left (hΓ τ ⟨hτ'.1.le, hτ'.2⟩) (Real.rpow_nonneg hpos.le _)
    calc heatHolderConst ι γ * (t - τ) ^ (-γ / 2) * ‖g τ‖
        = heatHolderConst ι γ * ((t - τ) ^ (-γ / 2) * ‖g τ‖) := mul_assoc _ _ _
      _ ≤ heatHolderConst ι γ * ((t - τ) ^ (-γ / 2) * Γ) := mul_le_mul_of_nonneg_left h2 hC
      _ = heatHolderConst ι γ * Γ * (t - τ) ^ (-γ / 2) := by ring
  /-- Step 4. Apply the bound for the H\"older constant of an integral
  (Lemma \ref{lem:torus-holder-integral}). -/
  have h4 := isHolder_intervalIntegral ht.1 hi hw hae
  rw [hint] at h4
  exact h4

/-- **Hölder bound of a mild solution at a positive time**: for `t > 0`, `f ∈ C(𝕋^d)` and a
continuous `g` with `‖g(τ)‖ ≤ Γ` on `[0, t]`, the function
`S(t) f + ∫₀ᵗ S(t - τ) g(τ) dτ` is `γ`-Hölder with constant
`C^{heat}_{γ,d} (t^{-γ/2} ‖f‖ + Γ t^{1-γ/2} / (1 - γ/2))`. -/
@[blueprint "lem:torus-holder-mild"
  (title := /-- H\"older bound of the Duhamel formula at a positive time -/)
  (statement := /-- Let $0<\gamma\le1$, $0<t\le T$, $f\in C(\mathbb T^d)$, and let
    $g:[0,T]\to C(\mathbb T^d)$ be continuous with $\|g(\tau)\|_{L^\infty}\le\Gamma$ for
    $\tau\in[0,t]$. Then
    $w:=e^{t\Delta_{\mathbb T^d}}f+\int_0^te^{(t-\tau)\Delta_{\mathbb T^d}}g(\tau)\,d\tau$
    satisfies
    \[
      [w]_{C^{0,\gamma}}\le C^{\rm heat}_{\gamma,d}
      \Bigl(t^{-\gamma/2}\|f\|_{L^\infty}+\Gamma\int_0^t(t-\tau)^{-\gamma/2}\,d\tau\Bigr)
      =C^{\rm heat}_{\gamma,d}
      \Bigl(t^{-\gamma/2}\|f\|_{L^\infty}+\Gamma\,\frac{t^{1-\gamma/2}}{1-\gamma/2}\Bigr).
    \]
    This is the heat-semigroup estimate applied to the initial term and to the Duhamel
    term. The hypothesis $t>0$ is needed: for $t=0$, $w=f$ is an arbitrary continuous
    function. -/)]
theorem isHolder_heatSemigroup_add_duhamelIntegral {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {T t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (f : C(UnitAddTorus ι, ℝ))
    {g : ℝ → C(UnitAddTorus ι, ℝ)} (hg : ContinuousOn g (Icc (0 : ℝ) T)) {Γ : ℝ}
    (hΓ : ∀ τ ∈ Icc (0 : ℝ) t, ‖g τ‖ ≤ Γ) :
    IsHolder (heatHolderConst ι γ * (t ^ (-γ / 2) * ‖f‖ + Γ * (t ^ (1 - γ / 2) / (1 - γ / 2))))
      γ (heatSemigroup ι t f + Duhamel.duhamelIntegral (heatSemigroup ι) g t) := by
  /-- The initial term is $\gamma$-H\"older with constant
  $C^{\rm heat}_{\gamma,d}t^{-\gamma/2}\|f\|$ (Lemma \ref{lem:torus-heat-holder-smoothing})
  and the Duhamel term with constant
  $C^{\rm heat}_{\gamma,d}\Gamma t^{1-\gamma/2}/(1-\gamma/2)$
  (Lemma \ref{lem:torus-holder-duhamel}); add (Lemma \ref{lem:torus-holder-sum}). -/
  have h1 := isHolder_heatSemigroup ht0 hγ0 hγ1 f
  have h2 := isHolder_duhamelIntegral_heatSemigroup hγ0 hγ1 ⟨ht0.le, htT⟩ hg hΓ
  refine (h1.add h2).mono (le_of_eq ?_)
  ring

/-- **The Fejér operator commutes with the Duhamel integral of the heat semigroup**:
`P_N ∫₀ᵗ S(t - τ) g(τ) dτ = ∫₀ᵗ P_N S(t - τ) g(τ) dτ` for a continuous `g`. -/
@[blueprint "lem:torus-holder-fejer-duhamel"
  (title := /-- The Fej\'er operator commutes with the Duhamel integral -/)
  (statement := /-- Let $0\le t\le T$ and let $g:[0,T]\to C(\mathbb T^d)$ be continuous. Then,
    with $S_N(s)=P_Ne^{s\Delta_{\mathbb T^d}}$,
    \[
      \mathcal K_N[g](t)=\int_0^tS_N(t-\tau)g(\tau)\,d\tau
      =P_N\int_0^te^{(t-\tau)\Delta_{\mathbb T^d}}g(\tau)\,d\tau=P_N\,\mathcal K[g](t) .
    \] -/)]
theorem fejerCutoff_duhamelIntegral_heatSemigroup (N : ℕ) {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {g : ℝ → C(UnitAddTorus ι, ℝ)} (hg : ContinuousOn g (Icc (0 : ℝ) T)) :
    Duhamel.duhamelIntegral (fun s => (fejerCutoff ι N).comp (heatSemigroup ι s)) g t =
      fejerCutoff ι N (Duhamel.duhamelIntegral (heatSemigroup ι) g t) := by
  /-- The integrand $\tau\mapsto e^{(t-\tau)\Delta}g(\tau)$ is continuous on $[0,t]$, hence
  Bochner integrable, and the bounded operator $P_N$ commutes with the Bochner integral
  (`ContinuousLinearMap.intervalIntegral\_comp\_comm`). -/
  have hS : Duhamel.IsBoundedStronglyContinuous (heatSemigroup ι) T 1 :=
    Duhamel.IsBoundedStronglyContinuous.of_continuous
      (fun s => (norm_heatSemigroup_le s).trans_eq NNReal.coe_one.symm)
      continuous_heatSemigroup_apply T
  have hi : IntervalIntegrable (fun τ => heatSemigroup ι (t - τ) (g τ)) volume 0 t :=
    ((Duhamel.continuousOn_duhamel_integrand hS hg ht).mono
      (uIcc_of_le ht.1).subset).intervalIntegrable
  exact (fejerCutoff ι N).intervalIntegral_comp_comm hi

/-- **Hölder bound of the Fejér-truncated Duhamel formula at a positive time**: the function
`P_N S(t) f + ∫₀ᵗ P_N S(t - τ) g(τ) dτ` has the Hölder constant of the untruncated one. -/
@[blueprint "lem:torus-holder-mild-fejer"
  (title := /-- H\"older bound of the truncated Duhamel formula at a positive time -/)
  (statement := /-- Let $0<\gamma\le1$, $0<t\le T$, $N\in\mathbb N$, $f\in C(\mathbb T^d)$,
    and let $g:[0,T]\to C(\mathbb T^d)$ be continuous with
    $\|g(\tau)\|_{L^\infty}\le\Gamma$ for $\tau\in[0,t]$. Then
    $w_N:=S_N(t)f+\mathcal K_N[g](t)$, $S_N(s)=P_Ne^{s\Delta_{\mathbb T^d}}$, satisfies
    \[
      [w_N]_{C^{0,\gamma}}\le C^{\rm heat}_{\gamma,d}
      \Bigl(t^{-\gamma/2}\|f\|_{L^\infty}+\Gamma\,\frac{t^{1-\gamma/2}}{1-\gamma/2}\Bigr),
    \]
    uniformly in $N$: Fej\'er averaging does not increase the H\"older seminorm. -/)]
theorem isHolder_fejerCutoff_heatSemigroup_add_duhamelIntegral (N : ℕ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) {T t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (f : C(UnitAddTorus ι, ℝ))
    {g : ℝ → C(UnitAddTorus ι, ℝ)} (hg : ContinuousOn g (Icc (0 : ℝ) T)) {Γ : ℝ}
    (hΓ : ∀ τ ∈ Icc (0 : ℝ) t, ‖g τ‖ ≤ Γ) :
    IsHolder (heatHolderConst ι γ * (t ^ (-γ / 2) * ‖f‖ + Γ * (t ^ (1 - γ / 2) / (1 - γ / 2))))
      γ (fejerCutoff ι N (heatSemigroup ι t f) +
        Duhamel.duhamelIntegral (fun s => (fejerCutoff ι N).comp (heatSemigroup ι s)) g t) := by
  /-- By Lemma \ref{lem:torus-holder-fejer-duhamel},
  $w_N=P_N\bigl(e^{t\Delta}f+\mathcal K[g](t)\bigr)$; apply
  Lemma \ref{lem:torus-holder-mild} and Lemma \ref{lem:torus-holder-fejer}. -/
  rw [fejerCutoff_duhamelIntegral_heatSemigroup N ⟨ht0.le, htT⟩ hg, ← map_add]
  exact (isHolder_heatSemigroup_add_duhamelIntegral hγ0 hγ1 ht0 htT f hg hΓ).fejerCutoff N

end UnitAddTorus
