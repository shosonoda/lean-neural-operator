import Mathlib
import Architect

/-!
# Hölder continuity on the unit torus

General material (a candidate for Mathlib): the Hölder condition for real continuous functions on
the unit torus `UnitAddTorus ι = (ℝ / ℤ)^ι`, with respect to the sup norm `‖x‖ = max_i ‖x_i‖` of
the torus (`‖x_i‖` is the distance of a representative of `x_i` to the nearest integer).

It is the common language of the three ingredients of the explicit Fourier truncation rate
(`prop:F:fourier-rate` of the paper): the Fejér approximation rate for Hölder functions, the
Sobolev embedding `H^s ⊂ C^{0,γ}` and the smoothing estimate of the heat semigroup.

## Normalization

The paper works on `ℝ^d / (2πℤ)^d`; in the coordinates `y = x / (2π)` of the unit torus a Hölder
seminorm changes by the factor `(2π)^γ`, which is absorbed in the constants.
-/

namespace UnitAddTorus

variable {ι : Type*} [Fintype ι]

/-- `IsHolder A γ f`: the function `f` is `γ`-Hölder with constant `A` on the unit torus. -/
@[blueprint "def:torus-holder"
  (title := /-- Hölder condition on the torus -/)
  (statement := /-- For $A\ge0$ and $\gamma>0$, a function $f\in C(\mathbb T^d)$ is
    \emph{$\gamma$-H\"older with constant $A$} if
    \[
      |f(x)-f(y)|\le A\,\|x-y\|^\gamma\qquad(x,y\in\mathbb T^d),
    \]
    where $\|x\|=\max_i\|x_i\|$ and $\|x_i\|$ is the distance of a representative of $x_i$ to
    $\mathbb Z$. The smallest such $A$ is the H\"older seminorm $[f]_{C^{0,\gamma}}$ of the
    unit torus. -/)]
def IsHolder (A γ : ℝ) (f : C(UnitAddTorus ι, ℝ)) : Prop :=
  ∀ x y : UnitAddTorus ι, |f x - f y| ≤ A * ‖x - y‖ ^ γ

@[blueprint "lem:torus-holder-mono"
  (title := /-- Monotonicity in the constant -/)
  (statement := /-- If $f$ is $\gamma$-H\"older with constant $A$ and $A\le A'$, then $f$ is
    $\gamma$-H\"older with constant $A'$. -/)]
theorem IsHolder.mono {A A' γ : ℝ} {f : C(UnitAddTorus ι, ℝ)} (hf : IsHolder A γ f)
    (hA : A ≤ A') : IsHolder A' γ f := fun x y =>
  (hf x y).trans (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (norm_nonneg _) _))

@[blueprint "lem:torus-holder-add"
  (title := /-- Translation form of the H\"older condition -/)
  (statement := /-- A function $f\in C(\mathbb T^d)$ is $\gamma$-H\"older with constant $A$ if
    and only if $|f(x+h)-f(x)|\le A\|h\|^\gamma$ for all $x,h\in\mathbb T^d$. -/)]
theorem isHolder_iff_add {A γ : ℝ} {f : C(UnitAddTorus ι, ℝ)} :
    IsHolder A γ f ↔ ∀ x h : UnitAddTorus ι, |f (x + h) - f x| ≤ A * ‖h‖ ^ γ := by
  constructor
  · intro hf x h
    simpa using hf (x + h) x
  · intro hf x y
    simpa using hf y (x - y)

end UnitAddTorus
