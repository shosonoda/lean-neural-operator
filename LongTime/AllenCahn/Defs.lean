import Mathlib
import Architect

/-!
# The explicit scalar Allen–Cahn flow (definitions)

Definition module for the scalar part of the Allen–Cahn example of the draft (its section on
the Allen–Cahn equation and the appendix on polynomial reactions). It imports no theorem
module.

## Encoding

* **Reaction.** `acReaction c = c - c ^ 3` is the reaction `F_*` of the Allen–Cahn equation
  `∂_t u = ν Δ u + u - u ^ 3`. The equilibrium of the signed problem is `z_* = 1`.
* **Scalar flow.** For a constant initial state `c 𝟏` the solution is constant in space, with
  value `Y_t(c)`, the solution of `y' = y - y ^ 3`, `y(0) = c`. The draft writes it in three
  forms that agree for `c > 0`:
  `(1 + (c^{-2} - 1) e^{-2t})^{-1/2}`, `c / D_t(c)` with
  `D_t(c) = √(c² + (1 - c²) e^{-2t})`, and `c (e^{-2t} + (1 - e^{-2t}) c²)^{-1/2}`.
  The definition is the second one: `acDenom t c` is `D_t(c)` and
  `acFlow t c = c / acDenom t c`. It is defined for all real `t` and `c`. For `t ≥ 0` the
  radicand `c² + (1 - c²) e^{-2t} = e^{-2t} + (1 - e^{-2t}) c²` is positive for every real
  `c`, and `acFlow t` is then the time-`t` map of `y' = y - y ^ 3` on the whole line (it is
  odd and fixes `0`); for `t < 0` and `|c| > 1` the radicand can be negative and the value is
  a junk value (`Real.sqrt` of a negative number is `0`). Every statement assumes `t ≥ 0`
  (or positivity of the radicand).
* **Constants.** `acEntryConst a b` is the coefficient
  `C(a, b) = max {(a^{-2} - 1) / 2, b - 1}` of `eq:ac-entry`, and `acDisplacementConst T` is
  `m_T = 2 Y_T(1/2) - 1` of the explicit constant for the direct bound (the least value of
  `|Y_T(c) - c| / |c - 1|` on `I = [1/2, 3/2]`).
-/

namespace LongTime

/-- The reaction `F_*(c) = c - c ^ 3` of the Allen–Cahn equation. -/
@[blueprint "def:lt-ac-reaction"
  (statement := /-- The reaction of the Allen--Cahn equation
  $\partial_tu=\nu\Delta u+u-u^3$ is $F_\ast(c)=c-c^3$. Its zeros are $0$ and $\pm1$. -/)]
def acReaction (c : ℝ) : ℝ := c - c ^ 3

/-- The denominator `D_t(c) = √(c² + (1 - c²) e^{-2t})` of the explicit scalar Allen–Cahn
flow. -/
@[blueprint "def:lt-ac-denom"
  (statement := /-- For real $t$ and $c$,
  \[
   D_t(c)=\sqrt{c^2+(1-c^2)e^{-2t}} .
  \]
  For $t\ge0$ the radicand equals $e^{-2t}+(1-e^{-2t})c^2\ge e^{-2t}>0$. -/)]
noncomputable def acDenom (t c : ℝ) : ℝ :=
  Real.sqrt (c ^ 2 + (1 - c ^ 2) * Real.exp (-2 * t))

/-- The explicit scalar Allen–Cahn flow `Y_t(c) = c / √(c² + (1 - c²) e^{-2t})`: the value at
time `t` of the solution of `y' = y - y ^ 3` with `y(0) = c`. -/
@[blueprint "def:lt-ac-flow"
  (statement := /-- The solution of the Allen--Cahn equation from the constant state
  $c\mathbf 1$ is constant in space, with value
  \[
   Y_t(c)=\frac{c}{D_t(c)}=\frac{c}{\sqrt{c^2+(1-c^2)e^{-2t}}},
  \]
  the solution of $y'=y-y^3$, $y(0)=c$. For $c>0$ this is
  $(1+(c^{-2}-1)e^{-2t})^{-\frac{1}{2}}$. In Lean the formula defines $Y_t(c)$ for all real
  $t$ and $c$; the statements assume $t\ge0$. -/)]
noncomputable def acFlow (t c : ℝ) : ℝ := c / acDenom t c

/-- The coefficient `C(a, b) = max {(a^{-2} - 1) / 2, b - 1}` of the entry bound
`eq:ac-entry`. -/
@[blueprint "def:lt-ac-entry-const"
  (statement := /-- For $0<a\le1\le b$,
  \[
   C(a,b)=\max\left\{\frac{a^{-2}-1}{2},\,b-1\right\} .
  \]
  For $[a,b]=[1/2,2]$, $C(a,b)=3/2$. -/)]
noncomputable def acEntryConst (a b : ℝ) : ℝ := max ((a⁻¹ ^ 2 - 1) / 2) (b - 1)

/-- The constant `m_T = 2 Y_T(1/2) - 1` of the explicit constant for the direct bound: the
least value of `|Y_T(c) - c| / |c - 1|` over `c ∈ [1/2, 3/2]`, `c ≠ 1`. -/
@[blueprint "def:lt-ac-displacement-const"
  (statement := /-- For $T\ge0$,
  \[
   m_T=2Y_T(1/2)-1=\frac{2}{\sqrt{1+3e^{-2T}}}-1 .
  \]
  It is the value at $c=1/2$ of $|Y_T(c)-c|/|c-1|$, and the least value of this quotient on
  $I=[1/2,3/2]$. -/)]
noncomputable def acDisplacementConst (T : ℝ) : ℝ := 2 * acFlow T (1 / 2) - 1

end LongTime
