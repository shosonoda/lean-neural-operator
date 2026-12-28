import Mathlib
import Architect

/-!
# The bound from uniform covers (definitions)

Definition module for the finite-sample bound for squared errors of the draft (`thm:dyadic`,
`eq:penalty`, `eq:sample`). It imports no theorem module.

## Encoding

* **Sample.** The `n` training inputs are a point `S : Fin n → U` of the product space.
  `empMean g S` is the empirical mean `Π^{(n)} g = n⁻¹ ∑ᵢ g(u_{0,i})`; the empirical mean of
  the square, `Π^{(n)} g²`, is `empMean (fun u => g u ^ 2) S`.
* **Scales.** `dyadicScale B k` is `r_k = B 2^{-k}`. The draft uses the scales `k ≥ 1`; in
  Lean the scales are indexed by all of `ℕ` (`r_0 = B`), hypotheses on the nets are stated
  for `1 ≤ k`, and sums over `k ≥ 1` are sums over `k : ℕ` of the terms with index `k + 1`.
* **Penalty.** `dyadicD H ζ k` is `D_k = H_k + k log 2 + log (1 / ζ)` and
  `dyadicPenalty B H ζ` is the series `∑_{k ≥ 1} r_k² D_k`, a `tsum`. A `tsum` of a
  non-summable family is `0` in Lean, so every statement that uses `dyadicPenalty` carries a
  summability hypothesis or proves summability.
* **Constants.** `c₀ = (1 - e⁻¹)⁻¹`; `sampleConst B A₀ A₁` is an explicit value of the
  constant `C` of `eq:sample`.
-/

namespace LongTime

variable {U : Type*}

/-- The constant `c₀ = (1 - e⁻¹)⁻¹` of the one-sided bound of a probability by an empirical
frequency. -/
@[blueprint "def:lt-c0"
  (statement := /-- $c_0=(1-e^{-1})^{-1}$. -/)]
noncomputable def c₀ : ℝ := (1 - Real.exp (-1))⁻¹

/-- The empirical mean `Π^{(n)} g = n⁻¹ ∑ᵢ g(u_{0,i})` of a function `g` on the sample
`S : Fin n → U`. -/
@[blueprint "def:lt-emp-mean"
  (statement := /-- For inputs $u_{0,1},\dots,u_{0,n}$ and a function $g$,
  \[
   \Pi^{(n)}g=\frac1n\sum_{i=1}^n g(u_{0,i}) .
  \]
  The empirical mean of the square is $\Pi^{(n)}g^2$. -/)]
noncomputable def empMean {n : ℕ} (g : U → ℝ) (S : Fin n → U) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, g (S i)

/-- The dyadic scale `r_k = B 2^{-k}`. -/
@[blueprint "def:lt-dyadic-scale"
  (statement := /-- For $B\in\mathbb R$ and an integer $k\ge0$, $r_k=B2^{-k}$. The bound
  from uniform covers uses the scales $k\ge1$. -/)]
noncomputable def dyadicScale (B : ℝ) (k : ℕ) : ℝ := B / 2 ^ k

/-- The exponent `D_k = H_k + k log 2 + log (1 / ζ)` of the union bound at the scale
`k`. -/
@[blueprint "def:lt-dyadic-D"
  (statement := /-- For log-cardinality bounds $H_k$ and a confidence parameter $\zeta$,
  \[
   D_k=H_k+k\log 2+\log(1/\zeta).
  \]
  -/)]
noncomputable def dyadicD (H : ℕ → ℝ) (ζ : ℝ) (k : ℕ) : ℝ :=
  H k + k * Real.log 2 + Real.log (1 / ζ)

/-- The series `∑_{k ≥ 1} r_k² D_k` of the bound from uniform covers. -/
@[blueprint "def:lt-dyadic-penalty"
  (statement := /-- With $r_k=B2^{-k}$ and $D_k=H_k+k\log2+\log(1/\zeta)$, the penalty series
  is
  \[
   \sum_{k\ge1}r_k^2D_k .
  \]
  In Lean this is an unconditional sum; statements that use it assume or prove that the
  series is summable. -/)]
noncomputable def dyadicPenalty (B : ℝ) (H : ℕ → ℝ) (ζ : ℝ) : ℝ :=
  ∑' k : ℕ, dyadicScale B (k + 1) ^ 2 * dyadicD H ζ (k + 1)

/-- An explicit value of the constant `C` of `eq:sample`:
`c₀ max {16, B², B² (A₀ + (4 / 3) log 2) + 3 B A₁}`. It depends only on `B`, `A₀`, `A₁`. -/
@[blueprint "def:lt-sample-const"
  (statement := /-- For the envelope $B$ and the covering parameters $A_0,A_1$,
  \[
   C=c_0\max\left\{16,\ B^2,\ B^2\left(A_0+\tfrac43\log2\right)+3BA_1\right\}.
  \]
  -/)]
noncomputable def sampleConst (B A₀ A₁ : ℝ) : ℝ :=
  c₀ * max 16 (max (B ^ 2) (B ^ 2 * (A₀ + 4 / 3 * Real.log 2) + 3 * B * A₁))

end LongTime
