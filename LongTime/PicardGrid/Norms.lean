import Mathlib
import Architect

/-!
# Grid norms and the comparison matrix of the contraction bound (definitions)

Definition module for the contraction bound `prop:rd-contract` of the draft for the
Picard-type grid model. It imports no theorem module.

## Encoding

* **Grid norms.** The draft uses the normalized grid norms
  `‖u‖_{p,h} = (m_h^{-1} ∑_x |u(x)|^p)^{1/p}` for `1 ≤ p < ∞` and the maximum norm for
  `p = ∞`. `gridNorm p u` is this number for `p : ℝ≥0∞`: for `p = ∞` it is the norm of
  `ι → ℝ` (the maximum norm, through the `Pi` instances), and for `p < ∞` the normalized sum
  with the real exponent `p.toReal`. On an empty grid it is `0`. The statements use it for
  `1 ≤ p` only (for `p = 0` the exponent `1 / p` is `1 / 0 = 0` in Lean).
* **Weights.** `rdWeight θ i = i (1 - (i - 1) θ) = ∑_{j<i} (1 - 2 j θ)`. With
  `θ = L_ρ γ_τ` and `i = M` the factor of the draft is
  `\hat δ = 1 - μ T [1 - (M - 1) L_ρ γ_τ] = 1 - μ τ · rdWeight θ M` (`T = M τ`).
* **Comparison matrix.** In the proof of `prop:rd-contract` the draft bounds the difference
  of two outputs by `P |w₀ - u₀|` with
  `P = S_τ^M - μ ∑_{i<M} (1 - 2 i L_ρ γ_τ) S_τ^{M-1} 𝓑_τ`, after commuting `S_τ` and `𝓑_τ`.
  `contractMatrix S B μ θ i` is the matrix obtained without commuting,
  `P_i = S^i - μ ∑_{j<i} (1 - 2 j θ) S^{i-1-j} B S^j`, defined by the recursion
  `P_0 = 1`, `P_{i+1} = S P_i - μ (1 - 2 i θ) B S^i`. For commuting `S` and `B` it is the
  matrix of the draft (`contractMatrix_succ_of_commute` in the theorem module).
-/

open scoped Matrix ENNReal

namespace LongTime

variable {ι : Type*} [Fintype ι]

/-- The normalized grid norm `‖u‖_{p,h}`: `(m_h^{-1} ∑_x |u(x)|^p)^{1/p}` for `p < ∞` and the
maximum norm for `p = ∞`, where `m_h` is the number of grid points. -/
@[blueprint "def:lt-grid-norm"
  (statement := /-- For a grid function $u$ on a grid with $m_h$ points,
  \[
   \|u\|_{p,h}=\Big(m_h^{-1}\sum_x|u(x)|^p\Big)^{\frac{1}{p}}\quad(1\le p<\infty),\qquad
   \|u\|_{\infty,h}=\max_x|u(x)| .
  \]
  -/)]
noncomputable def gridNorm (p : ℝ≥0∞) (u : ι → ℝ) : ℝ :=
  if p = ⊤ then ‖u‖ else ((Fintype.card ι : ℝ)⁻¹ * ∑ x, |u x| ^ p.toReal) ^ p.toReal⁻¹

/-- The weight `s_i = i (1 - (i - 1) θ) = ∑_{j<i} (1 - 2 j θ)` of the contraction bound. -/
@[blueprint "def:lt-rd-weight"
  (statement := /-- For a real $\theta$ and an integer $i\ge0$,
  \[
   s_i(\theta)=i\,[1-(i-1)\theta]=\sum_{j=0}^{i-1}(1-2j\theta) .
  \]
  With $\theta=L_\rho\gamma_\tau$ and $T=M\tau$, the factor of \texttt{prop:rd-contract} is
  $\widehat\delta=1-\mu T[1-(M-1)L_\rho\gamma_\tau]=1-\mu\tau s_M(\theta)$. -/)]
def rdWeight (θ : ℝ) (i : ℕ) : ℝ := i * (1 - ((i : ℝ) - 1) * θ)

/-- The comparison matrix `P_i = S^i - μ ∑_{j<i} (1 - 2 j θ) S^{i-1-j} B S^j` of the
contraction bound, defined by `P_0 = 1` and `P_{i+1} = S P_i - μ (1 - 2 i θ) B S^i`. -/
@[blueprint "def:lt-contract-matrix"
  (statement := /-- For matrices $S_\tau$, $\mathcal B_\tau$ on the grid and reals $\mu$,
  $\theta$, set $P_0=\mathrm{Id}$ and
  \[
   P_{i+1}=S_\tau P_i-\mu(1-2i\theta)\,\mathcal B_\tau S_\tau^i ,
  \]
  that is
  $P_i=S_\tau^i-\mu\sum_{j<i}(1-2j\theta)S_\tau^{i-1-j}\mathcal B_\tau S_\tau^j$. If
  $S_\tau$ and $\mathcal B_\tau$ commute, then
  $P_i=S_\tau^i-\mu\sum_{j<i}(1-2j\theta)S_\tau^{i-1}\mathcal B_\tau$ for $i\ge1$; with
  $\theta=L_\rho\gamma_\tau$ and $i=M$ this is the matrix $P$ in the proof of
  \texttt{prop:rd-contract}. -/)]
def contractMatrix [DecidableEq ι] (S B : Matrix ι ι ℝ) (μ θ : ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | i + 1 => S * contractMatrix S B μ θ i - (μ * (1 - 2 * (i : ℝ) * θ)) • (B * S ^ i)

end LongTime
