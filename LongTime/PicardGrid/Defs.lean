import Mathlib
import Architect

/-!
# Picard-type and ETD-type grid models (definitions)

Definition module for the two grid models of the draft (`def:fno-picard`, `def:fno-etd`).
It imports no theorem module.

## Encoding

* **Grid.** The grid is a finite type `ι`; grid functions are `ι → ℝ` with the pointwise
  order and (through the `Pi` instances) the maximum norm. The constant function `c 𝟏` is
  `fun _ => c`.
* **Linear part.** The draft takes `S_τ = e^{-τ A_h}` and `𝓑_τ = ∫₀^τ e^{-s A_h} ds` for the
  periodic grid Laplacian. No statement about the two models uses more than a few entrywise
  properties of this pair, so the models are defined for two arbitrary real matrices
  `S B : Matrix ι ι ℝ` acting by `Matrix.mulVec` (`S *ᵥ u`). The properties are collected in
  `GridPair S B τ γ`: nonnegative entries, `S 𝟏 = 𝟏`, `B 𝟏 = τ 𝟏` and `B ≤ γ S` entrywise.
  That the heat pair satisfies them (with `γ = ∫₀^τ e^{λ_h s} ds`) is proved later.
* **Entrywise order.** Inequalities between matrices are written `∀ i j, A i j ≤ B i j`.
  Mathlib's order on matrices (`MatrixOrder`) is the Loewner order and is never used.
* **Comparison constant.** The draft's `γ_τ` is the least `γ ≥ 0` with `𝓑_τ ≤ γ S_τ`. The
  minimum is not formed: `γ` is any constant with `B ≤ γ S` entrywise.
* **Nonlinearity.** `ρ : ℝ → ℝ` is an arbitrary function acting pointwise
  (`fun x => ρ (u x)`); no network structure enters.
* **Stage array.** `picardStage S B ρ u₀ k i` is the draft's `u_i^{(k)}`, defined for all
  `k i : ℕ` by the recursion of `def:fno-picard`. The numbers `M` (internal steps) and `K`
  (Picard iterations) only select the entry `u_M^{(K)}`: `picardMap S B ρ M K u₀`. The step
  length `τ = T / M` enters through `S` and `B` only.
* **Paths.** The interpolated paths `Γ^P`, `Γ^E` of the draft are not defined: they are
  determined by the node values `u_i^{(K)}`, `u_i^E` (`0 ≤ i ≤ M`), and the statements about
  them are stated for the node values.
* **Scalar recursion.** `scalarPicardStage τ ρ c k i` is the value `y_i^{(k)}` of the
  constant stage started at `c 𝟏` (when `S 𝟏 = 𝟏` and `B 𝟏 = τ 𝟏`), and
  `scalarPicardMap τ ρ M K` is the draft's `\hat Y_T`.
-/

open scoped Matrix

namespace LongTime

variable {ι : Type*} [Fintype ι]

/-- The stage array `u_i^{(k)}` of the Picard-type grid model (`def:fno-picard`):
`picardStage S B ρ u₀ k i` is the state at the internal time `i τ` in the `k`-th Picard
iteration:
`u_0^{(k)} = u₀`, `u_{i+1}^{(0)} = S u_i^{(0)}` and
`u_{i+1}^{(k+1)} = S u_i^{(k+1)} + B ρ(u_i^{(k)})`. -/
@[blueprint "def:lt-picard-stage"
  (statement := /-- Set $u_i^{(0)}=S_\tau^i u_0$ and $u_0^{(k)}=u_0$. For $k\ge0$ and
  $i\ge0$,
  \[
   u_{i+1}^{(k+1)}=S_\tau u_i^{(k+1)}+\mathcal B_\tau\rho(u_i^{(k)}),
  \]
  where $\rho$ acts pointwise. In Lean $S_\tau$ and $\mathcal B_\tau$ are two arbitrary real
  matrices on a finite grid and the array is defined for all $k,i\ge0$. -/)]
def picardStage (S B : Matrix ι ι ℝ) (ρ : ℝ → ℝ) (u₀ : ι → ℝ) : ℕ → ℕ → ι → ℝ
  | _, 0 => u₀
  | 0, i + 1 => S *ᵥ picardStage S B ρ u₀ 0 i
  | k + 1, i + 1 =>
      S *ᵥ picardStage S B ρ u₀ (k + 1) i + B *ᵥ fun x => ρ (picardStage S B ρ u₀ k i x)

/-- The time map `Φ^P_{h,M,K,ρ}` of the Picard-type grid model (`def:fno-picard`): `K`
Picard iterations on `M` internal steps, `Φ^P(u₀) = u_M^{(K)}`. -/
@[blueprint "def:fno-picard"
  (statement := /-- Set $u_i^{(0)}=S_\tau^i u_0$ and $u_0^{(k)}=u_0$. For $0\le k<K$, use
  \[
   u_{i+1}^{(k+1)}=S_\tau u_i^{(k+1)}+\mathcal B_\tau\rho(u_i^{(k)})\quad(0\le i<M).
  \]
  Define $\Gamma^{\rm P}_{h,M,K,\rho}[u_0]=\mathcal I_\tau(u_0^{(K)},\ldots,u_M^{(K)})$ and
  $\Phi^{\rm P}_{h,M,K,\rho}(u_0)=u_M^{(K)}$.

  In Lean only the time map $\Phi^{\rm P}$ and the node values $u_i^{(K)}$ are defined; the
  interpolation $\mathcal I_\tau$ is determined by the node values. -/)]
def picardMap (S B : Matrix ι ι ℝ) (ρ : ℝ → ℝ) (M K : ℕ) (u₀ : ι → ℝ) : ι → ℝ :=
  picardStage S B ρ u₀ K M

/-- One step `u ↦ S u + B ρ(u)` of first-order exponential time differencing (ETD1). -/
@[blueprint "def:lt-etd-step"
  (statement := /-- One step of first-order exponential time differencing (ETD1, exponential
  Euler):
  \[
   u\mapsto S_\tau u+\mathcal B_\tau\rho(u),
  \]
  where $\rho$ acts pointwise. -/)]
def etdStep (S B : Matrix ι ι ℝ) (ρ : ℝ → ℝ) (u : ι → ℝ) : ι → ℝ :=
  S *ᵥ u + B *ᵥ fun x => ρ (u x)

/-- The time map `Φ^E_{h,M,ρ}` of the ETD-type grid model (`def:fno-etd`): `M` successive
ETD1 steps. The node values of the path are `(etdStep S B ρ)^[i] u₀`, `0 ≤ i ≤ M`. -/
@[blueprint "def:fno-etd"
  (statement := /-- We use first-order exponential time differencing (ETD1), also called
  exponential Euler. Set $u_0^{\rm E}=u_0$ and compute
  \[
   u_{i+1}^{\rm E}=S_\tau u_i^{\rm E}+\mathcal B_\tau\rho(u_i^{\rm E})\quad(0\le i<M).
  \]
  Define $\Gamma^{\rm E}_{h,M,\rho}[u_0]=\mathcal I_\tau(u_0^{\rm E},\ldots,u_M^{\rm E})$ and
  $\Phi^{\rm E}_{h,M,\rho}(u_0)=u_M^{\rm E}$.

  In Lean only the time map $\Phi^{\rm E}$ and the node values $u_i^{\rm E}$ are defined. -/)]
def etdMap (S B : Matrix ι ι ℝ) (ρ : ℝ → ℝ) (M : ℕ) (u₀ : ι → ℝ) : ι → ℝ :=
  (etdStep S B ρ)^[M] u₀

/-- The entrywise hypotheses on the pair `(S_τ, 𝓑_τ)` used by the order results: both
matrices have nonnegative entries, `S 𝟏 = 𝟏`, `B 𝟏 = τ 𝟏`, and `B ≤ γ S` entrywise
(equivalently `B v ≤ γ S v` for every `v ≥ 0`). The constant `γ` is any comparison constant,
not necessarily the least one. -/
@[blueprint "def:lt-grid-pair"
  (statement := /-- The pair $(S_\tau,\mathcal B_\tau)$ of matrices on the grid satisfies,
  with all matrix inequalities taken entrywise,
  \[
   S_\tau\ge0,\quad \mathcal B_\tau\ge0,\quad S_\tau\mathbf 1=\mathbf 1,\quad
   \mathcal B_\tau\mathbf 1=\tau\mathbf 1,\quad \mathcal B_\tau\le\gamma S_\tau .
  \]
  For the heat pair $S_\tau=e^{-\tau A_h}$, $\mathcal B_\tau=\int_0^\tau e^{-sA_h}\,ds$ these
  hold with any $\gamma\ge\gamma_\tau$, where
  $\gamma_\tau=\min\{\gamma\ge0:\mathcal B_\tau\le\gamma S_\tau\}$ and
  $\tau\le\gamma_\tau\le\int_0^\tau e^{\lambda_h s}\,ds$. -/)]
structure GridPair (S B : Matrix ι ι ℝ) (τ γ : ℝ) : Prop where
  /-- The entries of `S` are nonnegative. -/
  S_nonneg : ∀ i j, 0 ≤ S i j
  /-- The entries of `B` are nonnegative. -/
  B_nonneg : ∀ i j, 0 ≤ B i j
  /-- `S` preserves constants. -/
  S_one : S *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1
  /-- `B` multiplies constants by `τ`. -/
  B_one : B *ᵥ (fun _ => (1 : ℝ)) = fun _ => τ
  /-- `B ≤ γ S` entrywise. -/
  B_le : ∀ i j, B i j ≤ γ * S i j

/-- The scalar recursion `y_i^{(k)}` followed by the Picard stages of a constant input
`c 𝟏` (when `S 𝟏 = 𝟏` and `B 𝟏 = τ 𝟏`): `y_0^{(k)} = c`, `y_{i+1}^{(0)} = y_i^{(0)}` and
`y_{i+1}^{(k+1)} = y_i^{(k+1)} + τ ρ(y_i^{(k)})`. -/
@[blueprint "def:lt-scalar-picard-stage"
  (statement := /-- For a constant initial state $c\mathbf 1$ all stages are constant, with
  values
  \[
   y_i^{(0)}=c,\quad y_0^{(k)}=c,\quad
   y_{i+1}^{(k+1)}=y_i^{(k+1)}+\tau\rho(y_i^{(k)}),
  \]
  that is $y_i^{(k+1)}=c+\tau\sum_{j<i}\rho(y_j^{(k)})$. -/)]
def scalarPicardStage (τ : ℝ) (ρ : ℝ → ℝ) (c : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => c
  | 0, i + 1 => scalarPicardStage τ ρ c 0 i
  | k + 1, i + 1 => scalarPicardStage τ ρ c (k + 1) i + τ * ρ (scalarPicardStage τ ρ c k i)

/-- The learned scalar update `\hat Y_T(c) = y_M^{(K)}` on constant inputs:
`Φ^P(c 𝟏) = \hat Y_T(c) 𝟏` when `S 𝟏 = 𝟏` and `B 𝟏 = τ 𝟏`. -/
@[blueprint "def:lt-scalar-picard-map"
  (statement := /-- The learned update on constant inputs is
  $\widehat Y_T(c)=y_M^{(K)}$, so that
  $\Phi^{\rm P}_{h,M,K,\rho}(c\mathbf 1)=\widehat Y_T(c)\mathbf 1$ when
  $S_\tau\mathbf 1=\mathbf 1$ and $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$. -/)]
def scalarPicardMap (τ : ℝ) (ρ : ℝ → ℝ) (M K : ℕ) (c : ℝ) : ℝ :=
  scalarPicardStage τ ρ c K M

/-! ### Non-vacuity

The pair `S = 1`, `B = τ • 1` (no diffusion) satisfies `GridPair` with `γ = τ` for every
`τ ≥ 0`. -/

example [DecidableEq ι] (τ : ℝ) (hτ : 0 ≤ τ) :
    GridPair (1 : Matrix ι ι ℝ) (τ • (1 : Matrix ι ι ℝ)) τ τ where
  S_nonneg i j := by
    rw [Matrix.one_apply]; split_ifs <;> norm_num
  B_nonneg i j := by
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [hτ]
  S_one := by simp
  B_one := by
    ext i
    simp [Matrix.smul_mulVec]
  B_le i j := by simp

end LongTime
