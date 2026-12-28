import LongTime.PicardGrid.Order
import LongTime.PicardGrid.Norms
import NeuralOperator.ToMathlib.SchurTest

/-!
# A contraction bound for the Picard-type grid model

Statement and proof of `prop:rd-contract` of the draft (display `eq:rd-contract`): if all
secant slopes of the reaction `ρ` lie in `[-L_ρ, -μ]`, the time map `Φ_ρ` of the Picard-type
grid model contracts the normalized grid norms `‖·‖_{p,h}`, `1 ≤ p ≤ ∞`, with the factor
`\hat δ = 1 - μ T [1 - (M - 1) L_ρ γ_τ] ≤ 1 - μ τ < 1`.

## Contents

* `rdWeight_eq_sum`, `rdWeight_le`, `rdWeight_ge`: the weights
  `s_i = i (1 - (i - 1) θ) = ∑_{j<i} (1 - 2 j θ)`, with `(i + 1) / 2 ≤ s_i ≤ i` when
  `1 ≤ i ≤ M` and `2 M θ ≤ 1`.
* `contractMatrix_mulVec_one`, `contractMatrix_one_vecMul`, `contractMatrix_entry_ge`,
  `contractMatrix_entry_nonneg`, `contractMatrix_succ_of_commute`: row sums, column sums and
  entrywise nonnegativity of the comparison matrix `P_i`, and its form for commuting
  matrices.
* `picardStage_sub_le_contractMatrix`, `picardStage_abs_sub_le_contractMatrix`: the
  componentwise bounds `0 ≤ D_i^{(k+1)} ≤ P_i z` for ordered inputs and
  `|Φ_ρ(w₀) - Φ_ρ(u₀)| ≤ P |w₀ - u₀|` for arbitrary inputs.
* `norm_le_of_abs_le_mulVec`, `gridNorm_le_of_abs_le_mulVec`: from a componentwise bound by
  a nonnegative matrix with constant row (and column) sums to the grid norms.
* `rd_contract_of_dom`, `rd_contract_of_matrix_test`, `rd_contract_factor`,
  `rd_contract_norms`, `prop_rd_contract`, `prop_rd_contract_box`: the contraction bound.

## Encoding and deviations from the draft

* **No commutation.** The draft's proof commutes `S_τ` and `𝓑_τ` and uses the matrix
  `P = S_τ^M - μ ∑_{i<M} (1 - 2 i L_ρ γ_τ) S_τ^{M-1} 𝓑_τ`. The proof here does not commute
  them: the comparison matrix is
  `P = S_τ^M - μ ∑_{i<M} (1 - 2 i L_ρ γ_τ) S_τ^{M-1-i} 𝓑_τ S_τ^i` (`contractMatrix`), which
  is the draft's matrix when `S_τ` and `𝓑_τ` commute (`contractMatrix_succ_of_commute`).
  Entrywise nonnegativity and the row sums `\hat δ` need only nonnegative entries,
  `S 𝟏 = 𝟏`, `B 𝟏 = τ 𝟏` and `B ≤ γ S` (the fields of `GridPair`).
* **Row sums and column sums.** The bound in the maximum norm uses the row sums of `P` only.
  For `p < ∞` the proof uses the column sums of `P` as well, hence `𝟏ᵀ S = 𝟏ᵀ` and
  `𝟏ᵀ B = τ 𝟏ᵀ`. These hold for the heat matrices of the draft (they are symmetric) but do
  not follow from the hypotheses of `prop:rd-order`; in the statements for general `p` they
  are explicit hypotheses, written with `Matrix.vecMul`.
* **Globally Lipschitz `ρ` first, then the box.** As for `prop:rd-order`, the hypothesis "on
  an interval containing all input and internal values" is circular, since the internal
  values depend on `ρ`. `prop_rd_contract` is stated for slopes on the whole line, and
  `prop_rd_contract_box` for slopes on `[a, b]` with `a < b` and `ρ(a) ≥ 0 ≥ ρ(b)`, for
  inputs in the box `a 𝟏 ≤ u ≤ b 𝟏` (through the clamp of `lem:stage-box`).
* **Slopes.** The hypothesis is written with the division of real numbers,
  `-L ≤ (ρ x - ρ y) / (x - y) ≤ -μ` for `x ≠ y`. It implies `μ ≤ L`, so the draft's
  assumption `μ ≤ L_ρ` is not a separate hypothesis.
* **Which hypotheses give what.** The norm inequality holds for every `μ ≥ 0`, every
  `M ≥ 0` and every `K ≥ 1` (`rd_contract_norms`); `K ≥ 1` is needed, since for `K = 0` the
  map is `S^M` and the factor `\hat δ < 1` fails for constant differences. The bound
  `\hat δ ≤ 1 - μ τ` needs `M ≥ 1` (for `M = 0`, `\hat δ = 1`); for `M = 1` it is an
  equality. `1 - μ τ < 1` needs `μ > 0` and `τ > 0`. `\hat δ ≥ 1 / 2` uses `τ ≤ γ`
  (`rd_contract_factor`).
* **Comparison constant.** `γ` is any constant with `B ≤ γ S` entrywise, not the least one.
  The bounds are proved in terms of a constant `θ ≥ 0` with `L B ≤ θ S` entrywise and
  `2 M θ ≤ 1` (`rd_contract_of_dom`), with the factor `1 - μ τ s_M(θ)`: `θ = L γ` gives
  `\hat δ`, and `θ = 1 / (2 M)` gives the factor `1 - μ τ (M + 1) / 2` under the draft's
  matrix test `2 M L B ≤ S` alone (`rd_contract_of_matrix_test`).
* **Grid norms.** `‖·‖_{p,h}` is `gridNorm p` for `p : ℝ≥0∞`; `gridNorm ⊤` is the norm of
  `ι → ℝ` (`gridNorm_top`), and the bound in the maximum norm is also stated with that norm
  directly.
* Matrix powers `S ^ i` need `[DecidableEq ι]`; the final statements do not mention powers
  and have no such hypothesis.
-/

open Function Set
open scoped Matrix NNReal ENNReal

namespace LongTime

variable {ι : Type*} [Fintype ι]

/-! ### The weights `s_i` -/

/-- `s_0 = 0`. -/
theorem rdWeight_zero (θ : ℝ) : rdWeight θ 0 = 0 := by
  simp [rdWeight]

/-- `s_1 = 1`. -/
theorem rdWeight_one (θ : ℝ) : rdWeight θ 1 = 1 := by
  simp [rdWeight]

/-- `s_{i+1} = s_i + (1 - 2 i θ)`. -/
theorem rdWeight_succ (θ : ℝ) (i : ℕ) :
    rdWeight θ (i + 1) = rdWeight θ i + (1 - 2 * (i : ℝ) * θ) := by
  simp only [rdWeight]
  push_cast
  ring

/-- The weight as a sum: `s_i = ∑_{j<i} (1 - 2 j θ)`. -/
@[blueprint "claim:lt-rd-weight"
  (statement := /-- For every real $\theta$ and every integer $i\ge0$,
  \[
   s_i(\theta)=i\,[1-(i-1)\theta]=\sum_{j=0}^{i-1}(1-2j\theta) .
  \]
  With $\theta=L_\rho\gamma_\tau$ and $i=M$ this is the sum
  $\sum_{i=0}^{M-1}(1-2iL_\rho\gamma_\tau)$ in the proof of \texttt{prop:rd-contract}. -/)]
theorem rdWeight_eq_sum (θ : ℝ) (i : ℕ) :
    rdWeight θ i = ∑ j ∈ Finset.range i, (1 - 2 * (j : ℝ) * θ) := by
  induction i with
  | zero => simp [rdWeight]
  | succ i ih => rw [Finset.sum_range_succ, ← ih, rdWeight_succ]

/-- `s_i ≤ i` for `θ ≥ 0`. -/
theorem rdWeight_le {θ : ℝ} (hθ : 0 ≤ θ) (i : ℕ) : rdWeight θ i ≤ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [rdWeight]
  · have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    rw [rdWeight]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ i) (sub_nonneg.mpr h1)) hθ]

/-- Lower bounds of the weights: if `θ ≥ 0`, `2 M θ ≤ 1` and `i ≤ M`, then `i / 2 ≤ s_i`, and
`(i + 1) / 2 ≤ s_i` (in particular `1 ≤ s_i`) when `i ≥ 1`. "The sum is at least one" in the
proof of `prop:rd-contract`. -/
@[blueprint "claim:lt-rd-weight-bounds"
  (statement := /-- Let $\theta\ge0$, $2M\theta\le1$ and $0\le i\le M$. Then
  $s_i(\theta)\ge i/2$, and for $i\ge1$
  \[
   s_i(\theta)=\sum_{j=0}^{i-1}(1-2j\theta)\ge\frac{i+1}{2}\ge1 .
  \]
  In particular the sum in the proof of \texttt{prop:rd-contract} is at least one. -/)]
theorem rdWeight_ge {θ : ℝ} {M i : ℕ} (hθ : 0 ≤ θ) (hstep : 2 * (M : ℝ) * θ ≤ 1)
    (hi : i ≤ M) :
    (i : ℝ) / 2 ≤ rdWeight θ i ∧ (1 ≤ i → ((i : ℝ) + 1) / 2 ≤ rdWeight θ i) ∧
      (1 ≤ i → 1 ≤ rdWeight θ i) := by
  /-- Since $i\theta\le M\theta\le1/2$,
  $s_i=i-i(i-1)\theta\ge i-(i-1)/2=(i+1)/2$ for $i\ge1$, and $s_i\ge i/2$ for all $i$. -/
  have hiM : (i : ℝ) ≤ M := Nat.cast_le.mpr hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h1 : (i : ℝ) * θ ≤ 1 / 2 := by nlinarith
  have h2 : ∀ _ : 1 ≤ i, ((i : ℝ) + 1) / 2 ≤ rdWeight θ i := fun h1i => by
    have h1i' : (1 : ℝ) ≤ i := by exact_mod_cast h1i
    rw [rdWeight]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1i') (by linarith : (0 : ℝ) ≤ 1 / 2 - (i : ℝ) * θ)]
  refine ⟨?_, h2, fun h1i => ?_⟩
  · rw [rdWeight]
    nlinarith [mul_nonneg hi0 hθ]
  · have h1i' : (1 : ℝ) ≤ i := by exact_mod_cast h1i
    linarith [h2 h1i]

/-! ### Matrices with nonnegative entries -/

/-- A matrix with nonnegative entries is monotone on vectors. -/
theorem mulVec_le_mulVec_of_entry_nonneg {A : Matrix ι ι ℝ} (hA : ∀ x y, 0 ≤ A x y)
    {v w : ι → ℝ} (h : v ≤ w) : A *ᵥ v ≤ A *ᵥ w := by
  intro x
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (hA x y)

/-- The powers of a matrix with nonnegative entries have nonnegative entries. -/
theorem pow_entry_nonneg [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : ∀ x y, 0 ≤ S x y) (i : ℕ)
    (x y : ι) : 0 ≤ (S ^ i) x y := by
  induction i generalizing x y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ i ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hS x z) (ih z y)

/-- If `S 𝟏 = 𝟏` then `S ^ i 𝟏 = 𝟏`. -/
theorem pow_mulVec_one [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS1 : S *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (i : ℕ) :
    (S ^ i) *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ_mulVec, ih, hS1]

/-- If `𝟏ᵀ S = 𝟏ᵀ` then `𝟏ᵀ S ^ i = 𝟏ᵀ`. -/
theorem one_vecMul_pow [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS1 : (fun _ => (1 : ℝ)) ᵥ* S = fun _ => 1) (i : ℕ) :
    (fun _ => (1 : ℝ)) ᵥ* (S ^ i) = fun _ => 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', ← Matrix.vecMul_vecMul, hS1, ih]

/-- Order preservation of every stage `(k, i)`, `i ≤ M`, for a constant `θ ≥ 0` with
`L B ≤ θ S` entrywise and `2 M θ ≤ 1`. -/
@[blueprint "claim:lt-stage-mono-dom"
  (statement := /-- Let $S_\tau,\mathcal B_\tau\ge0$ entrywise, let $\rho$ be globally
  $L_\rho$-Lipschitz, and let $\theta\ge0$ satisfy $L_\rho\mathcal B_\tau\le\theta S_\tau$
  entrywise and $2M\theta\le1$. If $u_0\le w_0$, then
  $u_i^{(k)}(u_0)\le u_i^{(k)}(w_0)$ for all $k\ge0$ and $0\le i\le M$. -/)]
theorem picardStage_mono_of_dom {S B : Matrix ι ι ℝ} {ρ : ℝ → ℝ} {θ : ℝ}
    {L : ℝ≥0} {M : ℕ} (hS : ∀ x y, 0 ≤ S x y) (hB : ∀ x y, 0 ≤ B x y) (hθ : 0 ≤ θ)
    (hdom : ∀ x y, L * B x y ≤ θ * S x y) (hρ : LipschitzWith L ρ)
    (hstep : 2 * (M : ℝ) * θ ≤ 1) {u₀ w₀ : ι → ℝ} (huw : u₀ ≤ w₀) (k : ℕ) {i : ℕ}
    (hi : i ≤ M) : picardStage S B ρ u₀ k i ≤ picardStage S B ρ w₀ k i := by
  classical
  /-- By \texttt{claim:lt-rd-internal-abs},
  $D_i^{(k)}\ge(1-2i\theta)S_\tau^iz\ge0$, because $2i\theta\le1$ and $S_\tau^iz\ge0$. -/
  intro x
  have h := (abs_le.mp (picardStage_sub_abs_le hS hB hθ hdom hρ hstep huw k hi x)).1
  have hv := pow_mulVec_nonneg_of_entry_nonneg hS (sub_nonneg.mpr huw) i x
  have hiM : (i : ℝ) ≤ M := Nat.cast_le.mpr hi
  have hiθ : 2 * (i : ℝ) * θ ≤ 1 := by nlinarith
  have h' := mul_le_mul_of_nonneg_right hiθ hv
  simp only [Pi.zero_apply] at hv
  linarith

/-! ### The comparison matrix -/

/-- `P_0 = 1`. -/
theorem contractMatrix_zero [DecidableEq ι] (S B : Matrix ι ι ℝ) (μ θ : ℝ) :
    contractMatrix S B μ θ 0 = 1 := rfl

/-- `P_{i+1} = S P_i - μ (1 - 2 i θ) B S^i`. -/
theorem contractMatrix_succ [DecidableEq ι] (S B : Matrix ι ι ℝ) (μ θ : ℝ) (i : ℕ) :
    contractMatrix S B μ θ (i + 1) =
      S * contractMatrix S B μ θ i - (μ * (1 - 2 * (i : ℝ) * θ)) • (B * S ^ i) := rfl

/-- The row sums of the comparison matrix: `P_i 𝟏 = (1 - μ τ s_i) 𝟏` when `S 𝟏 = 𝟏` and
`B 𝟏 = τ 𝟏`. -/
@[blueprint "claim:lt-contract-row"
  (statement := /-- If $S_\tau\mathbf 1=\mathbf 1$ and
  $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$, then every row of $P_i$ sums to
  $1-\mu\tau s_i(\theta)$:
  \[
   P_i\mathbf 1=\Big(1-\mu\tau\sum_{j=0}^{i-1}(1-2j\theta)\Big)\mathbf 1 .
  \]
  -/)]
theorem contractMatrix_mulVec_one [DecidableEq ι] {S B : Matrix ι ι ℝ} {τ : ℝ}
    (hS1 : S *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hB1 : B *ᵥ (fun _ => (1 : ℝ)) = fun _ => τ)
    (μ θ : ℝ) (i : ℕ) :
    contractMatrix S B μ θ i *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 - μ * τ * rdWeight θ i := by
  /-- Induction on $i$:
  $P_{i+1}\mathbf 1=S_\tau P_i\mathbf 1-\mu(1-2i\theta)\mathcal B_\tau S_\tau^i\mathbf 1
  =(1-\mu\tau s_i)\mathbf 1-\mu\tau(1-2i\theta)\mathbf 1$, and
  $s_{i+1}=s_i+(1-2i\theta)$. -/
  induction i with
  | zero => simp [contractMatrix, rdWeight]
  | succ i ih =>
    rw [contractMatrix_succ, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ih, pow_mulVec_one hS1, hB1, mulVec_const_of_mulVec_one hS1,
      rdWeight_succ]
    ext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The column sums of the comparison matrix: `𝟏ᵀ P_i = (1 - μ τ s_i) 𝟏ᵀ` when
`𝟏ᵀ S = 𝟏ᵀ` and `𝟏ᵀ B = τ 𝟏ᵀ`. -/
@[blueprint "claim:lt-contract-col"
  (statement := /-- If $\mathbf 1^\top S_\tau=\mathbf 1^\top$ and
  $\mathbf 1^\top\mathcal B_\tau=\tau\mathbf 1^\top$ (for instance if $S_\tau$ and
  $\mathcal B_\tau$ are symmetric with $S_\tau\mathbf 1=\mathbf 1$ and
  $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$), then every column of $P_i$ sums to
  $1-\mu\tau s_i(\theta)$. -/)]
theorem contractMatrix_one_vecMul [DecidableEq ι] {S B : Matrix ι ι ℝ} {τ : ℝ}
    (hS1 : (fun _ => (1 : ℝ)) ᵥ* S = fun _ => 1) (hB1 : (fun _ => (1 : ℝ)) ᵥ* B = fun _ => τ)
    (μ θ : ℝ) (i : ℕ) :
    (fun _ => (1 : ℝ)) ᵥ* contractMatrix S B μ θ i = fun _ => 1 - μ * τ * rdWeight θ i := by
  /-- Induction on $i$, as for the row sums:
  $\mathbf 1^\top P_{i+1}=\mathbf 1^\top P_i-\mu(1-2i\theta)\tau\,\mathbf 1^\top S_\tau^i$
  and $\mathbf 1^\top S_\tau^i=\mathbf 1^\top$. -/
  induction i with
  | zero => simp [contractMatrix, rdWeight]
  | succ i ih =>
    have hτ : (fun _ : ι => τ) ᵥ* (S ^ i) = fun _ => τ := by
      have h : (fun _ : ι => τ) = τ • (fun _ : ι => (1 : ℝ)) := by
        ext
        simp
      rw [h, Matrix.smul_vecMul, one_vecMul_pow hS1]
    rw [contractMatrix_succ, Matrix.vecMul_sub, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul,
      ← Matrix.vecMul_vecMul, hS1, ih, hB1, hτ, rdWeight_succ]
    ext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Entrywise lower bound of the comparison matrix: `P_i ≥ (1 - θ s_i) S^i` for `i ≤ M`,
when `μ B ≤ θ S` entrywise and `2 M θ ≤ 1`. -/
@[blueprint "claim:lt-contract-entry"
  (statement := /-- Let $S_\tau\ge0$ entrywise, $\theta\ge0$,
  $\mu\mathcal B_\tau\le\theta S_\tau$ entrywise and $2M\theta\le1$. For $0\le i\le M$,
  entrywise,
  \[
   P_i\ge\big(1-\theta s_i(\theta)\big)S_\tau^i\ge0 .
  \]
  In the draft: the matrix $P$ is entrywise nonnegative by the comparison
  $\mathcal B_\tau\le\gamma_\tau S_\tau$ and $\mu M\gamma_\tau\le1/2$. -/)]
theorem contractMatrix_entry_ge [DecidableEq ι] {S B : Matrix ι ι ℝ} {μ θ : ℝ} {M : ℕ}
    (hS : ∀ x y, 0 ≤ S x y) (hθ : 0 ≤ θ) (hdom : ∀ x y, μ * B x y ≤ θ * S x y)
    (hstep : 2 * (M : ℝ) * θ ≤ 1) {i : ℕ} (hi : i ≤ M) (x y : ι) :
    (1 - θ * rdWeight θ i) * (S ^ i) x y ≤ contractMatrix S B μ θ i x y := by
  /-- Induction on $i$. Since $1-2i\theta\ge0$ and $S_\tau^i\ge0$,
  $\mu(1-2i\theta)\mathcal B_\tau S_\tau^i\le\theta(1-2i\theta)S_\tau^{i+1}$, hence
  \[
   P_{i+1}=S_\tau P_i-\mu(1-2i\theta)\mathcal B_\tau S_\tau^i
   \ge\big(1-\theta s_i-\theta(1-2i\theta)\big)S_\tau^{i+1}
   =(1-\theta s_{i+1})S_\tau^{i+1} .
  \]
  -/
  induction i generalizing x y with
  | zero => simp [contractMatrix, rdWeight]
  | succ i ih =>
    have hi' : i ≤ M := Nat.le_of_succ_le hi
    have hw : 0 ≤ 1 - 2 * (i : ℝ) * θ := by
      have hiM : (i : ℝ) ≤ M := Nat.cast_le.mpr hi'
      nlinarith
    rw [contractMatrix_succ, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.mul_apply, pow_succ', Matrix.mul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib, rdWeight_succ]
    refine Finset.sum_le_sum fun z _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (ih hi' z y) (hS x z)
    have h2 := mul_le_mul_of_nonneg_right (hdom x z)
      (mul_nonneg hw (pow_entry_nonneg hS i z y))
    linarith

/-- The comparison matrix has nonnegative entries: `P_i ≥ 0` for `i ≤ M`, when `μ B ≤ θ S`
entrywise and `2 M θ ≤ 1`. -/
@[blueprint "claim:lt-contract-entry"
  (statement := /-- Under the same hypotheses, $P_i\ge0$ entrywise for $0\le i\le M$:
  $\theta s_i(\theta)\le i\theta\le1/2$. -/)]
theorem contractMatrix_entry_nonneg [DecidableEq ι] {S B : Matrix ι ι ℝ} {μ θ : ℝ} {M : ℕ}
    (hS : ∀ x y, 0 ≤ S x y) (hθ : 0 ≤ θ) (hdom : ∀ x y, μ * B x y ≤ θ * S x y)
    (hstep : 2 * (M : ℝ) * θ ≤ 1) {i : ℕ} (hi : i ≤ M) (x y : ι) :
    0 ≤ contractMatrix S B μ θ i x y := by
  have hiM : (i : ℝ) ≤ M := Nat.cast_le.mpr hi
  have h1 : θ * rdWeight θ i ≤ 1 := by
    have h2 := mul_le_mul_of_nonneg_left (rdWeight_le hθ i) hθ
    nlinarith
  exact (mul_nonneg (by linarith) (pow_entry_nonneg hS i x y)).trans
    (contractMatrix_entry_ge hS hθ hdom hstep hi x y)

/-- For commuting `S` and `B` the comparison matrix is the matrix of the draft:
`P_{i+1} = S^{i+1} - μ s_{i+1} S^i B`. -/
@[blueprint "claim:lt-contract-commute"
  (statement := /-- If $S_\tau$ and $\mathcal B_\tau$ commute, then for $i\ge1$
  \[
   P_i=S_\tau^i-\mu\sum_{j=0}^{i-1}(1-2j\theta)S_\tau^{i-1}\mathcal B_\tau .
  \]
  With $\theta=L_\rho\gamma_\tau$ and $i=M$ this is the matrix $P$ in the proof of
  \texttt{prop:rd-contract}. -/)]
theorem contractMatrix_succ_of_commute [DecidableEq ι] {S B : Matrix ι ι ℝ} (h : Commute S B)
    (μ θ : ℝ) (i : ℕ) :
    contractMatrix S B μ θ (i + 1) = S ^ (i + 1) - (μ * rdWeight θ (i + 1)) • (S ^ i * B) := by
  induction i with
  | zero => simp [contractMatrix, rdWeight]
  | succ i ih =>
    rw [contractMatrix_succ, ih, ← (h.pow_left (i + 1)).eq, mul_sub, Matrix.mul_smul,
      ← mul_assoc, ← pow_succ', ← pow_succ', rdWeight_succ θ (i + 1), sub_sub, ← add_smul]
    congr 2
    push_cast
    ring

/-! ### The componentwise bound -/

/-- The componentwise bound of the proof of `prop:rd-contract` for ordered inputs: if the
upper slope bound holds along the stages of the iteration `k`, the stage differences of the
iteration `k + 1` satisfy `D_i^{(k+1)} ≤ P_i z`. -/
@[blueprint "claim:lt-rd-contract-ordered"
  (title := /-- The componentwise bound for ordered inputs -/)
  (statement := /-- Let $S_\tau,\mathcal B_\tau\ge0$ entrywise, $\rho$ globally
  $L_\rho$-Lipschitz, $\theta\ge0$ with $L_\rho\mathcal B_\tau\le\theta S_\tau$ entrywise and
  $2M\theta\le1$, and $\mu\ge0$. Let $u_0\le w_0$, $z=w_0-u_0$ and
  $D_i^{(k)}=u_i^{(k)}(w_0)-u_i^{(k)}(u_0)$. If for all $j<M$ and all grid points
  \[
   \rho\big(u_j^{(k)}(w_0)\big)-\rho\big(u_j^{(k)}(u_0)\big)\le-\mu D_j^{(k)} ,
  \]
  then for $0\le i\le M$, componentwise,
  \[
   D_i^{(k+1)}\le P_iz,\qquad
   P_i=S_\tau^i-\mu\sum_{j<i}(1-2j\theta)S_\tau^{i-1-j}\mathcal B_\tau S_\tau^j .
  \]
  -/)]
theorem picardStage_sub_le_contractMatrix [DecidableEq ι] {S B : Matrix ι ι ℝ} {ρ : ℝ → ℝ}
    {θ μ : ℝ} {L : ℝ≥0} {M : ℕ} (hS : ∀ x y, 0 ≤ S x y) (hB : ∀ x y, 0 ≤ B x y) (hθ : 0 ≤ θ)
    (hdom : ∀ x y, L * B x y ≤ θ * S x y) (hρ : LipschitzWith L ρ)
    (hstep : 2 * (M : ℝ) * θ ≤ 1) (hμ : 0 ≤ μ) {u₀ w₀ : ι → ℝ} (huw : u₀ ≤ w₀) (k : ℕ)
    (hslope : ∀ j x, j < M →
      ρ (picardStage S B ρ w₀ k j x) - ρ (picardStage S B ρ u₀ k j x) ≤
        -μ * (picardStage S B ρ w₀ k j x - picardStage S B ρ u₀ k j x))
    {i : ℕ} (hi : i ≤ M) (x : ι) :
    picardStage S B ρ w₀ (k + 1) i x - picardStage S B ρ u₀ (k + 1) i x ≤
      (contractMatrix S B μ θ i *ᵥ (w₀ - u₀)) x := by
  induction i generalizing x with
  | zero => simp [picardStage_zero_right, contractMatrix]
  | succ i ih =>
    have hi' : i ≤ M := Nat.le_of_succ_le hi
    /-- Step 1. Apply the upper slope bound and then the lower bound of
    \texttt{eq:rd-internal}, $D_i^{(k)}\ge(1-2i\theta)S_\tau^iz$: componentwise,
    \[
     \rho\big(u_i^{(k)}(w_0)\big)-\rho\big(u_i^{(k)}(u_0)\big)\le-\mu D_i^{(k)}
     \le-\mu(1-2i\theta)S_\tau^iz .
    \]
    -/
    have hr : ((fun y => ρ (picardStage S B ρ w₀ k i y)) -
        fun y => ρ (picardStage S B ρ u₀ k i y)) ≤
          (-(μ * (1 - 2 * (i : ℝ) * θ))) • ((S ^ i) *ᵥ (w₀ - u₀)) := by
      intro y
      have h1 := hslope i y hi
      have h2 := (abs_le.mp (picardStage_sub_abs_le hS hB hθ hdom hρ hstep huw k hi' y)).1
      have h3 : μ * ((1 - 2 * (i : ℝ) * θ) * ((S ^ i) *ᵥ (w₀ - u₀)) y) ≤
          μ * (picardStage S B ρ w₀ k i y - picardStage S B ρ u₀ k i y) :=
        mul_le_mul_of_nonneg_left (by linarith) hμ
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    /-- Step 2. By the recursion of the stages,
    $D_{i+1}^{(k+1)}=S_\tau D_i^{(k+1)}
    +\mathcal B_\tau\big[\rho(u_i^{(k)}(w_0))-\rho(u_i^{(k)}(u_0))\big]$. The matrices
    $S_\tau$ and $\mathcal B_\tau$ have nonnegative entries, so the induction hypothesis
    $D_i^{(k+1)}\le P_iz$ and Step 1 give
    \[
     D_{i+1}^{(k+1)}\le S_\tau P_iz-\mu(1-2i\theta)\mathcal B_\tau S_\tau^iz=P_{i+1}z .
    \]
    -/
    have hE : picardStage S B ρ w₀ (k + 1) i - picardStage S B ρ u₀ (k + 1) i ≤
        contractMatrix S B μ θ i *ᵥ (w₀ - u₀) := fun y => ih hi' y
    have h1 := mulVec_le_mulVec_of_entry_nonneg hS hE x
    have h2 := mulVec_le_mulVec_of_entry_nonneg hB hr x
    have hdecomp : picardStage S B ρ w₀ (k + 1) (i + 1) x -
        picardStage S B ρ u₀ (k + 1) (i + 1) x =
        (S *ᵥ (picardStage S B ρ w₀ (k + 1) i - picardStage S B ρ u₀ (k + 1) i)) x +
          (B *ᵥ ((fun y => ρ (picardStage S B ρ w₀ k i y)) -
            fun y => ρ (picardStage S B ρ u₀ k i y))) x := by
      rw [picardStage, picardStage]
      simp only [Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]
      ring
    have hP : (contractMatrix S B μ θ (i + 1) *ᵥ (w₀ - u₀)) x =
        (S *ᵥ (contractMatrix S B μ θ i *ᵥ (w₀ - u₀))) x +
          (B *ᵥ ((-(μ * (1 - 2 * (i : ℝ) * θ))) • ((S ^ i) *ᵥ (w₀ - u₀)))) x := by
      rw [contractMatrix_succ, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hdecomp, hP]
    exact add_le_add h1 h2

/-- The componentwise bound of the proof of `prop:rd-contract` for arbitrary inputs:
`|u_i^{(k+1)}(w₀) - u_i^{(k+1)}(u₀)| ≤ P_i |w₀ - u₀|`, when the upper slope bound holds
along the stages of the componentwise minimum and maximum of the two inputs. -/
@[blueprint "claim:lt-rd-contract-abs"
  (title := /-- The componentwise bound for unordered inputs -/)
  (statement := /-- Under the hypotheses of \texttt{claim:lt-rd-contract-ordered} on
  $S_\tau$, $\mathcal B_\tau$, $\rho$, $\theta$ and $\mu$, let $u_0,w_0$ be two inputs, and
  assume the upper slope bound along the stages of the iteration $k$ of
  $u_0\wedge w_0\le u_0\vee w_0$ (componentwise minimum and maximum). Then for
  $0\le i\le M$, componentwise,
  \[
   \big|u_i^{(k+1)}(w_0)-u_i^{(k+1)}(u_0)\big|\le P_i\,|w_0-u_0| .
  \]
  -/)]
theorem picardStage_abs_sub_le_contractMatrix [DecidableEq ι] {S B : Matrix ι ι ℝ}
    {ρ : ℝ → ℝ} {θ μ : ℝ} {L : ℝ≥0} {M : ℕ} (hS : ∀ x y, 0 ≤ S x y) (hB : ∀ x y, 0 ≤ B x y)
    (hθ : 0 ≤ θ) (hdom : ∀ x y, L * B x y ≤ θ * S x y) (hρ : LipschitzWith L ρ)
    (hstep : 2 * (M : ℝ) * θ ≤ 1) (hμ : 0 ≤ μ) (u₀ w₀ : ι → ℝ) (k : ℕ)
    (hslope : ∀ j x, j < M →
      ρ (picardStage S B ρ (u₀ ⊔ w₀) k j x) - ρ (picardStage S B ρ (u₀ ⊓ w₀) k j x) ≤
        -μ * (picardStage S B ρ (u₀ ⊔ w₀) k j x - picardStage S B ρ (u₀ ⊓ w₀) k j x))
    {i : ℕ} (hi : i ≤ M) (x : ι) :
    |picardStage S B ρ w₀ (k + 1) i x - picardStage S B ρ u₀ (k + 1) i x| ≤
      (contractMatrix S B μ θ i *ᵥ |w₀ - u₀|) x := by
  /-- Step 1. Every stage preserves order (\texttt{claim:lt-stage-mono-dom}), so the stages
  of $u_0$ and of $w_0$ lie between those of $u_0\wedge w_0$ and of $u_0\vee w_0$. -/
  have hmono : ∀ {v v' : ι → ℝ}, v ≤ v' →
      picardStage S B ρ v (k + 1) i x ≤ picardStage S B ρ v' (k + 1) i x := fun hvv' =>
    picardStage_mono_of_dom hS hB hθ hdom hρ hstep hvv' (k + 1) hi x
  /-- Step 2. Apply \texttt{claim:lt-rd-contract-ordered} to the ordered pair
  $u_0\wedge w_0\le u_0\vee w_0$, whose difference is $|w_0-u_0|$. -/
  have hkey := picardStage_sub_le_contractMatrix hS hB hθ hdom hρ hstep hμ
    (inf_le_sup : u₀ ⊓ w₀ ≤ u₀ ⊔ w₀) k hslope hi x
  rw [sup_sub_inf_eq_abs_sub] at hkey
  have h1 := hmono (inf_le_left : u₀ ⊓ w₀ ≤ u₀)
  have h2 := hmono (inf_le_right : u₀ ⊓ w₀ ≤ w₀)
  have h3 := hmono (le_sup_left : u₀ ≤ u₀ ⊔ w₀)
  have h4 := hmono (le_sup_right : w₀ ≤ u₀ ⊔ w₀)
  rw [abs_le]
  constructor <;> linarith

/-! ### From the componentwise bound to norms -/

/-- `gridNorm ⊤` is the maximum norm. -/
@[simp]
theorem gridNorm_top (u : ι → ℝ) : gridNorm ⊤ u = ‖u‖ := by
  simp [gridNorm]

/-- The maximum norm: a componentwise bound `|f| ≤ P |z|` by a matrix with nonnegative
entries and row sums `δ` gives `‖f‖_∞ ≤ δ ‖z‖_∞`. -/
@[blueprint "claim:lt-sup-norm-le"
  (statement := /-- Let $P\ge0$ entrywise with $P\mathbf 1=\delta\mathbf 1$. If
  $|f|\le P|z|$ componentwise, then $\|f\|_{\infty}\le\delta\|z\|_{\infty}$ ("for
  $p=\infty$ use the row sums"). -/)]
theorem norm_le_of_abs_le_mulVec {P : Matrix ι ι ℝ} {δ : ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (hrow : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => δ) {f z : ι → ℝ}
    (h : ∀ x, |f x| ≤ (P *ᵥ |z|) x) : ‖f‖ ≤ δ * ‖z‖ := by
  /-- $|f(x)|\le\sum_yP(x,y)|z(y)|\le\sum_yP(x,y)\,\|z\|_\infty=\delta\|z\|_\infty$. -/
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hf : f = 0 := Subsingleton.elim _ _
    have hz : z = 0 := Subsingleton.elim _ _
    simp [hf, hz]
  · rw [pi_norm_le_iff_of_nonempty]
    intro x
    have h1 : P *ᵥ |z| ≤ P *ᵥ (fun _ => ‖z‖) :=
      mulVec_le_mulVec_of_entry_nonneg hP fun y => by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm z y
    rw [mulVec_const_of_mulVec_one hrow] at h1
    rw [Real.norm_eq_abs]
    exact (h x).trans (h1 x)

/-- The grid norms: a componentwise bound `|f| ≤ P |z|` by a matrix with nonnegative
entries whose rows and columns all sum to `δ` gives `‖f‖_{p,h} ≤ δ ‖z‖_{p,h}` for
`1 ≤ p ≤ ∞`. -/
@[blueprint "claim:lt-grid-norm-le"
  (statement := /-- Let $P\ge0$ entrywise with $P\mathbf 1=\delta\mathbf 1$ and
  $\mathbf 1^\top P=\delta\mathbf 1^\top$. If $|f|\le P|z|$ componentwise, then for
  $1\le p\le\infty$
  \[
   \|f\|_{p,h}\le\delta\,\|z\|_{p,h} .
  \]
  In the draft: apply Jensen's inequality to each row of $P/\widehat\delta$ and use the
  column sums for $p<\infty$; for $p=\infty$ use the row sums. -/)]
theorem gridNorm_le_of_abs_le_mulVec {P : Matrix ι ι ℝ} {δ : ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (hrow : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => δ)
    (hcol : (fun _ => (1 : ℝ)) ᵥ* P = fun _ => δ) {f z : ι → ℝ}
    (h : ∀ x, |f x| ≤ (P *ᵥ |z|) x) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    gridNorm p f ≤ δ * gridNorm p z := by
  by_cases hptop : p = ⊤
  · /-- Step 1. For $p=\infty$ this is \texttt{claim:lt-sup-norm-le}. -/
    simp only [gridNorm, hptop, ite_true]
    exact norm_le_of_abs_le_mulVec hP hrow h
  · have hp1 : 1 ≤ p.toReal := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).mpr hp
    have hp0 : 0 < p.toReal := by linarith
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [gridNorm, hptop, hp0.ne']
    · obtain ⟨x₀⟩ := hι
      /-- Step 2. For $p<\infty$, the Schur test (\texttt{lem:tm-schur-test-equal}) with row
      and column sums $\delta\ge0$ gives
      $\sum_x|f(x)|^p\le\sum_x\big(P|z|\big)(x)^p\le\delta^p\sum_x|z(x)|^p$. -/
      have hrow' : ∀ x, ∑ y, P x y = δ := fun x => by
        simpa [Matrix.mulVec, dotProduct] using congrFun hrow x
      have hcol' : ∀ y, ∑ x, P x y = δ := fun y => by
        simpa [Matrix.vecMul, dotProduct] using congrFun hcol y
      have hδ : 0 ≤ δ := hrow' x₀ ▸ Finset.sum_nonneg fun y _ => hP x₀ y
      have hS := Matrix.sum_abs_mulVec_rpow_le_of_sum_le hp1 hδ hP (fun x => (hrow' x).le)
        (fun y => (hcol' y).le) |z|
      have hsum : ∑ x, |f x| ^ p.toReal ≤ δ ^ p.toReal * ∑ x, |z x| ^ p.toReal := by
        calc ∑ x, |f x| ^ p.toReal ≤ ∑ x, |(P *ᵥ |z|) x| ^ p.toReal :=
              Finset.sum_le_sum fun x _ =>
                Real.rpow_le_rpow (abs_nonneg _) ((h x).trans (le_abs_self _)) hp0.le
          _ ≤ δ ^ p.toReal * ∑ y, |(|z|) y| ^ p.toReal := hS
          _ = δ ^ p.toReal * ∑ x, |z x| ^ p.toReal := by simp only [Pi.abs_apply, abs_abs]
      /-- Step 3. Multiply by $m_h^{-1}$ and take the power $1/p$. -/
      have hc : 0 ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
      have hz0 : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ x, |z x| ^ p.toReal :=
        mul_nonneg hc (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _)
      have hf0 : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ x, |f x| ^ p.toReal :=
        mul_nonneg hc (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _)
      simp only [gridNorm, hptop, ite_false]
      calc ((Fintype.card ι : ℝ)⁻¹ * ∑ x, |f x| ^ p.toReal) ^ p.toReal⁻¹
          ≤ (δ ^ p.toReal * ((Fintype.card ι : ℝ)⁻¹ * ∑ x, |z x| ^ p.toReal)) ^ p.toReal⁻¹ := by
            refine Real.rpow_le_rpow hf0 ?_ (inv_nonneg.mpr hp0.le)
            calc (Fintype.card ι : ℝ)⁻¹ * ∑ x, |f x| ^ p.toReal
                ≤ (Fintype.card ι : ℝ)⁻¹ * (δ ^ p.toReal * ∑ x, |z x| ^ p.toReal) :=
                  mul_le_mul_of_nonneg_left hsum hc
              _ = δ ^ p.toReal * ((Fintype.card ι : ℝ)⁻¹ * ∑ x, |z x| ^ p.toReal) := by ring
        _ = δ * ((Fintype.card ι : ℝ)⁻¹ * ∑ x, |z x| ^ p.toReal) ^ p.toReal⁻¹ := by
            rw [Real.mul_rpow (Real.rpow_nonneg hδ _) hz0, ← Real.rpow_mul hδ,
              mul_inv_cancel₀ hp0.ne', Real.rpow_one]

/-- A componentwise bound by the comparison matrix `P_M` gives the norm bounds with the
factor `1 - μ τ s_M`: in the maximum norm from the row sums, and in every grid norm when the
column sums of `S` and `B` are `1` and `τ` as well. -/
@[blueprint "claim:lt-contract-norm"
  (statement := /-- Let $S_\tau\ge0$ entrywise, $S_\tau\mathbf 1=\mathbf 1$,
  $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$, $\theta\ge0$,
  $\mu\mathcal B_\tau\le\theta S_\tau$ entrywise and $2M\theta\le1$. If
  $|f|\le P_M|z|$ componentwise, then
  $\|f\|_\infty\le(1-\mu\tau s_M(\theta))\|z\|_\infty$; if moreover
  $\mathbf 1^\top S_\tau=\mathbf 1^\top$ and
  $\mathbf 1^\top\mathcal B_\tau=\tau\mathbf 1^\top$, then
  $\|f\|_{p,h}\le(1-\mu\tau s_M(\theta))\|z\|_{p,h}$ for $1\le p\le\infty$. -/)]
theorem contractMatrix_norm_le [DecidableEq ι] {S B : Matrix ι ι ℝ} {τ θ μ : ℝ} {M : ℕ}
    (hS : ∀ x y, 0 ≤ S x y) (hS1 : S *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1)
    (hB1 : B *ᵥ (fun _ => (1 : ℝ)) = fun _ => τ) (hθ : 0 ≤ θ)
    (hdom : ∀ x y, μ * B x y ≤ θ * S x y) (hstep : 2 * (M : ℝ) * θ ≤ 1) {f z : ι → ℝ}
    (h : ∀ x, |f x| ≤ (contractMatrix S B μ θ M *ᵥ |z|) x) :
    ‖f‖ ≤ (1 - μ * τ * rdWeight θ M) * ‖z‖ ∧
    (((fun _ => (1 : ℝ)) ᵥ* S = fun _ => 1) → ((fun _ => (1 : ℝ)) ᵥ* B = fun _ => τ) →
      ∀ p : ℝ≥0∞, 1 ≤ p → gridNorm p f ≤ (1 - μ * τ * rdWeight θ M) * gridNorm p z) := by
  /-- $P_M\ge0$ entrywise (\texttt{claim:lt-contract-entry}), its rows sum to
  $1-\mu\tau s_M$ (\texttt{claim:lt-contract-row}) and, under the additional hypotheses, so
  do its columns (\texttt{claim:lt-contract-col}); conclude with
  \texttt{claim:lt-sup-norm-le} and \texttt{claim:lt-grid-norm-le}. -/
  have hP := contractMatrix_entry_nonneg hS hθ hdom hstep (le_refl M)
  have hrow := contractMatrix_mulVec_one hS1 hB1 μ θ M
  exact ⟨norm_le_of_abs_le_mulVec hP hrow h, fun hS1' hB1' p hp =>
    gridNorm_le_of_abs_le_mulVec hP hrow (contractMatrix_one_vecMul hS1' hB1' μ θ M) h hp⟩

/-! ### The contraction bound (`prop:rd-contract`) -/

/-- Secant slopes in `[-L, -μ]` on a set give the Lipschitz bound `L` there and the upper
slope bound in the form used in the proofs: `ρ x - ρ y ≤ -μ (x - y)` for `y ≤ x`. -/
@[blueprint "claim:lt-slope-bounds"
  (statement := /-- Let $\mu\ge0$ and let $s\subseteq\mathbb R$. If
  $-L\le\frac{\rho(x)-\rho(y)}{x-y}\le-\mu$ for all $x\ne y$ in $s$, then
  $|\rho(x)-\rho(y)|\le L|x-y|$ for $x,y\in s$, and
  $\rho(x)-\rho(y)\le-\mu(x-y)$ for $x,y\in s$ with $y\le x$. -/)]
theorem slope_bounds {ρ : ℝ → ℝ} {s : Set ℝ} {L μ : ℝ} (hμ : 0 ≤ μ)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      -L ≤ (ρ x - ρ y) / (x - y) ∧ (ρ x - ρ y) / (x - y) ≤ -μ) :
    (∀ x ∈ s, ∀ y ∈ s, |ρ x - ρ y| ≤ L * |x - y|) ∧
      ∀ x ∈ s, ∀ y ∈ s, y ≤ x → ρ x - ρ y ≤ -μ * (x - y) := by
  constructor
  · intro x hx y hy
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · obtain ⟨h1, h2⟩ := h x hx y hy hxy
      have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have hq : ρ x - ρ y = (ρ x - ρ y) / (x - y) * (x - y) := (div_mul_cancel₀ _ hne).symm
      rw [hq, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨h1, by linarith⟩) (abs_nonneg _)
  · intro x hx y hy hyx
    rcases eq_or_lt_of_le hyx with rfl | hlt
    · simp
    · have h2 := (h x hx y hy hlt.ne').2
      rwa [div_le_iff₀ (sub_pos.mpr hlt)] at h2

/-- The contraction bound in terms of a constant `θ ≥ 0` with `L B ≤ θ S` entrywise and
`2 M θ ≤ 1`, for a globally Lipschitz reaction with the upper slope bound `-μ`: the time map
contracts the maximum norm with the factor `1 - μ τ s_M(θ)`, and every grid norm when the
column sums of `S` and `B` are `1` and `τ`. -/
@[blueprint "claim:lt-rd-contract-dom"
  (title := /-- The contraction bound with a general comparison constant -/)
  (statement := /-- Let $S_\tau,\mathcal B_\tau\ge0$ entrywise with
  $S_\tau\mathbf 1=\mathbf 1$ and $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$. Let $\rho$ be
  globally $L_\rho$-Lipschitz with $\rho(x)-\rho(y)\le-\mu(x-y)$ for $y\le x$, where
  $0\le\mu\le L_\rho$. Let $\theta\ge0$ satisfy $L_\rho\mathcal B_\tau\le\theta S_\tau$
  entrywise and $2M\theta\le1$, and let $K\ge1$. Then for all grid inputs $u_0,w_0$
  \[
   \|\Phi_\rho(w_0)-\Phi_\rho(u_0)\|_{\infty}
   \le\Big(1-\mu\tau\sum_{i=0}^{M-1}(1-2i\theta)\Big)\|w_0-u_0\|_{\infty} ,
  \]
  and, if moreover $\mathbf 1^\top S_\tau=\mathbf 1^\top$ and
  $\mathbf 1^\top\mathcal B_\tau=\tau\mathbf 1^\top$, the same bound holds in
  $\|\cdot\|_{p,h}$ for every $1\le p\le\infty$. -/)]
theorem rd_contract_of_dom {S B : Matrix ι ι ℝ} {τ θ μ : ℝ} {ρ : ℝ → ℝ} {L : ℝ≥0} {M K : ℕ}
    (hS : ∀ x y, 0 ≤ S x y) (hB : ∀ x y, 0 ≤ B x y)
    (hS1 : S *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hB1 : B *ᵥ (fun _ => (1 : ℝ)) = fun _ => τ)
    (hθ : 0 ≤ θ) (hdom : ∀ x y, L * B x y ≤ θ * S x y) (hρ : LipschitzWith L ρ)
    (hslope : ∀ x y : ℝ, y ≤ x → ρ x - ρ y ≤ -μ * (x - y)) (hμ : 0 ≤ μ) (hμL : μ ≤ L)
    (hstep : 2 * (M : ℝ) * θ ≤ 1) (hK : 1 ≤ K) :
    (∀ u₀ w₀ : ι → ℝ, ‖picardMap S B ρ M K w₀ - picardMap S B ρ M K u₀‖ ≤
        (1 - μ * τ * rdWeight θ M) * ‖w₀ - u₀‖) ∧
    (((fun _ => (1 : ℝ)) ᵥ* S = fun _ => 1) → ((fun _ => (1 : ℝ)) ᵥ* B = fun _ => τ) →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ u₀ w₀ : ι → ℝ,
        gridNorm p (picardMap S B ρ M K w₀ - picardMap S B ρ M K u₀) ≤
          (1 - μ * τ * rdWeight θ M) * gridNorm p (w₀ - u₀)) := by
  classical
  /-- Step 1. Write $K=k+1$. The stages of the iteration $k$ of
  $u_0\wedge w_0\le u_0\vee w_0$ are ordered (\texttt{claim:lt-stage-mono-dom}), so the
  upper slope bound applies to them, and \texttt{claim:lt-rd-contract-abs} gives
  $|\Phi_\rho(w_0)-\Phi_\rho(u_0)|\le P_M|w_0-u_0|$ componentwise. -/
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have hdomμ : ∀ x y, μ * B x y ≤ θ * S x y := fun x y =>
    (mul_le_mul_of_nonneg_right hμL (hB x y)).trans (hdom x y)
  have hcomp : ∀ u₀ w₀ : ι → ℝ, ∀ x,
      |(picardMap S B ρ M (k + 1) w₀ - picardMap S B ρ M (k + 1) u₀) x| ≤
        (contractMatrix S B μ θ M *ᵥ |w₀ - u₀|) x := fun u₀ w₀ x =>
    picardStage_abs_sub_le_contractMatrix hS hB hθ hdom hρ hstep hμ u₀ w₀ k
      (fun j y hj => hslope _ _
        (picardStage_mono_of_dom hS hB hθ hdom hρ hstep inf_le_sup k hj.le y)) (le_refl M) x
  /-- Step 2. Since $\mu\le L_\rho$, also $\mu\mathcal B_\tau\le\theta S_\tau$; conclude
  with \texttt{claim:lt-contract-norm}. -/
  exact ⟨fun u₀ w₀ => (contractMatrix_norm_le hS hS1 hB1 hθ hdomμ hstep (hcomp u₀ w₀)).1,
    fun hS1' hB1' p hp u₀ w₀ =>
      (contractMatrix_norm_le hS hS1 hB1 hθ hdomμ hstep (hcomp u₀ w₀)).2 hS1' hB1' p hp⟩

/-- The contraction bound under the matrix test `2 M L B ≤ S` of the draft alone (no
comparison constant): the factor is `1 - μ τ (M + 1) / 2`. -/
@[blueprint "claim:lt-rd-contract-matrix-test"
  (title := /-- The contraction bound under the matrix test -/)
  (statement := /-- Let $S_\tau,\mathcal B_\tau\ge0$ entrywise with
  $S_\tau\mathbf 1=\mathbf 1$, $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$ and
  $2ML_\rho\mathcal B_\tau\le S_\tau$ entrywise. Let all secant slopes of $\rho$ lie in
  $[-L_\rho,-\mu]$ with $\mu\ge0$, and let $M,K\ge1$. Then for all grid inputs $u_0,w_0$
  \[
   \|\Phi_\rho(w_0)-\Phi_\rho(u_0)\|_{\infty}
   \le\Big(1-\mu\tau\,\frac{M+1}{2}\Big)\|w_0-u_0\|_{\infty} ,
  \]
  and, if moreover $\mathbf 1^\top S_\tau=\mathbf 1^\top$ and
  $\mathbf 1^\top\mathcal B_\tau=\tau\mathbf 1^\top$, the same bound holds in
  $\|\cdot\|_{p,h}$ for every $1\le p\le\infty$. The factor $\widehat\delta$ of
  \texttt{prop:rd-contract} is at most this one. -/)]
theorem rd_contract_of_matrix_test {S B : Matrix ι ι ℝ} {τ μ : ℝ} {ρ : ℝ → ℝ} {L : ℝ≥0}
    {M K : ℕ} (hS : ∀ x y, 0 ≤ S x y) (hB : ∀ x y, 0 ≤ B x y)
    (hS1 : S *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hB1 : B *ᵥ (fun _ => (1 : ℝ)) = fun _ => τ)
    (hmt : ∀ x y, 2 * (M : ℝ) * L * B x y ≤ S x y)
    (hslope : ∀ x y : ℝ, x ≠ y →
      -(L : ℝ) ≤ (ρ x - ρ y) / (x - y) ∧ (ρ x - ρ y) / (x - y) ≤ -μ)
    (hμ : 0 ≤ μ) (hM : 1 ≤ M) (hK : 1 ≤ K) :
    (∀ u₀ w₀ : ι → ℝ, ‖picardMap S B ρ M K w₀ - picardMap S B ρ M K u₀‖ ≤
        (1 - μ * τ * (((M : ℝ) + 1) / 2)) * ‖w₀ - u₀‖) ∧
    (((fun _ => (1 : ℝ)) ᵥ* S = fun _ => 1) → ((fun _ => (1 : ℝ)) ᵥ* B = fun _ => τ) →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ u₀ w₀ : ι → ℝ,
        gridNorm p (picardMap S B ρ M K w₀ - picardMap S B ρ M K u₀) ≤
          (1 - μ * τ * (((M : ℝ) + 1) / 2)) * gridNorm p (w₀ - u₀)) := by
  /-- The matrix test is $L_\rho\mathcal B_\tau\le\theta S_\tau$ with $\theta=1/(2M)$, and
  $2M\theta=1$, $s_M(\theta)=M\,[1-(M-1)/(2M)]=(M+1)/2$. Apply
  \texttt{claim:lt-rd-contract-dom}. -/
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hdom : ∀ x y, (L : ℝ) * B x y ≤ 1 / (2 * M) * S x y := fun x y => by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith [hmt x y]
  have hstep : 2 * (M : ℝ) * (1 / (2 * M)) ≤ 1 := le_of_eq (by field_simp)
  obtain ⟨hlip, hsl⟩ := slope_bounds (s := univ) hμ fun x _ y _ hxy => hslope x y hxy
  have hρ : LipschitzWith L ρ := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq]
    exact hlip x (mem_univ x) y (mem_univ y)
  have hμL : μ ≤ L := by
    obtain ⟨h1, h2⟩ := hslope 1 0 one_ne_zero
    linarith
  have he : ((M : ℝ) + 1) / 2 = rdWeight (1 / (2 * M)) M := by
    rw [rdWeight]
    field_simp
    ring
  rw [he]
  exact rd_contract_of_dom hS hB hS1 hB1 (by positivity) hdom hρ
    (fun x y hyx => hsl x (mem_univ x) y (mem_univ y) hyx) hμ hμL hstep hK

/-- The constants of `eq:rd-contract`: `1 / 2 ≤ \hat δ ≤ 1 - μ τ (M + 1) / 2 ≤ 1 - μ τ`, and
`1 - μ τ < 1` when `μ, τ > 0`, for `M ≥ 1`, `0 ≤ μ ≤ L` and `2 M L γ ≤ 1`. -/
@[blueprint "claim:lt-rd-contract-factor"
  (title := /-- The contraction factor -/)
  (statement := /-- Let $S_\tau,\mathcal B_\tau\ge0$ entrywise on a nonempty grid with
  $S_\tau\mathbf 1=\mathbf 1$, $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$ and
  $\mathcal B_\tau\le\gamma S_\tau$. Let $0\le\mu\le L_\rho$, $2ML_\rho\gamma\le1$, $M\ge1$
  and $T=M\tau$. Then
  \[
   \frac12\le1-\mu T\le\widehat\delta=1-\mu T[1-(M-1)L_\rho\gamma]
   \le1-\mu\tau\,\frac{M+1}{2}\le1-\mu\tau ,
  \]
  and $1-\mu\tau<1$ if $\mu>0$ and $\tau>0$. -/)]
theorem rd_contract_factor [Nonempty ι] {S B : Matrix ι ι ℝ} {τ γ μ : ℝ} {L : ℝ≥0} {M : ℕ}
    (h : GridPair S B τ γ) (hμ : 0 ≤ μ) (hμL : μ ≤ L) (hstep : 2 * (M : ℝ) * L * γ ≤ 1)
    (hM : 1 ≤ M) :
    1 / 2 ≤ 1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * γ) ∧
    1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * γ) ≤ 1 - μ * τ * (((M : ℝ) + 1) / 2) ∧
    1 - μ * τ * (((M : ℝ) + 1) / 2) ≤ 1 - μ * τ ∧
    (0 < μ → 0 < τ → 1 - μ * τ < 1) := by
  /-- Step 1. On a nonempty grid, $0\le\tau\le\gamma$ and $TL_\rho=M\tau L_\rho\le1/2$
  (\texttt{claim:lt-order-step}). With $\theta=L_\rho\gamma\ge0$,
  $\widehat\delta=1-\mu\tau s_M(\theta)$. -/
  obtain ⟨-, hτ0, hτγ, hTL⟩ := h.matrix_test hstep
  have hθ : 0 ≤ (L : ℝ) * γ := mul_nonneg L.coe_nonneg (hτ0.trans hτγ)
  have hstep' : 2 * (M : ℝ) * (L * γ) ≤ 1 := by
    rw [← mul_assoc]
    exact hstep
  have he : μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * γ) = μ * τ * rdWeight (L * γ) M := by
    rw [rdWeight]
    ring
  /-- Step 2. $(M+1)/2\le s_M(\theta)\le M$ (\texttt{claim:lt-rd-weight-bounds}), and
  $\mu\tau\ge0$, so $1-\mu T\le\widehat\delta\le1-\mu\tau(M+1)/2\le1-\mu\tau$; finally
  $\mu T\le L_\rho T\le1/2$. -/
  have hs1 := (rdWeight_ge hθ hstep' (le_refl M)).2.1 hM
  have hs2 := rdWeight_le hθ M
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hμτ : 0 ≤ μ * τ := mul_nonneg hμ hτ0
  have h1 : μ * τ * (((M : ℝ) + 1) / 2) ≤ μ * τ * rdWeight (L * γ) M :=
    mul_le_mul_of_nonneg_left hs1 hμτ
  have h2 : μ * τ * rdWeight (L * γ) M ≤ μ * τ * M := mul_le_mul_of_nonneg_left hs2 hμτ
  have h3 : μ * (τ * M) ≤ L * (τ * M) :=
    mul_le_mul_of_nonneg_right hμL (mul_nonneg hτ0 (Nat.cast_nonneg M))
  have h4 : μ * τ * 1 ≤ μ * τ * (((M : ℝ) + 1) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hμτ
  rw [he]
  refine ⟨by linarith, by linarith, by linarith, fun hμ' hτ' => ?_⟩
  have := mul_pos hμ' hτ'
  linarith

/-- `eq:rd-contract` of the draft, the norm inequality: for a reaction whose secant slopes
all lie in `[-L, -μ]`, `μ ≥ 0`, the time map of the Picard-type grid model with `K ≥ 1`
contracts the maximum norm with the factor `\hat δ = 1 - μ T [1 - (M - 1) L γ]`, `T = M τ`,
and every grid norm `‖·‖_{p,h}`, `1 ≤ p ≤ ∞`, when the column sums of `S` and `B` are `1`
and `τ`. -/
@[blueprint "eq:rd-contract"
  (title := /-- The contraction inequality -/)
  (statement := /-- Under the assumptions of \texttt{prop:rd-order} on a nonempty grid
  ($S_\tau,\mathcal B_\tau\ge0$ entrywise, $S_\tau\mathbf 1=\mathbf 1$,
  $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$, $\mathcal B_\tau\le\gamma S_\tau$ entrywise and
  $2ML_\rho\gamma\le1$), let $\mu\ge0$ and suppose all secant slopes of $\rho$ satisfy
  $-L_\rho\le\frac{\rho(x)-\rho(y)}{x-y}\le-\mu$ $(x\ne y)$. Let $K\ge1$ and $T=M\tau$. For
  any two inputs,
  \[
   \|\Phi_\rho(w_0)-\Phi_\rho(u_0)\|_{\infty}
   \le\widehat\delta\,\|w_0-u_0\|_{\infty},\quad
   \widehat\delta=1-\mu T[1-(M-1)L_\rho\gamma] ,
  \]
  and, if moreover $\mathbf 1^\top S_\tau=\mathbf 1^\top$ and
  $\mathbf 1^\top\mathcal B_\tau=\tau\mathbf 1^\top$, for $1\le p\le\infty$
  \[
   \|\Phi_\rho(w_0)-\Phi_\rho(u_0)\|_{p,h}\le\widehat\delta\,\|w_0-u_0\|_{p,h} .
  \]
  -/)]
theorem rd_contract_norms [Nonempty ι] {S B : Matrix ι ι ℝ} {τ γ μ : ℝ} {ρ : ℝ → ℝ}
    {L : ℝ≥0} {M K : ℕ} (h : GridPair S B τ γ)
    (hslope : ∀ x y : ℝ, x ≠ y →
      -(L : ℝ) ≤ (ρ x - ρ y) / (x - y) ∧ (ρ x - ρ y) / (x - y) ≤ -μ)
    (hμ : 0 ≤ μ) (hstep : 2 * (M : ℝ) * L * γ ≤ 1) (hK : 1 ≤ K) :
    (∀ u₀ w₀ : ι → ℝ, ‖picardMap S B ρ M K w₀ - picardMap S B ρ M K u₀‖ ≤
        (1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * γ)) * ‖w₀ - u₀‖) ∧
    (((fun _ => (1 : ℝ)) ᵥ* S = fun _ => 1) → ((fun _ => (1 : ℝ)) ᵥ* B = fun _ => τ) →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ u₀ w₀ : ι → ℝ,
        gridNorm p (picardMap S B ρ M K w₀ - picardMap S B ρ M K u₀) ≤
          (1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * γ)) * gridNorm p (w₀ - u₀)) := by
  /-- Step 1. With $\theta=L_\rho\gamma\ge0$ (on a nonempty grid $0\le\tau\le\gamma$), the
  comparison $\mathcal B_\tau\le\gamma S_\tau$ gives
  $L_\rho\mathcal B_\tau\le\theta S_\tau$, and $2M\theta\le1$. -/
  obtain ⟨-, hτ0, hτγ, -⟩ := h.matrix_test hstep
  have hθ : 0 ≤ (L : ℝ) * γ := mul_nonneg L.coe_nonneg (hτ0.trans hτγ)
  have hstep' : 2 * (M : ℝ) * (L * γ) ≤ 1 := by
    rw [← mul_assoc]
    exact hstep
  have hdom : ∀ x y, (L : ℝ) * B x y ≤ L * γ * S x y := fun x y => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.B_le x y) L.coe_nonneg
  /-- Step 2. The slope hypothesis gives that $\rho$ is globally $L_\rho$-Lipschitz, the
  upper slope bound, and $\mu\le L_\rho$ (\texttt{claim:lt-slope-bounds}). -/
  obtain ⟨hlip, hsl⟩ := slope_bounds (s := univ) hμ fun x _ y _ hxy => hslope x y hxy
  have hρ : LipschitzWith L ρ := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq]
    exact hlip x (mem_univ x) y (mem_univ y)
  have hμL : μ ≤ L := by
    obtain ⟨h1, h2⟩ := hslope 1 0 one_ne_zero
    linarith
  /-- Step 3. $\widehat\delta=1-\mu\tau s_M(\theta)$; apply
  \texttt{claim:lt-rd-contract-dom}. -/
  have he : μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * γ) = μ * τ * rdWeight (L * γ) M := by
    rw [rdWeight]
    ring
  rw [he]
  exact rd_contract_of_dom h.S_nonneg h.B_nonneg h.S_one h.B_one hθ hdom hρ
    (fun x y hyx => hsl x (mem_univ x) y (mem_univ y) hyx) hμ hμL hstep' hK

/-- `prop:rd-contract` of the draft (a contraction bound for the learned map), for slopes on
the whole line: the norm inequality `eq:rd-contract` in the maximum norm and, when the
column sums of `S` and `B` are `1` and `τ`, in every grid norm `‖·‖_{p,h}`, `1 ≤ p ≤ ∞`,
together with `1 / 2 ≤ \hat δ ≤ 1 - μ τ < 1`. -/
@[blueprint "prop:rd-contract"
  (title := /-- A contraction bound for the learned map -/)
  (statement := /-- Under the assumptions of \texttt{prop:rd-order}, take
  $0<\mu\le L_\rho$ and suppose all secant slopes on the same interval satisfy
  \[
   -L_\rho\le\frac{\rho(x)-\rho(y)}{x-y}\le-\mu<0\quad(x\ne y).
  \]
  For any two inputs in the box and $1\le p\le\infty$,
  \[
   \|\Phi_\rho(w_0)-\Phi_\rho(u_0)\|_{p,h}
   \le\widehat\delta\,\|w_0-u_0\|_{p,h},\quad
   \widehat\delta=1-\mu T[1-(M-1)L_\rho\gamma_\tau]\le1-\mu\tau<1.
  \]

  In Lean: the slopes are bounded on the whole line (so the box is the whole space; the
  version on a box $[a,b]$ is \texttt{claim:lt-rd-contract-box}); the grid is nonempty,
  $S_\tau,\mathcal B_\tau\ge0$ entrywise, $S_\tau\mathbf 1=\mathbf 1$,
  $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$, and $\gamma_\tau$ is replaced by any $\gamma$
  with $\mathcal B_\tau\le\gamma S_\tau$ entrywise and $2ML_\rho\gamma\le1$; $\mu>0$,
  $\tau>0$, $M\ge1$, $K\ge1$ and $T=M\tau$. The bound in the maximum norm holds under these
  hypotheses; the bound for all $1\le p\le\infty$ is proved under the additional hypotheses
  $\mathbf 1^\top S_\tau=\mathbf 1^\top$ and
  $\mathbf 1^\top\mathcal B_\tau=\tau\mathbf 1^\top$ on the column sums (true for symmetric
  $S_\tau$ and $\mathcal B_\tau$). No commutation of $S_\tau$ and $\mathcal B_\tau$ is
  used. The statement includes $\widehat\delta\ge1/2$. -/)]
theorem prop_rd_contract [Nonempty ι] {S B : Matrix ι ι ℝ} {τ γ μ : ℝ} {ρ : ℝ → ℝ}
    {L : ℝ≥0} {M K : ℕ} (h : GridPair S B τ γ)
    (hslope : ∀ x y : ℝ, x ≠ y →
      -(L : ℝ) ≤ (ρ x - ρ y) / (x - y) ∧ (ρ x - ρ y) / (x - y) ≤ -μ)
    (hμ : 0 < μ) (hτ : 0 < τ) (hstep : 2 * (M : ℝ) * L * γ ≤ 1) (hM : 1 ≤ M) (hK : 1 ≤ K) :
    (∀ u₀ w₀ : ι → ℝ, ‖picardMap S B ρ M K w₀ - picardMap S B ρ M K u₀‖ ≤
        (1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * γ)) * ‖w₀ - u₀‖) ∧
    (((fun _ => (1 : ℝ)) ᵥ* S = fun _ => 1) → ((fun _ => (1 : ℝ)) ᵥ* B = fun _ => τ) →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ u₀ w₀ : ι → ℝ,
        gridNorm p (picardMap S B ρ M K w₀ - picardMap S B ρ M K u₀) ≤
          (1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * γ)) * gridNorm p (w₀ - u₀)) ∧
    1 / 2 ≤ 1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * γ) ∧
    1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * γ) ≤ 1 - μ * τ ∧ 1 - μ * τ < 1 := by
  /-- Step 1. The two norm inequalities are \texttt{eq:rd-contract}: for ordered inputs the
  stage differences are nonnegative; the upper slope bound and then the lower bound in
  \texttt{eq:rd-internal} give $0\le\Phi_\rho(w_0)-\Phi_\rho(u_0)\le Pz$ with
  $P=S_\tau^M-\mu\sum_{i<M}(1-2iL_\rho\gamma)S_\tau^{M-1-i}\mathcal B_\tau S_\tau^i\ge0$,
  whose rows (and, under the additional hypotheses, columns) sum to $\widehat\delta$; for
  unordered inputs use their componentwise minimum and maximum. -/
  have hn := rd_contract_norms h hslope hμ.le hstep hK
  /-- Step 2. The slope hypothesis gives $\mu\le L_\rho$, and
  \texttt{claim:lt-rd-contract-factor} gives
  $1/2\le\widehat\delta\le1-\mu\tau<1$. -/
  have hμL : μ ≤ L := by
    obtain ⟨h1, h2⟩ := hslope 1 0 one_ne_zero
    linarith
  have hf := rd_contract_factor h hμ.le hμL hstep hM
  exact ⟨hn.1, hn.2, hf.1, hf.2.1.trans hf.2.2.1, hf.2.2.2 hμ hτ⟩

/-- `prop:rd-contract` on a box: if `ρ(a) ≥ 0 ≥ ρ(b)` and the secant slopes of `ρ` on
`[a, b]` lie in `[-L, -μ]`, the norm inequalities of `eq:rd-contract` hold for all inputs in
the box `a 𝟏 ≤ u ≤ b 𝟏`. Nothing is assumed on `ρ` outside `[a, b]`. -/
@[blueprint "claim:lt-rd-contract-box"
  (title := /-- The contraction bound on a box -/)
  (statement := /-- Let the grid be nonempty, $S_\tau,\mathcal B_\tau\ge0$ entrywise,
  $S_\tau\mathbf 1=\mathbf 1$, $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$,
  $\mathcal B_\tau\le\gamma S_\tau$ entrywise and $2ML_\rho\gamma\le1$. Let $a<b$,
  $\rho(a)\ge0\ge\rho(b)$, $\mu\ge0$, and suppose
  \[
   -L_\rho\le\frac{\rho(x)-\rho(y)}{x-y}\le-\mu\quad(x,y\in[a,b],\ x\ne y).
  \]
  Let $K\ge1$ and $T=M\tau$. For any two inputs $u_0,w_0$ in the box
  $\{a\mathbf 1\le u\le b\mathbf 1\}$,
  \[
   \|\Phi_\rho(w_0)-\Phi_\rho(u_0)\|_{\infty}
   \le\widehat\delta\,\|w_0-u_0\|_{\infty},\quad
   \widehat\delta=1-\mu T[1-(M-1)L_\rho\gamma] ,
  \]
  and, if moreover $\mathbf 1^\top S_\tau=\mathbf 1^\top$ and
  $\mathbf 1^\top\mathcal B_\tau=\tau\mathbf 1^\top$, the same bound holds in
  $\|\cdot\|_{p,h}$ for $1\le p\le\infty$. By \texttt{lem:stage-box} all stages of inputs in
  the box stay in the box, so only the values of $\rho$ on $[a,b]$ matter. -/)]
theorem prop_rd_contract_box [Nonempty ι] {S B : Matrix ι ι ℝ} {τ γ μ a b : ℝ} {ρ : ℝ → ℝ}
    {L : ℝ≥0} {M K : ℕ} (h : GridPair S B τ γ) (hab : a < b) (hρa : 0 ≤ ρ a) (hρb : ρ b ≤ 0)
    (hslope : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≠ y →
      -(L : ℝ) ≤ (ρ x - ρ y) / (x - y) ∧ (ρ x - ρ y) / (x - y) ≤ -μ)
    (hμ : 0 ≤ μ) (hstep : 2 * (M : ℝ) * L * γ ≤ 1) (hK : 1 ≤ K) :
    (∀ u₀ ∈ Icc (fun _ : ι => a) (fun _ => b), ∀ w₀ ∈ Icc (fun _ : ι => a) (fun _ => b),
      ‖picardMap S B ρ M K w₀ - picardMap S B ρ M K u₀‖ ≤
        (1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * γ)) * ‖w₀ - u₀‖) ∧
    (((fun _ => (1 : ℝ)) ᵥ* S = fun _ => 1) → ((fun _ => (1 : ℝ)) ᵥ* B = fun _ => τ) →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ u₀ ∈ Icc (fun _ : ι => a) (fun _ => b),
        ∀ w₀ ∈ Icc (fun _ : ι => a) (fun _ => b),
          gridNorm p (picardMap S B ρ M K w₀ - picardMap S B ρ M K u₀) ≤
            (1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * γ)) * gridNorm p (w₀ - u₀)) := by
  classical
  /-- Step 1. As in \texttt{eq:rd-contract}: $\theta=L_\rho\gamma\ge0$,
  $L_\rho\mathcal B_\tau\le\theta S_\tau$, $2M\theta\le1$; the slope hypothesis on $[a,b]$
  gives the Lipschitz bound $L_\rho$ and the upper slope bound there, and
  $\mu\le L_\rho$ (take $x=b$, $y=a$). -/
  obtain ⟨hmt, hτ0, hτγ, -⟩ := h.matrix_test hstep
  have hθ : 0 ≤ (L : ℝ) * γ := mul_nonneg L.coe_nonneg (hτ0.trans hτγ)
  have hstep' : 2 * (M : ℝ) * (L * γ) ≤ 1 := by
    rw [← mul_assoc]
    exact hstep
  have hdom : ∀ x y, (L : ℝ) * B x y ≤ L * γ * S x y := fun x y => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.B_le x y) L.coe_nonneg
  obtain ⟨hlip, hsl⟩ := slope_bounds hμ hslope
  have hρ : LipschitzOnWith L ρ (Icc a b) := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [Real.dist_eq, Real.dist_eq]
    exact hlip x hx y hy
  have hμL : μ ≤ L := by
    obtain ⟨h1, h2⟩ := hslope b (right_mem_Icc.mpr hab.le) a (left_mem_Icc.mpr hab.le) hab.ne'
    linarith
  have hdomμ : ∀ x y, μ * B x y ≤ L * γ * S x y := fun x y =>
    (mul_le_mul_of_nonneg_right hμL (h.B_nonneg x y)).trans (hdom x y)
  /-- Step 2. Let $\widetilde\rho$ be the clamped reaction of \texttt{claim:lt-clamp}: it is
  globally $L_\rho$-Lipschitz, agrees with $\rho$ on $[a,b]$, and for inputs in the box all
  stages computed with $\widetilde\rho$ lie in the box and equal those computed with
  $\rho$. -/
  obtain ⟨ρ', hρ'L, hEq, hst⟩ :=
    exists_clamped_reaction h.S_nonneg h.B_nonneg h.S_one h.B_one hab.le hρa hρb hρ hmt
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have he : μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * γ) = μ * τ * rdWeight (L * γ) M := by
    rw [rdWeight]
    ring
  /-- Step 3. For $u_0,w_0$ in the box, $u_0\wedge w_0$ and $u_0\vee w_0$ lie in the box,
  so the stages of the iteration $k$ computed with $\widetilde\rho$ take values in $[a,b]$,
  where $\widetilde\rho=\rho$ satisfies the upper slope bound. Hence
  \texttt{claim:lt-rd-contract-abs} for $\widetilde\rho$ gives
  $|\Phi_\rho(w_0)-\Phi_\rho(u_0)|\le P_M|w_0-u_0|$ componentwise. -/
  have hcomp : ∀ u₀ ∈ Icc (fun _ : ι => a) (fun _ => b),
      ∀ w₀ ∈ Icc (fun _ : ι => a) (fun _ => b), ∀ x,
      |(picardMap S B ρ M (k + 1) w₀ - picardMap S B ρ M (k + 1) u₀) x| ≤
        (contractMatrix S B μ (L * γ) M *ᵥ |w₀ - u₀|) x := by
    intro u₀ hu w₀ hw x
    have hinf : u₀ ⊓ w₀ ∈ Icc (fun _ : ι => a) (fun _ => b) :=
      ⟨le_inf hu.1 hw.1, inf_le_left.trans hu.2⟩
    have hsup : u₀ ⊔ w₀ ∈ Icc (fun _ : ι => a) (fun _ => b) :=
      ⟨hu.1.trans le_sup_left, sup_le hu.2 hw.2⟩
    have hkey := picardStage_abs_sub_le_contractMatrix (ρ := ρ') h.S_nonneg h.B_nonneg hθ hdom
      hρ'L hstep' hμ u₀ w₀ k
      (fun j y hj => by
        have h1 := (hst _ hsup k j hj.le).2
        have h2 := (hst _ hinf k j hj.le).2
        have hm1 : picardStage S B ρ' (u₀ ⊔ w₀) k j y ∈ Icc a b := ⟨h1.1 y, h1.2 y⟩
        have hm2 : picardStage S B ρ' (u₀ ⊓ w₀) k j y ∈ Icc a b := ⟨h2.1 y, h2.2 y⟩
        rw [← hEq hm1, ← hEq hm2]
        exact hsl _ hm1 _ hm2
          (picardStage_mono_of_dom h.S_nonneg h.B_nonneg hθ hdom hρ'L hstep' inf_le_sup k
            hj.le y))
      (le_refl M) x
    have e1 : picardMap S B ρ M (k + 1) w₀ = picardStage S B ρ' w₀ (k + 1) M :=
      (hst w₀ hw (k + 1) M le_rfl).1
    have e2 : picardMap S B ρ M (k + 1) u₀ = picardStage S B ρ' u₀ (k + 1) M :=
      (hst u₀ hu (k + 1) M le_rfl).1
    rw [e1, e2]
    exact hkey
  /-- Step 4. Conclude with \texttt{claim:lt-contract-norm}. -/
  rw [he]
  exact ⟨fun u₀ hu w₀ hw =>
      (contractMatrix_norm_le h.S_nonneg h.S_one h.B_one hθ hdomμ hstep' (hcomp u₀ hu w₀ hw)).1,
    fun hS1' hB1' p hp u₀ hu w₀ hw =>
      (contractMatrix_norm_le h.S_nonneg h.S_one h.B_one hθ hdomμ hstep'
        (hcomp u₀ hu w₀ hw)).2 hS1' hB1' p hp⟩

end LongTime
