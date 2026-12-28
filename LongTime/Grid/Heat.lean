import LongTime.Grid.Defs
import LongTime.PicardGrid.Contract
import LongTime.Setting.AllenCahn
import NeuralOperator.ToMathlib.MatrixExpNonneg

/-!
# The grid heat semigroup

Theorem module for the heat pair `S(t) = e^{-t A}`, `𝓑_τ = ∫₀^τ S(s) ds` of the grid models.
It formalizes the facts on the periodic grid stated in the draft before `prop:rd-true`
(positivity of `S(t)`, the lower bound `S(t) ≥ e^{-λ_h t} Id`, row and column sums one,
contraction in the maximum norm and in the normalized grid norms, the value of `λ_h`), and
the upper bound of the display `eq:rd-domination`: `𝓑_τ ≤ (∫₀^τ e^{λ_h s} ds) S_τ` entrywise.
The consequence is that the heat pair of the draft satisfies every hypothesis on `(S_τ, 𝓑_τ)`
of the statements on the Picard-type grid model. The last section is the remark of the draft
on boundary conditions (row sums of `A` that are nonnegative instead of zero).

## Contents

* **The periodic Laplacian.** `gridLaplacian_mulVec` (the formula of the draft for `A_h u`),
  `gridLaplacian_isSymm`, `gridLaplacian_isGridGenerator` (for `ν ≥ 0`), `gridLaplacian_diag`
  (the diagonal is `2 d ν / h²` when there are at least two points per axis) and
  `gridLaplacian_diag_le` (the diagonal is at most `2 d ν / h²` for every `m ≥ 1`).
* **The semigroup of a grid generator.** `heatSemigroup_zero`, `heatSemigroup_add`,
  `heatSemigroup_nonneg`, `heatSemigroup_mulVec_one`, `sum_heatSemigroup_apply`,
  `heatSemigroup_ge`, `heatSemigroup_diag_ge`, `norm_heatSemigroup_mulVec_le`; for symmetric
  `A`: `heatSemigroup_isSymm`, `one_vecMul_heatSemigroup`, `sum_heatSemigroup_apply_col`,
  `gridNorm_heatSemigroup_mulVec_le`. `heatSemigroup_le_exp_mul` is the inequality
  `S(s) ≤ e^{λ t} S(s + t)` behind `eq:rd-domination`.
* **The comparison constant.** `heatCompConst_eq`, `heatCompConst_zero_left`,
  `heatCompConst_zero_right`, `heatCompConst_nonneg`, `le_heatCompConst`,
  `heatCompConst_le`.
* **The Duhamel matrix.** `duhamelMatrix_zero`, `duhamelMatrix_mulVec`,
  `duhamelMatrix_nonneg`, `duhamelMatrix_mulVec_one`, `sum_duhamelMatrix_apply`,
  `norm_duhamelMatrix_mulVec_le`, `duhamelMatrix_le` (`eq:rd-domination`),
  `heatSemigroup_mul_duhamelMatrix_apply`, `commute_heatSemigroup_duhamelMatrix`; for
  symmetric `A`: `duhamelMatrix_isSymm`, `one_vecMul_duhamelMatrix`,
  `sum_duhamelMatrix_apply_col`, `gridNorm_duhamelMatrix_mulVec_le`.
* **The heat pair in the statements on the grid model.** `gridPair_heat` (the heat pair
  satisfies `GridPair` with `γ = ∫₀^τ e^{λ s} ds`), `heat_matrix_test` (the scalar test
  `2 M L γ ≤ 1` gives the matrix test `2 M L 𝓑_τ ≤ S_τ`),
  `acModelCondition_heat_of_matrix_test` and `acModelCondition_heat` (the conditions of
  `thm:ac-zeros` on the model), `prop_rd_contract_heat` and `prop_rd_contract_box_heat`
  (`prop:rd-contract` for the heat pair, in every grid norm when `A` is symmetric).
* **The heat pair of the periodic Laplacian.** `gridPair_gridLaplacian`,
  `one_vecMul_heatSemigroup_gridLaplacian`, `one_vecMul_duhamelMatrix_gridLaplacian`,
  `acModelCondition_gridLaplacian`, `prop_rd_contract_gridLaplacian`.
* **Nonnegative row sums.** `heatSemigroup_mulVec_one_le` and
  `norm_heatSemigroup_mulVec_le_of_row_nonneg`: if the off-diagonal entries of `A` are
  nonpositive and `A 𝟏 ≥ 0`, then `0 ≤ S(t) 𝟏 ≤ 𝟏` and `S(t)` is a contraction of the maximum
  norm (the paragraph of the draft on boundary conditions, with `H = -A`).

## Encoding and deviations from the draft

* **General generator.** The draft states the facts for `A_h = -ν Δ_h` on the periodic
  grid. They are proved for every real matrix `A` whose off-diagonal entries are nonpositive
  and whose rows sum to zero (`IsGridGenerator A`); the statements on column sums and on the
  grid norms `‖·‖_{p,h}`, `p < ∞`, assume in addition that `A` is symmetric. The periodic
  Laplacian is one instance.
* **Diffusivity and grid size.** The draft takes `ν > 0`. The statements hold for `ν ≥ 0`,
  for every number `m ≥ 1` of points per axis and every real `h` (for `h = 0` the matrix is
  zero).
* **The number `λ_h`.** The draft sets `λ_h = max_i (A_h)_{ii}`. The maximum is not formed:
  `lam` is any real number with `A i i ≤ lam` for all `i`. For the periodic Laplacian
  `lam = 2 d ν / h²` is admissible for every `m ≥ 1`, and it is the value of the diagonal
  when `m ≥ 2`.
* **The constant `γ_τ`.** The draft defines `γ_τ` as the least `γ ≥ 0` with
  `𝓑_τ ≤ γ S_τ` and states `τ ≤ γ_τ ≤ ∫₀^τ e^{λ_h s} ds`. The minimum is not formed. The
  upper bound is `duhamelMatrix_le`: the constant `heatCompConst lam τ = ∫₀^τ e^{lam s} ds`
  is a comparison constant. The lower bound `τ ≤ γ` for every comparison constant on a
  nonempty grid is `GridPair.matrix_test`; `le_heatCompConst` is the inequality
  `τ ≤ ∫₀^τ e^{lam s} ds` for `lam ≥ 0`.
* **Signs of the times.** The semigroup law, `S(t) 𝟏 = 𝟏`, `𝓑_τ 𝟏 = τ 𝟏`, symmetry and the
  column sums hold for all real times. Positivity, the lower bound, the contraction
  bounds and the domination assume nonnegative times.
* **Grid norms.** `gridNorm p` is the normalized grid norm `‖·‖_{p,h}` for `p : ℝ≥0∞`;
  `gridNorm ⊤` is the maximum norm (`gridNorm_top`).
-/

open Set
open scoped Matrix NNReal ENNReal

namespace LongTime

/-! ### The periodic Laplacian -/

section Laplacian

/-- The action of `A_h = -ν Δ_h` on a grid function: the formula of the draft. -/
@[blueprint "lem:lt-grid-laplacian-mulVec"
  (title := /-- The action of the periodic grid Laplacian -/)
  (statement := /-- Let $d\ge0$, $m\ge1$ and $\nu,h$ real. For every function $u$ on the
  periodic grid $(\mathbb Z/m\mathbb Z)^d$ and every grid point $x$, the matrix $A_h$ of
  \texttt{def:lt-grid-laplacian} satisfies
  \[
   (A_hu)(x)=-\frac{\nu}{h^2}\sum_{\ell=1}^d\big[u(x+e_\ell)-2u(x)+u(x-e_\ell)\big]
   =-\nu(\Delta_hu)(x) .
  \]
  -/)]
theorem gridLaplacian_mulVec (d m : ℕ) [NeZero m] (ν h : ℝ) (u : (Fin d → ZMod m) → ℝ)
    (x : Fin d → ZMod m) :
    (gridLaplacian d m ν h *ᵥ u) x =
      -(ν / h ^ 2 * ∑ ℓ : Fin d, (u (x + Pi.single ℓ 1) - 2 * u x + u (x - Pi.single ℓ 1))) := by
  /-- Step 1. For each axis $\ell$, summing the three Kronecker symbols against $u$ gives
  $\sum_y(2\delta_{y,x}-\delta_{y,x+e_\ell}-\delta_{y,x-e_\ell})u(y)
  =-[u(x+e_\ell)-2u(x)+u(x-e_\ell)]$. -/
  have key : ∀ ℓ : Fin d, ∑ y : Fin d → ZMod m,
      (2 * (if y = x then (1 : ℝ) else 0) - (if y = x + Pi.single ℓ 1 then 1 else 0)
        - (if y = x - Pi.single ℓ 1 then 1 else 0)) * u y =
      -(u (x + Pi.single ℓ 1) - 2 * u x + u (x - Pi.single ℓ 1)) := by
    intro ℓ
    simp only [sub_mul, mul_assoc, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  /-- Step 2. Exchange the sum over the grid points $y$ and the sum over the axes. -/
  simp only [Matrix.mulVec, dotProduct, gridLaplacian_apply]
  simp_rw [mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [key]
  rw [Finset.sum_neg_distrib, mul_neg]

/-- The matrix of `A_h = -ν Δ_h` on the periodic grid is symmetric. -/
@[blueprint "lem:lt-grid-laplacian-symm"
  (title := /-- The periodic grid Laplacian is symmetric -/)
  (statement := /-- For $d\ge0$, $m\ge1$ and real $\nu,h$, the matrix $A_h$ of
  \texttt{def:lt-grid-laplacian} is symmetric: $(A_h)_{yx}=(A_h)_{xy}$ for all grid points
  $x,y$. -/)]
theorem gridLaplacian_isSymm (d m : ℕ) [NeZero m] (ν h : ℝ) :
    (gridLaplacian d m ν h).IsSymm := by
  /-- $x=y+e_\ell$ if and only if $y=x-e_\ell$, and $x=y-e_\ell$ if and only if
  $y=x+e_\ell$: exchanging $x$ and $y$ exchanges the two neighbour terms of each axis. -/
  refine Matrix.IsSymm.ext fun x y => ?_
  rw [gridLaplacian_apply, gridLaplacian_apply]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h1 : x = y ↔ y = x := eq_comm
  have h2 : x = y + Pi.single ℓ 1 ↔ y = x - Pi.single ℓ 1 :=
    ⟨fun e => by rw [e, add_sub_cancel_right], fun e => by rw [e, sub_add_cancel]⟩
  have h3 : x = y - Pi.single ℓ 1 ↔ y = x + Pi.single ℓ 1 :=
    ⟨fun e => by rw [e, sub_add_cancel], fun e => by rw [e, add_sub_cancel_right]⟩
  simp only [h1, h2, h3]
  ring

/-- For `ν ≥ 0` the matrix of `A_h = -ν Δ_h` on the periodic grid is a grid generator: its
off-diagonal entries are nonpositive and `A_h 𝟏 = 0`. -/
@[blueprint "lem:lt-grid-laplacian-generator"
  (title := /-- The periodic grid Laplacian is a grid generator -/)
  (statement := /-- Let $d\ge0$, $m\ge1$, $\nu\ge0$ and $h$ real. The matrix
  $A_h=-\nu\Delta_h$ of \texttt{def:lt-grid-laplacian} is a grid generator
  (\texttt{def:lt-grid-generator}): $(A_h)_{xy}\le0$ for $x\ne y$, and $A_h\mathbf 1=0$. -/)]
theorem gridLaplacian_isGridGenerator (d m : ℕ) [NeZero m] {ν : ℝ} (hν : 0 ≤ ν) (h : ℝ) :
    IsGridGenerator (gridLaplacian d m ν h) where
  offDiag_nonpos x y hxy := by
    rw [gridLaplacian_apply]
    refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg hν (sq_nonneg h))
      (Finset.sum_nonpos fun ℓ _ => ?_)
    have h1 : (0 : ℝ) ≤ if y = x + Pi.single ℓ 1 then 1 else 0 := by
      split_ifs <;> norm_num
    have h2 : (0 : ℝ) ≤ if y = x - Pi.single ℓ 1 then 1 else 0 := by
      split_ifs <;> norm_num
    rw [ite_eq_right (Ne.symm hxy)]
    linarith
  mulVec_one := by
    ext x
    rw [gridLaplacian_mulVec]
    norm_num

/-- For `ν ≥ 0` every diagonal entry of `A_h = -ν Δ_h` is at most `2 d ν / h²`, for every
number `m ≥ 1` of points per axis. -/
@[blueprint "lem:lt-grid-laplacian-diag-le"
  (title := /-- An upper bound of the diagonal of the periodic grid Laplacian -/)
  (statement := /-- Let $d\ge0$, $m\ge1$, $\nu\ge0$ and $h$ real. Every diagonal entry of
  $A_h=-\nu\Delta_h$ satisfies
  \[
   (A_h)_{xx}\le\frac{2d\nu}{h^2} .
  \]
  Hence $\lambda=2d\nu/h^2$ is an admissible bound of the diagonal for every $m\ge1$ (for
  $m=1$ the matrix is zero). -/)]
theorem gridLaplacian_diag_le (d m : ℕ) [NeZero m] {ν : ℝ} (hν : 0 ≤ ν) (h : ℝ)
    (x : Fin d → ZMod m) : gridLaplacian d m ν h x x ≤ 2 * d * ν / h ^ 2 := by
  rw [gridLaplacian_apply]
  have hsum : ∑ ℓ : Fin d, (2 * (if x = x then (1 : ℝ) else 0)
      - (if x = x + Pi.single ℓ 1 then 1 else 0) - (if x = x - Pi.single ℓ 1 then 1 else 0)) ≤
      ∑ _ℓ : Fin d, (2 : ℝ) := by
    refine Finset.sum_le_sum fun ℓ _ => ?_
    have h1 : (0 : ℝ) ≤ if x = x + Pi.single ℓ 1 then 1 else 0 := by
      split_ifs <;> norm_num
    have h2 : (0 : ℝ) ≤ if x = x - Pi.single ℓ 1 then 1 else 0 := by
      split_ifs <;> norm_num
    rw [ite_eq_left rfl]
    linarith
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc ν / h ^ 2 * ∑ ℓ : Fin d, (2 * (if x = x then (1 : ℝ) else 0)
        - (if x = x + Pi.single ℓ 1 then 1 else 0) - (if x = x - Pi.single ℓ 1 then 1 else 0))
      ≤ ν / h ^ 2 * (d * 2) := mul_le_mul_of_nonneg_left hsum (div_nonneg hν (sq_nonneg h))
    _ = 2 * d * ν / h ^ 2 := by ring

/-- With at least two points per axis, every diagonal entry of `A_h = -ν Δ_h` is
`2 d ν / h²`: the value of `λ_h` in the draft. -/
@[blueprint "lem:lt-grid-laplacian-diag"
  (title := /-- The diagonal of the periodic grid Laplacian -/)
  (statement := /-- Let $d\ge0$, $m\ge2$ and $\nu,h$ real. Every diagonal entry of
  $A_h=-\nu\Delta_h$ is
  \[
   (A_h)_{xx}=\frac{2d\nu}{h^2} ,
  \]
  so that $\lambda_h=\max_x(A_h)_{xx}=2d\nu/h^2$ for at least two points per axis. For
  $m=2$ the neighbours $x+e_\ell$ and $x-e_\ell$ coincide; they still differ from $x$. -/)]
theorem gridLaplacian_diag (d : ℕ) {m : ℕ} [NeZero m] (hm : 2 ≤ m) (ν h : ℝ)
    (x : Fin d → ZMod m) : gridLaplacian d m ν h x x = 2 * d * ν / h ^ 2 := by
  /-- For $m\ge2$ the vector $e_\ell$ is not zero modulo $m$, so $x\pm e_\ell\ne x$ and
  each axis contributes $2$ to the sum of the definition. -/
  have : Fact (1 < m) := ⟨hm⟩
  have hne : ∀ ℓ : Fin d, (Pi.single ℓ (1 : ZMod m) : Fin d → ZMod m) ≠ 0 := fun ℓ => by
    rw [Ne, Pi.single_eq_zero_iff]
    exact one_ne_zero
  have h1 : ∀ ℓ : Fin d, ¬ x = x + Pi.single ℓ 1 := fun ℓ e =>
    hne ℓ (left_eq_add.mp e)
  have h2 : ∀ ℓ : Fin d, ¬ x = x - Pi.single ℓ 1 := fun ℓ e =>
    hne ℓ (sub_eq_self.mp e.symm)
  rw [gridLaplacian_apply]
  simp only [h1, h2, ite_true, ite_false, mul_one, sub_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Laplacian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-! ### The semigroup of a grid generator -/

/-- `S(0) = Id`. -/
@[blueprint "lem:lt-heat-zero"
  (title := /-- The semigroup at time zero -/)
  (statement := /-- For every real matrix $A$ on a finite grid, $S(0)=e^{-0\cdot A}$ is the
  identity matrix. -/)]
theorem heatSemigroup_zero (A : Matrix ι ι ℝ) : heatSemigroup A 0 = 1 :=
  Matrix.exp_neg_zero_smul A

/-- The semigroup law `S(s + t) = S(s) S(t)`, for all real `s`, `t`. -/
@[blueprint "lem:lt-heat-add"
  (title := /-- The semigroup law -/)
  (statement := /-- For every real matrix $A$ on a finite grid and all real $s,t$,
  \[
   S(s+t)=S(s)S(t),\qquad S(t)=e^{-tA}.
  \]
  -/)]
theorem heatSemigroup_add (A : Matrix ι ι ℝ) (s t : ℝ) :
    heatSemigroup A (s + t) = heatSemigroup A s * heatSemigroup A t :=
  Matrix.exp_neg_add_smul A s t

/-- Each entry of the semigroup is a continuous function of the time. -/
@[blueprint "lem:lt-heat-continuous"
  (title := /-- Continuity of the entries of the semigroup -/)
  (statement := /-- For every real matrix $A$ on a finite grid and all $i,j$, the function
  $t\mapsto S(t)_{ij}$ is continuous on $\mathbb R$. -/)]
theorem continuous_heatSemigroup_apply (A : Matrix ι ι ℝ) (i j : ι) :
    Continuous fun t : ℝ => heatSemigroup A t i j :=
  Matrix.continuous_exp_neg_smul_apply A i j

/-- The entries of the heat semigroup of a grid generator are nonnegative for `t ≥ 0`. -/
@[blueprint "lem:lt-heat-nonneg"
  (title := /-- Positivity of the grid heat semigroup -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}) and
  $t\ge0$. Then $S(t)_{ij}\ge0$ for all $i,j$, where $S(t)=e^{-tA}$. -/)]
theorem heatSemigroup_nonneg (hA : IsGridGenerator A) {t : ℝ} (ht : 0 ≤ t) (i j : ι) :
    0 ≤ heatSemigroup A t i j :=
  Matrix.exp_neg_smul_nonneg_of_offDiag_nonpos hA.offDiag_nonpos ht i j

/-- The heat semigroup of a grid generator preserves constants: `S(t) 𝟏 = 𝟏`, for every real
`t`. -/
@[blueprint "lem:lt-heat-one"
  (title := /-- The grid heat semigroup preserves constants -/)
  (statement := /-- Let $A$ be a grid generator and $t$ real. Then
  $S(t)\mathbf 1=\mathbf 1$. -/)]
theorem heatSemigroup_mulVec_one (hA : IsGridGenerator A) (t : ℝ) :
    heatSemigroup A t *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 :=
  Matrix.exp_neg_smul_mulVec_one hA.mulVec_one t

/-- Each row of the heat semigroup of a grid generator sums to one. -/
@[blueprint "lem:lt-heat-row-sum"
  (title := /-- The row sums of the grid heat semigroup -/)
  (statement := /-- Let $A$ be a grid generator and $t$ real. Then
  $\sum_jS(t)_{ij}=1$ for every row $i$. -/)]
theorem sum_heatSemigroup_apply (hA : IsGridGenerator A) (t : ℝ) (i : ι) :
    ∑ j, heatSemigroup A t i j = 1 :=
  Matrix.sum_exp_neg_smul_apply hA.mulVec_one t i

/-- The entrywise lower bound `S(t) ≥ e^{-λ t} Id` of the heat semigroup of a grid generator
whose diagonal is at most `λ`. -/
@[blueprint "lem:lt-heat-ge"
  (title := /-- The entrywise lower bound of the grid heat semigroup -/)
  (statement := /-- Let $A$ be a grid generator, let $\lambda$ be a real number with
  $A_{ii}\le\lambda$ for all $i$, and let $t\ge0$. Then, entrywise,
  \[
   S(t)\ge e^{-\lambda t}\,\mathrm{Id},\qquad\text{that is}\qquad
   e^{-\lambda t}\delta_{ij}\le S(t)_{ij}\ \text{ for all }i,j .
  \]
  In the draft: since $\lambda_h\mathrm{Id}-A_h$ is entrywise nonnegative, the exponential
  series gives $S(t)\ge e^{-\lambda_ht}\mathrm{Id}$ entrywise. -/)]
theorem heatSemigroup_ge (hA : IsGridGenerator A) {lam : ℝ} (hlam : ∀ i, A i i ≤ lam) {t : ℝ}
    (ht : 0 ≤ t) (i j : ι) :
    Real.exp (-(lam * t)) * (1 : Matrix ι ι ℝ) i j ≤ heatSemigroup A t i j :=
  Matrix.exp_neg_smul_ge hA.offDiag_nonpos hlam ht i j

/-- The diagonal entries of the heat semigroup of a grid generator are at least
`e^{-λ t}`. -/
@[blueprint "lem:lt-heat-diag-ge"
  (title := /-- The diagonal of the grid heat semigroup -/)
  (statement := /-- Let $A$ be a grid generator, $A_{ii}\le\lambda$ for all $i$, and
  $t\ge0$. Then $S(t)_{ii}\ge e^{-\lambda t}$ for all $i$. -/)]
theorem heatSemigroup_diag_ge (hA : IsGridGenerator A) {lam : ℝ} (hlam : ∀ i, A i i ≤ lam)
    {t : ℝ} (ht : 0 ≤ t) (i : ι) : Real.exp (-(lam * t)) ≤ heatSemigroup A t i i := by
  have h := heatSemigroup_ge hA hlam ht i i
  rwa [Matrix.one_apply_eq, mul_one] at h

/-- The heat semigroup of a grid generator is a contraction of the maximum norm. -/
@[blueprint "lem:lt-heat-norm-le"
  (title := /-- The grid heat semigroup contracts the maximum norm -/)
  (statement := /-- Let $A$ be a grid generator and $t\ge0$. Then for every grid function
  $v$
  \[
   \|S(t)v\|_{\infty}\le\|v\|_{\infty} .
  \]
  -/)]
theorem norm_heatSemigroup_mulVec_le (hA : IsGridGenerator A) {t : ℝ} (ht : 0 ≤ t)
    (v : ι → ℝ) : ‖heatSemigroup A t *ᵥ v‖ ≤ ‖v‖ :=
  Matrix.norm_exp_neg_smul_mulVec_le hA.offDiag_nonpos hA.mulVec_one ht v

/-- The semigroup of a symmetric matrix is symmetric. -/
@[blueprint "lem:lt-heat-symm"
  (title := /-- The semigroup of a symmetric matrix is symmetric -/)
  (statement := /-- Let $A$ be a symmetric real matrix on a finite grid and $t$ real. Then
  $S(t)=e^{-tA}$ is symmetric. -/)]
theorem heatSemigroup_isSymm (hsymm : A.IsSymm) (t : ℝ) : (heatSemigroup A t).IsSymm :=
  Matrix.IsSymm.exp (hsymm.smul t).neg

/-- For a symmetric grid generator the heat semigroup preserves constants from the left:
`𝟏ᵀ S(t) = 𝟏ᵀ`, for every real `t`. -/
@[blueprint "lem:lt-heat-col-sum"
  (title := /-- The column sums of the grid heat semigroup -/)
  (statement := /-- Let $A$ be a symmetric grid generator and $t$ real. Then
  $\mathbf 1^\top S(t)=\mathbf 1^\top$: every column of $S(t)$ sums to one. In the draft:
  since $A_h\mathbf 1=0$ and $A_h$ is symmetric, each row and column of $S(t)$ sums to
  one. -/)]
theorem one_vecMul_heatSemigroup (hA : IsGridGenerator A) (hsymm : A.IsSymm) (t : ℝ) :
    (fun _ => (1 : ℝ)) ᵥ* heatSemigroup A t = fun _ => 1 := by
  refine Matrix.one_vecMul_exp_neg_smul ?_ t
  rw [← Matrix.mulVec_transpose, hsymm.eq, hA.mulVec_one]

/-- For a symmetric grid generator each column of the heat semigroup sums to one. -/
@[blueprint "lem:lt-heat-col-sum-apply"
  (title := /-- The column sums of the grid heat semigroup, entrywise -/)
  (statement := /-- Let $A$ be a symmetric grid generator and $t$ real. Then
  $\sum_iS(t)_{ij}=1$ for every column $j$. -/)]
theorem sum_heatSemigroup_apply_col (hA : IsGridGenerator A) (hsymm : A.IsSymm) (t : ℝ)
    (j : ι) : ∑ i, heatSemigroup A t i j = 1 := by
  have h := congrFun (one_vecMul_heatSemigroup hA hsymm t) j
  simpa only [Matrix.vecMul, dotProduct, one_mul] using h

/-- For a symmetric grid generator the heat semigroup is a contraction of every normalized
grid norm `‖·‖_{p,h}`, `1 ≤ p ≤ ∞`. -/
@[blueprint "lem:lt-heat-grid-norm-le"
  (title := /-- The grid heat semigroup contracts the grid norms -/)
  (statement := /-- Let $A$ be a symmetric grid generator, $t\ge0$ and $1\le p\le\infty$.
  Then for every grid function $v$
  \[
   \|S(t)v\|_{p,h}\le\|v\|_{p,h} .
  \]
  In the draft: Jensen's inequality gives contractivity in every normalized grid norm
  $\|u\|_{p,h}=(m_h^{-1}\sum_x|u(x)|^p)^{1/p}$ for $1\le p<\infty$, as well as in the
  maximum norm. -/)]
theorem gridNorm_heatSemigroup_mulVec_le (hA : IsGridGenerator A) (hsymm : A.IsSymm) {t : ℝ}
    (ht : 0 ≤ t) {p : ℝ≥0∞} (hp : 1 ≤ p) (v : ι → ℝ) :
    gridNorm p (heatSemigroup A t *ᵥ v) ≤ gridNorm p v := by
  /-- $S(t)$ has nonnegative entries and its rows and columns sum to one, and
  $|S(t)v|\le S(t)|v|$ componentwise; apply \texttt{claim:lt-grid-norm-le} with
  $\delta=1$. -/
  have h := gridNorm_le_of_abs_le_mulVec (heatSemigroup_nonneg hA ht)
    (heatSemigroup_mulVec_one hA t) (one_vecMul_heatSemigroup hA hsymm t)
    (f := heatSemigroup A t *ᵥ v) (z := v)
    (abs_mulVec_le_of_entry_nonneg (heatSemigroup_nonneg hA ht) fun _ => le_rfl) hp
  rwa [one_mul] at h

/-- The inequality behind `eq:rd-domination`: `S(s) ≤ e^{λ t} S(s + t)` entrywise, for
`s, t ≥ 0` and a grid generator whose diagonal is at most `λ`. -/
@[blueprint "lem:lt-heat-le-exp-mul"
  (title := /-- Comparison of the semigroup at two times -/)
  (statement := /-- Let $A$ be a grid generator, $A_{ii}\le\lambda$ for all $i$, and
  $s,t\ge0$. Then, entrywise,
  \[
   S(s)\le e^{\lambda t}\,S(s+t) .
  \]
  In the draft, with $s+t=\tau$:
  $S_\tau=S(\tau-s)S(s)\ge e^{-\lambda_hs}S(\tau-s)$ for $0\le s\le\tau$. -/)]
theorem heatSemigroup_le_exp_mul (hA : IsGridGenerator A) {lam : ℝ} (hlam : ∀ i, A i i ≤ lam)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (i j : ι) :
    heatSemigroup A s i j ≤ Real.exp (lam * t) * heatSemigroup A (s + t) i j := by
  /-- Step 1. $S(s+t)=S(s)S(t)$, $S(s)\ge0$ and $S(t)\ge e^{-\lambda t}\mathrm{Id}$
  entrywise (\texttt{lem:lt-heat-nonneg}, \texttt{lem:lt-heat-ge}), so
  $S(s+t)_{ij}=\sum_kS(s)_{ik}S(t)_{kj}\ge e^{-\lambda t}S(s)_{ij}$. -/
  have hprod : Real.exp (-(lam * t)) * heatSemigroup A s i j ≤ heatSemigroup A (s + t) i j := by
    rw [heatSemigroup_add, Matrix.mul_apply]
    calc Real.exp (-(lam * t)) * heatSemigroup A s i j
        = ∑ k, heatSemigroup A s i k * (Real.exp (-(lam * t)) * (1 : Matrix ι ι ℝ) k j) := by
          rw [Finset.sum_eq_single j
            (fun k _ hk => by rw [Matrix.one_apply_ne hk, mul_zero, mul_zero])
            (fun hj => absurd (Finset.mem_univ j) hj), Matrix.one_apply_eq, mul_one, mul_comm]
      _ ≤ ∑ k, heatSemigroup A s i k * heatSemigroup A t k j :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (heatSemigroup_ge hA hlam ht k j) (heatSemigroup_nonneg hA hs i k)
  /-- Step 2. Multiply by $e^{\lambda t}>0$. -/
  have he : Real.exp (lam * t) * Real.exp (-(lam * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc heatSemigroup A s i j
      = Real.exp (lam * t) * (Real.exp (-(lam * t)) * heatSemigroup A s i j) := by
        rw [← mul_assoc, he, one_mul]
    _ ≤ Real.exp (lam * t) * heatSemigroup A (s + t) i j :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le

/-! ### The comparison constant -/

/-- The value of the comparison constant for `λ ≠ 0`:
`∫₀^τ e^{λ s} ds = (e^{λ τ} - 1) / λ`. -/
@[blueprint "lem:lt-heat-comp-const-eq"
  (title := /-- The value of the comparison constant -/)
  (statement := /-- For real $\lambda\ne0$ and real $\tau$,
  \[
   \gamma(\lambda,\tau)=\int_0^\tau e^{\lambda s}\,ds=\frac{e^{\lambda\tau}-1}{\lambda} .
  \]
  -/)]
theorem heatCompConst_eq {lam : ℝ} (hlam : lam ≠ 0) (τ : ℝ) :
    heatCompConst lam τ = (Real.exp (lam * τ) - 1) / lam := by
  rw [heatCompConst, intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) hlam,
    integral_exp, mul_zero, Real.exp_zero, smul_eq_mul, inv_mul_eq_div]

/-- The comparison constant for `λ = 0` is `τ`. -/
@[blueprint "lem:lt-heat-comp-const-zero-left"
  (title := /-- The comparison constant without diffusion -/)
  (statement := /-- For every real $\tau$, $\gamma(0,\tau)=\int_0^\tau1\,ds=\tau$. -/)]
theorem heatCompConst_zero_left (τ : ℝ) : heatCompConst 0 τ = τ := by
  simp [heatCompConst]

/-- The comparison constant for `τ = 0` is `0`. -/
@[blueprint "lem:lt-heat-comp-const-zero-right"
  (title := /-- The comparison constant at step zero -/)
  (statement := /-- For every real $\lambda$, $\gamma(\lambda,0)=0$. -/)]
theorem heatCompConst_zero_right (lam : ℝ) : heatCompConst lam 0 = 0 := by
  simp [heatCompConst]

/-- The comparison constant is nonnegative for `τ ≥ 0`. -/
@[blueprint "lem:lt-heat-comp-const-nonneg"
  (title := /-- The comparison constant is nonnegative -/)
  (statement := /-- For every real $\lambda$ and $\tau\ge0$,
  $\gamma(\lambda,\tau)=\int_0^\tau e^{\lambda s}\,ds\ge0$. -/)]
theorem heatCompConst_nonneg (lam : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ heatCompConst lam τ :=
  intervalIntegral.integral_nonneg hτ fun _ _ => (Real.exp_pos _).le

/-- The lower bound `τ ≤ ∫₀^τ e^{λ s} ds` for `λ ≥ 0` and `τ ≥ 0`. -/
@[blueprint "lem:lt-heat-comp-const-ge"
  (title := /-- A lower bound of the comparison constant -/)
  (statement := /-- For $\lambda\ge0$ and $\tau\ge0$,
  \[
   \tau\le\gamma(\lambda,\tau)=\int_0^\tau e^{\lambda s}\,ds .
  \]
  This is consistent with the lower bound $\tau\le\gamma_\tau$ of
  \texttt{eq:rd-domination}. -/)]
theorem le_heatCompConst {lam τ : ℝ} (hlam : 0 ≤ lam) (hτ : 0 ≤ τ) :
    τ ≤ heatCompConst lam τ := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hτ
    (f := fun _ => (1 : ℝ)) (g := fun s => Real.exp (lam * s))
    (continuous_const.intervalIntegrable 0 τ)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 τ)
    (fun s hs => Real.one_le_exp (mul_nonneg hlam hs.1))
  rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h

/-- The upper bound `∫₀^τ e^{λ s} ds ≤ τ e^{λ τ}` for `λ ≥ 0` and `τ ≥ 0`. -/
@[blueprint "lem:lt-heat-comp-const-le"
  (title := /-- An upper bound of the comparison constant -/)
  (statement := /-- For $\lambda\ge0$ and $\tau\ge0$,
  \[
   \gamma(\lambda,\tau)=\int_0^\tau e^{\lambda s}\,ds\le\tau e^{\lambda\tau} .
  \]
  -/)]
theorem heatCompConst_le {lam τ : ℝ} (hlam : 0 ≤ lam) (hτ : 0 ≤ τ) :
    heatCompConst lam τ ≤ τ * Real.exp (lam * τ) := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hτ
    (f := fun s => Real.exp (lam * s)) (g := fun _ => Real.exp (lam * τ))
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 τ)
    (continuous_const.intervalIntegrable 0 τ)
    (fun s hs => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hlam))
  rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h

/-! ### The Duhamel matrix -/

/-- `𝓑_0 = 0`. -/
@[blueprint "lem:lt-duhamel-zero"
  (title := /-- The Duhamel matrix at step zero -/)
  (statement := /-- For every real matrix $A$ on a finite grid,
  $\mathcal B_0=\int_0^0S(s)\,ds=0$. -/)]
theorem duhamelMatrix_zero (A : Matrix ι ι ℝ) : duhamelMatrix A 0 = 0 := by
  ext i j
  simp [duhamelMatrix_apply]

/-- The action of the Duhamel matrix on a grid function: `𝓑_τ v = ∫₀^τ S(s) v ds`,
coordinate by coordinate. -/
@[blueprint "lem:lt-duhamel-mulVec"
  (title := /-- The action of the Duhamel matrix -/)
  (statement := /-- For every real matrix $A$ on a finite grid, every real $\tau$, every
  grid function $v$ and every grid point $i$,
  \[
   (\mathcal B_\tau v)(i)=\int_0^\tau\big(S(s)v\big)(i)\,ds .
  \]
  -/)]
theorem duhamelMatrix_mulVec (A : Matrix ι ι ℝ) (τ : ℝ) (v : ι → ℝ) (i : ι) :
    (duhamelMatrix A τ *ᵥ v) i = ∫ s in (0 : ℝ)..τ, (heatSemigroup A s *ᵥ v) i := by
  have hint : ∀ j ∈ Finset.univ,
      IntervalIntegrable (fun s => heatSemigroup A s i j * v j) MeasureTheory.volume 0 τ :=
    fun j _ => ((continuous_heatSemigroup_apply A i j).mul continuous_const).intervalIntegrable
      0 τ
  simp only [Matrix.mulVec, dotProduct, duhamelMatrix_apply]
  rw [intervalIntegral.integral_finsetSum hint]
  exact Finset.sum_congr rfl fun j _ => (intervalIntegral.integral_mul_const (v j) _).symm

/-- The entries of the Duhamel matrix of a grid generator are nonnegative for `τ ≥ 0`. -/
@[blueprint "lem:lt-duhamel-nonneg"
  (title := /-- Positivity of the Duhamel matrix -/)
  (statement := /-- Let $A$ be a grid generator and $\tau\ge0$. Then
  $(\mathcal B_\tau)_{ij}=\int_0^\tau S(s)_{ij}\,ds\ge0$ for all $i,j$. -/)]
theorem duhamelMatrix_nonneg (hA : IsGridGenerator A) {τ : ℝ} (hτ : 0 ≤ τ) (i j : ι) :
    0 ≤ duhamelMatrix A τ i j := by
  rw [duhamelMatrix_apply]
  exact intervalIntegral.integral_nonneg hτ fun s hs => heatSemigroup_nonneg hA hs.1 i j

/-- The Duhamel matrix of a grid generator multiplies constants by `τ`: `𝓑_τ 𝟏 = τ 𝟏`, for
every real `τ`. -/
@[blueprint "lem:lt-duhamel-one"
  (title := /-- The Duhamel matrix on constants -/)
  (statement := /-- Let $A$ be a grid generator and $\tau$ real. Then
  $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$. -/)]
theorem duhamelMatrix_mulVec_one (hA : IsGridGenerator A) (τ : ℝ) :
    duhamelMatrix A τ *ᵥ (fun _ => (1 : ℝ)) = fun _ => τ := by
  /-- $(\mathcal B_\tau\mathbf 1)(i)=\int_0^\tau(S(s)\mathbf 1)(i)\,ds=\int_0^\tau1\,ds
  =\tau$ by \texttt{lem:lt-duhamel-mulVec} and \texttt{lem:lt-heat-one}. -/
  ext i
  rw [duhamelMatrix_mulVec]
  simp only [heatSemigroup_mulVec_one hA]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- Each row of the Duhamel matrix of a grid generator sums to `τ`. -/
@[blueprint "lem:lt-duhamel-row-sum"
  (title := /-- The row sums of the Duhamel matrix -/)
  (statement := /-- Let $A$ be a grid generator and $\tau$ real. Then
  $\sum_j(\mathcal B_\tau)_{ij}=\tau$ for every row $i$. -/)]
theorem sum_duhamelMatrix_apply (hA : IsGridGenerator A) (τ : ℝ) (i : ι) :
    ∑ j, duhamelMatrix A τ i j = τ := by
  have h := congrFun (duhamelMatrix_mulVec_one hA τ) i
  simpa only [Matrix.mulVec, dotProduct, mul_one] using h

/-- The Duhamel matrix of a grid generator has norm at most `τ` in the maximum norm. -/
@[blueprint "lem:lt-duhamel-norm-le"
  (title := /-- The Duhamel matrix in the maximum norm -/)
  (statement := /-- Let $A$ be a grid generator and $\tau\ge0$. Then for every grid function
  $v$
  \[
   \|\mathcal B_\tau v\|_{\infty}\le\tau\,\|v\|_{\infty} .
  \]
  -/)]
theorem norm_duhamelMatrix_mulVec_le (hA : IsGridGenerator A) {τ : ℝ} (hτ : 0 ≤ τ)
    (v : ι → ℝ) : ‖duhamelMatrix A τ *ᵥ v‖ ≤ τ * ‖v‖ :=
  norm_le_of_abs_le_mulVec (duhamelMatrix_nonneg hA hτ) (duhamelMatrix_mulVec_one hA τ)
    (abs_mulVec_le_of_entry_nonneg (duhamelMatrix_nonneg hA hτ) fun _ => le_rfl)

/-- The Duhamel matrix of a symmetric matrix is symmetric. -/
@[blueprint "lem:lt-duhamel-symm"
  (title := /-- The Duhamel matrix of a symmetric matrix is symmetric -/)
  (statement := /-- Let $A$ be a symmetric real matrix on a finite grid and $\tau$ real.
  Then $\mathcal B_\tau=\int_0^\tau S(s)\,ds$ is symmetric. -/)]
theorem duhamelMatrix_isSymm (hsymm : A.IsSymm) (τ : ℝ) : (duhamelMatrix A τ).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    rw [duhamelMatrix_apply, duhamelMatrix_apply]
    exact intervalIntegral.integral_congr fun s _ => (heatSemigroup_isSymm hsymm s).apply i j

/-- For a symmetric grid generator the Duhamel matrix multiplies constants by `τ` from the
left: `𝟏ᵀ 𝓑_τ = τ 𝟏ᵀ`, for every real `τ`. -/
@[blueprint "lem:lt-duhamel-col-sum"
  (title := /-- The column sums of the Duhamel matrix -/)
  (statement := /-- Let $A$ be a symmetric grid generator and $\tau$ real. Then
  $\mathbf 1^\top\mathcal B_\tau=\tau\mathbf 1^\top$: every column of $\mathcal B_\tau$ sums
  to $\tau$. -/)]
theorem one_vecMul_duhamelMatrix (hA : IsGridGenerator A) (hsymm : A.IsSymm) (τ : ℝ) :
    (fun _ => (1 : ℝ)) ᵥ* duhamelMatrix A τ = fun _ => τ := by
  rw [← Matrix.mulVec_transpose, (duhamelMatrix_isSymm hsymm τ).eq,
    duhamelMatrix_mulVec_one hA]

/-- For a symmetric grid generator each column of the Duhamel matrix sums to `τ`. -/
@[blueprint "lem:lt-duhamel-col-sum-apply"
  (title := /-- The column sums of the Duhamel matrix, entrywise -/)
  (statement := /-- Let $A$ be a symmetric grid generator and $\tau$ real. Then
  $\sum_i(\mathcal B_\tau)_{ij}=\tau$ for every column $j$. -/)]
theorem sum_duhamelMatrix_apply_col (hA : IsGridGenerator A) (hsymm : A.IsSymm) (τ : ℝ)
    (j : ι) : ∑ i, duhamelMatrix A τ i j = τ := by
  have h := congrFun (one_vecMul_duhamelMatrix hA hsymm τ) j
  simpa only [Matrix.vecMul, dotProduct, one_mul] using h

/-- For a symmetric grid generator the Duhamel matrix has norm at most `τ` in every
normalized grid norm `‖·‖_{p,h}`, `1 ≤ p ≤ ∞`. -/
@[blueprint "lem:lt-duhamel-grid-norm-le"
  (title := /-- The Duhamel matrix in the grid norms -/)
  (statement := /-- Let $A$ be a symmetric grid generator, $\tau\ge0$ and
  $1\le p\le\infty$. Then for every grid function $v$
  \[
   \|\mathcal B_\tau v\|_{p,h}\le\tau\,\|v\|_{p,h} .
  \]
  -/)]
theorem gridNorm_duhamelMatrix_mulVec_le (hA : IsGridGenerator A) (hsymm : A.IsSymm) {τ : ℝ}
    (hτ : 0 ≤ τ) {p : ℝ≥0∞} (hp : 1 ≤ p) (v : ι → ℝ) :
    gridNorm p (duhamelMatrix A τ *ᵥ v) ≤ τ * gridNorm p v :=
  gridNorm_le_of_abs_le_mulVec (duhamelMatrix_nonneg hA hτ) (duhamelMatrix_mulVec_one hA τ)
    (one_vecMul_duhamelMatrix hA hsymm τ)
    (abs_mulVec_le_of_entry_nonneg (duhamelMatrix_nonneg hA hτ) fun _ => le_rfl) hp

/-- `eq:rd-domination` of the draft, the upper bound: the Duhamel matrix of a grid generator
is dominated entrywise by the semigroup, `𝓑_τ ≤ γ S_τ` with `γ = ∫₀^τ e^{λ s} ds`, when the
diagonal of the generator is at most `λ` and `τ ≥ 0`. -/
@[blueprint "eq:rd-domination"
  (title := /-- Comparing the Duhamel term with diffusion -/)
  (statement := /-- All matrix inequalities below are entrywise. Define the least comparison
  constant by
  \[
   \gamma_\tau=\min\{\gamma\ge0:\mathcal B_\tau\le\gamma S_\tau\},\quad
   \tau\le\gamma_\tau\le\int_0^\tau e^{\lambda_h s}\,ds .
  \]

  \emph{Formalization.} The minimum is not formed. The statement is the upper bound: let
  $A$ be a grid generator (\texttt{def:lt-grid-generator}), let $\lambda$ be a real number
  with $A_{ii}\le\lambda$ for all $i$ (for instance $\lambda=\lambda_h=\max_iA_{ii}$), and
  let $\tau\ge0$. Then for all $i,j$
  \[
   (\mathcal B_\tau)_{ij}\le\Big(\int_0^\tau e^{\lambda s}\,ds\Big)\,S(\tau)_{ij} ,
  \]
  that is, $\gamma(\lambda,\tau)=\int_0^\tau e^{\lambda s}\,ds$
  (\texttt{def:lt-heat-comp-const}) is a comparison constant. The lower bound
  $\tau\le\gamma$ holds for every comparison constant $\gamma$ on a nonempty grid
  (\texttt{claim:lt-order-step}). -/)]
theorem duhamelMatrix_le (hA : IsGridGenerator A) {lam : ℝ} (hlam : ∀ i, A i i ≤ lam) {τ : ℝ}
    (hτ : 0 ≤ τ) (i j : ι) :
    duhamelMatrix A τ i j ≤ heatCompConst lam τ * heatSemigroup A τ i j := by
  /-- Step 1. For $0\le s\le\tau$, $S_\tau=S(\tau-s)S(s)\ge e^{-\lambda s}S(\tau-s)$
  entrywise, that is $S(\tau-s)\le e^{\lambda s}S_\tau$
  (\texttt{lem:lt-heat-le-exp-mul}). -/
  have hpt : ∀ s ∈ Icc (0 : ℝ) τ,
      heatSemigroup A (τ - s) i j ≤ Real.exp (lam * s) * heatSemigroup A τ i j := by
    intro s hs
    have h := heatSemigroup_le_exp_mul hA hlam (sub_nonneg.mpr hs.2) hs.1 i j
    rwa [sub_add_cancel] at h
  /-- Step 2. By the substitution $s\mapsto\tau-s$,
  $\mathcal B_\tau=\int_0^\tau S(\tau-s)\,ds$. -/
  have hsub : duhamelMatrix A τ i j = ∫ s in (0 : ℝ)..τ, heatSemigroup A (τ - s) i j := by
    rw [duhamelMatrix_apply,
      intervalIntegral.integral_comp_sub_left (fun s => heatSemigroup A s i j) τ, sub_self,
      sub_zero]
  /-- Step 3. Integrate the inequality of Step 1 over $[0,\tau]$: both sides are continuous
  in $s$, and $\int_0^\tau e^{\lambda s}S_\tau\,ds=\gamma(\lambda,\tau)S_\tau$. -/
  rw [hsub, heatCompConst, ← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_mono_on hτ
    (((continuous_heatSemigroup_apply A i j).comp
      (continuous_const.sub continuous_id)).intervalIntegrable 0 τ)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable 0 τ) hpt

/-- The product of the semigroup and the Duhamel matrix: `S(t) 𝓑_τ = ∫₀^τ S(t + s) ds`,
entry by entry. -/
@[blueprint "lem:lt-heat-mul-duhamel"
  (title := /-- The product of the semigroup and the Duhamel matrix -/)
  (statement := /-- For every real matrix $A$ on a finite grid, all real $t,\tau$ and all
  $i,j$,
  \[
   \big(S(t)\mathcal B_\tau\big)_{ij}=\int_0^\tau S(t+s)_{ij}\,ds .
  \]
  -/)]
theorem heatSemigroup_mul_duhamelMatrix_apply (A : Matrix ι ι ℝ) (t τ : ℝ) (i j : ι) :
    (heatSemigroup A t * duhamelMatrix A τ) i j =
      ∫ s in (0 : ℝ)..τ, heatSemigroup A (t + s) i j := by
  have hint : ∀ k ∈ Finset.univ, IntervalIntegrable
      (fun s => heatSemigroup A t i k * heatSemigroup A s k j) MeasureTheory.volume 0 τ :=
    fun k _ => (continuous_const.mul (continuous_heatSemigroup_apply A k j)).intervalIntegrable
      0 τ
  simp only [Matrix.mul_apply, duhamelMatrix_apply, heatSemigroup_add]
  rw [intervalIntegral.integral_finsetSum hint]
  exact Finset.sum_congr rfl fun k _ => (intervalIntegral.integral_const_mul _ _).symm

/-- The product of the Duhamel matrix and the semigroup: `𝓑_τ S(t) = ∫₀^τ S(s + t) ds`,
entry by entry. -/
@[blueprint "lem:lt-duhamel-mul-heat"
  (title := /-- The product of the Duhamel matrix and the semigroup -/)
  (statement := /-- For every real matrix $A$ on a finite grid, all real $t,\tau$ and all
  $i,j$,
  \[
   \big(\mathcal B_\tau S(t)\big)_{ij}=\int_0^\tau S(s+t)_{ij}\,ds .
  \]
  -/)]
theorem duhamelMatrix_mul_heatSemigroup_apply (A : Matrix ι ι ℝ) (t τ : ℝ) (i j : ι) :
    (duhamelMatrix A τ * heatSemigroup A t) i j =
      ∫ s in (0 : ℝ)..τ, heatSemigroup A (s + t) i j := by
  have hint : ∀ k ∈ Finset.univ, IntervalIntegrable
      (fun s => heatSemigroup A s i k * heatSemigroup A t k j) MeasureTheory.volume 0 τ :=
    fun k _ => ((continuous_heatSemigroup_apply A i k).mul continuous_const).intervalIntegrable
      0 τ
  simp only [Matrix.mul_apply, duhamelMatrix_apply, heatSemigroup_add]
  rw [intervalIntegral.integral_finsetSum hint]
  exact Finset.sum_congr rfl fun k _ => (intervalIntegral.integral_mul_const _ _).symm

/-- The semigroup and the Duhamel matrix commute. -/
@[blueprint "lem:lt-heat-duhamel-commute"
  (title := /-- The semigroup and the Duhamel matrix commute -/)
  (statement := /-- For every real matrix $A$ on a finite grid and all real $t,\tau$,
  \[
   S(t)\,\mathcal B_\tau=\mathcal B_\tau\,S(t) .
  \]
  In particular $S_\tau$ and $\mathcal B_\tau$ commute, so that the comparison matrix of
  \texttt{def:lt-contract-matrix} is the matrix $P$ of the draft
  (\texttt{claim:lt-contract-commute}). -/)]
theorem commute_heatSemigroup_duhamelMatrix (A : Matrix ι ι ℝ) (t τ : ℝ) :
    Commute (heatSemigroup A t) (duhamelMatrix A τ) := by
  /-- Both products have the entries $\int_0^\tau S(t+s)_{ij}\,ds$, because
  $S(t)S(s)=S(t+s)=S(s)S(t)$. -/
  ext i j
  rw [heatSemigroup_mul_duhamelMatrix_apply, duhamelMatrix_mul_heatSemigroup_apply]
  simp only [add_comm t]

/-! ### The heat pair in the statements on the grid model -/

/-- The heat pair `(S_τ, 𝓑_τ) = (e^{-τ A}, ∫₀^τ e^{-s A} ds)` of a grid generator satisfies
the entrywise hypotheses `GridPair` of the order results, with the comparison constant
`γ = ∫₀^τ e^{λ s} ds` for any bound `λ` of the diagonal of `A`. -/
@[blueprint "lem:lt-grid-pair-heat"
  (title := /-- The heat pair satisfies the entrywise hypotheses -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}), let
  $\lambda$ be a real number with $A_{ii}\le\lambda$ for all $i$, and let $\tau\ge0$. Then
  the heat pair $S_\tau=e^{-\tau A}$, $\mathcal B_\tau=\int_0^\tau e^{-sA}\,ds$ satisfies
  \texttt{def:lt-grid-pair} with $\gamma=\gamma(\lambda,\tau)=\int_0^\tau e^{\lambda s}\,ds$:
  entrywise,
  \[
   S_\tau\ge0,\quad \mathcal B_\tau\ge0,\quad S_\tau\mathbf 1=\mathbf 1,\quad
   \mathcal B_\tau\mathbf 1=\tau\mathbf 1,\quad \mathcal B_\tau\le\gamma S_\tau .
  \]
  -/)]
theorem gridPair_heat (hA : IsGridGenerator A) {lam : ℝ} (hlam : ∀ i, A i i ≤ lam) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    GridPair (heatSemigroup A τ) (duhamelMatrix A τ) τ (heatCompConst lam τ) := by
  /-- The five properties are \texttt{lem:lt-heat-nonneg}, \texttt{lem:lt-duhamel-nonneg},
  \texttt{lem:lt-heat-one}, \texttt{lem:lt-duhamel-one} and \texttt{eq:rd-domination}. -/
  exact ⟨heatSemigroup_nonneg hA hτ, duhamelMatrix_nonneg hA hτ, heatSemigroup_mulVec_one hA τ,
    duhamelMatrix_mulVec_one hA τ, duhamelMatrix_le hA hlam hτ⟩

/-- The scalar test `2 M L γ ≤ 1` with `γ = ∫₀^τ e^{λ s} ds` gives the matrix test
`2 M L 𝓑_τ ≤ S_τ` of the draft for the heat pair of a grid generator. -/
@[blueprint "lem:lt-heat-matrix-test"
  (title := /-- A sufficient scalar test for the heat pair -/)
  (statement := /-- Let $A$ be a grid generator, $A_{ii}\le\lambda$ for all $i$,
  $\tau\ge0$, $L\ge0$ and $M\ge0$ an integer. If
  \[
   2ML\int_0^\tau e^{\lambda s}\,ds\le1 ,
  \]
  then $2ML\,\mathcal B_\tau\le S_\tau$ entrywise. In the draft: replacing $\gamma_\tau$ by
  its explicit upper bound gives a sufficient scalar test. -/)]
theorem heat_matrix_test (hA : IsGridGenerator A) {lam : ℝ} (hlam : ∀ i, A i i ≤ lam) {τ : ℝ}
    (hτ : 0 ≤ τ) {L : ℝ≥0} {M : ℕ} (hstep : 2 * (M : ℝ) * L * heatCompConst lam τ ≤ 1)
    (i j : ι) : 2 * (M : ℝ) * L * duhamelMatrix A τ i j ≤ heatSemigroup A τ i j := by
  /-- $2ML\mathcal B_\tau\le2ML\gamma S_\tau\le S_\tau$ entrywise, by
  \texttt{eq:rd-domination} and $S_\tau\ge0$. -/
  have hML : 0 ≤ 2 * (M : ℝ) * L := by positivity
  calc 2 * (M : ℝ) * L * duhamelMatrix A τ i j
      ≤ 2 * (M : ℝ) * L * (heatCompConst lam τ * heatSemigroup A τ i j) :=
        mul_le_mul_of_nonneg_left (duhamelMatrix_le hA hlam hτ i j) hML
    _ = 2 * (M : ℝ) * L * heatCompConst lam τ * heatSemigroup A τ i j := by ring
    _ ≤ 1 * heatSemigroup A τ i j :=
        mul_le_mul_of_nonneg_right hstep (heatSemigroup_nonneg hA hτ i j)
    _ = heatSemigroup A τ i j := one_mul _

/-- The conditions of `thm:ac-zeros` on the model, for the heat pair of a grid generator and
the matrix test of the draft: the four properties of `(S_τ, 𝓑_τ)` in `ACModelCondition` hold
for every grid generator, and only the conditions on the reaction and the matrix test
`2 M L 𝓑_τ ≤ S_τ` remain as hypotheses. -/
@[blueprint "lem:lt-ac-model-heat-matrix-test"
  (title := /-- The conditions on the model for the heat pair, matrix test -/)
  (statement := /-- Let $A$ be a grid generator, $\tau>0$, $M,K\ge1$, and let
  $S_\tau=e^{-\tau A}$, $\mathcal B_\tau=\int_0^\tau e^{-sA}\,ds$. Let
  $f(c)=\sigma\rho(\sigma c)$ satisfy $f(a)\ge0\ge f(b)$ and be $L$-Lipschitz on $[a,b]$,
  and assume $2ML\,\mathcal B_\tau\le S_\tau$ entrywise. Then the Picard-type grid model
  with the heat pair $(S_\tau,\mathcal B_\tau)$ satisfies the conditions
  \texttt{def:lt-ac-model-condition} of \texttt{thm:ac-zeros}: no separate assumption on
  $S_\tau$ and $\mathcal B_\tau$ is needed. -/)]
theorem acModelCondition_heat_of_matrix_test (hA : IsGridGenerator A) {τ : ℝ} (hτ : 0 < τ)
    {ρ : ℝ → ℝ} {M K : ℕ} {σ a b : ℝ} {L : ℝ≥0} (hM : 1 ≤ M) (hK : 1 ≤ K)
    (hleft : 0 ≤ signedReaction σ ρ a) (hright : signedReaction σ ρ b ≤ 0)
    (hlip : LipschitzOnWith L (signedReaction σ ρ) (Icc a b))
    (hmt : ∀ x y, 2 * (M : ℝ) * L * duhamelMatrix A τ x y ≤ heatSemigroup A τ x y) :
    ACModelCondition (heatSemigroup A τ) (duhamelMatrix A τ) τ ρ M K σ a b L where
  S_nonneg := heatSemigroup_nonneg hA hτ.le
  B_nonneg := duhamelMatrix_nonneg hA hτ.le
  S_one := heatSemigroup_mulVec_one hA τ
  B_one := duhamelMatrix_mulVec_one hA τ
  τ_pos := hτ
  one_le_M := hM
  one_le_K := hK
  sign_left := hleft
  sign_right := hright
  lipschitz := hlip
  matrix_test := hmt

/-- The conditions of `thm:ac-zeros` on the model, for the heat pair of a grid generator and
the scalar test `2 M L ∫₀^τ e^{λ s} ds ≤ 1`. -/
@[blueprint "lem:lt-ac-model-heat"
  (title := /-- The conditions on the model for the heat pair, scalar test -/)
  (statement := /-- Let $A$ be a grid generator, $A_{ii}\le\lambda$ for all $i$, $\tau>0$,
  $M,K\ge1$, and let $S_\tau=e^{-\tau A}$, $\mathcal B_\tau=\int_0^\tau e^{-sA}\,ds$. Let
  $f(c)=\sigma\rho(\sigma c)$ satisfy $f(a)\ge0\ge f(b)$ and be $L$-Lipschitz on $[a,b]$,
  and assume
  \[
   2ML\int_0^\tau e^{\lambda s}\,ds\le1 .
  \]
  Then the Picard-type grid model with the heat pair $(S_\tau,\mathcal B_\tau)$ satisfies
  the conditions \texttt{def:lt-ac-model-condition} of \texttt{thm:ac-zeros}. -/)]
theorem acModelCondition_heat (hA : IsGridGenerator A) {lam : ℝ} (hlam : ∀ i, A i i ≤ lam)
    {τ : ℝ} (hτ : 0 < τ) {ρ : ℝ → ℝ} {M K : ℕ} {σ a b : ℝ} {L : ℝ≥0} (hM : 1 ≤ M)
    (hK : 1 ≤ K) (hleft : 0 ≤ signedReaction σ ρ a) (hright : signedReaction σ ρ b ≤ 0)
    (hlip : LipschitzOnWith L (signedReaction σ ρ) (Icc a b))
    (hstep : 2 * (M : ℝ) * L * heatCompConst lam τ ≤ 1) :
    ACModelCondition (heatSemigroup A τ) (duhamelMatrix A τ) τ ρ M K σ a b L :=
  acModelCondition_heat_of_matrix_test hA hτ hM hK hleft hright hlip
    (heat_matrix_test hA hlam hτ.le hstep)

/-- `prop:rd-contract` of the draft for the heat pair of a grid generator `A` whose diagonal
is at most `λ`, with `γ = ∫₀^τ e^{λ s} ds`: the contraction bound in the maximum norm, in
every grid norm `‖·‖_{p,h}`, `1 ≤ p ≤ ∞`, when `A` is symmetric, and
`1 / 2 ≤ \hat δ ≤ 1 - μ τ < 1`. -/
@[blueprint "lem:lt-rd-contract-heat"
  (title := /-- The contraction bound for the heat pair -/)
  (statement := /-- Let $A$ be a grid generator on a nonempty grid, $A_{ii}\le\lambda$ for
  all $i$, $\tau>0$, $S_\tau=e^{-\tau A}$, $\mathcal B_\tau=\int_0^\tau e^{-sA}\,ds$ and
  $\gamma=\int_0^\tau e^{\lambda s}\,ds$. Let $\mu>0$ and suppose all secant slopes of
  $\rho$ satisfy $-L_\rho\le\frac{\rho(x)-\rho(y)}{x-y}\le-\mu$ $(x\ne y)$. Let $M,K\ge1$,
  $T=M\tau$ and $2ML_\rho\gamma\le1$. Then for the time map $\Phi_\rho$ of the Picard-type
  grid model with the pair $(S_\tau,\mathcal B_\tau)$ and any two inputs,
  \[
   \|\Phi_\rho(w_0)-\Phi_\rho(u_0)\|_{\infty}
   \le\widehat\delta\,\|w_0-u_0\|_{\infty},\quad
   \widehat\delta=1-\mu T[1-(M-1)L_\rho\gamma],\quad
   \tfrac12\le\widehat\delta\le1-\mu\tau<1 ,
  \]
  and, if $A$ is symmetric, for every $1\le p\le\infty$
  \[
   \|\Phi_\rho(w_0)-\Phi_\rho(u_0)\|_{p,h}\le\widehat\delta\,\|w_0-u_0\|_{p,h} .
  \]
  This is \texttt{prop:rd-contract} for the heat pair: the hypotheses on
  $(S_\tau,\mathcal B_\tau)$, including those on the column sums, are consequences of the
  properties of $A$. -/)]
theorem prop_rd_contract_heat [Nonempty ι] (hA : IsGridGenerator A) {lam : ℝ}
    (hlam : ∀ i, A i i ≤ lam) {τ μ : ℝ} {ρ : ℝ → ℝ} {L : ℝ≥0} {M K : ℕ}
    (hslope : ∀ x y : ℝ, x ≠ y →
      -(L : ℝ) ≤ (ρ x - ρ y) / (x - y) ∧ (ρ x - ρ y) / (x - y) ≤ -μ)
    (hμ : 0 < μ) (hτ : 0 < τ) (hstep : 2 * (M : ℝ) * L * heatCompConst lam τ ≤ 1)
    (hM : 1 ≤ M) (hK : 1 ≤ K) :
    (∀ u₀ w₀ : ι → ℝ,
      ‖picardMap (heatSemigroup A τ) (duhamelMatrix A τ) ρ M K w₀ -
          picardMap (heatSemigroup A τ) (duhamelMatrix A τ) ρ M K u₀‖ ≤
        (1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * heatCompConst lam τ)) * ‖w₀ - u₀‖) ∧
    (A.IsSymm → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ u₀ w₀ : ι → ℝ,
      gridNorm p (picardMap (heatSemigroup A τ) (duhamelMatrix A τ) ρ M K w₀ -
          picardMap (heatSemigroup A τ) (duhamelMatrix A τ) ρ M K u₀) ≤
        (1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * heatCompConst lam τ)) *
          gridNorm p (w₀ - u₀)) ∧
    1 / 2 ≤ 1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * heatCompConst lam τ) ∧
    1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * heatCompConst lam τ) ≤ 1 - μ * τ ∧
    1 - μ * τ < 1 := by
  /-- Step 1. The heat pair satisfies the entrywise hypotheses with
  $\gamma=\int_0^\tau e^{\lambda s}\,ds$ (\texttt{lem:lt-grid-pair-heat}); apply
  \texttt{prop:rd-contract}. -/
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    prop_rd_contract (gridPair_heat hA hlam hτ.le) hslope hμ hτ hstep hM hK
  /-- Step 2. For symmetric $A$ the column sums of $S_\tau$ and $\mathcal B_\tau$ are $1$
  and $\tau$ (\texttt{lem:lt-heat-col-sum}, \texttt{lem:lt-duhamel-col-sum}), which are the
  additional hypotheses of the bound for $p<\infty$. -/
  exact ⟨h1, fun hsymm => h2 (one_vecMul_heatSemigroup hA hsymm τ)
    (one_vecMul_duhamelMatrix hA hsymm τ), h3, h4, h5⟩

/-- `prop:rd-contract` on a box for the heat pair of a grid generator: if `ρ(a) ≥ 0 ≥ ρ(b)`
and the secant slopes of `ρ` on `[a, b]` lie in `[-L, -μ]`, the contraction bound holds for
all inputs in the box `a 𝟏 ≤ u ≤ b 𝟏`, in the maximum norm and, when `A` is symmetric, in
every grid norm. -/
@[blueprint "lem:lt-rd-contract-box-heat"
  (title := /-- The contraction bound on a box for the heat pair -/)
  (statement := /-- Let $A$ be a grid generator on a nonempty grid, $A_{ii}\le\lambda$ for
  all $i$, $\tau\ge0$, $S_\tau=e^{-\tau A}$, $\mathcal B_\tau=\int_0^\tau e^{-sA}\,ds$ and
  $\gamma=\int_0^\tau e^{\lambda s}\,ds$. Let $a<b$, $\rho(a)\ge0\ge\rho(b)$, $\mu\ge0$, and
  suppose
  \[
   -L_\rho\le\frac{\rho(x)-\rho(y)}{x-y}\le-\mu\quad(x,y\in[a,b],\ x\ne y).
  \]
  Let $K\ge1$, $T=M\tau$ and $2ML_\rho\gamma\le1$. For any two inputs $u_0,w_0$ in the box
  $\{a\mathbf 1\le u\le b\mathbf 1\}$,
  \[
   \|\Phi_\rho(w_0)-\Phi_\rho(u_0)\|_{\infty}
   \le\widehat\delta\,\|w_0-u_0\|_{\infty},\quad
   \widehat\delta=1-\mu T[1-(M-1)L_\rho\gamma] ,
  \]
  and, if $A$ is symmetric, the same bound holds in $\|\cdot\|_{p,h}$ for
  $1\le p\le\infty$. This is \texttt{claim:lt-rd-contract-box} for the heat pair. -/)]
theorem prop_rd_contract_box_heat [Nonempty ι] (hA : IsGridGenerator A) {lam : ℝ}
    (hlam : ∀ i, A i i ≤ lam) {τ μ a b : ℝ} {ρ : ℝ → ℝ} {L : ℝ≥0} {M K : ℕ} (hτ : 0 ≤ τ)
    (hab : a < b) (hρa : 0 ≤ ρ a) (hρb : ρ b ≤ 0)
    (hslope : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≠ y →
      -(L : ℝ) ≤ (ρ x - ρ y) / (x - y) ∧ (ρ x - ρ y) / (x - y) ≤ -μ)
    (hμ : 0 ≤ μ) (hstep : 2 * (M : ℝ) * L * heatCompConst lam τ ≤ 1) (hK : 1 ≤ K) :
    (∀ u₀ ∈ Icc (fun _ : ι => a) (fun _ => b), ∀ w₀ ∈ Icc (fun _ : ι => a) (fun _ => b),
      ‖picardMap (heatSemigroup A τ) (duhamelMatrix A τ) ρ M K w₀ -
          picardMap (heatSemigroup A τ) (duhamelMatrix A τ) ρ M K u₀‖ ≤
        (1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * heatCompConst lam τ)) * ‖w₀ - u₀‖) ∧
    (A.IsSymm → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ u₀ ∈ Icc (fun _ : ι => a) (fun _ => b),
      ∀ w₀ ∈ Icc (fun _ : ι => a) (fun _ => b),
        gridNorm p (picardMap (heatSemigroup A τ) (duhamelMatrix A τ) ρ M K w₀ -
            picardMap (heatSemigroup A τ) (duhamelMatrix A τ) ρ M K u₀) ≤
          (1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * heatCompConst lam τ)) *
            gridNorm p (w₀ - u₀)) := by
  /-- Apply \texttt{claim:lt-rd-contract-box} to the heat pair
  (\texttt{lem:lt-grid-pair-heat}); for symmetric $A$ the hypotheses on the column sums are
  \texttt{lem:lt-heat-col-sum} and \texttt{lem:lt-duhamel-col-sum}. -/
  obtain ⟨h1, h2⟩ :=
    prop_rd_contract_box (gridPair_heat hA hlam hτ) hab hρa hρb hslope hμ hstep hK
  exact ⟨h1, fun hsymm => h2 (one_vecMul_heatSemigroup hA hsymm τ)
    (one_vecMul_duhamelMatrix hA hsymm τ)⟩

/-! ### The heat pair of the periodic Laplacian -/

section LaplacianPair

/-- The heat pair of the periodic grid Laplacian `A_h = -ν Δ_h`, `ν ≥ 0`, satisfies the
entrywise hypotheses `GridPair` with `γ = ∫₀^τ e^{λ_h s} ds`, `λ_h = 2 d ν / h²`. -/
@[blueprint "lem:lt-grid-pair-laplacian"
  (title := /-- The heat pair of the periodic grid Laplacian -/)
  (statement := /-- Let $d\ge0$, $m\ge1$, $\nu\ge0$, $h$ real and $\tau\ge0$. For
  $A_h=-\nu\Delta_h$ on the periodic grid $(\mathbb Z/m\mathbb Z)^d$ and
  $\lambda_h=2d\nu/h^2$, the heat pair $S_\tau=e^{-\tau A_h}$,
  $\mathcal B_\tau=\int_0^\tau e^{-sA_h}\,ds$ satisfies \texttt{def:lt-grid-pair} with
  $\gamma=\int_0^\tau e^{\lambda_hs}\,ds$: entrywise,
  \[
   S_\tau\ge0,\quad \mathcal B_\tau\ge0,\quad S_\tau\mathbf 1=\mathbf 1,\quad
   \mathcal B_\tau\mathbf 1=\tau\mathbf 1,\quad
   \mathcal B_\tau\le\Big(\int_0^\tau e^{\lambda_hs}\,ds\Big)S_\tau .
  \]
  -/)]
theorem gridPair_gridLaplacian (d m : ℕ) [NeZero m] {ν : ℝ} (hν : 0 ≤ ν) (h : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    GridPair (heatSemigroup (gridLaplacian d m ν h) τ) (duhamelMatrix (gridLaplacian d m ν h) τ)
      τ (heatCompConst (2 * d * ν / h ^ 2) τ) :=
  gridPair_heat (gridLaplacian_isGridGenerator d m hν h) (gridLaplacian_diag_le d m hν h) hτ

/-- The columns of the heat semigroup of the periodic grid Laplacian sum to one. -/
@[blueprint "lem:lt-heat-col-sum-laplacian"
  (title := /-- The column sums of the periodic heat semigroup -/)
  (statement := /-- Let $d\ge0$, $m\ge1$, $\nu\ge0$ and $h,t$ real. For $A_h=-\nu\Delta_h$
  on the periodic grid, $\mathbf 1^\top e^{-tA_h}=\mathbf 1^\top$. -/)]
theorem one_vecMul_heatSemigroup_gridLaplacian (d m : ℕ) [NeZero m] {ν : ℝ} (hν : 0 ≤ ν)
    (h t : ℝ) :
    (fun _ => (1 : ℝ)) ᵥ* heatSemigroup (gridLaplacian d m ν h) t = fun _ => 1 :=
  one_vecMul_heatSemigroup (gridLaplacian_isGridGenerator d m hν h)
    (gridLaplacian_isSymm d m ν h) t

/-- The columns of the Duhamel matrix of the periodic grid Laplacian sum to `τ`. -/
@[blueprint "lem:lt-duhamel-col-sum-laplacian"
  (title := /-- The column sums of the periodic Duhamel matrix -/)
  (statement := /-- Let $d\ge0$, $m\ge1$, $\nu\ge0$ and $h,\tau$ real. For
  $A_h=-\nu\Delta_h$ on the periodic grid and
  $\mathcal B_\tau=\int_0^\tau e^{-sA_h}\,ds$,
  $\mathbf 1^\top\mathcal B_\tau=\tau\mathbf 1^\top$. -/)]
theorem one_vecMul_duhamelMatrix_gridLaplacian (d m : ℕ) [NeZero m] {ν : ℝ} (hν : 0 ≤ ν)
    (h τ : ℝ) :
    (fun _ => (1 : ℝ)) ᵥ* duhamelMatrix (gridLaplacian d m ν h) τ = fun _ => τ :=
  one_vecMul_duhamelMatrix (gridLaplacian_isGridGenerator d m hν h)
    (gridLaplacian_isSymm d m ν h) τ

/-- The conditions of `thm:ac-zeros` on the model, for the heat pair of the periodic grid
Laplacian `A_h = -ν Δ_h`, `ν ≥ 0`, and the scalar test `2 M L ∫₀^τ e^{λ_h s} ds ≤ 1` with
`λ_h = 2 d ν / h²`. -/
@[blueprint "lem:lt-ac-model-laplacian"
  (title := /-- The conditions on the model for the periodic heat pair -/)
  (statement := /-- Let $d\ge0$, $m\ge1$, $\nu\ge0$, $h$ real, $\tau>0$, $M,K\ge1$,
  $A_h=-\nu\Delta_h$ on the periodic grid, $\lambda_h=2d\nu/h^2$,
  $S_\tau=e^{-\tau A_h}$ and $\mathcal B_\tau=\int_0^\tau e^{-sA_h}\,ds$. Let
  $f(c)=\sigma\rho(\sigma c)$ satisfy $f(a)\ge0\ge f(b)$ and be $L$-Lipschitz on $[a,b]$,
  and assume
  \[
   2ML\int_0^\tau e^{\lambda_hs}\,ds\le1 .
  \]
  Then the Picard-type grid model with the pair $(S_\tau,\mathcal B_\tau)$ satisfies the
  conditions \texttt{def:lt-ac-model-condition} of \texttt{thm:ac-zeros}. -/)]
theorem acModelCondition_gridLaplacian (d m : ℕ) [NeZero m] {ν : ℝ} (hν : 0 ≤ ν) (h : ℝ)
    {τ : ℝ} (hτ : 0 < τ) {ρ : ℝ → ℝ} {M K : ℕ} {σ a b : ℝ} {L : ℝ≥0} (hM : 1 ≤ M)
    (hK : 1 ≤ K) (hleft : 0 ≤ signedReaction σ ρ a) (hright : signedReaction σ ρ b ≤ 0)
    (hlip : LipschitzOnWith L (signedReaction σ ρ) (Icc a b))
    (hstep : 2 * (M : ℝ) * L * heatCompConst (2 * d * ν / h ^ 2) τ ≤ 1) :
    ACModelCondition (heatSemigroup (gridLaplacian d m ν h) τ)
      (duhamelMatrix (gridLaplacian d m ν h) τ) τ ρ M K σ a b L :=
  acModelCondition_heat (gridLaplacian_isGridGenerator d m hν h)
    (gridLaplacian_diag_le d m hν h) hτ hM hK hleft hright hlip hstep

/-- `prop:rd-contract` of the draft for the heat pair of the periodic grid Laplacian
`A_h = -ν Δ_h`, `ν ≥ 0`, with `λ_h = 2 d ν / h²` and `γ = ∫₀^τ e^{λ_h s} ds`: the
contraction bound in every grid norm `‖·‖_{p,h}`, `1 ≤ p ≤ ∞`, and
`1 / 2 ≤ \hat δ ≤ 1 - μ τ < 1`. -/
@[blueprint "lem:lt-rd-contract-laplacian"
  (title := /-- The contraction bound for the periodic heat pair -/)
  (statement := /-- Let $d\ge0$, $m\ge1$, $\nu\ge0$, $h$ real, $\tau>0$,
  $A_h=-\nu\Delta_h$ on the periodic grid $(\mathbb Z/m\mathbb Z)^d$,
  $\lambda_h=2d\nu/h^2$, $S_\tau=e^{-\tau A_h}$,
  $\mathcal B_\tau=\int_0^\tau e^{-sA_h}\,ds$ and $\gamma=\int_0^\tau e^{\lambda_hs}\,ds$.
  Let $\mu>0$ and suppose all secant slopes of $\rho$ satisfy
  $-L_\rho\le\frac{\rho(x)-\rho(y)}{x-y}\le-\mu$ $(x\ne y)$. Let $M,K\ge1$, $T=M\tau$ and
  $2ML_\rho\gamma\le1$. Then for the time map $\Phi_\rho$ of the Picard-type grid model
  with the pair $(S_\tau,\mathcal B_\tau)$, any two inputs and every $1\le p\le\infty$,
  \[
   \|\Phi_\rho(w_0)-\Phi_\rho(u_0)\|_{p,h}
   \le\widehat\delta\,\|w_0-u_0\|_{p,h},\quad
   \widehat\delta=1-\mu T[1-(M-1)L_\rho\gamma],\quad
   \tfrac12\le\widehat\delta\le1-\mu\tau<1 .
  \]
  This is \texttt{prop:rd-contract} for the heat pair of the draft, without hypotheses on
  $(S_\tau,\mathcal B_\tau)$; $p=\infty$ is the maximum norm. -/)]
theorem prop_rd_contract_gridLaplacian (d m : ℕ) [NeZero m] {ν : ℝ} (hν : 0 ≤ ν) (h : ℝ)
    {τ μ : ℝ} {ρ : ℝ → ℝ} {L : ℝ≥0} {M K : ℕ}
    (hslope : ∀ x y : ℝ, x ≠ y →
      -(L : ℝ) ≤ (ρ x - ρ y) / (x - y) ∧ (ρ x - ρ y) / (x - y) ≤ -μ)
    (hμ : 0 < μ) (hτ : 0 < τ)
    (hstep : 2 * (M : ℝ) * L * heatCompConst (2 * d * ν / h ^ 2) τ ≤ 1)
    (hM : 1 ≤ M) (hK : 1 ≤ K) :
    (∀ p : ℝ≥0∞, 1 ≤ p → ∀ u₀ w₀ : (Fin d → ZMod m) → ℝ,
      gridNorm p
          (picardMap (heatSemigroup (gridLaplacian d m ν h) τ)
              (duhamelMatrix (gridLaplacian d m ν h) τ) ρ M K w₀ -
            picardMap (heatSemigroup (gridLaplacian d m ν h) τ)
              (duhamelMatrix (gridLaplacian d m ν h) τ) ρ M K u₀) ≤
        (1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * heatCompConst (2 * d * ν / h ^ 2) τ)) *
          gridNorm p (w₀ - u₀)) ∧
    1 / 2 ≤ 1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * heatCompConst (2 * d * ν / h ^ 2) τ) ∧
    1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * heatCompConst (2 * d * ν / h ^ 2) τ) ≤
      1 - μ * τ ∧
    1 - μ * τ < 1 := by
  /-- $A_h$ is a symmetric grid generator whose diagonal is at most $\lambda_h$
  (\texttt{lem:lt-grid-laplacian-generator}, \texttt{lem:lt-grid-laplacian-symm},
  \texttt{lem:lt-grid-laplacian-diag-le}); apply \texttt{lem:lt-rd-contract-heat}. -/
  obtain ⟨-, h2, h3, h4, h5⟩ := prop_rd_contract_heat
    (gridLaplacian_isGridGenerator d m hν h) (gridLaplacian_diag_le d m hν h) hslope hμ hτ
    hstep hM hK
  exact ⟨h2 (gridLaplacian_isSymm d m ν h), h3, h4, h5⟩

end LaplacianPair

/-! ### Nonnegative row sums

The paragraph of the draft on boundary conditions: for `H = -A` with nonnegative off-diagonal
entries and `H 𝟏 ≤ 0` (for instance the centered difference heat operator on interior points
with zero boundary values), `0 ≤ e^{tH} 𝟏 ≤ 𝟏`, and `e^{tH}` is a contraction of the maximum
norm. The row sums of `A` need not vanish here, so `IsGridGenerator` is not assumed. -/

/-- If the off-diagonal entries of `A` are nonpositive and `A 𝟏 ≥ 0`, then `S(t) 𝟏 ≤ 𝟏` for
`t ≥ 0`: the rows of `S(t) = e^{-t A}` sum to at most one. -/
@[blueprint "lem:lt-heat-sub-one"
  (title := /-- The semigroup of a matrix with nonnegative row sums -/)
  (statement := /-- Let $A$ be a real matrix on a finite grid with $A_{ij}\le0$ for
  $i\ne j$ and $A\mathbf 1\ge0$ componentwise, and let $t\ge0$. Then $S(t)=e^{-tA}$ has
  nonnegative entries (\texttt{lem:tm-matexp-neg-smul-nonneg}) and
  \[
   S(t)\mathbf 1\le\mathbf 1\quad\text{componentwise}.
  \]
  In the draft, with $H=-A$: if all off-diagonal entries of $H$ are nonnegative and
  $H\mathbf 1\le0$, then $0\le e^{tH}\mathbf 1\le\mathbf 1$. -/)]
theorem heatSemigroup_mulVec_one_le (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hrow : ∀ i, 0 ≤ (A *ᵥ fun _ => (1 : ℝ)) i) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    (heatSemigroup A t *ᵥ fun _ => (1 : ℝ)) i ≤ 1 := by
  /-- Step 1. $\frac{d}{ds}S(s)\mathbf 1=-S(s)A\mathbf 1$ at every real $s$. -/
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r => (heatSemigroup A r *ᵥ fun _ => (1 : ℝ)) i)
      (-(heatSemigroup A s *ᵥ (A *ᵥ fun _ => (1 : ℝ))) i) s := fun s =>
    hasDerivAt_pi.1 (Matrix.hasDerivAt_exp_neg_smul_mulVec' A (fun _ => 1) s) i
  /-- Step 2. For $s\ge0$, $S(s)\ge0$ entrywise and $A\mathbf 1\ge0$, so the derivative
  is nonpositive and $s\mapsto(S(s)\mathbf 1)(i)$ is nonincreasing on $[0,\infty)$. -/
  have hanti : AntitoneOn (fun r => (heatSemigroup A r *ᵥ fun _ => (1 : ℝ)) i) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ => (hderiv s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hderiv s).deriv, neg_nonpos]
    exact Finset.sum_nonneg fun k _ => mul_nonneg
      (Matrix.exp_neg_smul_nonneg_of_offDiag_nonpos hoff hs.le i k) (hrow k)
  /-- Step 3. Hence $(S(t)\mathbf 1)(i)\le(S(0)\mathbf 1)(i)=1$. -/
  have h := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simpa only [heatSemigroup_zero, Matrix.one_mulVec] using h

/-- If the off-diagonal entries of `A` are nonpositive and `A 𝟏 ≥ 0`, then `S(t) = e^{-t A}`
is a contraction of the maximum norm for `t ≥ 0`. -/
@[blueprint "lem:lt-heat-sub-norm-le"
  (title := /-- Contraction for nonnegative row sums -/)
  (statement := /-- Let $A$ be a real matrix on a finite grid with $A_{ij}\le0$ for
  $i\ne j$ and $A\mathbf 1\ge0$ componentwise, and let $t\ge0$. Then for every grid
  function $v$
  \[
   \|S(t)v\|_{\infty}\le\|v\|_{\infty},\qquad S(t)=e^{-tA}.
  \]
  In the draft: the upper bound $e^{tH}\mathbf 1\le\mathbf 1$ gives a contraction in the
  maximum norm. -/)]
theorem norm_heatSemigroup_mulVec_le_of_row_nonneg (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hrow : ∀ i, 0 ≤ (A *ᵥ fun _ => (1 : ℝ)) i) {t : ℝ} (ht : 0 ≤ t) (v : ι → ℝ) :
    ‖heatSemigroup A t *ᵥ v‖ ≤ ‖v‖ := by
  /-- $S(t)$ has nonnegative entries and row sums at most one
  (\texttt{lem:lt-heat-sub-one}); apply \texttt{lem:tm-matexp-norm-mulVec-le}. -/
  refine Matrix.norm_mulVec_le_of_nonneg_of_sum_le_one (M := heatSemigroup A t)
    (Matrix.exp_neg_smul_nonneg_of_offDiag_nonpos hoff ht) (fun i => ?_) v
  have h := heatSemigroup_mulVec_one_le hoff hrow ht i
  simpa only [Matrix.mulVec, dotProduct, mul_one] using h

end LongTime
