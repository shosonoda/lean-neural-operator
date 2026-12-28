import LongTime.Grid.Defs
import LongTime.Order.Limit
import NeuralOperator.ToMathlib.CooperativeODE
import NeuralOperator.ToMathlib.MatrixExpNonneg

/-!
# The true flow of the grid reaction–diffusion equation

Theorem module for the grid equation `u' + A u = F(u)`, `u(0) = u₀` (`eq:rd` of the draft on a
finite grid) and for its time-`T` map `gridFlow A F T`. It formalizes, for the grid, the
proposition of the draft on the true flow of a scalar reaction–diffusion equation
(`prop:rd-true`) with its displays `eq:rd-compare` and `eq:rd-envelope`, and the Lipschitz
bound `Lip_{U₀}(Φ_*) ≤ exp(T max F')` stated at the end of its proof. The definitions are in
`LongTime/Grid/Defs.lean`.

## Contents

* **The generator.** `IsGridGenerator.mulVec_const`, `IsGridGenerator.mulVec_apply_le`,
  `IsGridGenerator.diag_nonneg`, `IsGridGenerator.exists_diag_le`,
  `IsGridGenerator.neg_le_neg_mulVec_add`: a grid generator annihilates constants, has a
  nonnegative diagonal, and `-(A w)_i + λ w_i ≥ -λ ‖w⁻‖` when `λ` bounds the diagonal.
* **Positivity.** `IsGridGenerator.nonneg_of_deriv_ge` (if `w_i' ≥ -(A w)_i - L |w_i|` and
  `w(0) ≥ 0` then `w ≥ 0`) and `IsGridGenerator.nonneg_of_deriv_ge_of_le_posPart` (the form
  used for the clamped equation).
* **The vector field.** `exists_lipschitzOnWith_gridField`, `locallyLipschitz_gridField`,
  `gridField_neg`.
* **Existence.** `exists_isGridSolution_mem_box`: if `F` is Lipschitz on `[c₋, c₊]` and
  `F(c₋) ≥ 0 ≥ F(c₊)`, every initial state in the box `{c₋ 𝟏 ≤ u ≤ c₊ 𝟏}` has a solution on
  `[0, T]` that stays in the box, for every `T ≥ 0`.
* **Uniqueness and the flow.** `IsGridSolution.eqOn` (uniqueness among all solutions for a
  locally Lipschitz `F`), `IsGridSolution.of_le`, `gridFlow_eq` (the flow is the value of any
  solution), `gridFlow_zero`, `exists_isGridSolution_gridFlow`.
* **Invariance, order, comparison.** `gridFlow_mem_box`, `IsGridSolution.le_of_le` (the
  comparison principle), `gridFlow_monotoneOn`, `gridFlow_mem_Icc_scalar`, `eq_rd_compare`
  (`eq:rd-compare`).
* **Oddness, semigroup property, constants.** `IsGridSolution.neg`, `gridFlow_neg`;
  `IsGridSolution.gridFlow_add`, `gridFlow_add`, `gridFlow_iterate` (the `J`-th iterate of
  the time-`T` map is the time-`J T` map); `isGridSolution_const`, `gridFlow_const`,
  `gridFlow_const_of_eq_zero`, `gridFlow_const_scalarFlow`.
* **The scalar flow.** `scalarFlow_eq`, `exists_hasDerivWithinAt_scalarFlow`,
  `scalarFlow_zero`, `scalarFlow_of_eq_zero`, `scalarFlow_mem_Icc`, `scalarFlow_monotoneOn`,
  `scalarFlow_add`, `scalarFlow_iterate`, `abs_scalarFlow_sub_le`, `scalarFlow_fixed_unique`,
  `scalarFlow_radius_add_le`, `tendsto_scalarFlow_radius`.
* **Lipschitz bounds.** `IsGridSolution.sub_le_mul_exp`, `IsGridSolution.norm_sub_le`,
  `dist_gridFlow_le`, `lipschitzOnWith_gridFlow`: under the one-sided slope bound
  `F(y) - F(x) ≤ β (y - x)` on `[c₋, c₊]` the flow is Lipschitz on the box with constant
  `e^{β T}`. `reaction_slope_le_of_deriv_le`: the slope bound follows from `F' ≤ β`.
* **Balls.** `closedBall_const_eq_Icc`, `closedBall_zero_eq_Icc`, `reaction_sign_of_slope`,
  `gridFlow_mapsTo_closedBall`, `dist_gridFlow_le_of_mem_closedBall`: invariance of the ball
  `\bar B_R(z 𝟏)` and the contraction factor `e^{-μ T}`.
* **The order structure and the true radius.** `orderScalarMap_gridFlow` (the pair of the
  true map and the scalar flow satisfies the hypotheses of the order argument),
  `iSup_edist_gridFlow`, `trueRadius_gridFlow`.
* **The proposition.** `rd_sign_condition` and `prop_rd_true` (`prop:rd-true` for the grid).
* **The mild form.** `IsGridSolution.mild`: a solution satisfies the mild equation
  `u(t) = S(t) u₀ + ∫₀ᵗ S(t - s) F(u(s)) ds`.

## Encoding and deviations from the draft

* **Grid only.** The draft states `prop:rd-true` for the torus and for the grid. This module
  treats the grid: a finite type `ι`, grid functions `ι → ℝ` with the maximum norm and the
  pointwise order.
* **General generator.** The draft takes `A = A_h = -ν Δ_h` with `ν > 0`. The statements
  hold for every real matrix `A` with nonpositive off-diagonal entries and zero row sums
  (`IsGridGenerator A`); the periodic Laplacian with `ν ≥ 0` is one instance. Symmetry of `A`
  is not used.
* **Reaction.** The draft assumes `F ∈ C¹`. Here `F` is locally Lipschitz (a `C¹` function is
  locally Lipschitz). Bounds on `F'` are replaced by one-sided bounds on the secant slopes,
  `F(y) - F(x) ≤ β (y - x)` for `x < y`; they follow from `F' ≤ β` by the mean value theorem
  (`reaction_slope_le_of_deriv_le`). Of `ass:rd`, the condition `F'(z_*) < 0` is not used,
  and `a < z_* < b` is weakened to `a ≤ z_* ≤ b`.
* **Solutions.** The draft speaks of mild solutions. `IsGridSolution` is the differential
  form, and the statements on existence and uniqueness are for it; `IsGridSolution.mild`
  shows that such a solution satisfies the mild equation. The converse is not formalized.
  Uniqueness is proved among all solutions, not only among bounded ones (a solution on
  `[0, T]` is continuous, hence bounded).
* **The proof.** The draft constructs local solutions by the contraction mapping theorem in
  the mild equation, obtains positivity from monotone iterates of the shifted mild equation
  and continues. Here the field is composed with the clamp to the box, which makes it bounded
  and Lipschitz, so that one application of the Picard–Lindelöf theorem gives a solution on
  `[0, T]`; a Grönwall argument on the negative part (the positivity lemma for cooperative
  linear differential inequalities) shows that this solution stays in the box, and the same
  lemma gives the comparison principle and the Lipschitz bounds.
* **Sets.** `U₀` is the closed ball `Metric.closedBall 0 R_in` of the maximum norm, which is
  the box `{-R_in 𝟏 ≤ u ≤ R_in 𝟏}` (`closedBall_zero_eq_Icc`); `C` is the box
  `Set.Icc (fun _ => a) (fun _ => b)`.
* **The scalar flow.** `Y_t(c)` is `scalarFlow F t c`, the grid flow on the grid with one
  point. Under the sign conditions of the statements it is the value at `t` of the unique
  solution of `y' = F(y)` from `c` (`exists_hasDerivWithinAt_scalarFlow`, `scalarFlow_eq`).
* **Junk values.** `gridFlow A F T u₀` is `u₀` when there is no solution and is not
  determined when `T < 0`; the statements assume `0 ≤ T`, a locally Lipschitz `F`, and
  (except for oddness and for `gridFlow_eq`) an initial state in a box at whose ends the
  reaction points inward, which gives existence.
-/

open Set Metric Filter Topology
open scoped NNReal Matrix

namespace LongTime

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {F : ℝ → ℝ}

/-! ### The generator -/

/-- A grid generator annihilates every constant state: `A (c 𝟏) = 0`. -/
@[blueprint "claim:lt-grid-gen-const"
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}). Then
  $A(c\mathbf 1)=0$ for every real $c$. -/)]
theorem IsGridGenerator.mulVec_const (hA : IsGridGenerator A) (c : ℝ) :
    A *ᵥ (fun _ => c) = 0 := by
  /-- $c\mathbf 1=c\cdot\mathbf 1$ and $A\mathbf 1=0$. -/
  have h : (fun _ : ι => c) = c • fun _ : ι => (1 : ℝ) := by
    funext i
    simp
  rw [h, Matrix.mulVec_smul, hA.mulVec_one, smul_zero]

/-- For a grid generator `A` and a nonnegative grid function `p`, `(A p)_i ≤ A_ii p_i`: the
off-diagonal terms are nonpositive. -/
@[blueprint "claim:lt-grid-gen-nonneg"
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}) and
  $p\ge0$ a grid function. Then for every grid point $i$,
  \[
   (Ap)_i\le A_{ii}\,p_i .
  \]
  -/)]
theorem IsGridGenerator.mulVec_apply_le (hA : IsGridGenerator A) {p : ι → ℝ} (hp : 0 ≤ p)
    (i : ι) : (A *ᵥ p) i ≤ A i i * p i := by
  classical
  /-- $(Ap)_i=A_{ii}p_i+\sum_{j\ne i}A_{ij}p_j$, and $A_{ij}p_j\le0$ for $j\ne i$. -/
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h : ∑ j ∈ Finset.univ.erase i, A i j * p j ≤ 0 :=
    Finset.sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg
      (hA.offDiag_nonpos i j (Finset.ne_of_mem_erase hj).symm) (hp j)
  linarith

/-- The diagonal of a grid generator is nonnegative. -/
@[blueprint "claim:lt-grid-gen-diag"
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}). Then
  $A_{ii}\ge0$ for every grid point $i$. -/)]
theorem IsGridGenerator.diag_nonneg (hA : IsGridGenerator A) (i : ι) : 0 ≤ A i i := by
  /-- \texttt{claim:lt-grid-gen-nonneg} with $p=\mathbf 1$:
  $0=(A\mathbf 1)_i\le A_{ii}$. -/
  have h := hA.mulVec_apply_le (p := fun _ => 1) (fun _ => zero_le_one) i
  rw [hA.mulVec_one] at h
  simpa using h

/-- The diagonal of a grid generator has a nonnegative upper bound (the number `λ_h` of the
draft, for which any upper bound of the diagonal may be taken). -/
@[blueprint "claim:lt-grid-gen-diag-bound"
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}) on a finite
  grid. There is $\lambda\ge0$ with $A_{ii}\le\lambda$ for every grid point $i$ (for
  instance $\lambda=\sum_iA_{ii}$, or $\lambda_h=\max_iA_{ii}$ on a nonempty grid). -/)]
theorem IsGridGenerator.exists_diag_le (hA : IsGridGenerator A) :
    ∃ lam : ℝ, 0 ≤ lam ∧ ∀ i, A i i ≤ lam :=
  ⟨∑ i, A i i, Finset.sum_nonneg fun i _ => hA.diag_nonneg i,
    fun i => Finset.single_le_sum (fun j _ => hA.diag_nonneg j) (Finset.mem_univ i)⟩

/-- The inequality behind every comparison argument: for a grid generator `A`, an upper bound
`λ` of its diagonal and every grid function `w`, `-(A w)_i + λ w_i ≥ -λ ‖w⁻‖`, where `w⁻` is
the negative part and the norm is the maximum norm. -/
@[blueprint "lem:lt-grid-gen-negpart"
  (title := /-- The generator and the negative part -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}) and
  $\lambda$ a real number with $A_{ii}\le\lambda$ for all $i$. For every grid function $w$,
  with the negative part $w^-=\max(-w,0)$ and the maximum norm, and every grid point $i$,
  \[
   -(Aw)_i+\lambda\,w_i\ge-\lambda\,\|w^-\| .
  \]
  -/)]
theorem IsGridGenerator.neg_le_neg_mulVec_add (hA : IsGridGenerator A) {lam : ℝ}
    (hlam : ∀ i, A i i ≤ lam) (w : ι → ℝ) (i : ι) :
    -(lam * ‖w⁻‖) ≤ -(A *ᵥ w) i + lam * w i := by
  /-- Put $m=\|w^-\|$, so that $w+m\mathbf 1\ge0$ (\texttt{lem:tm-ode-neg-norm-negpart-le}).
  Since $A\mathbf 1=0$, \texttt{claim:lt-grid-gen-nonneg} gives
  $(Aw)_i=(A(w+m\mathbf 1))_i\le A_{ii}(w_i+m)\le\lambda(w_i+m)$. -/
  have hw : ∀ j, -‖w⁻‖ ≤ w j := neg_norm_negPart_le_apply w
  have h1 := hA.mulVec_apply_le (p := w + fun _ => ‖w⁻‖)
    (fun j => by simpa using neg_le_iff_add_nonneg.1 (hw j)) i
  rw [Matrix.mulVec_add, hA.mulVec_const, add_zero, Pi.add_apply] at h1
  have h2 := mul_le_mul_of_nonneg_right (hlam i) (neg_le_iff_add_nonneg.1 (hw i))
  linarith

/-! ### Two positivity lemmas -/

/-- Positivity for the linearized grid equation: if `w_i' ≥ -(A w)_i - L |w_i|` on `[0, T]`
for every grid point `i` and `w(0) ≥ 0`, then `w ≥ 0` on `[0, T]`. This is the comparison
principle in the form used for differences of solutions (`L` bounds the secant slopes of the
reaction). -/
@[blueprint "lem:lt-grid-positivity"
  (title := /-- Positivity for the linearized grid equation -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}), $L\ge0$,
  and let $w$ be a function from $\mathbb R$ to the grid functions with the derivative
  $w'(t)$ relative to $[0,T]$ at every $t\in[0,T]$. If
  \[
   w_i'(t)\ge-(Aw(t))_i-L\,|w_i(t)|\qquad(t\in[0,T],\ i\text{ a grid point})
  \]
  and $w(0)\ge0$, then $w(t)\ge0$ for all $t\in[0,T]$. -/)]
theorem IsGridGenerator.nonneg_of_deriv_ge (hA : IsGridGenerator A) {w w' : ℝ → ι → ℝ}
    {T L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt w (w' t) (Icc 0 T) t)
    (hineq : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, -(A *ᵥ w t) i - L * |w t i| ≤ w' t i)
    (h0 : 0 ≤ w 0) : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ w t := by
  /-- Step 1. Take $\lambda\ge0$ with $A_{ii}\le\lambda$
  (\texttt{claim:lt-grid-gen-diag-bound}). By \texttt{lem:lt-grid-gen-negpart},
  $-(Aw)_i+\lambda w_i\ge-\lambda\|w^-\|$, and $L(w_i-|w_i|)\ge-2L\|w^-\|$ because
  $w_i\ge-\|w^-\|$. Hence
  $w_i'+(\lambda+L)w_i\ge-(\lambda+2L)\|w^-\|$ on $[0,T]$. -/
  obtain ⟨lam, hlam0, hlam⟩ := hA.exists_diag_le
  /-- Step 2. The positivity lemma for cooperative systems of linear differential
  inequalities (\texttt{lem:tm-ode-nonneg-icc}) with $C=\lambda+L$ and $K=\lambda+2L$ gives
  $w\ge0$ on $[0,T]$. -/
  refine nonneg_of_hasDerivWithinAt_Icc_add_ge (C := lam + L) (K := lam + 2 * L) hw
    (by positivity) (fun t ht i => ?_) h0
  have h1 := hineq t ht i
  have h2 := hA.neg_le_neg_mulVec_add hlam (w t) i
  have h3 := neg_norm_negPart_le_apply (w t) i
  have h4 : |w t i| ≤ w t i + 2 * ‖(w t)⁻‖ := by
    rw [abs_le]
    constructor <;> linarith [norm_nonneg ((w t)⁻)]
  nlinarith [mul_le_mul_of_nonneg_left h4 hL]

/-- Positivity in the form used for the clamped equation: if `w_i' ≥ -(A p)_i - L p_i` on
`[0, T]`, where `0 ≤ p_i ≤ max {w_i, 0}`, and `w(0) ≥ 0`, then `w ≥ 0` on `[0, T]`. -/
@[blueprint "lem:lt-grid-positivity-clamp"
  (title := /-- Positivity for the clamped grid equation -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}), $L\ge0$,
  and let $w$ be a function from $\mathbb R$ to the grid functions with the derivative
  $w'(t)$ relative to $[0,T]$ at every $t\in[0,T]$. Let $p(t)$ be grid functions with
  $0\le p_i(t)\le\max\{w_i(t),0\}$ for $t\in[0,T]$ and all $i$. If
  \[
   w_i'(t)\ge-(Ap(t))_i-L\,p_i(t)\qquad(t\in[0,T],\ i\text{ a grid point})
  \]
  and $w(0)\ge0$, then $w(t)\ge0$ for all $t\in[0,T]$. -/)]
theorem IsGridGenerator.nonneg_of_deriv_ge_of_le_posPart (hA : IsGridGenerator A)
    {w w' p : ℝ → ι → ℝ} {T L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt w (w' t) (Icc 0 T) t)
    (hp0 : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, 0 ≤ p t i)
    (hpw : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, p t i ≤ max (w t i) 0)
    (hineq : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, -(A *ᵥ p t) i - L * p t i ≤ w' t i)
    (h0 : 0 ≤ w 0) : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ w t := by
  /-- Step 1. Take $\lambda\ge0$ with $A_{ii}\le\lambda$
  (\texttt{claim:lt-grid-gen-diag-bound}). Since $p\ge0$,
  $(Ap)_i\le A_{ii}p_i$ (\texttt{claim:lt-grid-gen-nonneg}), so
  $w_i'\ge-(A_{ii}+L)p_i\ge-(\lambda+L)\max\{w_i,0\}$ and
  $w_i'+(\lambda+L)w_i\ge-(\lambda+L)\max\{-w_i,0\}\ge-(\lambda+L)\|w^-\|$. -/
  obtain ⟨lam, hlam0, hlam⟩ := hA.exists_diag_le
  /-- Step 2. The positivity lemma \texttt{lem:tm-ode-nonneg-icc} with
  $C=K=\lambda+L$ gives $w\ge0$ on $[0,T]$. -/
  refine nonneg_of_hasDerivWithinAt_Icc_add_ge (C := lam + L) (K := lam + L) hw
    (by positivity) (fun t ht i => ?_) h0
  have h1 := hineq t ht i
  have h2 := hA.mulVec_apply_le (hp0 t ht) i
  have h3 := neg_norm_negPart_le_apply (w t) i
  have h4 := hpw t ht i
  have h5 := hp0 t ht i
  have h6 : (A i i + L) * p t i ≤ (lam + L) * max (w t i) 0 :=
    mul_le_mul (by linarith [hlam i]) h4 h5 (by positivity)
  have h7 : (lam + L) * max (w t i) 0 ≤ (lam + L) * (w t i + ‖(w t)⁻‖) :=
    mul_le_mul_of_nonneg_left (max_le (by linarith [norm_nonneg ((w t)⁻)]) (by linarith))
      (by positivity)
  linarith

/-! ### The vector field -/

/-- If the reaction is Lipschitz on `[c₋, c₊]`, the grid vector field `u ↦ -A u + F(u)` is
Lipschitz on the box `{c₋ 𝟏 ≤ u ≤ c₊ 𝟏}` in the maximum norm. -/
@[blueprint "claim:lt-grid-field-lipschitz"
  (statement := /-- Let $A$ be a real matrix on a finite grid and let $F$ be $L$-Lipschitz
  on $[c_-,c_+]$. Then the vector field $G(u)=-Au+F(u)$ (\texttt{def:lt-grid-field}) is
  Lipschitz on the box $\{c_-\mathbf 1\le u\le c_+\mathbf 1\}$ in the maximum norm. (The
  proof gives the constant $\|A\|+L$, where $\|A\|$ is the operator norm of $A$ for the
  maximum norm; the statement asserts that a constant exists.) -/)]
theorem exists_lipschitzOnWith_gridField (A : Matrix ι ι ℝ) {lo hi : ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F (Icc lo hi)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (gridField A F) (Icc (fun _ : ι => lo) (fun _ => hi)) := by
  /-- The linear map $u\mapsto Au$ is Lipschitz on the whole space, and
  $\|F(u)-F(v)\|=\max_i|F(u_i)-F(v_i)|\le L\max_i|u_i-v_i|$ for $u,v$ in the box. -/
  have h1 : LipschitzWith ‖LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)‖₊
      (fun u : ι → ℝ => A *ᵥ u) :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).lipschitzWith
  have h2 : LipschitzOnWith L (fun (u : ι → ℝ) x => F (u x))
      (Icc (fun _ : ι => lo) (fun _ => hi)) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    rw [dist_pi_le_iff (by positivity)]
    intro i
    exact (hF.dist_le_mul _ ⟨hu.1 i, hu.2 i⟩ _ ⟨hv.1 i, hv.2 i⟩).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist u v i) L.coe_nonneg)
  exact ⟨_, h1.neg.lipschitzOnWith.add h2⟩

/-- For a locally Lipschitz reaction the grid vector field is locally Lipschitz. -/
@[blueprint "claim:lt-grid-field-locally-lipschitz"
  (statement := /-- Let $A$ be a real matrix on a finite grid and let $F$ be locally
  Lipschitz on $\mathbb R$ (for instance $F\in C^1$). Then the vector field $G(u)=-Au+F(u)$
  (\texttt{def:lt-grid-field}) is locally Lipschitz on the space of grid functions with the
  maximum norm. -/)]
theorem locallyLipschitz_gridField (A : Matrix ι ι ℝ) (hF : LocallyLipschitz F) :
    LocallyLipschitz (gridField A F) := by
  intro u
  /-- Fix $u$ and put $r=\|u\|+1$. A locally Lipschitz function is Lipschitz on the compact
  interval $[-r,r]$, so $G$ is Lipschitz on the box $\{-r\mathbf 1\le v\le r\mathbf 1\}$
  (\texttt{claim:lt-grid-field-lipschitz}), which contains the open ball of radius $1$ about
  $u$. -/
  obtain ⟨L, hL⟩ := (hF.locallyLipschitzOn (s := Icc (-(‖u‖ + 1)) (‖u‖ + 1)))
    |>.exists_lipschitzOnWith_of_compact isCompact_Icc
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_gridField A (ι := ι) hL
  refine ⟨K, _, Filter.mem_of_superset (Metric.ball_mem_nhds u one_pos) fun v hv => ?_, hK⟩
  have h1 : ∀ i, |v i - u i| < 1 := fun i => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist v u i).trans_lt hv
  have h2 : ∀ i, |u i| ≤ ‖u‖ := fun i => by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm u i
  exact ⟨fun i => by linarith [(abs_lt.1 (h1 i)).1, (abs_le.1 (h2 i)).1],
    fun i => by linarith [(abs_lt.1 (h1 i)).2, (abs_le.1 (h2 i)).2]⟩

/-- For an odd reaction the grid vector field is odd. -/
@[blueprint "claim:lt-grid-field-odd"
  (statement := /-- Let $A$ be a real matrix on a finite grid and let $F$ be odd,
  $F(-x)=-F(x)$ for all real $x$. Then $G(u)=-Au+F(u)$ (\texttt{def:lt-grid-field}) is odd:
  $G(-u)=-G(u)$. -/)]
theorem gridField_neg (A : Matrix ι ι ℝ) (hodd : ∀ x, F (-x) = -F x) (u : ι → ℝ) :
    gridField A F (-u) = -gridField A F u := by
  funext x
  simp only [gridField_apply, Matrix.mulVec_neg, Pi.neg_apply, hodd]
  ring

/-! ### Existence -/

/-- Global existence in a box: let `A` be a grid generator and let `F` be Lipschitz on
`[c₋, c₊]` with `F(c₋) ≥ 0 ≥ F(c₊)`. For every initial state in the box
`{c₋ 𝟏 ≤ u ≤ c₊ 𝟏}` and every `T ≥ 0` the grid equation has a solution on `[0, T]` with values
in the box. -/
@[blueprint "lem:lt-grid-existence"
  (title := /-- Existence of a solution in an invariant box -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}), let $F$ be
  Lipschitz on $[c_-,c_+]$ with
  \[
   F(c_-)\ge0\ge F(c_+),
  \]
  and let $c_-\mathbf 1\le u_0\le c_+\mathbf 1$. For every $T\ge0$ the grid equation
  $u'+Au=F(u)$ has a solution $u$ on $[0,T]$ from $u_0$ (\texttt{def:lt-grid-solution}) with
  $c_-\mathbf 1\le u(t)\le c_+\mathbf 1$ for all $t\in[0,T]$.

  Nothing is assumed on $F$ outside $[c_-,c_+]$. -/)]
theorem exists_isGridSolution_mem_box (hA : IsGridGenerator A) {lo hi : ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F (Icc lo hi)) (hlo : 0 ≤ F lo) (hhi : F hi ≤ 0)
    {u₀ : ι → ℝ} (hu₀ : u₀ ∈ Icc (fun _ : ι => lo) (fun _ => hi)) {T : ℝ} (hT : 0 ≤ T) :
    ∃ u, IsGridSolution A F u₀ T u ∧
      ∀ t ∈ Icc (0 : ℝ) T, u t ∈ Icc (fun _ : ι => lo) (fun _ => hi) := by
  /-- Step 0. If the grid is empty, the space of grid functions is a single point and the
  constant function is a solution. Otherwise $c_-\le c_+$, since the box contains $u_0$. -/
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨fun _ => u₀, ⟨rfl, fun t _ => ?_⟩, fun _ _ => hu₀⟩
    rw [Subsingleton.elim (gridField A F u₀) 0]
    exact hasDerivWithinAt_const t _ u₀
  have hlh : lo ≤ hi := (hu₀.1 (Classical.arbitrary ι)).trans (hu₀.2 (Classical.arbitrary ι))
  /-- Step 1. The field $G(u)=-Au+F(u)$ is Lipschitz on the box
  (\texttt{claim:lt-grid-field-lipschitz}). Composed with the coordinatewise clamp
  $\kappa$ to $[c_-,c_+]$ it is bounded and Lipschitz on the whole space, so the clamped
  equation $\alpha'=G(\kappa(\alpha))$, $\alpha(0)=u_0$, has a solution on $[0,T]$
  (\texttt{lem:tm-ode-exists-clamped}; one application of the Picard--Lindel\"of theorem,
  no continuation step). -/
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_gridField A (ι := ι) hF
  obtain ⟨α, h0, hα⟩ := exists_hasDerivWithinAt_comp_boxClamp hlh hK u₀ hT
  have hc : ∀ t i, boxClamp lo hi (α t) i ∈ Icc lo hi := fun t i =>
    ⟨(boxClamp_mem_Icc hlh (α t)).1 i, (boxClamp_mem_Icc hlh (α t)).2 i⟩
  /-- Step 2 (lower barrier). Put $w=\alpha-c_-\mathbf 1$ and
  $p=\kappa(\alpha)-c_-\mathbf 1$, so that $0\le p_i\le\max\{w_i,0\}$. Since
  $A\mathbf 1=0$, $A\kappa(\alpha)=Ap$, and
  $F(\kappa(\alpha)_i)\ge F(c_-)-L\,p_i\ge-L\,p_i$. Hence
  $w_i'=-(Ap)_i+F(\kappa(\alpha)_i)\ge-(Ap)_i-L\,p_i$, and
  \texttt{lem:lt-grid-positivity-clamp} gives $w\ge0$ on $[0,T]$. -/
  have hlower : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ α t - fun _ => lo := by
    refine hA.nonneg_of_deriv_ge_of_le_posPart (w := fun t => α t - fun _ => lo)
      (w' := fun t => gridField A F (boxClamp lo hi (α t)))
      (p := fun t => boxClamp lo hi (α t) - fun _ => lo) L.coe_nonneg
      (fun t ht => (hα t ht).sub_const _) (fun t _ i => sub_nonneg.2 (hc t i).1)
      (fun t _ i => ?_) (fun t _ i => ?_) (by rw [h0]; exact sub_nonneg.2 hu₀.1)
    · simp only [Pi.sub_apply, boxClamp_apply]
      rcases le_total lo (α t i) with h | h
      · rw [max_eq_left (sub_nonneg.2 h)]
        exact sub_le_sub_right (max_le h (min_le_right _ _)) _
      · rw [max_eq_left ((min_le_right _ _).trans h), sub_self]
        exact le_max_right _ _
    · rw [Matrix.mulVec_sub, hA.mulVec_const, sub_zero, gridField_apply, Pi.sub_apply]
      have h1 := hF.dist_le_mul _ (hc t i) _ (left_mem_Icc.2 hlh)
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hc t i).1)] at h1
      linarith [(abs_le.1 h1).1]
  /-- Step 3 (upper barrier). Put $w=c_+\mathbf 1-\alpha$ and
  $p=c_+\mathbf 1-\kappa(\alpha)$, so that again $0\le p_i\le\max\{w_i,0\}$. Now
  $A\kappa(\alpha)=-Ap$ and $-F(\kappa(\alpha)_i)\ge-F(c_+)-L\,p_i\ge-L\,p_i$, so
  $w_i'=(A\kappa(\alpha))_i-F(\kappa(\alpha)_i)\ge-(Ap)_i-L\,p_i$ and $w\ge0$ on $[0,T]$. -/
  have hupper : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ (fun _ => hi) - α t := by
    refine hA.nonneg_of_deriv_ge_of_le_posPart (w := fun t => (fun _ => hi) - α t)
      (w' := fun t => -gridField A F (boxClamp lo hi (α t)))
      (p := fun t => (fun _ => hi) - boxClamp lo hi (α t)) L.coe_nonneg
      (fun t ht => (hα t ht).const_sub _) (fun t _ i => sub_nonneg.2 (hc t i).2)
      (fun t _ i => ?_) (fun t _ i => ?_) (by rw [h0]; exact sub_nonneg.2 hu₀.2)
    · simp only [Pi.sub_apply, boxClamp_apply]
      rcases le_total (α t i) hi with h | h
      · rw [max_eq_left (sub_nonneg.2 h), min_eq_right h]
        exact sub_le_sub_left (le_max_right _ _) _
      · rw [min_eq_left h, max_eq_right hlh, sub_self]
        exact le_max_right _ _
    · simp only [Matrix.mulVec_sub, hA.mulVec_const, Pi.neg_apply, gridField_apply,
        Pi.sub_apply, Pi.zero_apply]
      have h1 := hF.dist_le_mul _ (hc t i) _ (right_mem_Icc.2 hlh)
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (boxClamp lo hi (α t) i),
        abs_of_nonneg (sub_nonneg.2 (hc t i).2)] at h1
      linarith [(abs_le.1 h1).2]
  /-- Step 4. So $\alpha(t)$ lies in the box for $t\in[0,T]$, where the clamp is the
  identity: $\alpha$ solves $\alpha'=G(\alpha)$ on $[0,T]$. -/
  have hmem : ∀ t ∈ Icc (0 : ℝ) T, α t ∈ Icc (fun _ : ι => lo) (fun _ => hi) := fun t ht =>
    ⟨sub_nonneg.1 (hlower t ht), sub_nonneg.1 (hupper t ht)⟩
  exact ⟨α, ⟨h0, fun t ht => boxClamp_of_mem (hmem t ht) ▸ hα t ht⟩, hmem⟩

/-! ### Uniqueness and the flow -/

/-- Uniqueness: for a locally Lipschitz reaction two solutions of the grid equation on
`[0, T]` from the same initial state agree on `[0, T]`. No bound on the solutions and no
condition on the matrix is assumed. -/
@[blueprint "lem:lt-grid-uniqueness"
  (title := /-- Uniqueness of the solution -/)
  (statement := /-- Let $A$ be a real matrix on a finite grid and let $F$ be locally
  Lipschitz on $\mathbb R$. If $u$ and $v$ are solutions on $[0,T]$ from the same $u_0$ of
  the grid equation $u'+Au=F(u)$ (\texttt{def:lt-grid-solution}), then $u(t)=v(t)$ for all
  $t\in[0,T]$. -/)]
theorem IsGridSolution.eqOn (hF : LocallyLipschitz F) {u₀ : ι → ℝ} {T : ℝ} {u v : ℝ → ι → ℝ}
    (hu : IsGridSolution A F u₀ T u) (hv : IsGridSolution A F u₀ T v) :
    EqOn u v (Icc 0 T) := by
  /-- The field $G(u)=-Au+F(u)$ is locally Lipschitz
  (\texttt{claim:lt-grid-field-locally-lipschitz}); the two solutions are continuous on
  $[0,T]$, hence stay in a compact set on which $G$ is Lipschitz, and Gr\"onwall's
  inequality applies (\texttt{lem:tm-ode-unique}). -/
  exact eqOn_Icc_of_hasDerivWithinAt_of_locallyLipschitz (locallyLipschitz_gridField A hF)
    hu.2 hv.2 (hu.1.trans hv.1.symm)

/-- A solution on `[0, T]` is a solution on `[0, T']` for `T' ≤ T`. -/
@[blueprint "claim:lt-grid-sol-restrict"
  (statement := /-- If $u$ is a solution on $[0,T]$ from $u_0$ of the grid equation
  (\texttt{def:lt-grid-solution}) and $T'\le T$, then $u$ is a solution on $[0,T']$ from
  $u_0$. -/)]
theorem IsGridSolution.of_le {u₀ : ι → ℝ} {T T' : ℝ} {u : ℝ → ι → ℝ}
    (hu : IsGridSolution A F u₀ T u) (hT : T' ≤ T) : IsGridSolution A F u₀ T' u :=
  ⟨hu.1, hasDerivWithinAt_Icc_of_le hT hu.2⟩

/-- For a locally Lipschitz reaction, the flow at any time `t ∈ [0, T]` is the value at `t`
of any solution on `[0, T]`. -/
@[blueprint "lem:lt-grid-flow-eq"
  (title := /-- The flow is the value of any solution -/)
  (statement := /-- Let $A$ be a real matrix on a finite grid, $F$ locally Lipschitz, and
  let $u$ be a solution on $[0,T]$ from $u_0$ of the grid equation
  (\texttt{def:lt-grid-solution}). Then the flow (\texttt{def:lt-grid-flow}) satisfies
  \[
   \Phi_t(u_0)=u(t)\qquad(t\in[0,T]).
  \]
  -/)]
theorem gridFlow_eq (hF : LocallyLipschitz F) {u₀ : ι → ℝ} {T : ℝ} {u : ℝ → ι → ℝ}
    (hu : IsGridSolution A F u₀ T u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    gridFlow A F t u₀ = u t := by
  /-- The restriction of $u$ is a solution on $[0,t]$
  (\texttt{claim:lt-grid-sol-restrict}), so a solution on $[0,t]$ exists and
  $\Phi_t(u_0)$ is the value at $t$ of one of them, which agrees with $u$ on $[0,t]$ by
  uniqueness (\texttt{lem:lt-grid-uniqueness}). -/
  have hu' := hu.of_le ht.2
  obtain ⟨v, hv, hv'⟩ := gridFlow_spec ⟨u, hu'⟩
  rw [hv']
  exact hv.eqOn hF hu' ⟨ht.1, le_rfl⟩

/-- At time `0` the flow is the identity, for every matrix and every reaction. -/
@[blueprint "claim:lt-grid-flow-zero"
  (statement := /-- For every real matrix $A$ on a finite grid, every
  $F:\mathbb R\to\mathbb R$ and every grid function $u_0$, $\Phi_0(u_0)=u_0$
  (\texttt{def:lt-grid-flow}). -/)]
theorem gridFlow_zero (A : Matrix ι ι ℝ) (F : ℝ → ℝ) (u₀ : ι → ℝ) :
    gridFlow A F 0 u₀ = u₀ := by
  /-- If there is a solution on $[0,0]$ from $u_0$, the flow is its value at $0$, which is
  $u_0$; otherwise the flow is $u_0$ by convention. -/
  by_cases h : ∃ u, IsGridSolution A F u₀ 0 u
  · obtain ⟨u, hu, hu'⟩ := gridFlow_spec h
    rw [hu', hu.1]
  · exact gridFlow_of_not_exists h

/-! ### Solutions in a box with inward reaction at its ends -/

/-- Global existence, with the flow: let `A` be a grid generator, `F` locally Lipschitz and
`F(c₋) ≥ 0 ≥ F(c₊)`. Every initial state in the box `{c₋ 𝟏 ≤ u ≤ c₊ 𝟏}` has, for every
`T ≥ 0`, a solution on `[0, T]` that stays in the box, and the flow at each `t ∈ [0, T]` is
its value at `t`. -/
@[blueprint "lem:lt-grid-flow-solution"
  (title := /-- The flow in an invariant box -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}), $F$
  locally Lipschitz, $F(c_-)\ge0\ge F(c_+)$, $c_-\mathbf 1\le u_0\le c_+\mathbf 1$ and
  $T\ge0$. Then there is a solution $u$ on $[0,T]$ from $u_0$ of the grid equation
  (\texttt{def:lt-grid-solution}) with
  \[
   c_-\mathbf 1\le u(t)\le c_+\mathbf 1,\qquad \Phi_t(u_0)=u(t)\qquad(t\in[0,T]).
  \]
  -/)]
theorem exists_isGridSolution_gridFlow (hA : IsGridGenerator A) (hF : LocallyLipschitz F)
    {lo hi : ℝ} (hlo : 0 ≤ F lo) (hhi : F hi ≤ 0) {u₀ : ι → ℝ}
    (hu₀ : u₀ ∈ Icc (fun _ : ι => lo) (fun _ => hi)) {T : ℝ} (hT : 0 ≤ T) :
    ∃ u, IsGridSolution A F u₀ T u ∧
      (∀ t ∈ Icc (0 : ℝ) T, u t ∈ Icc (fun _ : ι => lo) (fun _ => hi)) ∧
      ∀ t ∈ Icc (0 : ℝ) T, gridFlow A F t u₀ = u t := by
  /-- A locally Lipschitz function is Lipschitz on the compact interval $[c_-,c_+]$, so
  \texttt{lem:lt-grid-existence} gives a solution in the box; the flow is its value by
  \texttt{lem:lt-grid-flow-eq}. -/
  obtain ⟨L, hL⟩ := (hF.locallyLipschitzOn (s := Icc lo hi)).exists_lipschitzOnWith_of_compact
    isCompact_Icc
  obtain ⟨u, hu, hub⟩ := exists_isGridSolution_mem_box hA hL hlo hhi hu₀ hT
  exact ⟨u, hu, hub, fun t ht => gridFlow_eq hF hu ht⟩

/-- Invariance of a box: if `F(c₋) ≥ 0 ≥ F(c₊)`, the flow maps the box
`{c₋ 𝟏 ≤ u ≤ c₊ 𝟏}` into itself. -/
@[blueprint "lem:lt-grid-flow-box"
  (title := /-- Invariance of a box -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}), $F$
  locally Lipschitz and $F(c_-)\ge0\ge F(c_+)$. For every $T\ge0$ the flow $\Phi_T$
  (\texttt{def:lt-grid-flow}) maps the box $\{c_-\mathbf 1\le u\le c_+\mathbf 1\}$ into
  itself. With $c_\pm=\pm R_{\rm in}$ this is the invariance of $U_0$, and with
  $[c_-,c_+]=[a,b]$ the invariance of $\mathcal C$, in \texttt{prop:rd-true}. -/)]
theorem gridFlow_mem_box (hA : IsGridGenerator A) (hF : LocallyLipschitz F) {lo hi : ℝ}
    (hlo : 0 ≤ F lo) (hhi : F hi ≤ 0) {T : ℝ} (hT : 0 ≤ T) :
    MapsTo (gridFlow A F T) (Icc (fun _ : ι => lo) (fun _ => hi))
      (Icc (fun _ : ι => lo) (fun _ => hi)) := by
  /-- By \texttt{lem:lt-grid-flow-solution}, $\Phi_T(u_0)=u(T)$ for a solution $u$ with
  values in the box. -/
  intro u₀ hu₀
  obtain ⟨u, -, hub, huf⟩ := exists_isGridSolution_gridFlow hA hF hlo hhi hu₀ hT
  rw [huf T ⟨hT, le_rfl⟩]
  exact hub T ⟨hT, le_rfl⟩

/-! ### Comparison -/

/-- The comparison principle: two solutions of the grid equation with values in a box on
which the reaction is Lipschitz keep the order of their initial states. -/
@[blueprint "lem:lt-grid-comparison"
  (title := /-- The comparison principle -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}) and let
  $F$ be Lipschitz on $[c_-,c_+]$. Let $u$ and $v$ be solutions on $[0,T]$ of the grid
  equation from $u_0$ and $v_0$ (\texttt{def:lt-grid-solution}) with values in the box
  $\{c_-\mathbf 1\le w\le c_+\mathbf 1\}$ for $t\in[0,T]$. If $u_0\le v_0$, then
  \[
   u(t)\le v(t)\qquad(t\in[0,T]).
  \]
  -/)]
theorem IsGridSolution.le_of_le (hA : IsGridGenerator A) {lo hi : ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F (Icc lo hi)) {u₀ v₀ : ι → ℝ} {T : ℝ} {u v : ℝ → ι → ℝ}
    (hu : IsGridSolution A F u₀ T u) (hv : IsGridSolution A F v₀ T v)
    (hub : ∀ t ∈ Icc (0 : ℝ) T, u t ∈ Icc (fun _ : ι => lo) (fun _ => hi))
    (hvb : ∀ t ∈ Icc (0 : ℝ) T, v t ∈ Icc (fun _ : ι => lo) (fun _ => hi)) (h : u₀ ≤ v₀) :
    ∀ t ∈ Icc (0 : ℝ) T, u t ≤ v t := by
  intro t ht
  have h0 : 0 ≤ v 0 - u 0 := by
    rw [hu.1, hv.1]
    exact sub_nonneg.2 h
  /-- The difference $w=v-u$ satisfies $w(0)\ge0$ and
  $w_i'=-(Aw)_i+F(v_i)-F(u_i)\ge-(Aw)_i-L\,|w_i|$, because $u_i,v_i\in[c_-,c_+]$ and $F$
  is $L$-Lipschitz there. By \texttt{lem:lt-grid-positivity}, $w\ge0$ on $[0,T]$. -/
  have key := hA.nonneg_of_deriv_ge (w := fun t => v t - u t)
    (w' := fun t => gridField A F (v t) - gridField A F (u t)) L.coe_nonneg
    (fun t ht => (hv.2 t ht).fun_sub (hu.2 t ht)) (fun t ht i => ?_) h0 t ht
  · exact sub_nonneg.1 key
  simp only [Pi.sub_apply, gridField_apply, Matrix.mulVec_sub]
  have h1 := hF.dist_le_mul _ ⟨(hvb t ht).1 i, (hvb t ht).2 i⟩ _ ⟨(hub t ht).1 i, (hub t ht).2 i⟩
  rw [Real.dist_eq, Real.dist_eq] at h1
  linarith [(abs_le.1 h1).1]

/-- Order preservation: if `F(c₋) ≥ 0 ≥ F(c₊)`, the flow is monotone on the box
`{c₋ 𝟏 ≤ u ≤ c₊ 𝟏}`. -/
@[blueprint "lem:lt-grid-flow-monotone"
  (title := /-- The flow preserves order -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}), $F$
  locally Lipschitz and $F(c_-)\ge0\ge F(c_+)$. For every $T\ge0$ the flow $\Phi_T$
  (\texttt{def:lt-grid-flow}) preserves order on the box
  $\{c_-\mathbf 1\le u\le c_+\mathbf 1\}$: if $u_0\le v_0$ lie in the box, then
  $\Phi_T(u_0)\le\Phi_T(v_0)$. -/)]
theorem gridFlow_monotoneOn (hA : IsGridGenerator A) (hF : LocallyLipschitz F) {lo hi : ℝ}
    (hlo : 0 ≤ F lo) (hhi : F hi ≤ 0) {T : ℝ} (hT : 0 ≤ T) :
    MonotoneOn (gridFlow A F T) (Icc (fun _ : ι => lo) (fun _ => hi)) := by
  /-- The flows of $u_0$ and $v_0$ are the values at $T$ of solutions with values in the
  box (\texttt{lem:lt-grid-flow-solution}), on which $F$ is Lipschitz; apply the comparison
  principle \texttt{lem:lt-grid-comparison}. -/
  intro u₀ hu₀ v₀ hv₀ huv
  obtain ⟨L, hL⟩ := (hF.locallyLipschitzOn (s := Icc lo hi)).exists_lipschitzOnWith_of_compact
    isCompact_Icc
  obtain ⟨u, hu, hub, huf⟩ := exists_isGridSolution_gridFlow hA hF hlo hhi hu₀ hT
  obtain ⟨v, hv, hvb, hvf⟩ := exists_isGridSolution_gridFlow hA hF hlo hhi hv₀ hT
  rw [huf T ⟨hT, le_rfl⟩, hvf T ⟨hT, le_rfl⟩]
  exact hu.le_of_le hA hL hv hub hvb huv T ⟨hT, le_rfl⟩

/-- Comparison with the two constant corners: for `c₋ ≤ a ≤ b ≤ c₊` and
`a 𝟏 ≤ u₀ ≤ b 𝟏`, the flow of `u₀` lies between the flows of the constants `a 𝟏` and `b 𝟏`. -/
@[blueprint "claim:lt-grid-flow-compare-const"
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}), $F$
  locally Lipschitz, $F(c_-)\ge0\ge F(c_+)$ and $c_-\le a\le b\le c_+$. For $T\ge0$ and
  $a\mathbf 1\le u_0\le b\mathbf 1$,
  \[
   \Phi_T(a\mathbf 1)\le\Phi_T(u_0)\le\Phi_T(b\mathbf 1).
  \]
  -/)]
theorem gridFlow_mem_Icc_scalar (hA : IsGridGenerator A) (hF : LocallyLipschitz F) {lo hi : ℝ}
    (hlo : 0 ≤ F lo) (hhi : F hi ≤ 0) {a b : ℝ} (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ hi)
    {T : ℝ} (hT : 0 ≤ T) {u₀ : ι → ℝ} (hu₀ : u₀ ∈ Icc (fun _ : ι => a) (fun _ => b)) :
    gridFlow A F T u₀ ∈ Icc (gridFlow A F T fun _ : ι => a) (gridFlow A F T fun _ => b) := by
  /-- The three states $a\mathbf 1\le u_0\le b\mathbf 1$ lie in the box
  $\{c_-\mathbf 1\le u\le c_+\mathbf 1\}$, on which the flow preserves order
  (\texttt{lem:lt-grid-flow-monotone}). -/
  have hmono := gridFlow_monotoneOn hA hF hlo hhi hT
  have hca : (fun _ : ι => a) ∈ Icc (fun _ : ι => lo) (fun _ => hi) :=
    ⟨fun _ => ha, fun _ => hab.trans hb⟩
  have hcb : (fun _ : ι => b) ∈ Icc (fun _ : ι => lo) (fun _ => hi) :=
    ⟨fun _ => ha.trans hab, fun _ => hb⟩
  have hu : u₀ ∈ Icc (fun _ : ι => lo) (fun _ => hi) :=
    ⟨fun i => ha.trans (hu₀.1 i), fun i => (hu₀.2 i).trans hb⟩
  exact ⟨hmono hca hu hu₀.1, hmono hu hcb hu₀.2⟩

/-! ### Oddness -/

/-- For an odd reaction, the negative of a solution is a solution from the negative initial
state. -/
@[blueprint "claim:lt-grid-sol-odd"
  (statement := /-- Let $A$ be a real matrix on a finite grid and let $F$ be odd. If $u$ is
  a solution on $[0,T]$ from $u_0$ of the grid equation (\texttt{def:lt-grid-solution}), then
  $-u$ is a solution on $[0,T]$ from $-u_0$. -/)]
theorem IsGridSolution.neg (hodd : ∀ x, F (-x) = -F x) {u₀ : ι → ℝ} {T : ℝ} {u : ℝ → ι → ℝ}
    (hu : IsGridSolution A F u₀ T u) : IsGridSolution A F (-u₀) T (fun t => -u t) := by
  /-- $(-u)'=-G(u)=G(-u)$ by \texttt{claim:lt-grid-field-odd}. -/
  refine ⟨congrArg Neg.neg hu.1, fun t ht => ?_⟩
  rw [gridField_neg A hodd]
  exact (hu.2 t ht).fun_neg

/-- Oddness of the flow: for an odd, locally Lipschitz reaction and `T ≥ 0`,
`Φ_T(-u₀) = -Φ_T(u₀)` for every grid function `u₀`, whether or not a solution exists. -/
@[blueprint "lem:lt-grid-flow-odd"
  (title := /-- The flow of an odd reaction is odd -/)
  (statement := /-- Let $A$ be a real matrix on a finite grid, let $F$ be locally Lipschitz
  and odd, $F(-x)=-F(x)$, and let $T\ge0$. Then for every grid function $u_0$
  \[
   \Phi_T(-u_0)=-\Phi_T(u_0)
  \]
  (\texttt{def:lt-grid-flow}).

  \emph{Formalization.} No existence of a solution is assumed: if there is no solution on
  $[0,T]$ from $u_0$ there is none from $-u_0$, and both sides are $-u_0$ by the convention
  of \texttt{def:lt-grid-flow}. The condition $T\ge0$ is needed, since for $T<0$ the flow is
  an unspecified grid function. -/)]
theorem gridFlow_neg (hF : LocallyLipschitz F) (hodd : ∀ x, F (-x) = -F x) {T : ℝ} (hT : 0 ≤ T)
    (u₀ : ι → ℝ) : gridFlow A F T (-u₀) = -gridFlow A F T u₀ := by
  by_cases h : ∃ u, IsGridSolution A F u₀ T u
  · /-- Case 1: there is a solution $u$ from $u_0$. Then $-u$ is a solution from $-u_0$
    (\texttt{claim:lt-grid-sol-odd}), and the flows are the values at $T$
    (\texttt{lem:lt-grid-flow-eq}). -/
    obtain ⟨u, hu⟩ := h
    rw [gridFlow_eq hF hu ⟨hT, le_rfl⟩, gridFlow_eq hF (hu.neg hodd) ⟨hT, le_rfl⟩]
  · /-- Case 2: there is no solution from $u_0$. Then there is none from $-u_0$ (its
    negative would be a solution from $u_0$), and both flows are the initial states. -/
    have h' : ¬∃ u, IsGridSolution A F (-u₀) T u := by
      rintro ⟨u, hu⟩
      exact h ⟨_, by simpa using hu.neg hodd⟩
    rw [gridFlow_of_not_exists h, gridFlow_of_not_exists h']

/-! ### The semigroup property -/

/-- The semigroup property along a solution: if a solution on `[0, s + t]` from `u₀` exists,
then `Φ_{s+t}(u₀) = Φ_t(Φ_s(u₀))`. -/
@[blueprint "claim:lt-grid-flow-add-sol"
  (statement := /-- Let $A$ be a real matrix on a finite grid, $F$ locally Lipschitz,
  $s,t\ge0$, and suppose the grid equation has a solution on $[0,s+t]$ from $u_0$
  (\texttt{def:lt-grid-solution}). Then $\Phi_{s+t}(u_0)=\Phi_t(\Phi_s(u_0))$
  (\texttt{def:lt-grid-flow}). -/)]
theorem IsGridSolution.gridFlow_add (hF : LocallyLipschitz F) {u₀ : ι → ℝ} {s t : ℝ}
    {u : ℝ → ι → ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : IsGridSolution A F u₀ (s + t) u) :
    gridFlow A F (s + t) u₀ = gridFlow A F t (gridFlow A F s u₀) := by
  /-- Let $u$ be the solution. Then $\Phi_{s+t}(u_0)=u(s+t)$ and $\Phi_s(u_0)=u(s)$
  (\texttt{lem:lt-grid-flow-eq}), and $r\mapsto u(s+r)$ is a solution on $[0,t]$ from
  $u(s)$ (\texttt{lem:tm-ode-shift}), so $\Phi_t(u(s))=u(s+t)$. -/
  have hshift : IsGridSolution A F (u s) t (fun r => u (s + r)) :=
    ⟨by simp, hasDerivWithinAt_Icc_comp_const_add hs hu.2⟩
  rw [gridFlow_eq hF hu ⟨by linarith, le_rfl⟩, gridFlow_eq hF hu ⟨hs, by linarith⟩,
    gridFlow_eq hF hshift ⟨ht, le_rfl⟩]

/-- The semigroup property of the flow on a box with inward reaction at its ends. -/
@[blueprint "lem:lt-grid-flow-add"
  (title := /-- The semigroup property -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}), $F$
  locally Lipschitz and $F(c_-)\ge0\ge F(c_+)$. For $s,t\ge0$ and
  $c_-\mathbf 1\le u_0\le c_+\mathbf 1$,
  \[
   \Phi_{s+t}(u_0)=\Phi_t(\Phi_s(u_0))
  \]
  (\texttt{def:lt-grid-flow}). -/)]
theorem gridFlow_add (hA : IsGridGenerator A) (hF : LocallyLipschitz F) {lo hi : ℝ}
    (hlo : 0 ≤ F lo) (hhi : F hi ≤ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {u₀ : ι → ℝ}
    (hu₀ : u₀ ∈ Icc (fun _ : ι => lo) (fun _ => hi)) :
    gridFlow A F (s + t) u₀ = gridFlow A F t (gridFlow A F s u₀) := by
  /-- A solution on $[0,s+t]$ exists (\texttt{lem:lt-grid-flow-solution}); apply
  \texttt{claim:lt-grid-flow-add-sol}. -/
  obtain ⟨u, hu, -, -⟩ := exists_isGridSolution_gridFlow hA hF hlo hhi hu₀ (add_nonneg hs ht)
  exact hu.gridFlow_add hF hs ht

/-- The iterates of the time-`T` map are the flow at the times `J T`: the rollout states
`u_J = Φ_T^J(u₀)` are the values `u(J T)` of the solution. -/
@[blueprint "lem:lt-grid-flow-iterate"
  (title := /-- Iterates of the time map -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}), $F$
  locally Lipschitz, $F(c_-)\ge0\ge F(c_+)$ and $T\ge0$. For
  $c_-\mathbf 1\le u_0\le c_+\mathbf 1$ and every integer $J\ge0$,
  \[
   \Phi_T^{\,J}(u_0)=\Phi_{JT}(u_0)=u(JT;u_0),
  \]
  the value at time $JT$ of the solution from $u_0$. -/)]
theorem gridFlow_iterate (hA : IsGridGenerator A) (hF : LocallyLipschitz F) {lo hi : ℝ}
    (hlo : 0 ≤ F lo) (hhi : F hi ≤ 0) {T : ℝ} (hT : 0 ≤ T) {u₀ : ι → ℝ}
    (hu₀ : u₀ ∈ Icc (fun _ : ι => lo) (fun _ => hi)) (J : ℕ) :
    (gridFlow A F T)^[J] u₀ = gridFlow A F (J * T) u₀ := by
  /-- Induction on $J$ with $\Phi_0=\mathrm{id}$ (\texttt{claim:lt-grid-flow-zero}) and
  $\Phi_{JT+T}=\Phi_T\circ\Phi_{JT}$ on the box (\texttt{lem:lt-grid-flow-add}). -/
  induction J with
  | zero => simp [gridFlow_zero]
  | succ J ih =>
    rw [Function.iterate_succ_apply', ih, ← gridFlow_add hA hF hlo hhi
      (mul_nonneg (Nat.cast_nonneg J) hT) hT hu₀]
    congr 1
    push_cast
    ring

/-! ### Constant states and the scalar equation -/

/-- A solution of the scalar equation `y' = F(y)` gives a spatially constant solution of the
grid equation. -/
@[blueprint "claim:lt-grid-sol-const"
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}) and let
  $y:\mathbb R\to\mathbb R$ satisfy $y'(t)=F(y(t))$ for $t\in[0,T]$ (derivative relative to
  $[0,T]$). Then $u(t)=y(t)\mathbf 1$ is a solution on $[0,T]$ from $y(0)\mathbf 1$ of the
  grid equation (\texttt{def:lt-grid-solution}). -/)]
theorem isGridSolution_const (hA : IsGridGenerator A) {y : ℝ → ℝ} {T : ℝ}
    (hy : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t) :
    IsGridSolution A F (fun _ => y 0) T (fun t _ => y t) := by
  /-- $A(y\mathbf 1)=0$ (\texttt{claim:lt-grid-gen-const}), so
  $G(y\mathbf 1)=F(y)\mathbf 1=(y\mathbf 1)'$. -/
  refine ⟨rfl, fun t ht => ?_⟩
  have e : gridField A F (fun _ => y t) = fun _ => F (y t) := by
    funext i
    rw [gridField_apply, hA.mulVec_const]
    simp
  rw [e]
  exact hasDerivWithinAt_pi.2 fun _ => hy t ht

/-- Constants follow the scalar equation: if `y' = F(y)` on `[0, T]`, the flow maps the
constant state `y(0) 𝟏` to `y(T) 𝟏`. -/
@[blueprint "lem:lt-grid-flow-const"
  (title := /-- Constant states follow the scalar equation -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}), $F$
  locally Lipschitz, $T\ge0$, and let $y:\mathbb R\to\mathbb R$ satisfy $y'(t)=F(y(t))$ for
  $t\in[0,T]$ (derivative relative to $[0,T]$). Then
  \[
   \Phi_T(y(0)\mathbf 1)=y(T)\mathbf 1
  \]
  (\texttt{def:lt-grid-flow}). -/)]
theorem gridFlow_const (hA : IsGridGenerator A) (hF : LocallyLipschitz F) {y : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hy : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t) :
    gridFlow A F T (fun _ => y 0) = fun _ => y T := by
  /-- $y\mathbf 1$ is a solution (\texttt{claim:lt-grid-sol-const}); the flow is its value
  at $T$ (\texttt{lem:lt-grid-flow-eq}). -/
  exact gridFlow_eq hF (isGridSolution_const hA hy) ⟨hT, le_rfl⟩

/-- A constant state at a zero of the reaction is an equilibrium of the flow. -/
@[blueprint "claim:lt-grid-flow-equilibrium"
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}), $F$
  locally Lipschitz, $F(z)=0$ and $T\ge0$. Then $u_\ast=z\mathbf 1$ is a fixed point of the
  flow: $\Phi_T(z\mathbf 1)=z\mathbf 1$ (\texttt{def:lt-grid-flow}). -/)]
theorem gridFlow_const_of_eq_zero (hA : IsGridGenerator A) (hF : LocallyLipschitz F) {z : ℝ}
    (hz : F z = 0) {T : ℝ} (hT : 0 ≤ T) : gridFlow A F T (fun _ => z) = fun _ => z := by
  /-- The constant function $y\equiv z$ solves $y'=F(y)=0$; apply
  \texttt{lem:lt-grid-flow-const}. -/
  exact gridFlow_const hA hF (y := fun _ => z) hT fun t _ => by
    rw [hz]
    exact hasDerivWithinAt_const t _ z

/-- The scalar flow is the value of any solution of the scalar equation. -/
@[blueprint "claim:lt-scalar-flow-eq"
  (statement := /-- Let $F$ be locally Lipschitz and let $y:\mathbb R\to\mathbb R$ satisfy
  $y'(t)=F(y(t))$ for $t\in[0,T]$ (derivative relative to $[0,T]$). Then the scalar flow
  (\texttt{def:lt-scalar-flow}) satisfies $Y_t(y(0))=y(t)$ for $t\in[0,T]$. -/)]
theorem scalarFlow_eq (hF : LocallyLipschitz F) {y : ℝ → ℝ} {T : ℝ}
    (hy : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) : scalarFlow F t (y 0) = y t :=
  congrFun (gridFlow_const (A := (0 : Matrix Unit Unit ℝ)) isGridGenerator_zero hF ht.1
    (hasDerivWithinAt_Icc_of_le ht.2 hy)) ()

/-- Global existence for the scalar equation in an interval with inward reaction at its
ends, with the scalar flow. -/
@[blueprint "lem:lt-scalar-flow-solution"
  (title := /-- The scalar flow in an invariant interval -/)
  (statement := /-- Let $F$ be locally Lipschitz, $F(c_-)\ge0\ge F(c_+)$, $c\in[c_-,c_+]$
  and $T\ge0$. There is $y:\mathbb R\to\mathbb R$ with $y(0)=c$,
  \[
   y'(t)=F(y(t)),\qquad y(t)\in[c_-,c_+],\qquad Y_t(c)=y(t)\qquad(t\in[0,T]),
  \]
  the derivative being taken relative to $[0,T]$ and $Y_t$ being the scalar flow
  (\texttt{def:lt-scalar-flow}). So $Y_t(c)$ is the value at time $t$ of the solution of
  $y'=F(y)$ from $c$, as in the draft. -/)]
theorem exists_hasDerivWithinAt_scalarFlow (hF : LocallyLipschitz F) {lo hi : ℝ}
    (hlo : 0 ≤ F lo) (hhi : F hi ≤ 0) {c : ℝ} (hc : c ∈ Icc lo hi) {T : ℝ} (hT : 0 ≤ T) :
    ∃ y : ℝ → ℝ, y 0 = c ∧
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, y t ∈ Icc lo hi) ∧
      ∀ t ∈ Icc (0 : ℝ) T, scalarFlow F t c = y t := by
  /-- This is \texttt{lem:lt-grid-flow-solution} on the grid with one point and $A=0$,
  which is a grid generator; the single component of the solution is $y$. -/
  obtain ⟨u, hu, hub, huf⟩ := exists_isGridSolution_gridFlow (A := (0 : Matrix Unit Unit ℝ))
    isGridGenerator_zero hF hlo hhi (u₀ := fun _ => c) ⟨fun _ => hc.1, fun _ => hc.2⟩ hT
  refine ⟨fun t => u t (), congrFun hu.1 (), fun t ht => ?_,
    fun t ht => ⟨(hub t ht).1 (), (hub t ht).2 ()⟩, fun t ht => congrFun (huf t ht) ()⟩
  have h := hasDerivWithinAt_pi.1 (hu.2 t ht) ()
  simpa [gridField_apply] using h

/-- Constants follow the scalar flow: `Φ_T(c 𝟏) = Y_T(c) 𝟏` for `c` in an interval with
inward reaction at its ends. -/
@[blueprint "lem:lt-grid-flow-const-scalar"
  (title := /-- Constant states follow the scalar flow -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}), $F$
  locally Lipschitz, $F(c_-)\ge0\ge F(c_+)$, $c\in[c_-,c_+]$ and $T\ge0$. Then
  \[
   \Phi_T(c\mathbf 1)=Y_T(c)\mathbf 1 ,
  \]
  with the scalar flow $Y_T$ of $y'=F(y)$ (\texttt{def:lt-scalar-flow}). In particular the
  bounds of \texttt{eq:rd-compare} are attained by the constant inputs. -/)]
theorem gridFlow_const_scalarFlow (hA : IsGridGenerator A) (hF : LocallyLipschitz F)
    {lo hi : ℝ} (hlo : 0 ≤ F lo) (hhi : F hi ≤ 0) {c : ℝ} (hc : c ∈ Icc lo hi) {T : ℝ}
    (hT : 0 ≤ T) : gridFlow A F T (fun _ : ι => c) = fun _ => scalarFlow F T c := by
  /-- Take the scalar solution $y$ from $c$ (\texttt{lem:lt-scalar-flow-solution}), for
  which $Y_T(c)=y(T)$, and apply \texttt{lem:lt-grid-flow-const}. -/
  obtain ⟨y, hy0, hy, -, hyf⟩ := exists_hasDerivWithinAt_scalarFlow hF hlo hhi hc hT
  rw [hyf T ⟨hT, le_rfl⟩, ← hy0]
  exact gridFlow_const hA hF hT hy

/-- At time `0` the scalar flow is the identity. -/
@[blueprint "claim:lt-scalar-flow-zero"
  (statement := /-- For every $F:\mathbb R\to\mathbb R$ and every real $c$, $Y_0(c)=c$
  (\texttt{def:lt-scalar-flow}). -/)]
theorem scalarFlow_zero (F : ℝ → ℝ) (c : ℝ) : scalarFlow F 0 c = c :=
  congrFun (gridFlow_zero (0 : Matrix Unit Unit ℝ) F fun _ => c) ()

/-- A zero of the reaction is a fixed point of the scalar flow. -/
@[blueprint "claim:lt-scalar-flow-equilibrium"
  (statement := /-- Let $F$ be locally Lipschitz, $F(z)=0$ and $T\ge0$. Then $Y_T(z)=z$
  (\texttt{def:lt-scalar-flow}). -/)]
theorem scalarFlow_of_eq_zero (hF : LocallyLipschitz F) {z : ℝ} (hz : F z = 0) {T : ℝ}
    (hT : 0 ≤ T) : scalarFlow F T z = z :=
  congrFun (gridFlow_const_of_eq_zero (A := (0 : Matrix Unit Unit ℝ)) isGridGenerator_zero hF hz
    hT) ()

/-- The scalar flow maps an interval with inward reaction at its ends into itself. -/
@[blueprint "claim:lt-scalar-flow-box"
  (statement := /-- Let $F$ be locally Lipschitz, $F(c_-)\ge0\ge F(c_+)$ and $T\ge0$. Then
  $Y_T$ (\texttt{def:lt-scalar-flow}) maps $[c_-,c_+]$ into itself. -/)]
theorem scalarFlow_mem_Icc (hF : LocallyLipschitz F) {lo hi : ℝ} (hlo : 0 ≤ F lo)
    (hhi : F hi ≤ 0) {T : ℝ} (hT : 0 ≤ T) :
    MapsTo (scalarFlow F T) (Icc lo hi) (Icc lo hi) := by
  /-- $Y_T(c)=y(T)$ for a solution $y$ with values in $[c_-,c_+]$
  (\texttt{lem:lt-scalar-flow-solution}). -/
  intro c hc
  obtain ⟨y, -, -, hyb, hyf⟩ := exists_hasDerivWithinAt_scalarFlow hF hlo hhi hc hT
  rw [hyf T ⟨hT, le_rfl⟩]
  exact hyb T ⟨hT, le_rfl⟩

/-- The scalar flow is nondecreasing on an interval with inward reaction at its ends. -/
@[blueprint "claim:lt-scalar-flow-monotone"
  (statement := /-- Let $F$ be locally Lipschitz, $F(c_-)\ge0\ge F(c_+)$ and $T\ge0$. Then
  $Y_T$ (\texttt{def:lt-scalar-flow}) is nondecreasing on $[c_-,c_+]$. -/)]
theorem scalarFlow_monotoneOn (hF : LocallyLipschitz F) {lo hi : ℝ} (hlo : 0 ≤ F lo)
    (hhi : F hi ≤ 0) {T : ℝ} (hT : 0 ≤ T) : MonotoneOn (scalarFlow F T) (Icc lo hi) :=
  fun c hc c' hc' hcc' =>
    gridFlow_monotoneOn (A := (0 : Matrix Unit Unit ℝ)) isGridGenerator_zero hF hlo hhi hT
      (a := fun _ => c) ⟨fun _ => hc.1, fun _ => hc.2⟩ (b := fun _ => c')
      ⟨fun _ => hc'.1, fun _ => hc'.2⟩ (fun _ => hcc') ()

/-- The semigroup property of the scalar flow on an interval with inward reaction at its
ends. -/
@[blueprint "claim:lt-scalar-flow-add"
  (statement := /-- Let $F$ be locally Lipschitz and $F(c_-)\ge0\ge F(c_+)$. For $s,t\ge0$
  and $c\in[c_-,c_+]$, $Y_{s+t}(c)=Y_t(Y_s(c))$ (\texttt{def:lt-scalar-flow}). -/)]
theorem scalarFlow_add (hF : LocallyLipschitz F) {lo hi : ℝ} (hlo : 0 ≤ F lo) (hhi : F hi ≤ 0)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {c : ℝ} (hc : c ∈ Icc lo hi) :
    scalarFlow F (s + t) c = scalarFlow F t (scalarFlow F s c) := by
  /-- \texttt{lem:lt-grid-flow-add} on the grid with one point, with
  $\Phi_s(c\mathbf 1)=Y_s(c)\mathbf 1$ (\texttt{lem:lt-grid-flow-const-scalar}). -/
  have h := gridFlow_add (A := (0 : Matrix Unit Unit ℝ)) isGridGenerator_zero hF hlo hhi hs ht
    (u₀ := fun _ => c) ⟨fun _ => hc.1, fun _ => hc.2⟩
  rw [gridFlow_const_scalarFlow isGridGenerator_zero hF hlo hhi hc hs] at h
  exact congrFun h ()

/-- `eq:rd-compare` of the draft for the grid: for `a 𝟏 ≤ u₀ ≤ b 𝟏` the solution lies
between the scalar solutions from `a` and from `b`,
`Y_t(a) 𝟏 ≤ u(t; u₀) ≤ Y_t(b) 𝟏`. -/
@[blueprint "eq:rd-compare"
  (title := /-- Comparison with the scalar flow -/)
  (statement := /-- For $u_0\in\mathcal C$ and $t\ge0$,
  \[
   Y_t(a)\mathbf 1\le u(t;u_0)\le Y_t(b)\mathbf 1 .
  \]

  \emph{Formalization.} For the grid equation $u'+Au=F(u)$ with a grid generator $A$
  (\texttt{def:lt-grid-generator}) and a locally Lipschitz $F$. The hypotheses are
  $F(c_-)\ge0\ge F(c_+)$ and $c_-\le a\le b\le c_+$ (under \texttt{ass:rd} one may take
  $[c_-,c_+]=[a,b]$ or $[-R_{\rm in},R_{\rm in}]$), and
  $\mathcal C=\{a\mathbf 1\le u_0\le b\mathbf 1\}$; $u(t;u_0)=\Phi_t(u_0)$ is the flow
  (\texttt{def:lt-grid-flow}) and $Y_t$ the scalar flow (\texttt{def:lt-scalar-flow}). Both
  bounds are attained, by \texttt{lem:lt-grid-flow-const-scalar}. -/)]
theorem eq_rd_compare (hA : IsGridGenerator A) (hF : LocallyLipschitz F) {lo hi : ℝ}
    (hlo : 0 ≤ F lo) (hhi : F hi ≤ 0) {a b : ℝ} (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ hi)
    {T : ℝ} (hT : 0 ≤ T) {u₀ : ι → ℝ} (hu₀ : u₀ ∈ Icc (fun _ : ι => a) (fun _ => b)) :
    gridFlow A F T u₀ ∈ Icc (fun _ : ι => scalarFlow F T a) (fun _ => scalarFlow F T b) := by
  /-- By \texttt{claim:lt-grid-flow-compare-const} the flow of $u_0$ lies between the flows
  of $a\mathbf 1$ and $b\mathbf 1$ (order preservation), and these are $Y_t(a)\mathbf 1$ and
  $Y_t(b)\mathbf 1$ (\texttt{lem:lt-grid-flow-const-scalar}). -/
  have h := gridFlow_mem_Icc_scalar hA hF hlo hhi ha hab hb hT hu₀
  rwa [gridFlow_const_scalarFlow hA hF hlo hhi ⟨ha, hab.trans hb⟩ hT,
    gridFlow_const_scalarFlow hA hF hlo hhi ⟨ha.trans hab, hb⟩ hT] at h

/-! ### The Lipschitz bound -/

/-- The slope bound `F(y) - F(x) ≤ β (y - x)` follows from `F' ≤ β` (mean value theorem). -/
@[blueprint "claim:lt-rd-slope-deriv"
  (statement := /-- Let $F$ be continuous on $[c_-,c_+]$ and differentiable on $(c_-,c_+)$
  with $F'\le\beta$ there. Then
  \[
   F(y)-F(x)\le\beta\,(y-x)\qquad(c_-\le x<y\le c_+).
  \]
  This is how the conditions on $F'$ of the draft enter the statements on the flow. -/)]
theorem reaction_slope_le_of_deriv_le {lo hi β : ℝ} (hc : ContinuousOn F (Icc lo hi))
    (hd : DifferentiableOn ℝ F (Ioo lo hi)) (hβ : ∀ x ∈ Ioo lo hi, deriv F x ≤ β) :
    ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x < y → F y - F x ≤ β * (y - x) := fun x hx y hy hxy =>
  (convex_Icc lo hi).image_sub_le_mul_sub_of_deriv_le hc (by rwa [interior_Icc])
    (by rwa [interior_Icc]) x hx y hy hxy.le

/-- One-sided Lipschitz estimate for two solutions in a box: under the slope bound
`F(y) - F(x) ≤ β (y - x)` on `[c₋, c₊]`, if `u₀ - v₀ ≤ δ 𝟏` with `δ ≥ 0` then
`u(t) - v(t) ≤ δ e^{β t} 𝟏` on `[0, T]`. -/
@[blueprint "lem:lt-grid-lipschitz-one-sided"
  (title := /-- One-sided estimate of the difference of two solutions -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}), let $F$
  be Lipschitz on $[c_-,c_+]$ with
  \[
   F(y)-F(x)\le\beta\,(y-x)\qquad(c_-\le x<y\le c_+)
  \]
  for a real $\beta$, and let $u$, $v$ be solutions on $[0,T]$ of the grid equation from
  $u_0$, $v_0$ (\texttt{def:lt-grid-solution}) with values in the box
  $\{c_-\mathbf 1\le w\le c_+\mathbf 1\}$. If $\delta\ge0$ and $u_0-v_0\le\delta\mathbf 1$,
  then
  \[
   u(t)-v(t)\le\delta\,e^{\beta t}\,\mathbf 1\qquad(t\in[0,T]).
  \]
  -/)]
theorem IsGridSolution.sub_le_mul_exp (hA : IsGridGenerator A) {lo hi : ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F (Icc lo hi)) {β : ℝ}
    (hslope : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x < y → F y - F x ≤ β * (y - x))
    {u₀ v₀ : ι → ℝ} {T : ℝ} {u v : ℝ → ι → ℝ}
    (hu : IsGridSolution A F u₀ T u) (hv : IsGridSolution A F v₀ T v)
    (hub : ∀ t ∈ Icc (0 : ℝ) T, u t ∈ Icc (fun _ : ι => lo) (fun _ => hi))
    (hvb : ∀ t ∈ Icc (0 : ℝ) T, v t ∈ Icc (fun _ : ι => lo) (fun _ => hi)) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : ∀ i, u₀ i - v₀ i ≤ δ) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ i, u t i - v t i ≤ δ * Real.exp (β * t) := by
  intro t ht i
  /-- Step 1. Compare with the spatially constant function $\delta e^{\beta t}\mathbf 1$:
  put $w(t)=\delta e^{\beta t}\mathbf 1-(u(t)-v(t))$. Then $w(0)\ge0$, and since
  $A\mathbf 1=0$,
  $w_i'=-(Aw)_i+\delta\beta e^{\beta t}-\big(F(u_i)-F(v_i)\big)$. -/
  have hexp : ∀ t : ℝ, HasDerivAt (fun t => δ * Real.exp (β * t))
      (δ * (Real.exp (β * t) * β)) t := fun t => by
    simpa using (((hasDerivAt_id t).const_mul β).exp).const_mul δ
  have h0 : 0 ≤ (fun _ : ι => δ * Real.exp (β * 0)) - (u 0 - v 0) := by
    intro j
    rw [hu.1, hv.1]
    simpa using hδ j
  have hβ1 := neg_abs_le β
  have hβ2 := abs_nonneg β
  have hL := L.coe_nonneg
  /-- Step 2. The forcing term satisfies
  $\delta\beta e^{\beta t}-\big(F(u_i)-F(v_i)\big)\ge-(L+|\beta|)\,|w_i|$. If $v_i<u_i$, the
  slope bound gives $F(u_i)-F(v_i)\le\beta(u_i-v_i)$ and the left-hand side is at least
  $\beta w_i$. If $u_i<v_i$, then $w_i=\delta e^{\beta t}+(v_i-u_i)>0$ and the Lipschitz
  bound gives $F(u_i)-F(v_i)\le L(v_i-u_i)$. If $u_i=v_i$, both sides are multiples of
  $\delta e^{\beta t}=w_i$. -/
  have core : ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      -((L + |β|) * |δ * Real.exp (β * t) - (u t j - v t j)|) ≤
        δ * (Real.exp (β * t) * β) - (F (u t j) - F (v t j)) := by
    intro t ht j
    have he : 0 ≤ δ * Real.exp (β * t) := mul_nonneg hδ0 (Real.exp_pos _).le
    have huj : u t j ∈ Icc lo hi := ⟨(hub t ht).1 j, (hub t ht).2 j⟩
    have hvj : v t j ∈ Icc lo hi := ⟨(hvb t ht).1 j, (hvb t ht).2 j⟩
    rcases lt_trichotomy (v t j) (u t j) with h | h | h
    · have h1 := hslope _ hvj _ huj h
      have h2 := neg_abs_le (β * (δ * Real.exp (β * t) - (u t j - v t j)))
      rw [abs_mul] at h2
      nlinarith [mul_nonneg hL (abs_nonneg (δ * Real.exp (β * t) - (u t j - v t j)))]
    · rw [h, sub_self, sub_zero, sub_self, sub_zero, abs_of_nonneg he]
      nlinarith [mul_nonneg hL he, mul_nonneg hβ2 he]
    · have h1 := hF.dist_le_mul _ huj _ hvj
      rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.2 h)] at h1
      rw [abs_of_nonneg (show 0 ≤ δ * Real.exp (β * t) - (u t j - v t j) by linarith)]
      nlinarith [mul_nonneg hL he, mul_nonneg hβ2 he, (abs_le.1 h1).2,
        mul_nonneg hβ2 (sub_nonneg.2 h.le)]
  /-- Step 3. By \texttt{lem:lt-grid-positivity} with the constant $L+|\beta|$, $w\ge0$ on
  $[0,T]$, which is the claim. -/
  have key := hA.nonneg_of_deriv_ge
    (w := fun t => (fun _ : ι => δ * Real.exp (β * t)) - (u t - v t))
    (w' := fun t => (fun _ : ι => δ * (Real.exp (β * t) * β)) -
      (gridField A F (u t) - gridField A F (v t)))
    (L := L + |β|) (by positivity)
    (fun t ht => (hasDerivWithinAt_pi.2 fun _ => (hexp t).hasDerivWithinAt).fun_sub
      ((hu.2 t ht).fun_sub (hv.2 t ht))) (fun t ht j => ?_) h0 t ht i
  · simpa using key
  simp only [Pi.sub_apply, gridField_apply, Matrix.mulVec_sub, hA.mulVec_const, Pi.zero_apply]
  linarith [core t ht j]

/-- Lipschitz estimate for two solutions in a box: under the slope bound
`F(y) - F(x) ≤ β (y - x)` on `[c₋, c₊]`, `‖u(t) - v(t)‖ ≤ e^{β t} ‖u₀ - v₀‖` on `[0, T]`. -/
@[blueprint "lem:lt-grid-lipschitz-sol"
  (title := /-- Lipschitz dependence on the initial state -/)
  (statement := /-- Under the hypotheses of \texttt{lem:lt-grid-lipschitz-one-sided} on $A$,
  $F$, $\beta$ and the solutions $u$, $v$, in the maximum norm,
  \[
   \|u(t)-v(t)\|\le e^{\beta t}\,\|u_0-v_0\|\qquad(t\in[0,T]).
  \]
  -/)]
theorem IsGridSolution.norm_sub_le (hA : IsGridGenerator A) {lo hi : ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F (Icc lo hi)) {β : ℝ}
    (hslope : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x < y → F y - F x ≤ β * (y - x))
    {u₀ v₀ : ι → ℝ} {T : ℝ} {u v : ℝ → ι → ℝ}
    (hu : IsGridSolution A F u₀ T u) (hv : IsGridSolution A F v₀ T v)
    (hub : ∀ t ∈ Icc (0 : ℝ) T, u t ∈ Icc (fun _ : ι => lo) (fun _ => hi))
    (hvb : ∀ t ∈ Icc (0 : ℝ) T, v t ∈ Icc (fun _ : ι => lo) (fun _ => hi)) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖u t - v t‖ ≤ Real.exp (β * t) * ‖u₀ - v₀‖ := by
  intro t ht
  /-- Apply \texttt{lem:lt-grid-lipschitz-one-sided} with $\delta=\|u_0-v_0\|$ to the pairs
  $(u,v)$ and $(v,u)$: comparing the difference with the two spatially constant functions
  $\pm\delta e^{\beta t}\mathbf 1$ gives $|u_i(t)-v_i(t)|\le\delta e^{\beta t}$ for every
  $i$. -/
  have h0 : ∀ i, |u₀ i - v₀ i| ≤ ‖u₀ - v₀‖ := fun i => by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (u₀ - v₀) i
  have h1 := hu.sub_le_mul_exp hA hF hslope hv hub hvb (norm_nonneg (u₀ - v₀))
    (fun i => (le_abs_self _).trans (h0 i)) t ht
  have h2 := hv.sub_le_mul_exp hA hF hslope hu hvb hub (norm_nonneg (u₀ - v₀))
    (fun i => (neg_le_abs _).trans' (by rw [neg_sub]) |>.trans (h0 i)) t ht
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
  intro i
  rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
  constructor <;> linarith [h1 i, h2 i]

/-- The Lipschitz bound of the flow on a box: under the slope bound
`F(y) - F(x) ≤ β (y - x)` on `[c₋, c₊]` and `F(c₋) ≥ 0 ≥ F(c₊)`,
`‖Φ_T(u₀) - Φ_T(v₀)‖ ≤ e^{β T} ‖u₀ - v₀‖` for `u₀, v₀` in the box. With `c_± = ± R_in` and
`β = max F'` this is `Lip_{U₀}(Φ_*) ≤ exp(T max F')` of the draft. -/
@[blueprint "lem:lt-grid-flow-lipschitz"
  (title := /-- The Lipschitz bound of the true flow -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}), $F$
  locally Lipschitz, $F(c_-)\ge0\ge F(c_+)$, and
  \[
   F(y)-F(x)\le\beta\,(y-x)\qquad(c_-\le x<y\le c_+)
  \]
  for a real $\beta$. For $T\ge0$ and $u_0,v_0$ in the box
  $\{c_-\mathbf 1\le u\le c_+\mathbf 1\}$, in the maximum norm,
  \[
   \|\Phi_T(u_0)-\Phi_T(v_0)\|\le e^{\beta T}\,\|u_0-v_0\| .
  \]
  With $c_\pm=\pm R_{\rm in}$ and $\beta=\max_{[-R_{\rm in},R_{\rm in}]}F'$ this is
  $\operatorname{Lip}_{U_0}(\Phi_\ast)\le\exp(T\max_{[-R_{\rm in},R_{\rm in}]}F')$, the last
  line of the proof of \texttt{prop:rd-true}. -/)]
theorem dist_gridFlow_le (hA : IsGridGenerator A) (hF : LocallyLipschitz F) {lo hi β : ℝ}
    (hlo : 0 ≤ F lo) (hhi : F hi ≤ 0)
    (hslope : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x < y → F y - F x ≤ β * (y - x))
    {T : ℝ} (hT : 0 ≤ T) {u₀ v₀ : ι → ℝ} (hu₀ : u₀ ∈ Icc (fun _ : ι => lo) (fun _ => hi))
    (hv₀ : v₀ ∈ Icc (fun _ : ι => lo) (fun _ => hi)) :
    ‖gridFlow A F T u₀ - gridFlow A F T v₀‖ ≤ Real.exp (β * T) * ‖u₀ - v₀‖ := by
  /-- The flows are the values at $T$ of solutions with values in the box
  (\texttt{lem:lt-grid-flow-solution}), on which $F$ is Lipschitz; apply
  \texttt{lem:lt-grid-lipschitz-sol}. -/
  obtain ⟨L, hL⟩ := (hF.locallyLipschitzOn (s := Icc lo hi)).exists_lipschitzOnWith_of_compact
    isCompact_Icc
  obtain ⟨u, hu, hub, huf⟩ := exists_isGridSolution_gridFlow hA hF hlo hhi hu₀ hT
  obtain ⟨v, hv, hvb, hvf⟩ := exists_isGridSolution_gridFlow hA hF hlo hhi hv₀ hT
  rw [huf T ⟨hT, le_rfl⟩, hvf T ⟨hT, le_rfl⟩]
  exact hu.norm_sub_le hA hL hslope hv hub hvb T ⟨hT, le_rfl⟩

/-- The bound `dist_gridFlow_le` as a Lipschitz condition on the box. -/
@[blueprint "claim:lt-grid-flow-lipschitz-on"
  (statement := /-- Under the hypotheses of \texttt{lem:lt-grid-flow-lipschitz}, the flow
  $\Phi_T$ is Lipschitz on the box $\{c_-\mathbf 1\le u\le c_+\mathbf 1\}$ with constant
  $e^{\beta T}$, in the maximum norm. -/)]
theorem lipschitzOnWith_gridFlow (hA : IsGridGenerator A) (hF : LocallyLipschitz F)
    {lo hi β : ℝ} (hlo : 0 ≤ F lo) (hhi : F hi ≤ 0)
    (hslope : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x < y → F y - F x ≤ β * (y - x))
    {T : ℝ} (hT : 0 ≤ T) :
    LipschitzOnWith (Real.exp (β * T)).toNNReal (gridFlow A F T)
      (Icc (fun _ : ι => lo) (fun _ => hi)) := by
  refine LipschitzOnWith.of_dist_le_mul fun u₀ hu₀ v₀ hv₀ => ?_
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, dist_eq_norm, dist_eq_norm]
  exact dist_gridFlow_le hA hF hlo hhi hslope hT hu₀ hv₀

/-- The Lipschitz bound of the scalar flow. -/
@[blueprint "claim:lt-scalar-flow-lipschitz"
  (statement := /-- Let $F$ be locally Lipschitz, $F(c_-)\ge0\ge F(c_+)$ and
  $F(y)-F(x)\le\beta(y-x)$ for $c_-\le x<y\le c_+$. For $T\ge0$ and $c,c'\in[c_-,c_+]$,
  \[
   |Y_T(c)-Y_T(c')|\le e^{\beta T}\,|c-c'|
  \]
  (\texttt{def:lt-scalar-flow}). -/)]
theorem abs_scalarFlow_sub_le (hF : LocallyLipschitz F) {lo hi β : ℝ} (hlo : 0 ≤ F lo)
    (hhi : F hi ≤ 0)
    (hslope : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x < y → F y - F x ≤ β * (y - x))
    {T : ℝ} (hT : 0 ≤ T) {c c' : ℝ} (hc : c ∈ Icc lo hi) (hc' : c' ∈ Icc lo hi) :
    |scalarFlow F T c - scalarFlow F T c'| ≤ Real.exp (β * T) * |c - c'| := by
  /-- \texttt{lem:lt-grid-flow-lipschitz} on the grid with one point and $A=0$. -/
  have h := dist_gridFlow_le (A := (0 : Matrix Unit Unit ℝ)) isGridGenerator_zero hF hlo hhi
    hslope hT (u₀ := fun _ => c) (v₀ := fun _ => c') ⟨fun _ => hc.1, fun _ => hc.2⟩
    ⟨fun _ => hc'.1, fun _ => hc'.2⟩
  have h1 : ((fun _ : Unit => c) - fun _ => c') = fun _ => c - c' := rfl
  rw [h1, pi_norm_const, Real.norm_eq_abs] at h
  refine le_trans ?_ h
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm (gridFlow 0 F T (fun _ => c) - gridFlow 0 F T fun _ => c') ()

/-! ### Balls about a constant equilibrium -/

/-- The closed ball of the maximum norm about a constant state is a box. -/
@[blueprint "claim:lt-ball-box"
  (statement := /-- For $R\ge0$ and a real $z$, the closed ball of the maximum norm about
  $z\mathbf 1$ is a box:
  \[
   \overline B_R(z\mathbf 1)=\{(z-R)\mathbf 1\le u\le(z+R)\mathbf 1\} .
  \]
  -/)]
theorem closedBall_const_eq_Icc {z R : ℝ} (hR : 0 ≤ R) :
    closedBall (fun _ : ι => z) R = Icc (fun _ => z - R) (fun _ => z + R) := by
  ext v
  rw [mem_closedBall, dist_pi_le_iff hR]
  simp only [Real.dist_eq, abs_le, mem_Icc, Pi.le_def]
  exact ⟨fun h => ⟨fun i => by linarith [(h i).1], fun i => by linarith [(h i).2]⟩,
    fun h i => ⟨by linarith [h.1 i], by linarith [h.2 i]⟩⟩

/-- The set `U₀ = {‖u‖ ≤ R}` of the draft is the box `{-R 𝟏 ≤ u ≤ R 𝟏}`. -/
@[blueprint "claim:lt-ball-box-zero"
  (statement := /-- For $R\ge0$, in the maximum norm,
  $U_0=\{u:\|u\|\le R\}=\{-R\mathbf 1\le u\le R\mathbf 1\}$. -/)]
theorem closedBall_zero_eq_Icc {R : ℝ} (hR : 0 ≤ R) :
    closedBall (0 : ι → ℝ) R = Icc (fun _ => -R) (fun _ => R) := by
  have h := closedBall_const_eq_Icc (ι := ι) (z := 0) hR
  simp only [zero_sub, zero_add] at h
  exact h

/-- A negative slope bound about a zero of the reaction gives inward signs at the ends:
if `F(z) = 0` and `F(y) - F(x) ≤ -μ (y - x)` on `[z - R, z + R]` with `μ, R ≥ 0`, then
`F(z - R) ≥ 0 ≥ F(z + R)`. -/
@[blueprint "claim:lt-rd-slope-sign"
  (statement := /-- Let $R\ge0$, $\mu\ge0$, $F(z)=0$ and $F(y)-F(x)\le-\mu(y-x)$ for
  $z-R\le x<y\le z+R$. Then
  \[
   F(z-R)\ge0\ge F(z+R)
  \]
  (the slope bound gives $F(z-R)\ge\mu R$ and $F(z+R)\le-\mu R$). In the draft, with $R>0$
  and $\mu_\ast>0$: since $F(z_\ast)=0$ and $F'\le-\mu_\ast$ on $[z_\ast-R,z_\ast+R]$, we
  have $F(z_\ast-R)>0>F(z_\ast+R)$. -/)]
theorem reaction_sign_of_slope {z R μ : ℝ} (hR : 0 ≤ R) (hμ : 0 ≤ μ) (hz : F z = 0)
    (hslope : ∀ x ∈ Icc (z - R) (z + R), ∀ y ∈ Icc (z - R) (z + R), x < y →
      F y - F x ≤ -μ * (y - x)) : 0 ≤ F (z - R) ∧ F (z + R) ≤ 0 := by
  rcases hR.eq_or_lt with rfl | hR'
  · simp [hz]
  · have h1 := hslope (z - R) ⟨le_rfl, by linarith⟩ z ⟨by linarith, by linarith⟩ (by linarith)
    have h2 := hslope z ⟨by linarith, by linarith⟩ (z + R) ⟨by linarith, le_rfl⟩ (by linarith)
    rw [hz] at h1 h2
    constructor <;> nlinarith [mul_nonneg hμ hR]

/-- Invariance of a ball about a constant equilibrium: if `F(z) = 0` and
`F(y) - F(x) ≤ -μ (y - x)` on `[z - R, z + R]` with `μ ≥ 0`, the flow maps the closed ball
`\bar B_R(z 𝟏)` of the maximum norm into itself. -/
@[blueprint "lem:lt-grid-flow-ball"
  (title := /-- Invariance of a ball about the equilibrium -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}), $F$
  locally Lipschitz, $R\ge0$, $\mu\ge0$, $F(z)=0$ and
  \[
   F(y)-F(x)\le-\mu\,(y-x)\qquad(z-R\le x<y\le z+R).
  \]
  Then for every $T\ge0$ the closed ball $\overline B_R(u_\ast)$, $u_\ast=z\mathbf 1$, of the
  maximum norm is invariant under $\Phi_T$ (\texttt{def:lt-grid-flow}). -/)]
theorem gridFlow_mapsTo_closedBall (hA : IsGridGenerator A) (hF : LocallyLipschitz F)
    {z R μ : ℝ} (hR : 0 ≤ R) (hμ : 0 ≤ μ) (hz : F z = 0)
    (hslope : ∀ x ∈ Icc (z - R) (z + R), ∀ y ∈ Icc (z - R) (z + R), x < y →
      F y - F x ≤ -μ * (y - x)) {T : ℝ} (hT : 0 ≤ T) :
    MapsTo (gridFlow A F T) (closedBall (fun _ : ι => z) R) (closedBall (fun _ => z) R) := by
  /-- The ball is the box $\{(z-R)\mathbf 1\le u\le(z+R)\mathbf 1\}$
  (\texttt{claim:lt-ball-box}), and $F(z-R)\ge0\ge F(z+R)$
  (\texttt{claim:lt-rd-slope-sign}); apply \texttt{lem:lt-grid-flow-box}. -/
  obtain ⟨h1, h2⟩ := reaction_sign_of_slope hR hμ hz hslope
  rw [closedBall_const_eq_Icc hR]
  exact gridFlow_mem_box hA hF h1 h2 hT

/-- Contraction on a ball about a constant equilibrium: under the hypotheses of
`gridFlow_mapsTo_closedBall`, `dist (Φ_T u₀) (Φ_T v₀) ≤ e^{-μ T} dist u₀ v₀` for `u₀, v₀` in
the ball. -/
@[blueprint "lem:lt-grid-flow-ball-contraction"
  (title := /-- Contraction on a ball about the equilibrium -/)
  (statement := /-- Under the hypotheses of \texttt{lem:lt-grid-flow-ball}, for
  $u_0,v_0\in\overline B_R(u_\ast)$ and $T\ge0$, in the maximum norm,
  \[
   \|\Phi_T(u_0)-\Phi_T(v_0)\|\le e^{-\mu T}\,\|u_0-v_0\| ,
  \]
  that is, $\operatorname{Lip}_{\overline B_R(u_\ast)}(\Phi_\ast)\le e^{-\mu T}$. -/)]
theorem dist_gridFlow_le_of_mem_closedBall (hA : IsGridGenerator A) (hF : LocallyLipschitz F)
    {z R μ : ℝ} (hR : 0 ≤ R) (hμ : 0 ≤ μ) (hz : F z = 0)
    (hslope : ∀ x ∈ Icc (z - R) (z + R), ∀ y ∈ Icc (z - R) (z + R), x < y →
      F y - F x ≤ -μ * (y - x)) {T : ℝ} (hT : 0 ≤ T) {u₀ v₀ : ι → ℝ}
    (hu₀ : u₀ ∈ closedBall (fun _ : ι => z) R) (hv₀ : v₀ ∈ closedBall (fun _ : ι => z) R) :
    dist (gridFlow A F T u₀) (gridFlow A F T v₀) ≤ Real.exp (-μ * T) * dist u₀ v₀ := by
  /-- \texttt{lem:lt-grid-flow-lipschitz} on the box
  $\{(z-R)\mathbf 1\le u\le(z+R)\mathbf 1\}$ with $\beta=-\mu$. -/
  obtain ⟨h1, h2⟩ := reaction_sign_of_slope hR hμ hz hslope
  rw [closedBall_const_eq_Icc hR] at hu₀ hv₀
  rw [dist_eq_norm, dist_eq_norm]
  exact dist_gridFlow_le hA hF h1 h2 hslope hT hu₀ hv₀

/-! ### The order structure and the true radius -/

/-- The true flow and the scalar flow satisfy the hypotheses of the order argument: if
`F(a) ≥ 0 ≥ F(b)`, the time-`T` map preserves order on the box `{a 𝟏 ≤ u ≤ b 𝟏}`, maps the
constant `c 𝟏` to `Y_T(c) 𝟏`, and `Y_T` is a continuous self-map of `[a, b]`. -/
@[blueprint "lem:lt-grid-flow-order-scalar"
  (title := /-- The true flow satisfies the hypotheses of the order argument -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}), $F$
  locally Lipschitz, $F(a)\ge0\ge F(b)$ and $T\ge0$. Then the pair $(\Phi_T,Y_T)$ of the
  flow (\texttt{def:lt-grid-flow}) and the scalar flow (\texttt{def:lt-scalar-flow})
  satisfies the hypotheses of the order argument (\texttt{def:lt-order-scalar-map}):
  $\Phi_T$ preserves order on $\mathcal C=\{a\mathbf 1\le u\le b\mathbf 1\}$,
  $\Phi_T(c\mathbf 1)=Y_T(c)\mathbf 1$ for $c\in[a,b]$, and $Y_T:[a,b]\to[a,b]$ is
  continuous. Hence the statements on order-preserving maps (\texttt{thm:order-limit},
  \texttt{cor:ac-tail}) apply to the true grid flow. -/)]
theorem orderScalarMap_gridFlow (hA : IsGridGenerator A) (hF : LocallyLipschitz F) {a b : ℝ}
    (ha : 0 ≤ F a) (hb : F b ≤ 0) {T : ℝ} (hT : 0 ≤ T) :
    OrderScalarMap (gridFlow A F T) (scalarFlow F T) a b := by
  /-- Order preservation is \texttt{lem:lt-grid-flow-monotone}, the action on constants is
  \texttt{lem:lt-grid-flow-const-scalar} and the invariance of $[a,b]$ is
  \texttt{claim:lt-scalar-flow-box}. For continuity, $F$ is $L$-Lipschitz on $[a,b]$, so
  its secant slopes are at most $L$ and $Y_T$ is Lipschitz on $[a,b]$ with constant
  $e^{LT}$ (\texttt{claim:lt-scalar-flow-lipschitz}). -/
  obtain ⟨L, hL⟩ := (hF.locallyLipschitzOn (s := Icc a b)).exists_lipschitzOnWith_of_compact
    isCompact_Icc
  have hslope : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → F y - F x ≤ L * (y - x) := by
    intro x hx y hy hxy
    have h := hL.dist_le_mul _ hy _ hx
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 hxy)] at h
    exact (le_abs_self _).trans h
  have hlip : LipschitzOnWith (Real.exp (L * T)).toNNReal (scalarFlow F T) (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun c hc c' hc' => ?_
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.dist_eq, Real.dist_eq]
    exact abs_scalarFlow_sub_le hF ha hb hslope hT hc hc'
  exact ⟨gridFlow_monotoneOn hA hF ha hb hT,
    fun c hc => gridFlow_const_scalarFlow hA hF ha hb hc hT, scalarFlow_mem_Icc hF ha hb hT,
    hlip.continuousOn⟩

/-- The iterates of the scalar time-`T` map are the scalar flow at the times `J T`. -/
@[blueprint "claim:lt-scalar-flow-iterate"
  (statement := /-- Let $F$ be locally Lipschitz, $F(c_-)\ge0\ge F(c_+)$ and $T\ge0$. For
  $c\in[c_-,c_+]$ and every integer $J\ge0$, $Y_T^{\,J}(c)=Y_{JT}(c)$
  (\texttt{def:lt-scalar-flow}). -/)]
theorem scalarFlow_iterate (hF : LocallyLipschitz F) {lo hi : ℝ} (hlo : 0 ≤ F lo)
    (hhi : F hi ≤ 0) {T : ℝ} (hT : 0 ≤ T) {c : ℝ} (hc : c ∈ Icc lo hi) (J : ℕ) :
    (scalarFlow F T)^[J] c = scalarFlow F (J * T) c := by
  /-- On the grid with one point, $\Phi_T^{\,J}(c\mathbf 1)=Y_T^{\,J}(c)\mathbf 1$
  (\texttt{claim:lt-order-const}) and $\Phi_T^{\,J}(c\mathbf 1)=\Phi_{JT}(c\mathbf 1)$
  (\texttt{lem:lt-grid-flow-iterate}). -/
  have h1 := (orderScalarMap_gridFlow (A := (0 : Matrix Unit Unit ℝ)) isGridGenerator_zero hF
    hlo hhi hT).iterate_const hc J
  have h2 := gridFlow_iterate (A := (0 : Matrix Unit Unit ℝ)) isGridGenerator_zero hF hlo hhi hT
    (u₀ := fun _ => c) ⟨fun _ => hc.1, fun _ => hc.2⟩ J
  exact (congrFun h1 ()).symm.trans (congrFun h2 ())

/-- The identity of `eq:rd-envelope` for the grid, at every time `T ≥ 0` and for every centre
`z`: the largest distance to `z 𝟏` among the states at time `T` from the box
`C = {a 𝟏 ≤ u ≤ b 𝟏}` is the larger of the two endpoint distances of the scalar flow. -/
@[blueprint "lem:lt-grid-flow-radius"
  (title := /-- The true radius is attained at the two constant corners -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}) on a
  finite nonempty grid, $F$ locally Lipschitz, $a\le b$, $F(a)\ge0\ge F(b)$ and
  $\mathcal C=\{a\mathbf 1\le u\le b\mathbf 1\}$. For every $t\ge0$ and every real $z$, in
  the maximum norm,
  \[
   \sup_{u_0\in\mathcal C}\|u(t;u_0)-z\mathbf 1\|=\max_{c\in\{a,b\}}|Y_t(c)-z| .
  \]
  With $z=z_\ast$ this is the identity
  $R_{\mathcal C}(t)=\max_{c\in\{a,b\}}|Y_t(c)-z_\ast|$ of \texttt{eq:rd-envelope}. The
  supremum is taken in $[0,\infty]$. -/)]
theorem iSup_edist_gridFlow [Nonempty ι] (hA : IsGridGenerator A) (hF : LocallyLipschitz F)
    {a b : ℝ} (ha : 0 ≤ F a) (hb : F b ≤ 0) (hab : a ≤ b) {T : ℝ} (hT : 0 ≤ T) (z : ℝ) :
    ⨆ u₀ ∈ Icc (fun _ : ι => a) (fun _ => b), edist (gridFlow A F T u₀) (fun _ => z) =
      ENNReal.ofReal (max |scalarFlow F T a - z| |scalarFlow F T b - z|) := by
  /-- By \texttt{eq:rd-compare} every value of $u(t;u_0)$ lies in $[Y_t(a),Y_t(b)]$, and the
  distance to $z$ on an interval is largest at an endpoint; both endpoints are attained by
  the constant inputs. This is \texttt{claim:lt-order-radius} for the pair $(\Phi_t,Y_t)$
  (\texttt{lem:lt-grid-flow-order-scalar}) at the first step. -/
  have h := (orderScalarMap_gridFlow hA hF ha hb hT).iSup_edist_iterate hab z 1
  simpa [endpointRadius] using h

/-- The true radius of the box `C` at the rollout step `J` is the larger of the two endpoint
distances of the scalar flow at time `J T`. -/
@[blueprint "claim:lt-grid-flow-true-radius"
  (statement := /-- Under the hypotheses of \texttt{lem:lt-grid-flow-radius}, for $T\ge0$,
  every real $z$ and every integer $J\ge0$, the true radius (\texttt{def:lt-true-radius})
  of $\mathcal C$ about $z\mathbf 1$ for the time map $\Phi_\ast=\Phi_T$ is
  \[
   R_{\mathcal C}(JT)=\sup_{u_0\in\mathcal C}\|\Phi_T^{\,J}(u_0)-z\mathbf 1\|
   =\max_{c\in\{a,b\}}|Y_{JT}(c)-z| .
  \]
  -/)]
theorem trueRadius_gridFlow [Nonempty ι] (hA : IsGridGenerator A) (hF : LocallyLipschitz F)
    {a b : ℝ} (ha : 0 ≤ F a) (hb : F b ≤ 0) (hab : a ≤ b) {T : ℝ} (hT : 0 ≤ T) (z : ℝ)
    (J : ℕ) :
    trueRadius (gridFlow A F T) (Icc (fun _ : ι => a) (fun _ => b)) (fun _ => z) J =
      ENNReal.ofReal (max |scalarFlow F (J * T) a - z| |scalarFlow F (J * T) b - z|) := by
  /-- \texttt{claim:lt-order-radius} for the pair $(\Phi_T,Y_T)$, and
  $Y_T^{\,J}=Y_{JT}$ on $[a,b]$ (\texttt{claim:lt-scalar-flow-iterate}). -/
  rw [trueRadius, (orderScalarMap_gridFlow hA hF ha hb hT).iSup_edist_iterate hab z J,
    endpointRadius, scalarFlow_iterate hF ha hb hT (left_mem_Icc.2 hab),
    scalarFlow_iterate hF ha hb hT (right_mem_Icc.2 hab)]

/-! ### The limit of the scalar flow -/

/-- If `z` is the only zero of the reaction in `[a, b]`, it is the only fixed point in
`[a, b]` of the scalar time-`T` map, for every `T > 0`. -/
@[blueprint "lem:lt-scalar-flow-fixed"
  (title := /-- The fixed points of the scalar time map -/)
  (statement := /-- Let $F$ be locally Lipschitz, $F(a)\ge0\ge F(b)$, $F(z)=0$, and let
  $z$ be the only zero of $F$ in $[a,b]$. For $T>0$, if $c\in[a,b]$ and $Y_T(c)=c$
  (\texttt{def:lt-scalar-flow}), then $c=z$. -/)]
theorem scalarFlow_fixed_unique (hF : LocallyLipschitz F) {a b z : ℝ} (ha : 0 ≤ F a)
    (hb : F b ≤ 0) (hFz : F z = 0) (hzero : ∀ c ∈ Icc a b, F c = 0 → c = z) {T : ℝ}
    (hT : 0 < T) : ∀ c ∈ Icc a b, scalarFlow F T c = c → c = z := by
  intro c hc hfix
  /-- Step 1. Let $y$ be the solution of $y'=F(y)$ from $c$, with values in $[a,b]$
  (\texttt{lem:lt-scalar-flow-solution}). Since $y(T)=Y_T(c)=c=y(0)$, the mean value
  theorem gives $\xi\in(0,T)$ with $F(y(\xi))=y'(\xi)=0$, hence $y(\xi)=z$. -/
  obtain ⟨y, hy0, hy, hyb, hyf⟩ := exists_hasDerivWithinAt_scalarFlow hF ha hb hc hT.le
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope y (fun t => F (y t)) hT
    (HasDerivWithinAt.continuousOn hy)
    (fun t ht => (hy t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hyT : y T = y 0 := by rw [← hyf T ⟨hT.le, le_rfl⟩, hfix, hy0]
  have hFξ : F (y ξ) = 0 := by rw [hξe, hyT, sub_self, zero_div]
  have hξ' : ξ ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hξ
  have h1 : scalarFlow F ξ c = z := by rw [hyf ξ hξ', hzero _ (hyb ξ hξ') hFξ]
  /-- Step 2. By the semigroup property (\texttt{claim:lt-scalar-flow-add}) and because $z$
  is an equilibrium (\texttt{claim:lt-scalar-flow-equilibrium}),
  $c=Y_T(c)=Y_{T-\xi}(Y_\xi(c))=Y_{T-\xi}(z)=z$. -/
  have h2 := scalarFlow_add hF ha hb hξ.1.le (sub_nonneg.2 hξ.2.le) hc
  rw [add_sub_cancel, hfix, h1, scalarFlow_of_eq_zero hF hFz (sub_nonneg.2 hξ.2.le)] at h2
  exact h2

/-- The larger of the two endpoint distances `|Y_t(a) - z|`, `|Y_t(b) - z|` to an equilibrium
`z ∈ [a, b]` does not increase in time. -/
@[blueprint "claim:lt-scalar-flow-radius-antitone"
  (statement := /-- Let $F$ be locally Lipschitz, $F(a)\ge0\ge F(b)$, $z\in[a,b]$ and
  $F(z)=0$. Then for $s,t\ge0$,
  \[
   \max_{c\in\{a,b\}}|Y_{t+s}(c)-z|\le\max_{c\in\{a,b\}}|Y_s(c)-z|
  \]
  (\texttt{def:lt-scalar-flow}): the larger of the two endpoint distances to the
  equilibrium does not increase in time. -/)]
theorem scalarFlow_radius_add_le (hF : LocallyLipschitz F) {a b z : ℝ} (ha : 0 ≤ F a)
    (hb : F b ≤ 0) (hz : z ∈ Icc a b) (hFz : F z = 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    max |scalarFlow F (t + s) a - z| |scalarFlow F (t + s) b - z| ≤
      max |scalarFlow F s a - z| |scalarFlow F s b - z| := by
  have hab : a ≤ b := hz.1.trans hz.2
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab
  have hbI : b ∈ Icc a b := right_mem_Icc.2 hab
  /-- $Y_s$ is nondecreasing on $[a,b]$ (\texttt{claim:lt-scalar-flow-monotone}), maps
  $[a,b]$ into itself (\texttt{claim:lt-scalar-flow-box}) and fixes $z$. Hence
  $a\le Y_t(a)\le z\le Y_t(b)\le b$, and applying $Y_s$ with $Y_{t+s}=Y_s\circ Y_t$
  (\texttt{claim:lt-scalar-flow-add}) gives
  $Y_s(a)\le Y_{t+s}(a)\le z\le Y_{t+s}(b)\le Y_s(b)$. -/
  have hmono := scalarFlow_monotoneOn hF ha hb hs
  have hta := scalarFlow_mem_Icc hF ha hb ht haI
  have htb := scalarFlow_mem_Icc hF ha hb ht hbI
  have htz : scalarFlow F t z = z := scalarFlow_of_eq_zero hF hFz ht
  have hsz : scalarFlow F s z = z := scalarFlow_of_eq_zero hF hFz hs
  have h1 : scalarFlow F t a ≤ z := htz ▸ scalarFlow_monotoneOn hF ha hb ht haI hz hz.1
  have h2 : z ≤ scalarFlow F t b := htz ▸ scalarFlow_monotoneOn hF ha hb ht hz hbI hz.2
  have h3 : scalarFlow F s a ≤ scalarFlow F (t + s) a := by
    rw [scalarFlow_add hF ha hb ht hs haI]
    exact hmono haI hta hta.1
  have h4 : scalarFlow F (t + s) a ≤ z := by
    rw [scalarFlow_add hF ha hb ht hs haI, ← hsz]
    exact hmono hta hz h1
  have h5 : scalarFlow F (t + s) b ≤ scalarFlow F s b := by
    rw [scalarFlow_add hF ha hb ht hs hbI]
    exact hmono htb hbI htb.2
  have h6 : z ≤ scalarFlow F (t + s) b := by
    rw [scalarFlow_add hF ha hb ht hs hbI, ← hsz]
    exact hmono hz htb h2
  refine max_le_max ?_ ?_
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- The limit of `eq:rd-envelope`: if `z ∈ [a, b]` is the only zero of the reaction in
`[a, b]` and `F(a) ≥ 0 ≥ F(b)`, then `max_{c ∈ {a, b}} |Y_t(c) - z| → 0` as `t → ∞`: the
scalar solutions from `a` and from `b` converge to `z`. -/
@[blueprint "lem:lt-scalar-flow-limit"
  (title := /-- The scalar solutions from the two ends converge to the equilibrium -/)
  (statement := /-- Let $F$ be locally Lipschitz, $F(a)\ge0\ge F(b)$, $z\in[a,b]$,
  $F(z)=0$, and let $z$ be the only zero of $F$ in $[a,b]$. Then
  \[
   \max_{c\in\{a,b\}}|Y_t(c)-z|\longrightarrow0\qquad(t\to\infty)
  \]
  (\texttt{def:lt-scalar-flow}): the scalar solutions from $a$ and from $b$ converge to
  $z$. This is the limit in \texttt{eq:rd-envelope}. -/)]
theorem tendsto_scalarFlow_radius (hF : LocallyLipschitz F) {a b z : ℝ} (ha : 0 ≤ F a)
    (hb : F b ≤ 0) (hz : z ∈ Icc a b) (hFz : F z = 0)
    (hzero : ∀ c ∈ Icc a b, F c = 0 → c = z) :
    Tendsto (fun t : ℝ => max |scalarFlow F t a - z| |scalarFlow F t b - z|) atTop (𝓝 0) := by
  have hab : a ≤ b := hz.1.trans hz.2
  /-- Step 1 (integer times). The time-one map $Y_1$ is a continuous nondecreasing self-map
  of $[a,b]$ (\texttt{lem:lt-grid-flow-order-scalar} on the grid with one point) whose only
  fixed point is $z$ (\texttt{lem:lt-scalar-flow-fixed}). So its orbits from $a$ and from
  $b$ converge to $z$ (\texttt{claim:lt-radius-unique}), and $Y_1^{\,J}=Y_J$
  (\texttt{claim:lt-scalar-flow-iterate}). -/
  have hdisc : Tendsto (fun J : ℕ => max |scalarFlow F J a - z| |scalarFlow F J b - z|) atTop
      (𝓝 0) := by
    have h := (orderScalarMap_gridFlow (A := (0 : Matrix Unit Unit ℝ)) isGridGenerator_zero hF
      ha hb zero_le_one).tendsto_endpointRadius_of_unique hab
      (scalarFlow_fixed_unique hF ha hb hFz hzero one_pos)
    refine h.congr fun J => ?_
    rw [endpointRadius, scalarFlow_iterate hF ha hb zero_le_one (left_mem_Icc.2 hab),
      scalarFlow_iterate hF ha hb zero_le_one (right_mem_Icc.2 hab), mul_one]
  /-- Step 2 (all times). The quantity does not increase in time
  (\texttt{claim:lt-scalar-flow-radius-antitone}), so its value at $t\ge0$ is at most its
  value at the integer part of $t$, which tends to zero. -/
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hdisc.comp tendsto_nat_floor_atTop) (Eventually.of_forall fun t => le_max_of_le_left
      (abs_nonneg _)) ((eventually_ge_atTop 0).mono fun t ht => ?_)
  have h := scalarFlow_radius_add_le hF ha hb hz hFz (s := (⌊t⌋₊ : ℝ)) (t := t - ⌊t⌋₊)
    (Nat.cast_nonneg _) (sub_nonneg.2 (Nat.floor_le ht))
  rwa [sub_add_cancel] at h

/-! ### The proposition on the true flow -/

/-- The sign condition of `ass:rd` gives inward signs at the ends of `[a, b]` and makes
`z_*` the only zero of the reaction there. -/
@[blueprint "claim:lt-rd-sign-condition"
  (statement := /-- Let $a\le z_\ast\le b$, $F(z_\ast)=0$ and $(c-z_\ast)F(c)<0$ for
  $c\in[a,b]\setminus\{z_\ast\}$ (the sign condition of \texttt{ass:rd}). Then
  $F(a)\ge0\ge F(b)$, and $z_\ast$ is the only zero of $F$ in $[a,b]$. -/)]
theorem rd_sign_condition {a b z : ℝ} (hz : z ∈ Icc a b) (hFz : F z = 0)
    (hsign : ∀ c ∈ Icc a b, c ≠ z → (c - z) * F c < 0) :
    0 ≤ F a ∧ F b ≤ 0 ∧ ∀ c ∈ Icc a b, F c = 0 → c = z := by
  have hab : a ≤ b := hz.1.trans hz.2
  refine ⟨?_, ?_, fun c hc h0 => ?_⟩
  · rcases hz.1.eq_or_lt with h | h
    · rw [h, hFz]
    · have := hsign a (left_mem_Icc.2 hab) h.ne
      nlinarith
  · rcases hz.2.eq_or_lt with h | h
    · rw [← h, hFz]
    · have := hsign b (right_mem_Icc.2 hab) h.ne'
      nlinarith
  · by_contra hne
    have := hsign c hc hne
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this

/-- `prop:rd-true` of the draft for the grid equation `u' + A u = F(u)`.

Let `A` be a grid generator on a finite nonempty grid, `F` locally Lipschitz with
`F(-R_in) ≥ 0 ≥ F(R_in)`, `-R_in ≤ a ≤ z_* ≤ b ≤ R_in`, `F(z_*) = 0` and
`(c - z_*) F(c) < 0` for `c ∈ [a, b] ∖ {z_*}`. With `U₀ = {‖u‖ ≤ R_in}` (maximum norm),
`C = {a 𝟏 ≤ u ≤ b 𝟏}`, the flow `Φ_t = gridFlow A F t` and the scalar flow
`Y_t = scalarFlow F t`:

1. for every `T ≥ 0` and `u₀ ∈ U₀` there is a solution on `[0, T]` from `u₀`; it is the only
   one, stays in `U₀`, and its value at `t` is `Φ_t(u₀)`;
2. for every `t ≥ 0`: `Φ_t` preserves order on `U₀`, maps `U₀` and `C` into themselves,
   `Y_t(a) 𝟏 ≤ Φ_t(u₀) ≤ Y_t(b) 𝟏` for `u₀ ∈ C` (`eq:rd-compare`), both bounds are attained
   by the constant inputs, and
   `sup_{u₀ ∈ C} ‖Φ_t(u₀) - z_* 𝟏‖ = max_{c ∈ {a, b}} |Y_t(c) - z_*|`;
3. `max_{c ∈ {a, b}} |Y_t(c) - z_*| → 0` as `t → ∞` (`eq:rd-envelope`);
4. if `R, μ ≥ 0` and `F(y) - F(x) ≤ -μ (y - x)` on `[z_* - R, z_* + R]`, the closed ball
   `\bar B_R(z_* 𝟏)` is invariant under `Φ_T` and `Φ_T` is Lipschitz on it with constant
   `e^{-μ T}`, for every `T ≥ 0`. -/
@[blueprint "prop:rd-true"
  (title := /-- The true flow of the grid reaction--diffusion equation -/)
  (statement := /-- Under \texttt{ass:rd}, for either choice of $X$, the true equation has
  a unique global mild solution for each $u_0\in U_0$. The flow preserves order, and both
  $U_0$ and $\mathcal C$ are invariant. For $u_0\in\mathcal C$ and $t\ge0$,
  \[
   Y_t(a)\mathbf 1\le u(t;u_0)\le Y_t(b)\mathbf 1 .
  \]
  Both bounds are attained. In particular,
  \[
   R_{\mathcal C}(t)=\sup_{u_0\in\mathcal C}\|u(t;u_0)-u_\ast\|_X
   =\max_{c\in\{a,b\}}|Y_t(c)-z_\ast|\longrightarrow0 .
  \]
  If $R>0$, $[z_\ast-R,z_\ast+R]\subseteq[-R_{\rm in},R_{\rm in}]$ and
  $F'\le-\mu_\ast<0$ there, then $\overline B_R(u_\ast)$ is invariant and
  $\operatorname{Lip}_{\overline B_R(u_\ast)}(\Phi_\ast)\le e^{-\mu_\ast T}$.

  \emph{Formalization.} The statement is for the grid: $X$ is the space of real functions
  on a finite nonempty grid with the maximum norm, and the equation is $u'+Au=F(u)$ for a
  grid generator $A$ (\texttt{def:lt-grid-generator}; $A_h=-\nu\Delta_h$, $\nu\ge0$, is
  one). The hypotheses are: $F$ locally Lipschitz (in place of $F\in C^1$),
  $F(-R_{\rm in})\ge0\ge F(R_{\rm in})$, $-R_{\rm in}\le a\le z_\ast\le b\le R_{\rm in}$
  (in place of $a<z_\ast<b$), $F(z_\ast)=0$ and $(c-z_\ast)F(c)<0$ for
  $c\in[a,b]\setminus\{z_\ast\}$; the condition $F'(z_\ast)<0$ of \texttt{ass:rd} is not
  used. $U_0$ is the closed ball of radius $R_{\rm in}$ about $0$,
  $\mathcal C=\{a\mathbf 1\le u\le b\mathbf 1\}$, $u(t;u_0)=\Phi_t(u_0)$ is the flow
  (\texttt{def:lt-grid-flow}) and $Y_t$ the scalar flow (\texttt{def:lt-scalar-flow}).
  The conclusions are:
  (1) for every $T\ge0$ and $u_0\in U_0$ there is a solution $u$ on $[0,T]$ from $u_0$ in
  the differential sense (\texttt{def:lt-grid-solution}; it satisfies the mild equation by
  \texttt{lem:lt-grid-mild}), every solution on $[0,T]$ from $u_0$ agrees with $u$ on
  $[0,T]$, $u(t)\in U_0$ and $\Phi_t(u_0)=u(t)$ for $t\in[0,T]$;
  (2) for every $t\ge0$, $\Phi_t$ preserves order on $U_0$, maps $U_0$ into $U_0$ and
  $\mathcal C$ into $\mathcal C$, satisfies the displayed comparison on $\mathcal C$ with
  $\Phi_t(a\mathbf 1)=Y_t(a)\mathbf 1$ and $\Phi_t(b\mathbf 1)=Y_t(b)\mathbf 1$, and
  $\sup_{u_0\in\mathcal C}\|\Phi_t(u_0)-z_\ast\mathbf 1\|
  =\max_{c\in\{a,b\}}|Y_t(c)-z_\ast|$ (supremum in $[0,\infty]$);
  (3) $\max_{c\in\{a,b\}}|Y_t(c)-z_\ast|\to0$ as $t\to\infty$;
  (4) for all $R\ge0$, $\mu\ge0$ and $T\ge0$, if $F(y)-F(x)\le-\mu(y-x)$ for
  $z_\ast-R\le x<y\le z_\ast+R$ (which follows from $F'\le-\mu$ there,
  \texttt{claim:lt-rd-slope-deriv}), then $\overline B_R(u_\ast)$ is invariant under
  $\Phi_T$ and $\|\Phi_T(u_0)-\Phi_T(v_0)\|\le e^{-\mu T}\|u_0-v_0\|$ on it. The inclusion
  $[z_\ast-R,z_\ast+R]\subseteq[-R_{\rm in},R_{\rm in}]$ is not needed. -/)]
theorem prop_rd_true [Nonempty ι] (hA : IsGridGenerator A) (hF : LocallyLipschitz F)
    {Rin a b z : ℝ} (hlo : 0 ≤ F (-Rin)) (hhi : F Rin ≤ 0) (ha : -Rin ≤ a) (hz : z ∈ Icc a b)
    (hb : b ≤ Rin) (hFz : F z = 0) (hsign : ∀ c ∈ Icc a b, c ≠ z → (c - z) * F c < 0) :
    (∀ T : ℝ, 0 ≤ T → ∀ u₀ ∈ closedBall (0 : ι → ℝ) Rin, ∃ u, IsGridSolution A F u₀ T u ∧
      (∀ v, IsGridSolution A F u₀ T v → EqOn v u (Icc 0 T)) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u t ∈ closedBall (0 : ι → ℝ) Rin ∧ gridFlow A F t u₀ = u t) ∧
    (∀ t : ℝ, 0 ≤ t →
      MonotoneOn (gridFlow A F t) (closedBall (0 : ι → ℝ) Rin) ∧
      MapsTo (gridFlow A F t) (closedBall (0 : ι → ℝ) Rin) (closedBall (0 : ι → ℝ) Rin) ∧
      MapsTo (gridFlow A F t) (Icc (fun _ => a) (fun _ => b)) (Icc (fun _ => a) (fun _ => b)) ∧
      (∀ u₀ ∈ Icc (fun _ : ι => a) (fun _ => b),
        gridFlow A F t u₀ ∈ Icc (fun _ : ι => scalarFlow F t a) (fun _ => scalarFlow F t b)) ∧
      gridFlow A F t (fun _ : ι => a) = (fun _ => scalarFlow F t a) ∧
      gridFlow A F t (fun _ : ι => b) = (fun _ => scalarFlow F t b) ∧
      ⨆ u₀ ∈ Icc (fun _ : ι => a) (fun _ => b), edist (gridFlow A F t u₀) (fun _ => z) =
        ENNReal.ofReal (max |scalarFlow F t a - z| |scalarFlow F t b - z|)) ∧
    Tendsto (fun t : ℝ => max |scalarFlow F t a - z| |scalarFlow F t b - z|) atTop (𝓝 0) ∧
    ∀ R μ T : ℝ, 0 ≤ R → 0 ≤ μ → 0 ≤ T →
      (∀ x ∈ Icc (z - R) (z + R), ∀ y ∈ Icc (z - R) (z + R), x < y →
        F y - F x ≤ -μ * (y - x)) →
      MapsTo (gridFlow A F T) (closedBall (fun _ : ι => z) R) (closedBall (fun _ => z) R) ∧
      ∀ u₀ ∈ closedBall (fun _ : ι => z) R, ∀ v₀ ∈ closedBall (fun _ : ι => z) R,
        dist (gridFlow A F T u₀) (gridFlow A F T v₀) ≤ Real.exp (-μ * T) * dist u₀ v₀ := by
  have hab : a ≤ b := hz.1.trans hz.2
  have hR : 0 ≤ Rin := by linarith
  /-- Step 0. The sign condition gives $F(a)\ge0\ge F(b)$ and makes $z_\ast$ the only zero
  of $F$ in $[a,b]$ (\texttt{claim:lt-rd-sign-condition}); $U_0$ is the box
  $\{-R_{\rm in}\mathbf 1\le u\le R_{\rm in}\mathbf 1\}$ (\texttt{claim:lt-ball-box-zero}).
  So the reaction points inward at the ends of both boxes $U_0$ and $\mathcal C$. -/
  obtain ⟨hFa, hFb, hzero⟩ := rd_sign_condition hz hFz hsign
  rw [closedBall_zero_eq_Icc hR]
  refine ⟨fun T hT u₀ hu₀ => ?_, fun t ht => ?_, ?_, fun R μ T hR hμ hT hslope => ?_⟩
  · /-- Step 1 (existence and uniqueness). The field composed with the clamp to
    $[-R_{\rm in},R_{\rm in}]$ is bounded and Lipschitz, so the clamped equation has a
    solution on $[0,T]$; the positivity lemma shows that it stays in $U_0$, where the clamp
    is the identity (\texttt{lem:lt-grid-existence}, \texttt{lem:lt-grid-flow-solution}).
    Uniqueness among all solutions is Gr\"onwall's inequality
    (\texttt{lem:lt-grid-uniqueness}). -/
    obtain ⟨u, hu, hub, huf⟩ := exists_isGridSolution_gridFlow hA hF hlo hhi hu₀ hT
    exact ⟨u, hu, fun v hv => hv.eqOn hF hu, fun t ht => ⟨hub t ht, huf t ht⟩⟩
  · /-- Step 2 (order, invariance, comparison). The difference $w$ of two solutions in
    $U_0$ satisfies $w_i'\ge-(Aw)_i-L|w_i|$ with $L$ a Lipschitz constant of $F$, and the
    positivity lemma gives the comparison principle (\texttt{lem:lt-grid-comparison},
    \texttt{lem:lt-grid-flow-monotone}). The boxes $U_0$ and $\mathcal C$ are invariant
    (\texttt{lem:lt-grid-flow-box}). Constants follow the scalar equation
    (\texttt{lem:lt-grid-flow-const-scalar}), so order preservation gives
    \texttt{eq:rd-compare}, with both bounds attained, and the identity for the radius
    (\texttt{lem:lt-grid-flow-radius}). -/
    exact ⟨gridFlow_monotoneOn hA hF hlo hhi ht, gridFlow_mem_box hA hF hlo hhi ht,
      gridFlow_mem_box hA hF hFa hFb ht,
      fun u₀ hu₀ => eq_rd_compare hA hF hFa hFb le_rfl hab le_rfl ht hu₀,
      gridFlow_const_scalarFlow hA hF hFa hFb (left_mem_Icc.2 hab) ht,
      gridFlow_const_scalarFlow hA hF hFa hFb (right_mem_Icc.2 hab) ht,
      iSup_edist_gridFlow hA hF hFa hFb hab ht z⟩
  · /-- Step 3 (the limit). The scalar solutions from $a$ and $b$ increase and decrease,
    respectively, to $z_\ast$: the time-one map of the scalar flow has no other fixed point
    in $[a,b]$, since a fixed point would give a time at which the velocity vanishes
    (\texttt{lem:lt-scalar-flow-limit}). -/
    exact tendsto_scalarFlow_radius hF hFa hFb hz hFz hzero
  · /-- Step 4 (local contraction). Since $F(z_\ast)=0$ and the slopes are at most $-\mu$
    on $[z_\ast-R,z_\ast+R]$, $F(z_\ast-R)\ge0\ge F(z_\ast+R)$ and the ball, which is a
    box, is invariant (\texttt{lem:lt-grid-flow-ball}). Comparing the difference of two
    solutions in the ball with the two spatially constant functions
    $\pm e^{-\mu t}\|u_0-v_0\|\mathbf 1$ gives the contraction bound
    (\texttt{lem:lt-grid-flow-ball-contraction}). -/
    exact ⟨gridFlow_mapsTo_closedBall hA hF hR hμ hFz hslope hT, fun u₀ hu₀ v₀ hv₀ =>
      dist_gridFlow_le_of_mem_closedBall hA hF hR hμ hFz hslope hT hu₀ hv₀⟩

/-! ### The mild form of a solution -/

/-- A solution of the grid equation satisfies the mild equation of the draft (`eq:mild`):
`u(t) = S(t) u₀ + ∫₀ᵗ S(t - s) F(u(s)) ds` for `t ∈ [0, T]`, with `S(t) = e^{-t A}`; the
integral is taken at each grid point. The reaction is assumed continuous on the set of
values of the solution (this holds for a locally Lipschitz `F`). -/
@[blueprint "lem:lt-grid-mild"
  (title := /-- A solution of the grid equation is a mild solution -/)
  (statement := /-- Let $A$ be a real matrix on a finite grid, $S(t)=e^{-tA}$
  (\texttt{def:lt-heat-semigroup}), and let $u$ be a solution on $[0,T]$ from $u_0$ of the
  grid equation $u'+Au=F(u)$ (\texttt{def:lt-grid-solution}), where $F$ is continuous on the
  set $\{u(t)(x):t\in[0,T],\ x\text{ a grid point}\}$ of its values (for instance $F$
  continuous on $\mathbb R$). Then $u$ satisfies the mild equation \texttt{eq:mild}: for
  every $t\in[0,T]$ and every grid point $x$,
  \[
   u(t)(x)=\big(S(t)u_0\big)(x)+\int_0^t\big(S(t-s)F(u(s))\big)(x)\,ds .
  \]
  Under these hypotheses the integrand is continuous in $s$ on $[0,t]$, so the integral is
  an ordinary one. No condition on $A$ is needed. -/)]
theorem IsGridSolution.mild [DecidableEq ι] {u₀ : ι → ℝ} {T : ℝ} {u : ℝ → ι → ℝ}
    (hu : IsGridSolution A F u₀ T u)
    (hF : ContinuousOn F (⋃ t ∈ Icc (0 : ℝ) T, range (u t)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : ι) :
    u t x = (heatSemigroup A t *ᵥ u₀) x +
      ∫ s in (0 : ℝ)..t, (heatSemigroup A (t - s) *ᵥ fun z => F (u s z)) x := by
  /-- Step 1. Fix $t$ and $x$ and put $g(s)=\big(S(t-s)u(s)\big)(x)
  =\sum_jS(t-s)_{xj}u_j(s)$ for $s\in[0,t]$. The entries of $s\mapsto S(t-s)$ have the
  derivative $(S(t-s)A)_{xj}$ (\texttt{lem:tm-matexp-hasDerivAt-apply-right}) and
  $u_j'(s)=-(Au(s))_j+F(u_j(s))$, so by the product rule
  \[
   g'(s)=\big(S(t-s)Au(s)\big)(x)+\big(S(t-s)(-Au(s)+F(u(s)))\big)(x)
   =\big(S(t-s)F(u(s))\big)(x).
  \]
  -/
  set g : ℝ → ℝ := fun s => (heatSemigroup A (t - s) *ᵥ u s) x with hg
  set g' : ℝ → ℝ := fun s => (heatSemigroup A (t - s) *ᵥ fun z => F (u s z)) x with hg'
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have huc : ContinuousOn u (Icc 0 t) := (HasDerivWithinAt.continuousOn hu.2).mono hsub
  have hSc : ∀ j, Continuous fun s : ℝ => heatSemigroup A (t - s) x j := fun j =>
    (Matrix.continuous_exp_neg_smul_apply A x j).comp (continuous_const.sub continuous_id)
  have hSd : ∀ (s : ℝ) (j : ι), HasDerivAt (fun s : ℝ => heatSemigroup A (t - s) x j)
      ((heatSemigroup A (t - s) * A) x j) s := by
    intro s j
    have h1 := Matrix.hasDerivAt_exp_neg_smul_apply' A (t - s) x j
    have h2 : HasDerivAt (fun s : ℝ => t - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have h3 := HasDerivAt.scomp (h := fun s : ℝ => t - s) s h1 h2
    simpa [heatSemigroup, Function.comp_def] using h3
  have hgd : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt g (g' s) (Icc 0 t) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun s => ∑ j, heatSemigroup A (t - s) x j * u s j)
        (∑ j, ((heatSemigroup A (t - s) * A) x j * u s j +
          heatSemigroup A (t - s) x j * gridField A F (u s) j)) (Icc 0 t) s :=
      HasDerivWithinAt.fun_sum fun j _ => (hSd s j).hasDerivWithinAt.mul
        (hasDerivWithinAt_pi.1 ((hu.2 s (hsub hs)).mono hsub) j)
    have h2 : ∑ j, ((heatSemigroup A (t - s) * A) x j * u s j +
        heatSemigroup A (t - s) x j * gridField A F (u s) j) = g' s := by
      rw [Finset.sum_add_distrib]
      change ((heatSemigroup A (t - s) * A) *ᵥ u s) x +
        (heatSemigroup A (t - s) *ᵥ gridField A F (u s)) x = _
      rw [gridField, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Pi.add_apply,
        Pi.neg_apply, add_neg_cancel_left]
    rw [← h2]
    exact h1
  /-- Step 2. $g$ is continuous on $[0,t]$ and $g'$ is continuous on $[0,t]$, because $u$
  is continuous there and $F$ is continuous on the values of $u$. By the fundamental
  theorem of calculus, $\int_0^tg'(s)\,ds=g(t)-g(0)$. -/
  have hgc : ContinuousOn g (Icc 0 t) := HasDerivWithinAt.continuousOn hgd
  have hg'c : ContinuousOn g' (Icc 0 t) := by
    have h1 : ∀ j, ContinuousOn (fun s => F (u s j)) (Icc 0 t) := fun j =>
      hF.comp ((continuous_apply j).comp_continuousOn huc) fun s hs =>
        mem_iUnion₂.2 ⟨s, hsub hs, mem_range_self j⟩
    exact continuousOn_finsetSum _ fun j _ => (hSc j).continuousOn.mul (h1 j)
  have hftc : ∫ s in (0 : ℝ)..t, g' s = g t - g 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right (by rwa [uIcc_of_le ht.1])
      (fun s hs => ?_) (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ht.1]))
    rw [min_eq_left ht.1, max_eq_right ht.1] at hs
    exact ((hgd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt
  /-- Step 3. $g(t)=\big(S(0)u(t)\big)(x)=u(t)(x)$ and $g(0)=\big(S(t)u_0\big)(x)$. -/
  have hgt : g t = u t x := by
    simp only [hg, sub_self, heatSemigroup, zero_smul, neg_zero, NormedSpace.exp_zero,
      Matrix.one_mulVec]
  have hg0 : g 0 = (heatSemigroup A t *ᵥ u₀) x := by
    simp only [hg, sub_zero, hu.1]
  rw [hftc, hgt, hg0]
  ring

end LongTime
