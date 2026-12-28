import LongTime.Grid.Flow
import LongTime.AllenCahn.Main

/-!
# The Allen–Cahn example for the true flow of the grid equation

The statements of `LongTime/AllenCahn/Main.lean` on the Allen–Cahn example (`thm:ac-zeros`,
`cor:ac-data` of the draft, with the explicit bound) take the true time map `Φ_*` as a map
that satisfies the hypothesis `ACGridFlow` (odd, order preserving, constants follow the scalar
flow). This module constructs the true map: `Φ_* = gridFlow A acReaction T` is the time-`T`
map of the grid Allen–Cahn equation `u' + A u = u - u³`, for an arbitrary grid generator `A`
(a real matrix with nonpositive off-diagonal entries and zero row sums, for instance
`-ν Δ_h` with `ν ≥ 0`). It satisfies `ACGridFlow` for every `T ≥ 0` and every box, with no
assumption on the flow, so that the statements hold for the solution of the grid equation.

## Contents

* **The reaction.** `locallyLipschitz_acReaction`, `acReaction_neg`, `acReaction_sign`
  (`F(-c) ≥ 0 ≥ F(c)` for `c ≥ 1`, so that every box `{-c 𝟏 ≤ u ≤ c 𝟏}`, `c ≥ 1`, is
  invariant), `acReaction_slope_le` (the secant slopes of `F` on `[σ - R, σ + R]` are at most
  `1 - 3 (1 - R)²`).
* **The true flow.** `exists_isGridSolution_acReaction`: for every initial state and every
  `T ≥ 0` the grid Allen–Cahn equation has a unique solution on `[0, T]`; it is bounded by
  `max {1, ‖u₀‖}` and its values are the flow. `gridFlow_acReaction_neg` (oddness),
  `monotone_gridFlow_acReaction` (order preservation on the whole space),
  `gridFlow_acReaction_const` (`Φ_T(c 𝟏) = Y_T(c) 𝟏` with the closed form `acFlow` of the
  scalar flow, for every real `c`), `scalarFlow_acReaction`, `gridFlow_acReaction_add`
  (semigroup property), `gridFlow_acReaction_iterate` (`Φ_T^J = Φ_{JT}`).
* **The instance.** `acGridFlow : ACGridFlow (gridFlow A acReaction T) T a b` for every grid
  generator `A`, every `T ≥ 0` and all real `a`, `b`.
* **Local contraction.** `acGridFlow_local_contraction`: for `0 ≤ R ≤ 1` the ball
  `\bar B_R(σ 𝟏)` is invariant and the true map is Lipschitz on it with constant
  `δ_* = e^{-[3 (1 - R)² - 1] T}`, which is less than one for `R < 1 - 1/√3` and `T > 0`.
* **The theorems for the true flow.** `ac_trueRadius_gridFlow` (`eq:ac-true` on the grid, at
  every real time), `eq_ac_both_gridFlow`, `eq_ac_zeros_gridFlow`,
  `ac_zeros_uniform_gridFlow`, `thm_ac_zeros_gridFlow` (`thm:ac-zeros`),
  `cor_ac_data_explicit_gridFlow`, `cor_ac_data_gridFlow` (`cor:ac-data`): the statements of
  `LongTime/AllenCahn/Main.lean` with `Φ_* = gridFlow A acReaction T` and without the
  hypothesis `ACGridFlow`.

## Encoding and deviations from the draft

* **Grid only.** The draft states the example on the torus and on the grid; the true map is
  constructed here for the grid.
* **The generator.** The draft takes `A = A_h = -ν Δ_h`. Every grid generator is allowed
  (`IsGridGenerator A`); no symmetry and no positivity of `ν` is used.
* **No restriction to `U₀`.** The reaction `c - c³` points inward at the ends of every
  interval `[-c, c]` with `c ≥ 1`, so the flow is defined, odd and order preserving on the
  whole space of grid functions; `R_in` and the conditions `b ≤ R_in`, `1 + R ≤ R_in` of the
  draft play no role.
* **The scalar flow.** The draft's `Y_t` is the closed form `acFlow t`; it agrees with the
  scalar flow `scalarFlow acReaction t` of the grid equation for `t ≥ 0`
  (`scalarFlow_acReaction`).
-/

open MeasureTheory Filter Topology Metric Function Set
open scoped ENNReal NNReal Matrix

namespace LongTime

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {T : ℝ}

/-! ### The reaction -/

/-- The Allen–Cahn reaction `c - c³` is locally Lipschitz. -/
@[blueprint "claim:lt-ac-reaction-lipschitz"
  (statement := /-- The Allen--Cahn reaction $F_\ast(c)=c-c^3$ (\texttt{def:lt-ac-reaction})
  is continuously differentiable, hence locally Lipschitz on $\mathbb R$. -/)]
theorem locallyLipschitz_acReaction : LocallyLipschitz acReaction := by
  have h : ContDiff ℝ 1 acReaction := by
    unfold acReaction
    fun_prop
  exact h.locallyLipschitz

/-- The Allen–Cahn reaction is odd. -/
@[blueprint "claim:lt-ac-reaction-odd"
  (statement := /-- The Allen--Cahn reaction $F_\ast(c)=c-c^3$ is odd:
  $F_\ast(-x)=-F_\ast(x)$. -/)]
theorem acReaction_neg (x : ℝ) : acReaction (-x) = -acReaction x := by
  simp only [acReaction]
  ring

/-- The Allen–Cahn reaction points inward at the ends of `[-c, c]` for `c ≥ 1`. -/
@[blueprint "claim:lt-ac-reaction-sign"
  (statement := /-- For $c\ge1$ the Allen--Cahn reaction $F_\ast(c)=c-c^3$ satisfies
  \[
   F_\ast(-c)\ge0\ge F_\ast(c),
  \]
  since $F_\ast(c)=-c(c-1)(c+1)$. So the reaction points inward at the ends of $[-c,c]$. -/)]
theorem acReaction_sign {c : ℝ} (hc : 1 ≤ c) : 0 ≤ acReaction (-c) ∧ acReaction c ≤ 0 := by
  have h := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ c) (sub_nonneg.2 hc))
    (by linarith : (0 : ℝ) ≤ c + 1)
  simp only [acReaction]
  constructor <;> nlinarith

/-- On `[σ - R, σ + R]`, `σ = ± 1` and `R ≤ 1`, the secant slopes of the Allen–Cahn reaction
are at most `1 - 3 (1 - R)²`. -/
@[blueprint "claim:lt-ac-reaction-slope"
  (statement := /-- Let $\sigma\in\{-1,1\}$ and $R\le1$. For $\sigma-R\le x<y\le\sigma+R$,
  \[
   F_\ast(y)-F_\ast(x)\le-\big(3(1-R)^2-1\big)(y-x) .
  \]
  This is the bound $F_\ast'\le1-3(1-R)^2$ on $[1-R,1+R]$ of the draft, for secant slopes
  and both signs. -/)]
theorem acReaction_slope_le {σ R : ℝ} (hσ : σ = 1 ∨ σ = -1) (hR : R ≤ 1) :
    ∀ x ∈ Icc (σ - R) (σ + R), ∀ y ∈ Icc (σ - R) (σ + R), x < y →
      acReaction y - acReaction x ≤ -(3 * (1 - R) ^ 2 - 1) * (y - x) := by
  intro x hx y hy hxy
  /-- $F_\ast(y)-F_\ast(x)=(y-x)\big(1-(x^2+xy+y^2)\big)$, and $x$, $y$ have the sign
  $\sigma$ and absolute value at least $1-R\ge0$, so $x^2,xy,y^2\ge(1-R)^2$. -/
  have h0 : 0 ≤ 1 - R := sub_nonneg.2 hR
  have h4 : acReaction y - acReaction x = (y - x) * (1 - (x ^ 2 + x * y + y ^ 2)) := by
    simp only [acReaction]
    ring
  have h5 : 3 * (1 - R) ^ 2 ≤ x ^ 2 + x * y + y ^ 2 := by
    rcases hσ with rfl | rfl
    · have h1 : (1 - R) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0 hx.1 2
      have h2 : (1 - R) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ h0 hy.1 2
      nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hy.1), hx.1, hy.1]
    · have hx' : 1 - R ≤ -x := by linarith [hx.2]
      have hy' : 1 - R ≤ -y := by linarith [hy.2]
      have h1 : (1 - R) ^ 2 ≤ (-x) ^ 2 := pow_le_pow_left₀ h0 hx' 2
      have h2 : (1 - R) ^ 2 ≤ (-y) ^ 2 := pow_le_pow_left₀ h0 hy' 2
      nlinarith [mul_nonneg (sub_nonneg.2 hx') (sub_nonneg.2 hy')]
  rw [h4]
  nlinarith [mul_nonneg (sub_nonneg.2 hxy.le) (sub_nonneg.2 h5)]

/-! ### The true flow of the grid Allen–Cahn equation -/

/-- Global existence and uniqueness for the grid Allen–Cahn equation, for every initial
state: the solution on `[0, T]` exists, is unique, is bounded by `max {1, ‖u₀‖}`, and its
value at `t` is the flow `gridFlow A acReaction t u₀`. -/
@[blueprint "lem:lt-ac-grid-solution"
  (title := /-- Global solutions of the grid Allen--Cahn equation -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}) on a finite
  grid, $T\ge0$ and $u_0$ any grid function. The grid Allen--Cahn equation
  \[
   u'+Au=u-u^3,\qquad u(0)=u_0,
  \]
  has a solution $u$ on $[0,T]$ (\texttt{def:lt-grid-solution}); every solution on $[0,T]$
  from $u_0$ agrees with $u$ on $[0,T]$; and for $t\in[0,T]$, in the maximum norm,
  \[
   \|u(t)\|\le\max\{1,\|u_0\|\},\qquad \Phi_t(u_0)=u(t),
  \]
  where $\Phi_t$ is the flow (\texttt{def:lt-grid-flow}) of the equation. -/)]
theorem exists_isGridSolution_acReaction (hA : IsGridGenerator A) (hT : 0 ≤ T) (u₀ : ι → ℝ) :
    ∃ u, IsGridSolution A acReaction u₀ T u ∧
      (∀ v, IsGridSolution A acReaction u₀ T v → EqOn v u (Icc 0 T)) ∧
      ∀ t ∈ Icc (0 : ℝ) T, ‖u t‖ ≤ max 1 ‖u₀‖ ∧ gridFlow A acReaction t u₀ = u t := by
  /-- Step 1. Put $c=\max\{1,\|u_0\|\}\ge1$. Then $u_0$ lies in the box
  $\{-c\mathbf 1\le u\le c\mathbf 1\}$, which is the closed ball of radius $c$
  (\texttt{claim:lt-ball-box-zero}), and $F_\ast(-c)\ge0\ge F_\ast(c)$
  (\texttt{claim:lt-ac-reaction-sign}). -/
  have hc1 : (1 : ℝ) ≤ max 1 ‖u₀‖ := le_max_left _ _
  have hc0 : (0 : ℝ) ≤ max 1 ‖u₀‖ := zero_le_one.trans hc1
  have hu₀ : u₀ ∈ closedBall (0 : ι → ℝ) (max 1 ‖u₀‖) := by
    rw [mem_closedBall, dist_zero_right]
    exact le_max_right _ _
  rw [closedBall_zero_eq_Icc hc0] at hu₀
  /-- Step 2. By \texttt{lem:lt-grid-flow-solution} there is a solution with values in the
  box whose values are the flow; uniqueness is \texttt{lem:lt-grid-uniqueness}. -/
  obtain ⟨u, hu, hub, huf⟩ := exists_isGridSolution_gridFlow hA locallyLipschitz_acReaction
    (acReaction_sign hc1).1 (acReaction_sign hc1).2 hu₀ hT
  refine ⟨u, hu, fun v hv => hv.eqOn locallyLipschitz_acReaction hu, fun t ht => ⟨?_, huf t ht⟩⟩
  have h := hub t ht
  rwa [← closedBall_zero_eq_Icc hc0, mem_closedBall, dist_zero_right] at h

/-- The true flow of the grid Allen–Cahn equation is odd, on the whole space. -/
@[blueprint "claim:lt-ac-grid-flow-odd"
  (statement := /-- Let $A$ be a real matrix on a finite grid and $T\ge0$. The flow $\Phi_T$
  (\texttt{def:lt-grid-flow}) of the grid Allen--Cahn equation $u'+Au=u-u^3$ is odd:
  $\Phi_T(-u_0)=-\Phi_T(u_0)$ for every grid function $u_0$. -/)]
theorem gridFlow_acReaction_neg (hT : 0 ≤ T) (u₀ : ι → ℝ) :
    gridFlow A acReaction T (-u₀) = -gridFlow A acReaction T u₀ :=
  gridFlow_neg locallyLipschitz_acReaction acReaction_neg hT u₀

/-- The true flow of the grid Allen–Cahn equation preserves order, on the whole space. -/
@[blueprint "claim:lt-ac-grid-flow-monotone"
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}) and
  $T\ge0$. The flow $\Phi_T$ of the grid Allen--Cahn equation $u'+Au=u-u^3$ preserves order
  on the whole space: if $u_0\le v_0$ then $\Phi_T(u_0)\le\Phi_T(v_0)$. -/)]
theorem monotone_gridFlow_acReaction (hA : IsGridGenerator A) (hT : 0 ≤ T) :
    Monotone (gridFlow A acReaction T) := by
  intro u₀ v₀ huv
  /-- Both states lie in the box $\{-c\mathbf 1\le u\le c\mathbf 1\}$ with
  $c=\max\{1,\|u_0\|,\|v_0\|\}\ge1$, at whose ends the reaction points inward
  (\texttt{claim:lt-ac-reaction-sign}); apply \texttt{lem:lt-grid-flow-monotone}. -/
  have hc1 : (1 : ℝ) ≤ max 1 (max ‖u₀‖ ‖v₀‖) := le_max_left _ _
  have hc0 : (0 : ℝ) ≤ max 1 (max ‖u₀‖ ‖v₀‖) := zero_le_one.trans hc1
  have hu₀ : u₀ ∈ closedBall (0 : ι → ℝ) (max 1 (max ‖u₀‖ ‖v₀‖)) := by
    rw [mem_closedBall, dist_zero_right]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hv₀ : v₀ ∈ closedBall (0 : ι → ℝ) (max 1 (max ‖u₀‖ ‖v₀‖)) := by
    rw [mem_closedBall, dist_zero_right]
    exact (le_max_right _ _).trans (le_max_right _ _)
  rw [closedBall_zero_eq_Icc hc0] at hu₀ hv₀
  exact gridFlow_monotoneOn hA locallyLipschitz_acReaction (acReaction_sign hc1).1
    (acReaction_sign hc1).2 hT hu₀ hv₀ huv

/-- Constant states follow the scalar Allen–Cahn flow `Y_T = acFlow T`, for every real
constant. -/
@[blueprint "claim:lt-ac-grid-flow-const"
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}) and
  $T\ge0$. For every real $c$ the flow of the grid Allen--Cahn equation satisfies
  \[
   \Phi_T(c\mathbf 1)=Y_T(c)\mathbf 1,
  \]
  with the closed form $Y_T$ of the scalar flow (\texttt{def:lt-ac-flow}). -/)]
theorem gridFlow_acReaction_const (hA : IsGridGenerator A) (hT : 0 ≤ T) (c : ℝ) :
    gridFlow A acReaction T (fun _ : ι => c) = fun _ => acFlow T c := by
  /-- $t\mapsto Y_t(c)$ solves $y'=y-y^3$ on $[0,T]$ with $Y_0(c)=c$
  (\texttt{claim:lt-ac-flow-ode}); apply \texttt{lem:lt-grid-flow-const}. -/
  have h := gridFlow_const hA locallyLipschitz_acReaction (y := fun t => acFlow t c) hT
    (fun t ht => (hasDerivAt_acFlow_time ht.1 c).hasDerivWithinAt)
  simpa only [acFlow_zero_time] using h

/-- The scalar flow of the Allen–Cahn reaction is the closed form `acFlow`. -/
@[blueprint "claim:lt-ac-scalar-flow"
  (statement := /-- For $T\ge0$ and every real $c$, the scalar flow
  (\texttt{def:lt-scalar-flow}) of the reaction $F_\ast(c)=c-c^3$ is the closed form of
  \texttt{def:lt-ac-flow}: the value at time $T$ of the solution of $y'=y-y^3$ from $c$ is
  $Y_T(c)=c\,(c^2+(1-c^2)e^{-2T})^{-1/2}$. -/)]
theorem scalarFlow_acReaction (hT : 0 ≤ T) (c : ℝ) : scalarFlow acReaction T c = acFlow T c := by
  have h := scalarFlow_eq locallyLipschitz_acReaction (y := fun t => acFlow t c) (T := T)
    (fun t ht => (hasDerivAt_acFlow_time ht.1 c).hasDerivWithinAt) ⟨hT, le_rfl⟩
  simpa only [acFlow_zero_time] using h

/-- The semigroup property of the true flow of the grid Allen–Cahn equation, on the whole
space. -/
@[blueprint "claim:lt-ac-grid-flow-add"
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}). For
  $s,t\ge0$ and every grid function $u_0$, the flow of the grid Allen--Cahn equation
  satisfies $\Phi_{s+t}(u_0)=\Phi_t(\Phi_s(u_0))$. -/)]
theorem gridFlow_acReaction_add (hA : IsGridGenerator A) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (u₀ : ι → ℝ) :
    gridFlow A acReaction (s + t) u₀ = gridFlow A acReaction t (gridFlow A acReaction s u₀) := by
  /-- A solution on $[0,s+t]$ exists (\texttt{lem:lt-ac-grid-solution}); apply
  \texttt{claim:lt-grid-flow-add-sol}. -/
  obtain ⟨u, hu, -, -⟩ := exists_isGridSolution_acReaction hA (add_nonneg hs ht) u₀
  exact hu.gridFlow_add locallyLipschitz_acReaction hs ht

/-- The iterates of the true time-`T` map are the flow at the times `J T`: the true rollout
states are the values of the solution at the times `J T`. -/
@[blueprint "claim:lt-ac-grid-flow-iterate"
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}) and
  $T\ge0$. For every grid function $u_0$ and every integer $J\ge0$, the true time map
  $\Phi_\ast=\Phi_T$ of the grid Allen--Cahn equation satisfies
  \[
   \Phi_\ast^{\,J}(u_0)=\Phi_{JT}(u_0)=u(JT;u_0) .
  \]
  -/)]
theorem gridFlow_acReaction_iterate (hA : IsGridGenerator A) (hT : 0 ≤ T) (u₀ : ι → ℝ) (J : ℕ) :
    (gridFlow A acReaction T)^[J] u₀ = gridFlow A acReaction (J * T) u₀ := by
  /-- Induction on $J$ with $\Phi_0=\mathrm{id}$ (\texttt{claim:lt-grid-flow-zero}) and the
  semigroup property (\texttt{claim:lt-ac-grid-flow-add}). -/
  induction J with
  | zero => simp [gridFlow_zero]
  | succ J ih =>
    rw [Function.iterate_succ_apply', ih,
      ← gridFlow_acReaction_add hA (mul_nonneg (Nat.cast_nonneg J) hT) hT]
    congr 1
    push_cast
    ring

/-- The true time-`T` map of the grid Allen–Cahn equation `u' + A u = u - u³` acts as the
Allen–Cahn flow on every box: it is odd, preserves order, and maps the constant `c 𝟏` to
`Y_T(c) 𝟏`. No assumption is made on the flow: `A` is any grid generator and `T ≥ 0`. -/
@[blueprint "lem:lt-ac-grid-flow-instance"
  (title := /-- The true flow of the grid Allen--Cahn equation -/)
  (statement := /-- Let $A$ be a grid generator (\texttt{def:lt-grid-generator}) on a finite
  grid (a real matrix with nonpositive off-diagonal entries and zero row sums, for instance
  $A_h=-\nu\Delta_h$ with $\nu\ge0$), and let $T\ge0$. The time-$T$ map
  $\Phi_\ast=\Phi_T$ (\texttt{def:lt-grid-flow}) of the grid Allen--Cahn equation
  \[
   u'+Au=u-u^3
  \]
  acts as the Allen--Cahn flow on $\{a\mathbf 1\le w\le b\mathbf 1\}$
  (\texttt{def:lt-ac-grid-flow}) for all real $a$, $b$:
  \[
   \Phi_\ast(-w)=-\Phi_\ast(w),\qquad
   w\le w'\ \Rightarrow\ \Phi_\ast(w)\le\Phi_\ast(w'),\qquad
   \Phi_\ast(c\mathbf 1)=Y_T(c)\mathbf 1 .
  \]
  So the hypothesis on the true map in \texttt{thm:ac-zeros} and \texttt{cor:ac-data} holds
  for the solution map of the grid equation, with no assumption on the flow. -/)]
theorem acGridFlow (hA : IsGridGenerator A) (hT : 0 ≤ T) (a b : ℝ) :
    ACGridFlow (gridFlow A acReaction T) T a b := by
  /-- The flow is odd on the whole space because the reaction is odd
  (\texttt{claim:lt-ac-grid-flow-odd}); it preserves order on the whole space by the
  comparison principle, since every box $\{-c\mathbf 1\le u\le c\mathbf 1\}$ with $c\ge1$
  is invariant (\texttt{claim:lt-ac-grid-flow-monotone}); and a constant state follows the
  scalar equation $y'=y-y^3$, whose solution is $Y_t(c)$
  (\texttt{claim:lt-ac-grid-flow-const}). -/
  exact ⟨fun w _ => gridFlow_acReaction_neg hT w,
    (monotone_gridFlow_acReaction hA hT).monotoneOn _,
    fun c _ => gridFlow_acReaction_const hA hT c⟩

/-! ### Local contraction of the true flow -/

/-- The local contraction of the true map stated after `eq:ac-true` in the draft, on the
grid: for `0 ≤ R ≤ 1` the ball `\bar B_R(σ 𝟏)` is invariant under the true flow, the flow is
Lipschitz there with constant `δ_* = e^{-[3 (1 - R)² - 1] T}`, and `δ_* < 1` when
`R < 1 - 1/√3` and `T > 0`. -/
@[blueprint "claim:lt-ac-grid-local-contraction"
  (title := /-- Local contraction of the true Allen--Cahn flow on the grid -/)
  (statement := /-- If $0<R<1-1/\sqrt{3}$ and $1+R\le R_{\rm in}$, the ball
  $\overline B_R(u_\ast)$ is invariant. Since $F_\ast'\le 1-3(1-R)^2$ there, the true map
  contracts with factor $\delta_\ast=e^{-[3(1-R)^2-1]T}$.

  \emph{Formalization.} For the grid Allen--Cahn equation $u'+Au=u-u^3$ with a grid
  generator $A$ (\texttt{def:lt-grid-generator}), $\sigma\in\{-1,1\}$, $u_\ast=\sigma\mathbf 1$,
  $0\le R\le1$ and $T\ge0$: the closed ball $\overline B_R(u_\ast)$ of the maximum norm is
  invariant under the flow $\Phi_T$,
  \[
   \|\Phi_T(u_0)-\Phi_T(v_0)\|\le\delta_\ast\,\|u_0-v_0\|
   \qquad(u_0,v_0\in\overline B_R(u_\ast)),
  \]
  and $\delta_\ast<1$ if $R<1-1/\sqrt3$ and $T>0$. The condition $1+R\le R_{\rm in}$ is not
  needed. The scalar part is \texttt{claim:lt-ac-local-contraction}. -/)]
theorem acGridFlow_local_contraction (hA : IsGridGenerator A) {σ R : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hR : 0 ≤ R) (hR1 : R ≤ 1) (hT : 0 ≤ T) :
    MapsTo (gridFlow A acReaction T) (closedBall (fun _ : ι => σ) R)
      (closedBall (fun _ => σ) R) ∧
    (∀ u₀ ∈ closedBall (fun _ : ι => σ) R, ∀ v₀ ∈ closedBall (fun _ : ι => σ) R,
      dist (gridFlow A acReaction T u₀) (gridFlow A acReaction T v₀) ≤
        Real.exp (-(3 * (1 - R) ^ 2 - 1) * T) * dist u₀ v₀) ∧
    (R < 1 - 1 / √3 → 0 < T → Real.exp (-(3 * (1 - R) ^ 2 - 1) * T) < 1) := by
  /-- Step 1. The ball is the box $\{(\sigma-R)\mathbf 1\le u\le(\sigma+R)\mathbf 1\}$
  (\texttt{claim:lt-ball-box}), and $F_\ast(\sigma-R)\ge0\ge F_\ast(\sigma+R)$ because
  $F_\ast(1-R)=(1-R)R(2-R)\ge0$, $F_\ast(1+R)=-(1+R)R(2+R)\le0$ and $F_\ast$ is odd. So the
  ball is invariant (\texttt{lem:lt-grid-flow-box}). -/
  have hsign : 0 ≤ acReaction (σ - R) ∧ acReaction (σ + R) ≤ 0 := by
    have h1 : 0 ≤ (1 - R) * R * (2 - R) :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 hR1) hR) (by linarith)
    have h2 : 0 ≤ (1 + R) * R * (2 + R) :=
      mul_nonneg (mul_nonneg (by linarith) hR) (by linarith)
    rcases hσ with rfl | rfl <;> simp only [acReaction] <;> constructor <;> nlinarith
  rw [closedBall_const_eq_Icc hR]
  /-- Step 2. The secant slopes of $F_\ast$ on $[\sigma-R,\sigma+R]$ are at most
  $-(3(1-R)^2-1)$ (\texttt{claim:lt-ac-reaction-slope}), so
  \texttt{lem:lt-grid-flow-lipschitz} gives the Lipschitz bound. The last claim is part of
  \texttt{claim:lt-ac-local-contraction}. -/
  refine ⟨gridFlow_mem_box hA locallyLipschitz_acReaction hsign.1 hsign.2 hT,
    fun u₀ hu₀ v₀ hv₀ => ?_, (acFlow_local_contraction hR hR1 hT).2.2⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact dist_gridFlow_le hA locallyLipschitz_acReaction hsign.1 hsign.2
    (acReaction_slope_le hσ hR1) hT hu₀ hv₀

/-! ### The theorems on the Allen–Cahn example for the true flow -/

section Unconditional

variable [Nonempty ι] {S B : Matrix ι ι ℝ} {τ σ a b : ℝ} {ρ : ℝ → ℝ} {L : ℝ≥0} {M K : ℕ}

/-- `eq:ac-true` of the draft on the grid, for the true flow and at every time `t ≥ 0`: the
true radius of `C_σ` about `σ 𝟏` at time `t` is `max {1 - Y_t(a), Y_t(b) - 1}`, and is at
most `C(a, b) e^{-2t}`. -/
@[blueprint "claim:lt-ac-grid-true-radius"
  (title := /-- The true radius of $\mathcal C_\sigma$ for the true flow on the grid -/)
  (statement := /-- On the torus and on the grid,
  \[
   R_{\mathcal C_\sigma}(t)=\max\{1-Y_t(a),Y_t(b)-1\}
   \le\max\left\{\frac{a^{-2}-1}{2},b-1\right\}e^{-2t}.
  \]

  \emph{Formalization.} This is the statement for the true flow of the grid equation. Let
  $A$ be a grid generator (\texttt{def:lt-grid-generator}) on a finite nonempty grid,
  $\sigma\in\{-1,1\}$, $0<a\le1\le b$ and $t\ge0$ real. With the flow $u(t;u_0)=\Phi_t(u_0)$
  (\texttt{def:lt-grid-flow}) of the grid Allen--Cahn equation $u'+Au=u-u^3$ and
  $R_{\mathcal C_\sigma}(t)=\sup_{u_0\in\mathcal C_\sigma}\|u(t;u_0)-\sigma\mathbf 1\|$ in
  the maximum norm (supremum in $[0,\infty]$), the displayed identity and bound hold; the
  constant is $C(a,b)$ of \texttt{def:lt-ac-entry-const}. The scalar part is
  \texttt{eq:ac-true}, and \texttt{eq:ac-entry} is the statement at the times $t=JT$ for a
  map that satisfies \texttt{def:lt-ac-grid-flow}. -/)]
theorem ac_trueRadius_gridFlow (hA : IsGridGenerator A) (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a)
    (ha1 : a ≤ 1) (hb : 1 ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    ⨆ u₀ ∈ signedBox ι σ a b, edist (gridFlow A acReaction t u₀) (fun _ => σ) =
        ENNReal.ofReal (max (1 - acFlow t a) (acFlow t b - 1)) ∧
      ⨆ u₀ ∈ signedBox ι σ a b, edist (gridFlow A acReaction t u₀) (fun _ => σ) ≤
        ENNReal.ofReal (acEntryConst a b * Real.exp (-2 * t)) := by
  /-- The time-$t$ map acts as the Allen--Cahn flow at time $t$
  (\texttt{lem:lt-ac-grid-flow-instance}); apply \texttt{eq:ac-entry} to it at the first
  step $J=1$. -/
  have h := ac_grid_trueRadius hσ ha ha1 hb ht (acGridFlow hA ht a b) 1
  simpa only [trueRadius, Function.iterate_one, Nat.cast_one, one_mul] using h

/-- `eq:ac-both` for the true flow of the grid equation: the entry criterion of
`thm:ac-zeros`, with the true state at step `J` written as the solution at time `J T`. -/
@[blueprint "claim:lt-ac-both-true"
  (title := /-- The entry criterion for the true flow -/)
  (statement := /-- This is \texttt{eq:ac-both} for the true flow of the grid equation. Let
  $A$ be a grid generator (\texttt{def:lt-grid-generator}) on a finite nonempty grid,
  $\sigma\in\{-1,1\}$, $0<a\le1\le b$, and let the model
  $\Phi_\rho$ (\texttt{def:fno-picard}) satisfy \texttt{def:lt-ac-model-condition} for
  $\sigma$ on $[a,b]$, with $T=M\tau$. Let $u(t;u_0)$ be the solution of the grid
  Allen--Cahn equation $u'+Au=u-u^3$ from $u_0$ (\texttt{def:lt-grid-flow}). For every real
  $R$ and every integer $J\ge0$,
  \[
   u(JT;u_0),\ \Phi_\rho^{\,J}(u_0)\in\overline B_R(\sigma\mathbf 1)
   \quad\text{for all }u_0\in\mathcal C_\sigma
  \]
  if and only if
  \[
   \max_{c\in\{a,b\}}\max\{|Y_{JT}(c)-1|,|\widehat Y_T^{\,J}(c)-1|\}\le R .
  \]
  -/)]
theorem eq_ac_both_gridFlow (hA : IsGridGenerator A) (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a)
    (ha1 : a ≤ 1) (hb : 1 ≤ b) (hT : T = M * τ) (hmod : ACModelCondition S B τ ρ M K σ a b L)
    (R : ℝ) (J : ℕ) :
    (∀ u ∈ signedBox ι σ a b, gridFlow A acReaction (J * T) u ∈ closedBall (fun _ => σ) R ∧
        (picardMap S B ρ M K)^[J] u ∈ closedBall (fun _ => σ) R) ↔
      max (max |acFlow (J * T) a - 1| |(scalarPicardMap τ (signedReaction σ ρ) M K)^[J] a - 1|)
        (max |acFlow (J * T) b - 1|
          |(scalarPicardMap τ (signedReaction σ ρ) M K)^[J] b - 1|) ≤ R := by
  /-- \texttt{eq:ac-both} for the true time map $\Phi_\ast=\Phi_T$
  (\texttt{lem:lt-ac-grid-flow-instance}), whose $J$-th iterate is the flow at time $JT$
  (\texttt{claim:lt-ac-grid-flow-iterate}). -/
  have hT0 : 0 ≤ T := (hmod.T_pos hT).le
  have h := eq_ac_both hσ ha ha1 hb hT hmod (acGridFlow hA hT0 a b) R J
  simpa only [gridFlow_acReaction_iterate hA hT0] using h

/-- `eq:ac-zeros` for the true flow of the grid equation. -/
@[blueprint "claim:lt-ac-zeros-limit-true"
  (title := /-- The limiting error for the true flow -/)
  (statement := /-- This is \texttt{eq:ac-zeros} for the true flow of the grid equation.
  Under the hypotheses of \texttt{claim:lt-ac-both-true}, with the true time map
  $\Phi_\ast=\Phi_T$ of the grid Allen--Cahn equation $u'+Au=u-u^3$,
  \[
   \lim_{J\to\infty}E_J[\Phi_\rho,\mathcal C_\sigma]
   =\max_{\substack{a\le c\le b\\\rho(\sigma c)=0}}|c-1| :
  \]
  the set of zeros of $c\mapsto\rho(\sigma c)$ in $[a,b]$ is nonempty, $|c-1|$ attains its
  maximum $m$ on it, and the worst-case rollout error
  $E_J[\Phi_\rho,\mathcal C_\sigma]$ against the true flow
  (\texttt{def:lt-sup-rollout-error}) converges to $m$ in $[0,\infty]$. -/)]
theorem eq_ac_zeros_gridFlow (hA : IsGridGenerator A) (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a)
    (ha1 : a ≤ 1) (hb : 1 ≤ b) (hT : T = M * τ)
    (hmod : ACModelCondition S B τ ρ M K σ a b L) :
    ∃ m : ℝ, IsGreatest ((fun c => |c - 1|) '' {c | c ∈ Icc a b ∧ ρ (σ * c) = 0}) m ∧
      Tendsto (fun J => supRolloutError (picardMap S B ρ M K) (gridFlow A acReaction T)
        (signedBox ι σ a b) J) atTop (𝓝 (ENNReal.ofReal m)) := by
  /-- \texttt{eq:ac-zeros} for the true time map, which acts as the Allen--Cahn flow at
  time $T=M\tau>0$ on the box (\texttt{lem:lt-ac-grid-flow-instance}). -/
  exact eq_ac_zeros hσ ha ha1 hb hT hmod (acGridFlow hA (hmod.T_pos hT).le a b)

/-- Last conclusion of `thm:ac-zeros` for the true flow of the grid equation. -/
@[blueprint "claim:lt-ac-zeros-uniform-true"
  (title := /-- Uniform convergence of the error for the true flow -/)
  (statement := /-- This is \texttt{claim:lt-ac-zeros-uniform} for the true flow of the grid
  equation. Under the hypotheses of \texttt{claim:lt-ac-both-true}, with the true time map
  $\Phi_\ast=\Phi_T$ of the grid Allen--Cahn equation $u'+Au=u-u^3$: if every zero of
  $f(c)=\sigma\rho(\sigma c)$ in $[a,b]$ equals $c_\rho$, then the rollout error
  (\texttt{def:lt-rollout-error}) satisfies $e_J(\Phi_\rho;u_0)\to|c_\rho-1|$ uniformly on
  $\mathcal C_\sigma$. -/)]
theorem ac_zeros_uniform_gridFlow (hA : IsGridGenerator A) (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a)
    (ha1 : a ≤ 1) (hb : 1 ≤ b) (hT : T = M * τ) (hmod : ACModelCondition S B τ ρ M K σ a b L)
    {cρ : ℝ} (huniq : ∀ c ∈ Icc a b, signedReaction σ ρ c = 0 → c = cρ) :
    TendstoUniformlyOn
      (fun J u => rolloutError (picardMap S B ρ M K) (gridFlow A acReaction T) J u)
      (fun _ => |cρ - 1|) atTop (signedBox ι σ a b) := by
  /-- \texttt{claim:lt-ac-zeros-uniform} for the true time map, which acts as the
  Allen--Cahn flow at time $T=M\tau>0$ on the box (\texttt{lem:lt-ac-grid-flow-instance}). -/
  exact ac_zeros_uniform hσ ha ha1 hb hT hmod (acGridFlow hA (hmod.T_pos hT).le a b) huniq

/-- `thm:ac-zeros` of the draft for the true flow of the grid Allen–Cahn equation: the
statement of `thm_ac_zeros` with `Φ_* = gridFlow A acReaction T` and without any hypothesis
on the true map. -/
@[blueprint "cor:lt-ac-zeros-true"
  (title := /-- Entry and limiting error, for the true flow of the grid equation -/)
  (statement := /-- This is \texttt{thm:ac-zeros} for the true flow of the grid equation.
  Let $A$ be a grid generator (\texttt{def:lt-grid-generator}) on a finite nonempty grid
  (for instance $A_h=-\nu\Delta_h$, $\nu\ge0$), with the maximum norm, and let the true map
  $\Phi_\ast=\Phi_T$ be the time-$T$ map (\texttt{def:lt-grid-flow}) of the grid
  Allen--Cahn equation $u'+Au=u-u^3$. Let $\sigma\in\{-1,1\}$, $0<a\le1\le b$, and let
  the model $\Phi_\rho=\Phi^{\rm P}_{h,M,K,\rho}$ (\texttt{def:fno-picard}) satisfy
  \texttt{def:lt-ac-model-condition} for $\sigma$ on $[a,b]$:
  $S_\tau,\mathcal B_\tau\ge0$ entrywise, $S_\tau\mathbf 1=\mathbf 1$,
  $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$, $\tau>0$, $M,K\ge1$, and for
  $f(c)=\sigma\rho(\sigma c)$,
  \[
   f(a)\ge0\ge f(b),\qquad 2ML_\rho\mathcal B_\tau\le S_\tau\ \text{entrywise},
  \]
  with a Lipschitz bound $L_\rho$ of $f$ on $[a,b]$; let $T=M\tau$. Then:
  \begin{enumerate}
  \item $\sigma\Phi_\rho(\sigma c\mathbf 1)=\widehat Y_T(c)\mathbf 1$ for every real $c$,
  with the scalar Picard map $\widehat Y_T$ of $f$ (\texttt{def:lt-scalar-picard-map});
  \item $\Phi_\rho$ maps $\mathcal C_\sigma$ into itself;
  \item for every real $R$ and $J\ge0$, both trajectories $\Phi_\ast^{\,J}(u_0)=u(JT;u_0)$
  and $\Phi_\rho^{\,J}(u_0)$ lie in $\overline B_R(\sigma\mathbf 1)$ for every
  $u_0\in\mathcal C_\sigma$ if and only if
  \[
   \max_{c\in\{a,b\}}\max\{|Y_{JT}(c)-1|,|\widehat Y_T^{\,J}(c)-1|\}\le R ;
  \]
  \item the set of zeros of $c\mapsto\rho(\sigma c)$ in $[a,b]$ is nonempty, $|c-1|$
  attains its maximum on it, and
  \[
   \lim_{J\to\infty}E_J[\Phi_\rho,\mathcal C_\sigma]
   =\max_{\substack{a\le c\le b\\\rho(\sigma c)=0}}|c-1|
  \]
  in $[0,\infty]$;
  \item if every zero of $f$ in $[a,b]$ equals $c_\rho$, then
  $e_J(\Phi_\rho;u_0)\to|c_\rho-1|$ uniformly on $\mathcal C_\sigma$.
  \end{enumerate}
  No hypothesis is made on the true map: it is the solution map of the grid equation
  (\texttt{lem:lt-ac-grid-flow-instance}). -/)]
theorem thm_ac_zeros_gridFlow (hA : IsGridGenerator A) (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a)
    (ha1 : a ≤ 1) (hb : 1 ≤ b) (hT : T = M * τ)
    (hmod : ACModelCondition S B τ ρ M K σ a b L) :
    (∀ c : ℝ, σ • picardMap S B ρ M K (fun _ => σ * c) =
      fun _ => scalarPicardMap τ (signedReaction σ ρ) M K c) ∧
    MapsTo (picardMap S B ρ M K) (signedBox ι σ a b) (signedBox ι σ a b) ∧
    (∀ (R : ℝ) (J : ℕ),
      (∀ u ∈ signedBox ι σ a b, (gridFlow A acReaction T)^[J] u ∈ closedBall (fun _ => σ) R ∧
        (picardMap S B ρ M K)^[J] u ∈ closedBall (fun _ => σ) R) ↔
      max (max |acFlow (J * T) a - 1| |(scalarPicardMap τ (signedReaction σ ρ) M K)^[J] a - 1|)
        (max |acFlow (J * T) b - 1|
          |(scalarPicardMap τ (signedReaction σ ρ) M K)^[J] b - 1|) ≤ R) ∧
    (∃ m : ℝ, IsGreatest ((fun c => |c - 1|) '' {c | c ∈ Icc a b ∧ ρ (σ * c) = 0}) m ∧
      Tendsto (fun J => supRolloutError (picardMap S B ρ M K) (gridFlow A acReaction T)
        (signedBox ι σ a b) J) atTop (𝓝 (ENNReal.ofReal m))) ∧
    ∀ cρ : ℝ, (∀ c ∈ Icc a b, signedReaction σ ρ c = 0 → c = cρ) →
      TendstoUniformlyOn
        (fun J u => rolloutError (picardMap S B ρ M K) (gridFlow A acReaction T) J u)
        (fun _ => |cρ - 1|) atTop (signedBox ι σ a b) := by
  /-- The true time map acts as the Allen--Cahn flow at time $T=M\tau>0$ on the box
  (\texttt{lem:lt-ac-grid-flow-instance}): it is odd because the reaction is odd, it
  preserves order by the comparison principle, and constants follow the scalar equation.
  Apply \texttt{thm:ac-zeros}. -/
  exact thm_ac_zeros hσ ha ha1 hb hT hmod (acGridFlow hA (hmod.T_pos hT).le a b)

/-- The explicit bound of `cor:ac-data` (`cor_ac_data_explicit`) for the true flow of the
grid Allen–Cahn equation, without any hypothesis on the true map. -/
@[blueprint "cor:lt-ac-data-explicit-true"
  (title := /-- Larger test amplitudes: the explicit bound, for the true flow -/)
  (statement := /-- This is \texttt{lem:lt-ac-data-explicit} for the true flow of the grid
  equation. Let $A$ be a grid generator (\texttt{def:lt-grid-generator}) on a finite
  nonempty grid, $T>0$, and let the true map $\Phi_\ast=\Phi_T$ be the time-$T$ map
  (\texttt{def:lt-grid-flow}) of the grid Allen--Cahn equation $u'+Au=u-u^3$. Let
  $\Pi_{\rm train}$ be a probability measure on the grid functions that satisfies
  \texttt{def:lt-ac-training-law}, $n\ge1$ and $0<\zeta<1$. With
  \[
   m_T=2Y_T(1/2)-1,\qquad N=\left\lceil\frac{4(e^{\frac12}+e^T)}{m_T}\right\rceil ,
  \]
  there is a measurable set $E$ of samples $(u_{0,1},\dots,u_{0,n})$ with
  $\Pi_{\rm train}^{\otimes n}(E)\ge1-\zeta$ such that for every sample in $E$, every
  $\sigma\in\{-1,1\}$ and every model $(S_\tau,\mathcal B_\tau,\tau,\rho,M,K)$ with
  $T=M\tau$ that satisfies \texttt{def:lt-ac-model-condition} for this $\sigma$ on
  $[1/2,2]$ and $f(c)<0$ for $3/2<c\le2$: the limit
  $m=\lim_JE_J[\Phi_\rho,\mathcal C_\sigma]
  =\max\{|c-1|:1/2\le c\le2,\ \rho(\sigma c)=0\}$ satisfies
  \[
   m\le\max\left\{\left(\frac{96N\widehat L_n[\Phi_\rho]}{m_T^2}\right)^{\frac13},
   \frac{48N\log(16N/\zeta)}{n}\right\},
  \]
  where $\widehat L_n[\Phi_\rho]$ is the empirical one-step risk of the model against the
  true flow on the sample, in the maximum norm (\texttt{def:lt-emp-risk}), and
  $\limsup_JL_J[\Phi_\rho,\Pi_{\rm test}]\le m^2$ for every probability measure
  $\Pi_{\rm test}$ with $\Pi_{\rm test}(\mathcal C_\sigma)=1$. The event depends on the
  inputs only; the model is quantified after the event and may depend on the sample. -/)]
theorem cor_ac_data_explicit_gridFlow (hA : IsGridGenerator A) {n : ℕ} (hn : 0 < n)
    (Ptrain : Measure (ι → ℝ)) [IsProbabilityMeasure Ptrain] (hP : ACTrainingLaw Ptrain)
    (hT : 0 < T) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ E : Set (Fin n → ι → ℝ), MeasurableSet E ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => Ptrain).real E ∧
      ∀ D ∈ E, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        ∀ (S B : Matrix ι ι ℝ) (τ : ℝ) (ρ : ℝ → ℝ) (L : ℝ≥0) (M K : ℕ),
        ACModelCondition S B τ ρ M K σ (1 / 2) 2 L → T = M * τ →
        (∀ c ∈ Ioc (3 / 2 : ℝ) 2, signedReaction σ ρ c < 0) →
        ∃ m : ℝ,
          IsGreatest ((fun c => |c - 1|) '' {c | c ∈ Icc (1 / 2 : ℝ) 2 ∧ ρ (σ * c) = 0}) m ∧
          Tendsto (fun J => supRolloutError (picardMap S B ρ M K) (gridFlow A acReaction T)
            (signedBox ι σ (1 / 2) 2) J) atTop (𝓝 (ENNReal.ofReal m)) ∧
          m ≤ max ((96 * acDataCount T *
                empRisk (picardMap S B ρ M K) (gridFlow A acReaction T) D /
              acDisplacementConst T ^ 2) ^ (1 / 3 : ℝ))
            (48 * acDataCount T * Real.log (16 * acDataCount T / ζ) / n) ∧
          ∀ Ptest : Measure (ι → ℝ), IsProbabilityMeasure Ptest →
            (∀ᵐ u ∂Ptest, u ∈ signedBox ι σ (1 / 2) 2) →
            limsup (fun J => risk (picardMap S B ρ M K) (gridFlow A acReaction T) Ptest J)
              atTop ≤ m ^ 2 := by
  /-- The true time map acts as the Allen--Cahn flow at time $T$ on
  $\{\frac12\mathbf 1\le w\le2\cdot\mathbf 1\}$ (\texttt{lem:lt-ac-grid-flow-instance});
  apply \texttt{lem:lt-ac-data-explicit}. -/
  exact cor_ac_data_explicit hn Ptrain hP hT (acGridFlow hA hT.le (1 / 2) 2) hζ hζ1

/-- `cor:ac-data` of the draft for the true flow of the grid Allen–Cahn equation: the
statement of `cor_ac_data` with `Φ_* = gridFlow A acReaction T` and without any hypothesis
on the true map. -/
@[blueprint "cor:lt-ac-data-true"
  (title := /-- Larger test amplitudes, for the true flow of the grid equation -/)
  (statement := /-- This is \texttt{cor:ac-data} for the true flow of the grid equation.
  Take $[a,b]=[1/2,2]$. Let $A$ be a grid generator (\texttt{def:lt-grid-generator}) on a
  finite nonempty grid, $T>0$, and let the true map $\Phi_\ast=\Phi_T$ be the time-$T$ map
  (\texttt{def:lt-grid-flow}) of the grid Allen--Cahn equation $u'+Au=u-u^3$. Let
  $\Pi_{\rm train}$ be a probability measure on the grid functions with
  $\Pi_{\rm train}\ge\frac12\Pi_{\rm unif}$ (\texttt{def:lt-ac-training-law}: with
  probability $1/2$ a constant drawn uniformly on $[-3/2,3/2]$, otherwise any law), and
  draw $n\ge1$ i.i.d.\ training inputs from it. For $0<\zeta<1$ there is a measurable set
  $E$ of samples with $\Pi_{\rm train}^{\otimes n}(E)\ge1-\zeta$ such that for every sample
  in $E$, every $\sigma\in\{-1,1\}$ and every model
  $(S_\tau,\mathcal B_\tau,\tau,\rho,M,K)$ with $T=M\tau$ that satisfies
  \texttt{def:lt-ac-model-condition} for this $\sigma$ on $[1/2,2]$ and $f(c)<0$ for
  $3/2<c\le2$,
  \[
   \lim_{J\to\infty}E_J[\Phi_\rho,\mathcal C_\sigma]
   \le C_T'\max\left\{\widehat L_n[\Phi_\rho]^{\frac13},\frac{\log(2/\zeta)}{n}\right\},
  \]
  with the explicit constant $C_T'$ of \texttt{def:lt-ac-data-const}, which depends only
  on $T$. The limit exists and equals
  $\max\{|c-1|:1/2\le c\le2,\ \rho(\sigma c)=0\}$. For every probability measure
  $\Pi_{\rm test}$ with $\Pi_{\rm test}(\mathcal C_\sigma)=1$,
  $\limsup_JL_J[\Phi_\rho,\Pi_{\rm test}]$ is at most the square of the bound. Here
  $\widehat L_n[\Phi_\rho]$ is the empirical one-step risk of the model against the true
  flow on the sample, in the maximum norm (\texttt{def:lt-emp-risk}). The event covers both
  signs and depends on the inputs only; the model is quantified after the event and may
  depend on the sample. No hypothesis is made on the true map: it is the solution map of
  the grid equation (\texttt{lem:lt-ac-grid-flow-instance}). -/)]
theorem cor_ac_data_gridFlow (hA : IsGridGenerator A) {n : ℕ} (hn : 0 < n)
    (Ptrain : Measure (ι → ℝ)) [IsProbabilityMeasure Ptrain] (hP : ACTrainingLaw Ptrain)
    (hT : 0 < T) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ E : Set (Fin n → ι → ℝ), MeasurableSet E ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => Ptrain).real E ∧
      ∀ D ∈ E, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        ∀ (S B : Matrix ι ι ℝ) (τ : ℝ) (ρ : ℝ → ℝ) (L : ℝ≥0) (M K : ℕ),
        ACModelCondition S B τ ρ M K σ (1 / 2) 2 L → T = M * τ →
        (∀ c ∈ Ioc (3 / 2 : ℝ) 2, signedReaction σ ρ c < 0) →
        ∃ m : ℝ,
          IsGreatest ((fun c => |c - 1|) '' {c | c ∈ Icc (1 / 2 : ℝ) 2 ∧ ρ (σ * c) = 0}) m ∧
          Tendsto (fun J => supRolloutError (picardMap S B ρ M K) (gridFlow A acReaction T)
            (signedBox ι σ (1 / 2) 2) J) atTop (𝓝 (ENNReal.ofReal m)) ∧
          m ≤ acDataConst T *
            max (empRisk (picardMap S B ρ M K) (gridFlow A acReaction T) D ^ (1 / 3 : ℝ))
              (Real.log (2 / ζ) / n) ∧
          ∀ Ptest : Measure (ι → ℝ), IsProbabilityMeasure Ptest →
            (∀ᵐ u ∂Ptest, u ∈ signedBox ι σ (1 / 2) 2) →
            limsup (fun J => risk (picardMap S B ρ M K) (gridFlow A acReaction T) Ptest J)
                atTop ≤
              (acDataConst T *
                max (empRisk (picardMap S B ρ M K) (gridFlow A acReaction T) D ^ (1 / 3 : ℝ))
                  (Real.log (2 / ζ) / n)) ^ 2 := by
  /-- The true time map acts as the Allen--Cahn flow at time $T$ on
  $\{\frac12\mathbf 1\le w\le2\cdot\mathbf 1\}$ (\texttt{lem:lt-ac-grid-flow-instance});
  apply \texttt{cor:ac-data}. -/
  exact cor_ac_data hn Ptrain hP hT (acGridFlow hA hT.le (1 / 2) 2) hζ hζ1

end Unconditional

end LongTime
