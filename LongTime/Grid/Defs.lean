import Mathlib
import Architect

/-!
# The grid heat semigroup and the true grid flow (definitions)

Definition module for the grid version of the scalar reaction–diffusion equation of the draft
(`eq:rd`: `∂_t u + A u = F(u)`, `u(0) = u₀`, with `A = A_h = -ν Δ_h`), for the heat pair
`S(t) = e^{-t A_h}`, `𝓑_τ = ∫₀^τ S(s) ds` of the grid models and for the constant
`∫₀^τ e^{λ_h s} ds` of `eq:rd-domination`. It imports no theorem module.

## Encoding

* **Grid.** As in the other modules, the grid is a finite type `ι`, grid functions are
  `ι → ℝ` with the pointwise order and the maximum norm, the constant function `c 𝟏` is
  `fun _ => c`, and matrices act by `Matrix.mulVec` (`A *ᵥ u`).
* **Generator.** No statement on the heat semigroup or on the true flow uses more of the
  matrix `A_h` than two properties: its off-diagonal entries are nonpositive and `A_h 𝟏 = 0`.
  They are collected in `IsGridGenerator A`, and the definitions below take an arbitrary real
  matrix `A : Matrix ι ι ℝ`.
* **Periodic Laplacian.** `gridLaplacian d m ν h` is the matrix of `A_h = -ν Δ_h` on the
  periodic grid `Fin d → ZMod m` (`d` axes, `m ≥ 1` points per axis, `m ^ d` grid points).
  The grid point `x` stands for the point `h x` of the draft, and `x ± h e_ℓ` is
  `x ± Pi.single ℓ 1`, computed modulo `m`. The spacing `h` and the diffusivity `ν` are real
  parameters; for `h = 0` the matrix is `0` (division by zero).
* **The number `λ_h`.** The draft sets `λ_h = max_i (A_h)_{ii}`. The maximum is not formed:
  the statements take any real `lam` with `A i i ≤ lam` for all `i`.
* **Semigroup.** `heatSemigroup A t` is the matrix exponential `e^{-t A}`
  (`NormedSpace.exp`), for every real `t`.
* **Duhamel matrix.** `duhamelMatrix A τ` is `𝓑_τ = ∫₀^τ e^{-s A} ds`, with the integral
  taken entry by entry (an interval integral of a continuous real function for each entry).
* **Comparison constant.** `heatCompConst lam τ` is `∫₀^τ e^{lam s} ds`, the upper bound of
  the draft for its least comparison constant `γ_τ`.
* **Solutions.** The draft speaks of mild solutions. On a finite grid the mild equation and
  the system of ordinary differential equations `u' = -A u + F(u)`, `u(0) = u₀`, describe
  the same continuous functions (for `0 ≤ T` and a continuous reaction `F`; that a solution
  of the system satisfies the mild equation is proved in `LongTime/Grid/Flow.lean`, the
  converse is not formalized). The definition `IsGridSolution A F u₀ T u`
  uses the differential form, with the derivative taken within `[0, T]`. The function `u` is
  defined on all of `ℝ`; only its values on `[0, T]` and at `0` enter.
* **True flow.** `gridFlow A F T u₀` is the value at time `T` of a chosen solution on
  `[0, T]` from `u₀`, and `u₀` itself if there is none. It is the time-`T` map `Φ_*` of the
  draft when `0 ≤ T` and the solution is unique. No existence or uniqueness statement is
  part of this module.
* **Scalar flow.** `scalarFlow F t c` is the draft's `Y_t(c)`, the value at time `t` of the
  solution of `y' = F(y)` from `c`. It is the grid flow on the grid with one point (`Unit`)
  and the zero matrix.
-/

open Set
open scoped Matrix

namespace LongTime

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of `A_h = -ν Δ_h` on the periodic grid `Fin d → ZMod m` with `m` points per
axis:
`(A_h u)(x) = -(ν / h²) ∑_ℓ (u(x + e_ℓ) - 2 u(x) + u(x - e_ℓ))`, where `e_ℓ = Pi.single ℓ 1`
and the sums `x ± e_ℓ` are taken modulo `m`. The entry at `(x, y)` counts, for each axis `ℓ`,
`2` if `y = x`, `-1` if `y = x + e_ℓ` and `-1` if `y = x - e_ℓ`; the three cases may
coincide, so the formula is right also for `m = 1` (where the matrix is `0`) and for `m = 2`
(where `x + e_ℓ = x - e_ℓ` and the entry at this neighbour is `-2 ν / h²`). For `h = 0` the
factor `ν / h ^ 2` is `0` in Lean and the matrix is `0`.

The formula does not use the instance `[NeZero m]` (`m ≥ 1`). It is part of the signature
because the grid `Fin d → ZMod m` is finite only for `m ≥ 1` (`ZMod 0` is `ℤ`), and every
statement on the matrix needs a finite grid. -/
@[blueprint "def:lt-grid-laplacian"
  (statement := /-- Let $d\ge0$ and $m\ge1$ be integers and let $\nu$, $h$ be real. On the
  periodic grid $(\mathbb Z/m\mathbb Z)^d$ with $m$ points per axis (the grid point $x$
  stands for the point $hx$ of the draft) set
  \[
   (\Delta_h u)(x)=h^{-2}\sum_{\ell=1}^d[u(x+e_\ell)-2u(x)+u(x-e_\ell)],\qquad
   A_h=-\nu\Delta_h ,
  \]
  where $e_\ell$ are the coordinate vectors and $x\pm e_\ell$ is computed modulo $m$. The
  matrix of $A_h$ is
  \[
   (A_h)_{xy}=\frac{\nu}{h^2}\sum_{\ell=1}^d
   \big(2\delta_{y,x}-\delta_{y,x+e_\ell}-\delta_{y,x-e_\ell}\big),
  \]
  with the Kronecker symbol $\delta$. The formula covers $m=1$, where $A_h=0$, and $m=2$,
  where $x+e_\ell=x-e_\ell$ and the entry at this neighbour is $-2\nu/h^2$.

  \emph{Formalization.} $\nu$ and $h$ are arbitrary real numbers. For $h=0$ the quotient
  $\nu/h^2$ is $0$ and $A_h=0$. The condition $\nu\ge0$ is a hypothesis of the statements
  that need it. -/)]
noncomputable def gridLaplacian (d m : ℕ) [NeZero m] (ν h : ℝ) :
    Matrix (Fin d → ZMod m) (Fin d → ZMod m) ℝ :=
  Matrix.of fun x y => ν / h ^ 2 * ∑ ℓ : Fin d,
    (2 * (if y = x then 1 else 0) - (if y = x + Pi.single ℓ 1 then 1 else 0)
      - (if y = x - Pi.single ℓ 1 then 1 else 0))

/-- The structural hypotheses on the matrix `A` of the grid equation `u' + A u = F(u)`: the
off-diagonal entries of `A` are nonpositive and `A 𝟏 = 0` (every row sums to zero). They hold
for `A_h = -ν Δ_h` with `ν ≥ 0`, and they are all that the statements on the heat semigroup
`e^{-t A}` and on the true grid flow use. Symmetry of `A` is not included. -/
@[blueprint "def:lt-grid-generator"
  (statement := /-- A real matrix $A$ on a finite grid is a \emph{grid generator} if its
  off-diagonal entries are nonpositive and its rows sum to zero:
  \[
   A_{ij}\le0\quad(i\ne j),\qquad A\mathbf 1=0 .
  \]
  Equivalently, $H=-A$ has nonnegative off-diagonal entries and $H\mathbf 1=0$. These are
  the properties of $A_h=-\nu\Delta_h$, $\nu\ge0$, that the statements on the heat semigroup
  $S(t)=e^{-tA}$ and on the true flow of the grid equation use: positivity of $S(t)$,
  $S(t)\mathbf 1=\mathbf 1$, the comparison of solutions and the reduction to the scalar
  equation on constants. Symmetry of $A$ is not part of the definition. -/)]
structure IsGridGenerator (A : Matrix ι ι ℝ) : Prop where
  /-- The off-diagonal entries of `A` are nonpositive. -/
  offDiag_nonpos : ∀ i j, i ≠ j → A i j ≤ 0
  /-- `A` annihilates constants: every row of `A` sums to zero. -/
  mulVec_one : A *ᵥ (fun _ => (1 : ℝ)) = 0

/-- The semigroup `S(t) = e^{-t A}` of a real matrix `A` on the grid: the matrix exponential
of `-(t • A)`. For `A = A_h` it is the heat semigroup of the periodic grid. It is defined for
every real `t` and every matrix `A`. -/
@[blueprint "def:lt-heat-semigroup"
  (statement := /-- For a real matrix $A$ on a finite grid and a real $t$,
  \[
   S(t)=e^{-tA}=\sum_{k=0}^\infty\frac{(-tA)^k}{k!} .
  \]
  For $A=A_h$ this is the heat semigroup of the periodic grid, and $S_\tau=S(\tau)$ is the
  linear part of the grid models. It is defined for every real $t$ and every matrix $A$;
  the statements on positivity and contraction assume $t\ge0$ and a grid generator $A$
  (\texttt{def:lt-grid-generator}). -/)]
noncomputable def heatSemigroup (A : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  NormedSpace.exp (-(t • A))

/-- The Duhamel matrix `𝓑_τ = ∫₀^τ e^{-s A} ds` of a real matrix `A` on the grid, with the
integral taken entry by entry: the entry at `(i, j)` is the interval integral of the
continuous function `s ↦ heatSemigroup A s i j` over `[0, τ]`. For `τ < 0` the interval
integral is the oriented one, `-∫_τ^0`. -/
@[blueprint "def:lt-duhamel-matrix"
  (statement := /-- For a real matrix $A$ on a finite grid and a real $\tau$,
  \[
   \mathcal B_\tau=\int_0^\tau S(s)\,ds,\qquad
   (\mathcal B_\tau)_{ij}=\int_0^\tau\big(e^{-sA}\big)_{ij}\,ds ,
  \]
  the integral being taken entry by entry. Every entry of $S(s)=e^{-sA}$ is a continuous
  function of $s$, so these are integrals of continuous functions. For $\tau<0$ the integral
  is the oriented one, $\int_0^\tau=-\int_\tau^0$; the statements assume $\tau\ge0$. -/)]
noncomputable def duhamelMatrix (A : Matrix ι ι ℝ) (τ : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∫ s in (0 : ℝ)..τ, heatSemigroup A s i j

/-- The constant `γ = ∫₀^τ e^{λ s} ds` of `eq:rd-domination`: with `λ = λ_h`, an upper bound
of the diagonal of `A_h`, it is the draft's upper bound of the least constant `γ_τ` with
`𝓑_τ ≤ γ_τ S_τ` entrywise. For `τ < 0` the interval integral is the oriented one. -/
@[blueprint "def:lt-heat-comp-const"
  (statement := /-- For real $\lambda$ and $\tau$,
  \[
   \gamma(\lambda,\tau)=\int_0^\tau e^{\lambda s}\,ds ,
  \]
  which is $(e^{\lambda\tau}-1)/\lambda$ for $\lambda\ne0$ and $\tau$ for $\lambda=0$. With
  $\lambda=\lambda_h=\max_i(A_h)_{ii}$ it is the upper bound of the least comparison
  constant $\gamma_\tau$ in \texttt{eq:rd-domination}:
  $\mathcal B_\tau\le\gamma(\lambda_h,\tau)\,S_\tau$ entrywise for $\tau\ge0$. For $\tau<0$
  the integral is the oriented one, $\int_0^\tau=-\int_\tau^0$. -/)]
noncomputable def heatCompConst (lam τ : ℝ) : ℝ := ∫ s in (0 : ℝ)..τ, Real.exp (lam * s)

/-- The right-hand side `u ↦ -A u + F(u)` of the grid reaction–diffusion equation
`u' + A u = F(u)`, where the reaction `F` acts pointwise: the value at the grid point `x` is
`-(A u)(x) + F(u(x))`. -/
@[blueprint "def:lt-grid-field"
  (statement := /-- For a real matrix $A$ on a finite grid and $F:\mathbb R\to\mathbb R$,
  the right-hand side of the grid reaction--diffusion equation $u'+Au=F(u)$
  (\texttt{eq:rd} with $A_\ast=A$) is the vector field
  \[
   G(u)=-Au+F(u),\qquad G(u)(x)=-(Au)(x)+F(u(x)),
  \]
  where $F$ acts pointwise on grid functions. -/)]
def gridField (A : Matrix ι ι ℝ) (F : ℝ → ℝ) (u : ι → ℝ) : ι → ℝ :=
  -(A *ᵥ u) + fun x => F (u x)

/-- `IsGridSolution A F u₀ T u` says that `u : ℝ → ι → ℝ` solves the grid equation
`u' + A u = F(u)` on `[0, T]` from the initial state `u₀`: `u 0 = u₀`, and at every
`t ∈ [0, T]` the function `u` has the derivative `-A u(t) + F(u(t))` within `[0, T]`
(one-sided at the two ends). The values of `u` outside `[0, T]` play no role, except `u 0`.

For `T ≤ 0` the differential condition is empty (the interval `[0, T]` is empty for `T < 0`
and is the single point `0` for `T = 0`, where every vector is a derivative within the
interval), so that the definition reduces to `u 0 = u₀`. -/
@[blueprint "def:lt-grid-solution"
  (statement := /-- Let $A$ be a real matrix on a finite grid, $F:\mathbb R\to\mathbb R$,
  $u_0$ a grid function and $T$ a real number. A function $u$ from $\mathbb R$ to the grid
  functions is a \emph{solution on $[0,T]$ from $u_0$} of the grid equation $u'+Au=F(u)$ if
  \[
   u(0)=u_0,\qquad u'(t)=-Au(t)+F(u(t))\quad\text{for all }t\in[0,T],
  \]
  where $u'(t)$ is the derivative of $u$ relative to $[0,T]$ (one-sided at $0$ and at $T$).
  The values of $u$ outside $[0,T]$ play no role, except $u(0)$.

  The draft speaks of mild solutions, that is, of the equation (\texttt{eq:mild})
  \[
   u(t)=S(t)u_0+\int_0^tS(t-s)F(u(s))\,ds\quad\text{for all }t\in[0,T],\qquad S(t)=e^{-tA}.
  \]
  On a finite grid, for $T\ge0$ and continuous $F$, the continuous solutions of the mild
  equation are the solutions in the above sense. This equivalence is not part of the
  definition, which uses the differential form; that a solution in the above sense satisfies
  the mild equation is \texttt{lem:lt-grid-mild}, and the converse is not formalized.

  \emph{Formalization.} For $T\le0$ the differential condition is empty ($[0,T]$ is empty
  for $T<0$, and for $T=0$ it is a single point, relative to which every vector is a
  derivative), so that the definition reduces to $u(0)=u_0$. The statements assume
  $T\ge0$. -/)]
def IsGridSolution (A : Matrix ι ι ℝ) (F : ℝ → ℝ) (u₀ : ι → ℝ) (T : ℝ) (u : ℝ → ι → ℝ) :
    Prop :=
  u 0 = u₀ ∧ ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt u (gridField A F (u t)) (Icc 0 T) t

open Classical in
/-- The time-`T` map of the grid equation `u' + A u = F(u)`: `gridFlow A F T u₀` is the value
`u T` of a solution `u` on `[0, T]` from `u₀` (`IsGridSolution A F u₀ T u`), chosen by
`Classical.choose` among all of them.

Junk values. If there is no solution on `[0, T]` from `u₀`, the value is the default `u₀`.
The value is meaningful only when `0 ≤ T` and the solution on `[0, T]` is unique (for
instance when `F` is locally Lipschitz): then it is `u T` for every solution `u`. If there
are several solutions, it is the value of one of them. For `T < 0` every function with
`u 0 = u₀` is a solution and the value is an unspecified grid function. -/
@[blueprint "def:lt-grid-flow"
  (statement := /-- Let $A$ be a real matrix on a finite grid, $F:\mathbb R\to\mathbb R$,
  $T$ a real number and $u_0$ a grid function. The time-$T$ map of the grid equation
  $u'+Au=F(u)$ is
  \[
   \Phi_T(u_0)=u(T),
  \]
  where $u$ is a solution on $[0,T]$ from $u_0$ (\texttt{def:lt-grid-solution}). For
  $A=A_h$ this is the true map $\Phi_\ast$ of the draft on the grid.

  \emph{Formalization.} The solution $u$ is chosen once and for all among the solutions on
  $[0,T]$ from $u_0$. If there is no solution on $[0,T]$ from $u_0$, then
  $\Phi_T(u_0)=u_0$ by convention. The value is meaningful only for $T\ge0$ and when the
  solution on $[0,T]$ is unique (for instance when $F$ is locally Lipschitz): then
  $\Phi_T(u_0)=u(T)$ for every solution $u$ on $[0,T]$ from $u_0$. For $T<0$ every $u$ with
  $u(0)=u_0$ is a solution in the sense of \texttt{def:lt-grid-solution}, and
  $\Phi_T(u_0)$ is an unspecified grid function. -/)]
noncomputable def gridFlow (A : Matrix ι ι ℝ) (F : ℝ → ℝ) (T : ℝ) (u₀ : ι → ℝ) : ι → ℝ :=
  if h : ∃ u, IsGridSolution A F u₀ T u then h.choose T else u₀

/-- The flow `Y_t(c)` of the scalar equation `y' = F(y)`: the value at time `t` of the
solution from `c`. It is defined as the grid flow on the grid with one point (`Unit`) and the
zero matrix, applied to the constant `c`: `gridFlow 0 F t (fun _ => c) ()`.

Junk values, as for `gridFlow`: the value is `c` if `y' = F(y)` has no solution on `[0, t]`
from `c`, and it is meaningful only when `0 ≤ t` and the solution on `[0, t]` is unique. -/
@[blueprint "def:lt-scalar-flow"
  (statement := /-- For $F:\mathbb R\to\mathbb R$ and real $t$, $c$,
  \[
   Y_t(c)=y(t),\qquad y'=F(y)\ \text{on }[0,t],\quad y(0)=c ,
  \]
  the value at time $t$ of the solution of the scalar equation from $c$.

  \emph{Formalization.} By definition, $Y_t(c)$ is the value of $\Phi_t(c\mathbf 1)$ at the
  single grid point, where $\Phi_t$ is the grid flow (\texttt{def:lt-grid-flow}) for the
  grid with one point and $A=0$.
  Hence $Y_t(c)=c$ by convention if $y'=F(y)$ has no solution on $[0,t]$ from $c$, and the
  value is meaningful only for $t\ge0$ and when the solution on $[0,t]$ is unique (for
  instance when $F$ is locally Lipschitz). -/)]
noncomputable def scalarFlow (F : ℝ → ℝ) (t c : ℝ) : ℝ :=
  gridFlow (0 : Matrix Unit Unit ℝ) F t (fun _ => c) ()

/-! ### Unfolding lemmas -/

/-- The entries of the periodic grid Laplacian. -/
theorem gridLaplacian_apply (d m : ℕ) [NeZero m] (ν h : ℝ) (x y : Fin d → ZMod m) :
    gridLaplacian d m ν h x y = ν / h ^ 2 * ∑ ℓ : Fin d,
      (2 * (if y = x then 1 else 0) - (if y = x + Pi.single ℓ 1 then 1 else 0)
        - (if y = x - Pi.single ℓ 1 then 1 else 0)) :=
  rfl

/-- The entries of the Duhamel matrix are the integrals of the entries of the semigroup. -/
@[simp]
theorem duhamelMatrix_apply (A : Matrix ι ι ℝ) (τ : ℝ) (i j : ι) :
    duhamelMatrix A τ i j = ∫ s in (0 : ℝ)..τ, heatSemigroup A s i j :=
  rfl

omit [DecidableEq ι] in
/-- The value of the grid vector field at a grid point. -/
@[simp]
theorem gridField_apply (A : Matrix ι ι ℝ) (F : ℝ → ℝ) (u : ι → ℝ) (x : ι) :
    gridField A F u x = -(A *ᵥ u) x + F (u x) :=
  rfl

omit [DecidableEq ι] in
/-- If the grid equation has a solution on `[0, T]` from `u₀`, then `gridFlow A F T u₀` is
the value at `T` of one of its solutions. -/
theorem gridFlow_spec {A : Matrix ι ι ℝ} {F : ℝ → ℝ} {T : ℝ} {u₀ : ι → ℝ}
    (h : ∃ u, IsGridSolution A F u₀ T u) :
    ∃ u, IsGridSolution A F u₀ T u ∧ gridFlow A F T u₀ = u T :=
  ⟨h.choose, h.choose_spec, dite_eq_left h⟩

omit [DecidableEq ι] in
/-- If the grid equation has no solution on `[0, T]` from `u₀`, then `gridFlow A F T u₀` is
the default value `u₀`. -/
theorem gridFlow_of_not_exists {A : Matrix ι ι ℝ} {F : ℝ → ℝ} {T : ℝ} {u₀ : ι → ℝ}
    (h : ¬∃ u, IsGridSolution A F u₀ T u) : gridFlow A F T u₀ = u₀ :=
  dite_eq_right h

/-! ### Non-vacuity

The zero matrix (no diffusion) is a grid generator. On the grid with one point it is the
matrix in the definition of `scalarFlow`. -/

omit [DecidableEq ι] in
/-- The zero matrix satisfies `IsGridGenerator`. -/
theorem isGridGenerator_zero : IsGridGenerator (0 : Matrix ι ι ℝ) where
  offDiag_nonpos _ _ _ := le_rfl
  mulVec_one := Matrix.zero_mulVec _

end LongTime
