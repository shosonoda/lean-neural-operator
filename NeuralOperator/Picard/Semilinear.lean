import NeuralOperator.Picard.WellPosed
import NeuralOperator.Picard.Covering
import NeuralOperator.ToMathlib.DuhamelOperator

/-!
# The semilinear Picard map and Proposition B.1 (`prop:ass_app`)

Theorem module for Appendix B of the paper: a sufficient condition on the equation class
`Ω_eq = 𝒜 × 𝓕` for the uniform Picard contraction assumption (Assumption 3.1).

## Encoding

* `X` is a compact space (the closure of `D`, or the torus) and `E = C(X, ℝ)` with the sup
  norm; `InitialData X R`, `SolutionSpace X T M`, `QuerySpace X T` are the concrete carrier of
  `NeuralOperator/Setting/Picard.lean`.
* The linear part of an equation is a family `S : ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)` (the paper's
  `S_A(t)`), the nonlinearity is a function `F : ℝ → ℝ` acting pointwise through the
  superposition operator `Duhamel.superposition F`.
* `semilinearPicardMap S F u₀ u` is the Picard map
  `𝒯_{ω,u₀}[u](t) = S(t) u₀ + ∫₀ᵗ S(t - τ) F(u(τ)) dτ` (`eq:picard-map-omega`) as a self-map of
  `U_M = SolutionSpace X T M`. It is `Duhamel.picardBall S (Duhamel.superposition F) M u₀ u`,
  a total definition; `semilinearPicardMap_apply` says that under the hypotheses of the
  proposition it has the Duhamel form (no junk branch is taken).
* The equations are indexed by an arbitrary type `Ω` through `S : Ω → ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)`
  and `F : Ω → ℝ → ℝ`. The paper's `Ω_eq = 𝒜 × 𝓕` is the case `S (A, F) = S_A`, `F (A, F) = F`.
* `IsSemilinearClass S F T R M C L δ` bundles the hypotheses of the proposition, with explicit
  constants `C` (the paper's `C_𝒜(T)`) and `L` (the paper's `L_𝓕(M)`).

## Statements

* `prop_ass_app_contraction`, `prop_ass_app_init`: the two inequalities of Assumption 3.1 with
  `δ` and `C_S = C`; `semilinearPicardMap_apply`: well-definedness.
* `semilinearPicardSystem h`: the resulting `PicardSystem` (through `PicardSystem.ofConcrete`),
  with `δ`, `C_S = C`, `M` as stated (`rfl` lemmas). `prop_ass_app` collects everything.
* `semilinear_solution_mild`: the solution operator `𝒢_ω` of this system solves the mild
  formulation (P').
* `dist_semilinear_base_le`: every state of `U_M` lies within `M` of the base point `0`, so the
  solutions satisfy the hypothesis `d(𝒢_ω(u₀), 0) ≤ M` of Lemmas 4.1 and 4.2 (the truncation
  error `M δ^ℓ` for semilinear classes is `semilinear_truncation_error` in
  `NeuralOperator/Torus/Contraction.lean`, which imports both this module and the lemmas).
* `dist_semilinearPicardMap_nonlin_le`, `paramEDist_semilinear_le`: two equations with the same
  linear part and nonlinearities at uniform distance `η` on `[-M, M]` satisfy
  `d_Ω(ω, ω') ≤ T C η`.
* `rem_common_local_time`, `rem_common_local_time_zero`,
  `IsSemilinearClass.of_common_local_time` (the remark "Choice of a common local time",
  `eq:B:common-local-time`): common bounds `C_S`, `L` with `C_S R < M` give a positive time
  `min{(M - C_S R) / (C_S L M), δ / (C_S L)}` below which the conditions `con-map_key` hold, and
  hence the hypotheses of the proposition for every `0 ≤ T ≤ min{T₀, …}`.
* Continuity and measurability on the concrete carrier (`continuous_uncurry_b`,
  `continuous_uncurry_solutionEval`, `measurable_uncurry_b`, `measurable_uncurry_solutionEval`):
  the hypotheses "jointly measurable" of the theorems of Sections 4 and 5 hold for every
  Picard system on the concrete carrier with point evaluation, for the Borel σ-algebras.

## Deviations from the paper

* **Function space.** The paper assumes that the restriction of `S_A(t)` to
  `C_b(D) = C(D) ∩ L^∞(D)` (sup norm) is a `C₀`-semigroup on `C_b(D)`, with
  `sup_{0<t≤T} ‖S_A(t)‖_{L^∞→L^∞} ≤ C_𝒜(T)`; its remark on continuity and boundary
  compatibility explains that strong continuity on `L²(D)` alone is not enough and that `C_b(D)`
  may be replaced by a closed subspace on which the semigroups are strongly continuous
  (`C(𝕋^d)` on the torus, `C₀(D)` for Dirichlet problems). Here the space is `C(X, ℝ)` for a
  compact space `X`, and the hypothesis is: for every equation, `S` is a family of bounded
  operators on `C(X, ℝ)`, bounded by `C` in operator norm and strongly continuous on `[0, T]`
  (`Duhamel.IsBoundedStronglyContinuous`). The torus is the case `X = 𝕋^d`; `C_b(D)` is of this
  form with `X` the Stone-Čech compactification of `D`. The space `C₀(D)` is not of the form
  `C(X)`: for it only the abstract `PicardSystem` applies, not this file.
* **Operator norm.** Only the operator norm on `C(X, ℝ)` enters; it is at most the paper's
  `L^∞(D) → L^∞(D)` norm.
* **The semigroup law and `S(0) = id` are not assumed**: the estimates do not use them.
* **The bound on `[0, T]`.** `C` bounds `‖S(t)‖` for `0 ≤ t ≤ T` (the paper: `0 < t ≤ T` in
  `key_L^infty-est`, `0 ≤ t ≤ T` in `ass:L^infty-contractive`); under strong continuity on
  `[0, T]` with `T > 0` the two suprema coincide.
* **Explicit constants.** `C` and `L` are any upper bounds (`‖S_ω(t)‖ ≤ C`,
  `Lip_{[-M,M]}(F_ω) ≤ L`), not the suprema `C_𝒜(T)`, `L_𝓕(M)`; the conditions `con-map_key`
  are stated with them. With the suprema this is the paper's statement; the suprema are finite
  exactly when such bounds exist.
* **Ranges.** `0 ≤ T`, `0 ≤ M`, `δ < 1`, any real `R` (the paper: `R, M, T > 0`,
  `δ ∈ (0, 1)`).
* **Nonlinearity.** `F : ℝ → ℝ` with `F 0 = 0`, `L`-Lipschitz on `[-M, M]`; nothing is assumed
  outside `[-M, M]` (as in the paper).
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal

namespace NeuralOperator

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {Ω : Type*} {T R M : ℝ}

/-! ### The semilinear Picard map -/

/-- The semilinear Picard map
`𝒯_{ω,u₀}[u](t) = S(t) u₀ + ∫₀ᵗ S(t - τ) F(u(τ)) dτ` on `U_M`, for a family `S` of bounded
operators on `C(X, ℝ)` and a nonlinearity `F : ℝ → ℝ` acting pointwise. Total definition: see
`semilinearPicardMap_apply`. -/
@[blueprint "eq:picard-map-omega"
  (title := /-- Semilinear Picard map -/)
  (statement := /-- For $\omega=(A,F)\in\Omega_{\rm eq}$ and $u_0\in U_{0,R}$, define the
    Picard map $\mathcal T_{\omega,u_0}$ by
    \[
      \mathcal T_{\omega,u_0}[v](t):=S_A(t)u_0+\int_0^t S_A(t-\tau)F(v(\tau))\,d\tau ,
    \]
    where $S_A(t)$ is the semigroup generated by $A$ and $F(v(\tau))$ is the function
    $x\mapsto F(v(\tau)(x))$.

    \emph{Formalization.} $S_A$ is a family $S:\mathbb R\to\mathcal L(C(X))$ of bounded
    operators on $C(X,\mathbb R)$, $F:\mathbb R\to\mathbb R$, and the map is defined on the
    ball $U_M$ with values in $U_M$. The definition is total: if the right-hand side is not a
    continuous function of $t$ with sup norm at most $M$, the value is a junk value; under
    the hypotheses of Proposition \ref{prop:ass_app} this does not happen. -/)]
noncomputable def semilinearPicardMap (S : ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)) (F : ℝ → ℝ)
    (u₀ : InitialData X R) (u : SolutionSpace X T M) : SolutionSpace X T M :=
  Duhamel.picardBall S (Duhamel.superposition F) M u₀.val u

/-! ### The hypotheses of Proposition B.1 -/

/-- The hypotheses of Proposition B.1 for a class of equations indexed by `Ω`, with linear
parts `S ω` (families of bounded operators on `C(X, ℝ)`) and nonlinearities `F ω`:
`key_L^infty-est` with the bound `C`, `example_key` with the bound `L`, and `con-map_key`. -/
@[blueprint "def:no-semilinear-class"
  (title := /-- Hypotheses of Proposition B.1 -/)
  (statement := /-- Let $\Omega_{\rm eq}$ be a class of equations
    $\omega=(S_\omega,F_\omega)$, and let $R\in\mathbb R$, $M,T\ge0$, $C,L\ge0$ and
    $0\le\delta<1$. The class satisfies the hypotheses of Proposition \ref{prop:ass_app} if
    \begin{itemize}
    \item for every $\omega$, $(S_\omega(t))_t$ is a family of bounded operators on
      $C(X,\mathbb R)$ with $\|S_\omega(t)\|\le C$ for $0\le t\le T$ which is strongly
      continuous on $[0,T]$ (the paper: the restriction of $S_A(t)$ to
      $C_b(D):=C(D)\cap L^\infty(D)$ is a $C_0$-semigroup on $C_b(D)$, and
      $C_{\mathcal A}(T):=\sup_{A\in\mathcal A}\sup_{0<t\le T}
      \|S_A(t)\|_{L^\infty(D)\to L^\infty(D)}<\infty$);
    \item for every $\omega$, $F_\omega:\mathbb R\to\mathbb R$, $F_\omega(0)=0$ and
      ${\rm Lip}_{[-M,M]}(F_\omega)\le L$ (the paper:
      $L_{\mathcal F}(M):=\sup_{F\in\mathcal F}{\rm Lip}_{[-M,M]}(F)<\infty$);
    \item $C R+T\,C\,L\,M\le M$ and $T\,C\,L\le\delta$.
    \end{itemize} -/)]
structure IsSemilinearClass (S : Ω → ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)) (F : Ω → ℝ → ℝ)
    (T R M : ℝ) (C L δ : ℝ≥0) : Prop where
  /-- `0 ≤ T`. -/
  T_nonneg : 0 ≤ T
  /-- `0 ≤ M`. -/
  M_nonneg : 0 ≤ M
  /-- Every linear part is bounded by `C` and strongly continuous on `[0, T]`. -/
  family : ∀ ω, Duhamel.IsBoundedStronglyContinuous (S ω) T C
  /-- `F ω 0 = 0`: the nonlinearity vanishes at `0`. -/
  nonlin_zero : ∀ ω, F ω 0 = 0
  /-- `F ω` is `L`-Lipschitz on `[-M, M]`. -/
  nonlin_lipschitz : ∀ ω, LipschitzOnWith L (F ω) (Icc (-M) M)
  /-- `C R + T C L M ≤ M`. -/
  self_map : C * R + T * C * L * M ≤ M
  /-- `T C L ≤ δ`. -/
  contraction : T * C * L ≤ δ
  /-- `δ < 1`. -/
  δ_lt_one : δ < 1

/-- Non-vacuity: the equations `∂ₜ u = F(u)` (`S(t) = id`) with `F(r) = r` satisfy the
hypotheses with `T = 1/2`, `R = 1`, `M = 2`, `C = L = 1`, `δ = 1/2`. -/
example : IsSemilinearClass (X := X) (fun _ : Unit => fun _ : ℝ => ContinuousLinearMap.id ℝ _)
    (fun _ : Unit => fun r : ℝ => r) (1 / 2) 1 2 1 1 (1 / 2) where
  T_nonneg := by norm_num
  M_nonneg := by norm_num
  family _ := Duhamel.IsBoundedStronglyContinuous.id _
  nonlin_zero _ := rfl
  nonlin_lipschitz _ := LipschitzWith.id.lipschitzOnWith
  self_map := by norm_num
  contraction := by norm_num
  δ_lt_one := by
    rw [← NNReal.coe_lt_coe]
    norm_num

section Proposition

variable {S : Ω → ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)} {F : Ω → ℝ → ℝ} {C L δ : ℝ≥0}

/-- The superposition operator of `F_ω` is `L`-Lipschitz on the ball of radius `M`. -/
@[blueprint "prop:ass_app"
  (statement := /-- (Superposition.) Under the hypotheses of the proposition, $f\mapsto
    F_\omega\circ f$ is
    $L$-Lipschitz on the ball $\{f\in C(X):\|f\|_\infty\le M\}$. -/)]
theorem IsSemilinearClass.lipschitzOnWith_superposition
    (h : IsSemilinearClass S F T R M C L δ) (ω : Ω) :
    LipschitzOnWith L (Duhamel.superposition (X := X) (F ω)) (closedBall 0 M) :=
  Duhamel.lipschitzOnWith_superposition (h.nonlin_lipschitz ω)

/-- `‖u₀‖ ≤ R` for `u₀ ∈ U_{0,R}`. -/
@[blueprint "lem:no-carrier-norm-le"
  (statement := /-- For $u_0\in U_{0,R}$, $\|u_0\|_{L^\infty}\le R$. For $u\in U_M$,
    $\|u\|_{L^\infty(Q_T)}\le
    M$ and $\|u(t)\|_{L^\infty}\le M$ for every $t\in[0,T]$. -/)]
theorem InitialData.norm_le (u₀ : InitialData X R) : ‖u₀.val‖ ≤ R :=
  (dist_zero_right u₀.val).ge.trans (mem_closedBall.1 u₀.property)

/-- `‖u‖ ≤ M` for `u ∈ U_M`. -/
@[blueprint "lem:no-carrier-norm-le"
  (statement := /-- (Solution space.) For $u\in U_M$, $\|u\|_{L^\infty(Q_T)}\le M$. -/)]
theorem SolutionSpace.norm_le (u : SolutionSpace X T M) : ‖u.val‖ ≤ M :=
  (dist_zero_right u.val).ge.trans (mem_closedBall.1 u.property)

/-- `‖u(t)‖ ≤ M` for `u ∈ U_M` and `t ∈ [0, T]`. -/
@[blueprint "lem:no-carrier-norm-le"
  (statement := /-- (Time slices.) For $u\in U_M$ and $t\in[0,T]$, $\|u(t)\|_{L^\infty}\le M$. -/)]
theorem SolutionSpace.norm_apply_le (u : SolutionSpace X T M) (t : Icc (0 : ℝ) T) :
    ‖u.val t‖ ≤ M :=
  (u.val.norm_coe_le_norm t).trans u.norm_le

/-- **Proposition B.1, well-definedness**: under the hypotheses, the semilinear Picard map is
the restriction to `U_M` of the Picard map `Duhamel.picardMap` (the image stays in `U_M`). -/
@[blueprint "prop:ass_app"
  (statement := /-- (Well-definedness.) Under the hypotheses of the proposition,
    $\mathcal T_{\omega,u_0}$ maps $U_M$ into itself: for $u_0\in U_{0,R}$ and $u\in U_M$,
    $t\mapsto S_\omega(t)u_0+\int_0^tS_\omega(t-\tau)F_\omega(u(\tau))\,d\tau$ is continuous
    from $[0,T]$ to $C(X)$ and
    $\|\mathcal T_{\omega,u_0}[u]\|_{L^\infty(Q_T)}\le CR+T\,C\,L\,M\le M$. -/)]
theorem semilinearPicardMap_coe (h : IsSemilinearClass S F T R M C L δ) (ω : Ω)
    (u₀ : InitialData X R) (u : SolutionSpace X T M) :
    (semilinearPicardMap (S ω) (F ω) u₀ u).val =
      Duhamel.picardMap (S ω) (Duhamel.superposition (F ω)) u₀.val u.val :=
  Duhamel.picardBall_coe (h.family ω) h.T_nonneg (h.lipschitzOnWith_superposition ω)
    (Duhamel.superposition_zero (h.nonlin_zero ω)) h.self_map u₀.norm_le u

/-- **Proposition B.1, well-definedness**: under the hypotheses, the semilinear Picard map has
the Duhamel form `𝒯_{ω,u₀}[u](t) = S(t) u₀ + ∫₀ᵗ S(t - τ) F(u(τ)) dτ` (an identity in
`C(X, ℝ)`; the integral is a Bochner integral). -/
@[blueprint "prop:ass_app"
  (statement := /-- (Duhamel form.) Under the hypotheses of the proposition, for
    $u_0\in U_{0,R}$, $u\in U_M$ and $t\in[0,T]$,
    $\mathcal T_{\omega,u_0}[u](t)=S_\omega(t)u_0
      +\int_0^tS_\omega(t-\tau)F_\omega(u(\tau))\,d\tau$ in $C(X,\mathbb R)$. -/)]
theorem semilinearPicardMap_apply (h : IsSemilinearClass S F T R M C L δ) (ω : Ω)
    (u₀ : InitialData X R) (u : SolutionSpace X T M) (t : Icc (0 : ℝ) T) :
    (semilinearPicardMap (S ω) (F ω) u₀ u).val t =
      S ω t u₀.val + ∫ τ in (0 : ℝ)..t,
        S ω (t - τ) (Duhamel.superposition (F ω) (IccExtend h.T_nonneg u.val τ)) :=
  Duhamel.picardBall_apply (h.family ω) h.T_nonneg (h.lipschitzOnWith_superposition ω)
    (Duhamel.superposition_zero (h.nonlin_zero ω)) h.self_map u₀.norm_le u t

/-- Under the hypotheses, the nonlinear term is the pointwise composition:
`F(u(τ))(x) = F(u(τ)(x))` for `u ∈ U_M`. -/
@[blueprint "prop:ass_app"
  (statement := /-- (Nonlinear term.) For $u\in U_M$, $\tau\in[0,T]$ and $x\in X$,
    $F_\omega(u(\tau))(x)=F_\omega(u(\tau)(x))$, and $|u(\tau)(x)|\le M$. -/)]
theorem superposition_solutionSpace_apply (h : IsSemilinearClass S F T R M C L δ) (ω : Ω)
    (u : SolutionSpace X T M) (τ : Icc (0 : ℝ) T) (x : X) :
    Duhamel.superposition (F ω) (u.val τ) x = F ω (u.val τ x) :=
  Duhamel.superposition_apply (h.nonlin_lipschitz ω).continuousOn (u.norm_apply_le τ) x

/-- **Proposition B.1, `δ`-contractivity** (`picard_contraction'`):
`‖𝒯_{ω,u₀}[u] - 𝒯_{ω,u₀}[v]‖ ≤ δ ‖u - v‖` for `u, v ∈ U_M`. -/
@[blueprint "prop:ass_app"
  (title := /-- A sufficient condition for Assumption 3.1 -/)
  (statement := /-- Let $R,M,T>0$ and $\delta\in(0,1)$. Set
    $C_b(D):=C(D)\cap L^\infty(D)$, equipped with the supremum norm. Let $\mathcal A$ be a
    class of linear operators with associated $C_0$-semigroups $S_A(t)$ on $L^2(D)$ such
    that, for any $A\in\mathcal A$, the restriction of $S_A(t)$ to $C_b(D)$ is a
    $C_0$-semigroup on $C_b(D)$, and
    \[
      C_{\mathcal A}(T) := \sup_{A\in\mathcal A}\sup_{0<t\le T}
      \|S_A(t)\|_{L^\infty(D)\to L^\infty(D)}<\infty.
    \]
    Let $\mathcal F$ be a class of functions $F:\mathbb R\to\mathbb R$ satisfying $F(0)=0$
    and
    \[
      L_{\mathcal F}(M):=\sup_{F\in\mathcal F}{\rm Lip}_{[-M,M]}(F)<\infty.
    \]
    If
    \[
      C_{\mathcal A}(T)R+TC_{\mathcal A}(T)L_{\mathcal F}(M)M\le M,\quad
      TC_{\mathcal A}(T)L_{\mathcal F}(M)\le\delta,
    \]
    then $\Omega_{\rm eq}:=\mathcal A\times\mathcal F$ satisfies
    Assumption~\ref{ass:contraction} with $C_S=C_{\mathcal A}(T)$.

    \emph{Formalization.} $C_b(D)$ is replaced by $C(X,\mathbb R)$ for a compact space $X$
    (the torus, or a compactification of $D$), and the semigroups by families of bounded
    operators on $C(X,\mathbb R)$ that are bounded by $C$ in operator norm and strongly
    continuous on $[0,T]$; the semigroup law and the semigroups on $L^2(D)$ are not used.
    The constants $C$ and $L$ are upper bounds for $\|S_\omega(t)\|$ ($0\le t\le T$) and
    ${\rm Lip}_{[-M,M]}(F_\omega)$; $R$ is any real number, $T,M\ge0$ and $0\le\delta<1$.
    The conclusion is: the Picard maps are well defined $U_M\to U_M$, are
    $\delta$-contractive, and are $C$-Lipschitz in $u_0$; hence they form an abstract Picard
    system with the constants $\delta$, $C_S=C$, $M$. This statement: for $u,v\in U_M$,
    $\|\mathcal T_{\omega,u_0}[u]-\mathcal T_{\omega,u_0}[v]\|_{L^\infty(Q_T)}
      \le\delta\|u-v\|_{L^\infty(Q_T)}$. -/)]
theorem prop_ass_app_contraction (h : IsSemilinearClass S F T R M C L δ) (ω : Ω)
    (u₀ : InitialData X R) (u v : SolutionSpace X T M) :
    dist (semilinearPicardMap (S ω) (F ω) u₀ u) (semilinearPicardMap (S ω) (F ω) u₀ v) ≤
      δ * dist u v := by
  /-- By the Lipschitz bound of the Picard map on the ball,
  $\|\mathcal T_{\omega,u_0}[u]-\mathcal T_{\omega,u_0}[v]\|
    \le T\,C\,L\,\|u-v\|\le\delta\|u-v\|$: the difference is
  $\int_0^tS_\omega(t-\tau)\bigl(F_\omega(u(\tau))-F_\omega(v(\tau))\bigr)d\tau$, and
  $u(\tau,x),v(\tau,x)\in[-M,M]$. -/
  refine (Duhamel.dist_picardBall_le (h.family ω) h.T_nonneg (h.lipschitzOnWith_superposition ω)
    (Duhamel.superposition_zero (h.nonlin_zero ω)) h.self_map u₀.norm_le u v).trans ?_
  exact mul_le_mul_of_nonneg_right h.contraction dist_nonneg

/-- **Proposition B.1, Lipschitz continuity with respect to `u₀`** (`picard_CDoI'`):
`‖𝒯_{ω,u₀}[u] - 𝒯_{ω,v₀}[u]‖ ≤ C ‖u₀ - v₀‖`. -/
@[blueprint "prop:ass_app"
  (statement := /-- (Lipschitz continuity with respect to $u_0$.) Under the hypotheses of the
    proposition, for $u_0,v_0\in U_{0,R}$ and $u\in U_M$,
    $\|\mathcal T_{\omega,u_0}[u]-\mathcal T_{\omega,v_0}[u]\|_{L^\infty(Q_T)}
      \le C\|u_0-v_0\|_{L^\infty(D)}$. -/)]
theorem prop_ass_app_init (h : IsSemilinearClass S F T R M C L δ) (ω : Ω)
    (u₀ v₀ : InitialData X R) (u : SolutionSpace X T M) :
    dist (semilinearPicardMap (S ω) (F ω) u₀ u) (semilinearPicardMap (S ω) (F ω) v₀ u) ≤
      C * dist u₀ v₀ := by
  /-- By the definition of the Picard map,
  $\mathcal T_{\omega,u_0}[u](t)-\mathcal T_{\omega,v_0}[u](t)=S_\omega(t)(u_0-v_0)$, and
  $\|S_\omega(t)\|\le C$ for $t\in[0,T]$. -/
  exact Duhamel.dist_picardBall_init_le (h.family ω) h.T_nonneg
    (h.lipschitzOnWith_superposition ω) (Duhamel.superposition_zero (h.nonlin_zero ω))
    h.self_map u₀.norm_le v₀.norm_le u

/-- The Picard system of a semilinear class: Assumption 3.1 holds with the constants `δ`,
`C_S = C` and `M`. -/
@[blueprint "prop:ass_app"
  (statement := /-- (The Picard system.) Under the hypotheses of the proposition,
    $(U_{0,R},U_M,Q_T)$ with the maps $\mathcal T_{\omega,u_0}$, the base point $0$ and the
    point evaluation is an abstract Picard system (Assumption \ref{ass:contraction}) with
    the constants $\delta$, $C_S=C$ and $M$. -/)]
noncomputable def semilinearPicardSystem (h : IsSemilinearClass S F T R M C L δ) :
    PicardSystem Ω (InitialData X R) (SolutionSpace X T M) (QuerySpace X T) :=
  PicardSystem.ofConcrete h.M_nonneg (fun ω => semilinearPicardMap (S ω) (F ω)) δ C h.δ_lt_one
    (prop_ass_app_contraction h) (prop_ass_app_init h)

@[simp]
theorem semilinearPicardSystem_T (h : IsSemilinearClass S F T R M C L δ) (ω : Ω) :
    (semilinearPicardSystem h).T ω = semilinearPicardMap (S ω) (F ω) := rfl

@[simp]
theorem semilinearPicardSystem_δ (h : IsSemilinearClass S F T R M C L δ) :
    (semilinearPicardSystem h).δ = δ := rfl

@[simp]
theorem semilinearPicardSystem_CS (h : IsSemilinearClass S F T R M C L δ) :
    (semilinearPicardSystem h).CS = C := rfl

@[simp]
theorem semilinearPicardSystem_M (h : IsSemilinearClass S F T R M C L δ) :
    (semilinearPicardSystem h).M = M := rfl

@[simp]
theorem semilinearPicardSystem_eval (h : IsSemilinearClass S F T R M C L δ) :
    (semilinearPicardSystem h).eval = SolutionSpace.eval := rfl

@[simp]
theorem semilinearPicardSystem_base (h : IsSemilinearClass S F T R M C L δ) :
    (semilinearPicardSystem h).base = SolutionSpace.zero T h.M_nonneg := rfl

/-- **Proposition B.1**: under the hypotheses, Assumption 3.1 holds with `C_S = C`: there is a
Picard system on `(U_{0,R}, U_M, Q_T)` whose Picard maps are the semilinear Picard maps in
Duhamel form, with the constants `δ`, `C_S = C` and `M`, the base point `0` and the point
evaluation. -/
@[blueprint "prop:ass_app"
  (statement := /-- (Summary.) Under the hypotheses of the proposition there is an abstract
    Picard system on $(U_{0,R},U_M,Q_T)$ with constants $\delta$, $C_S=C$, $M$, base point
    $0$ and point evaluation, whose Picard maps are
    $\mathcal T_{\omega,u_0}[u](t)=S_\omega(t)u_0
      +\int_0^tS_\omega(t-\tau)F_\omega(u(\tau))\,d\tau$. -/)]
theorem prop_ass_app (h : IsSemilinearClass S F T R M C L δ) :
    ∃ P : PicardSystem Ω (InitialData X R) (SolutionSpace X T M) (QuerySpace X T),
      P.δ = δ ∧ P.CS = C ∧ P.M = M ∧ P.base = SolutionSpace.zero T h.M_nonneg ∧
      P.eval = SolutionSpace.eval ∧
      ∀ (ω : Ω) (u₀ : InitialData X R) (u : SolutionSpace X T M) (t : Icc (0 : ℝ) T),
        (P.T ω u₀ u).val t = S ω t u₀.val + ∫ τ in (0 : ℝ)..t,
          S ω (t - τ) (Duhamel.superposition (F ω) (IccExtend h.T_nonneg u.val τ)) :=
  ⟨semilinearPicardSystem h, rfl, rfl, rfl, rfl, rfl, semilinearPicardMap_apply h⟩

/-- The solution operator `𝒢_ω` of the semilinear Picard system solves the mild formulation
(P'): `u(t) = S(t) u₀ + ∫₀ᵗ S(t - τ) F(u(τ)) dτ`. -/
@[blueprint "lem:no-semilinear-mild"
  (title := /-- The solution operator gives mild solutions -/)
  (statement := /-- Under the hypotheses of Proposition \ref{prop:ass_app}, for every
    $\omega$ and $u_0\in U_{0,R}$ the function $u:=\mathcal G_\omega(u_0)\in U_M$ satisfies
    the mild formulation
    \[
      u(t) = S_\omega(t) u_0 + \int_0^t S_\omega(t-\tau) F_\omega(u(\tau))\, d\tau ,
      \qquad t\in[0,T],
    \]
    and it is the only element of $U_M$ with this property. -/)]
theorem semilinear_solution_mild (h : IsSemilinearClass S F T R M C L δ) (ω : Ω)
    (u₀ : InitialData X R) (t : Icc (0 : ℝ) T) :
    ((semilinearPicardSystem h).solution ω u₀).val t =
      S ω t u₀.val + ∫ τ in (0 : ℝ)..t, S ω (t - τ) (Duhamel.superposition (F ω)
        (IccExtend h.T_nonneg ((semilinearPicardSystem h).solution ω u₀).val τ)) := by
  /-- $\mathcal G_\omega(u_0)$ is the fixed point of $\mathcal T_{\omega,u_0}$
  (Proposition \ref{prop:LWP} (i)); apply the Duhamel form of the Picard map to it. -/
  have hfix := (prop_LWP_i (semilinearPicardSystem h) ω).1 u₀
  rw [semilinearPicardSystem_T] at hfix
  have happ := semilinearPicardMap_apply h ω u₀ ((semilinearPicardSystem h).solution ω u₀) t
  rw [hfix] at happ
  exact happ

/-- Uniqueness of mild solutions in `U_M`: an element of `U_M` that satisfies the mild
formulation is `𝒢_ω(u₀)`. -/
@[blueprint "lem:no-semilinear-mild"
  (statement := /-- (Uniqueness.) If $u\in U_M$ satisfies
    $u(t)=S_\omega(t)u_0+\int_0^tS_\omega(t-\tau)F_\omega(u(\tau))\,d\tau$ for all
    $t\in[0,T]$, then $u=\mathcal G_\omega(u_0)$. -/)]
theorem semilinear_solution_unique (h : IsSemilinearClass S F T R M C L δ) (ω : Ω)
    (u₀ : InitialData X R) (u : SolutionSpace X T M)
    (hu : ∀ t : Icc (0 : ℝ) T, u.val t = S ω t u₀.val + ∫ τ in (0 : ℝ)..t,
      S ω (t - τ) (Duhamel.superposition (F ω) (IccExtend h.T_nonneg u.val τ))) :
    u = (semilinearPicardSystem h).solution ω u₀ := by
  /-- The hypothesis says that $u$ is a fixed point of $\mathcal T_{\omega,u_0}$ (Duhamel
  form, `Subtype.ext`, `ContinuousMap.ext`); fixed points are unique
  (Proposition \ref{prop:LWP} (i)). -/
  refine (prop_LWP_i (semilinearPicardSystem h) ω).2.1 u₀ u ?_
  rw [semilinearPicardSystem_T]
  refine Subtype.ext (ContinuousMap.ext fun t => ?_)
  rw [semilinearPicardMap_apply h ω u₀ u t, ← hu t]

/-! ### The state space is the ball around the base point -/

/-- For a semilinear class, every state `u ∈ U_M` lies within `M` of the base point `0` of the
Picard system. In particular `d(𝒢_ω(u₀), 0) ≤ M` for all `ω` and `u₀`: the hypothesis on the
solution in Lemmas 4.1 and 4.2 (`lem_picard_error1`, `lem_picard_error2`) and in Theorem 5.1
holds for every semilinear class. -/
@[blueprint "lem:no-semilinear-ball"
  (title := /-- The solutions of a semilinear class lie in the ball around the base point -/)
  (statement := /-- Under the hypotheses of Proposition \ref{prop:ass_app}, the base point of
    the semilinear Picard system is the zero function and every state $u\in U_M$ satisfies
    $\|u-0\|_{L^\infty(Q_T)}\le M$. In particular
    $\|\mathcal G_\omega(u_0)\|_{L^\infty(Q_T)}\le M$ for all $\omega$ and $u_0\in U_{0,R}$:
    the hypothesis $d(\mathcal G_\omega[v],0)\le M$ of the formal
    Lemmas \ref{lem:picard_error1} and \ref{lem:picard_error2} holds for every semilinear
    class. -/)]
theorem dist_semilinear_base_le (h : IsSemilinearClass S F T R M C L δ)
    (u : SolutionSpace X T M) :
    dist u (semilinearPicardSystem h).base ≤ (semilinearPicardSystem h).M := by
  /-- $U_M$ is by definition the closed ball of radius $M$ around $0$ in
  $C([0,T];C(X))$. -/
  exact Metric.mem_closedBall.1 u.property

/-! ### Dependence on the nonlinearity -/

/-- Two equations with the same linear part whose nonlinearities differ by at most `η` on
`[-M, M]` have Picard maps at uniform distance at most `T C η`. -/
@[blueprint "lem:no-semilinear-param"
  (title := /-- Dependence of the Picard map on the nonlinearity -/)
  (statement := /-- Under the hypotheses of Proposition \ref{prop:ass_app}, let
    $\omega,\omega'$ have the same linear part $S_\omega=S_{\omega'}$ and
    $|F_\omega(r)-F_{\omega'}(r)|\le\eta$ for $r\in[-M,M]$. Then for all $u_0\in U_{0,R}$ and
    $u\in U_M$,
    $\|\mathcal T_{\omega,u_0}[u]-\mathcal T_{\omega',u_0}[u]\|_{L^\infty(Q_T)}\le T\,C\,\eta$:
    the initial-data terms cancel. Consequently
    $d_\Omega(\omega,\omega')\le T\,C\,\|F_\omega-F_{\omega'}\|_{L^\infty([-M,M])}$. -/)]
theorem dist_semilinearPicardMap_nonlin_le (h : IsSemilinearClass S F T R M C L δ) {ω ω' : Ω}
    (hS : S ω = S ω') {η : ℝ} (hη : ∀ r ∈ Icc (-M) M, |F ω r - F ω' r| ≤ η)
    (u₀ : InitialData X R) (u : SolutionSpace X T M) :
    dist (semilinearPicardMap (S ω) (F ω) u₀ u) (semilinearPicardMap (S ω') (F ω') u₀ u) ≤
      T * C * η := by
  /-- The difference is
  $\int_0^tS_\omega(t-\tau)\bigl(F_\omega(u(\tau))-F_{\omega'}(u(\tau))\bigr)d\tau$, and
  $\|F_\omega(f)-F_{\omega'}(f)\|_\infty\le\eta$ for $\|f\|_\infty\le M$; apply the
  dependence of the Picard map on the nonlinearity on the ball. -/
  rw [← hS]
  exact Duhamel.dist_picardBall_nonlin_le (h.family ω) h.T_nonneg
    (h.lipschitzOnWith_superposition ω) (Duhamel.superposition_zero (h.nonlin_zero ω))
    (h.lipschitzOnWith_superposition ω') (Duhamel.superposition_zero (h.nonlin_zero ω'))
    h.self_map u₀.norm_le
    (fun f hf => Duhamel.norm_superposition_sub_le (h.nonlin_lipschitz ω).continuousOn
      (h.nonlin_lipschitz ω').continuousOn hη (mem_closedBall_zero_iff.1 hf)) u

/-- The parameter distance of two equations with the same linear part is at most `T C η` when
the nonlinearities differ by at most `η ≥ 0` on `[-M, M]`. -/
@[blueprint "lem:no-semilinear-param"
  (statement := /-- (Parameter distance.) Under the same hypotheses and $\eta\ge0$,
    $d_\Omega(\omega,\omega')\le T\,C\,\eta$. -/)]
theorem paramEDist_semilinear_le (h : IsSemilinearClass S F T R M C L δ) {ω ω' : Ω}
    (hS : S ω = S ω') {η : ℝ} (hη : ∀ r ∈ Icc (-M) M, |F ω r - F ω' r| ≤ η) :
    (semilinearPicardSystem h).paramEDist ω ω' ≤ ENNReal.ofReal (T * C * η) := by
  /-- Take the supremum over $u_0\in U_{0,R}$ and $u\in U_M$ in the previous bound
  (`iSup₂\_le`, `edist\_dist`, `ENNReal.ofReal\_le\_ofReal`). -/
  refine iSup₂_le fun u₀ u => ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (dist_semilinearPicardMap_nonlin_le h hS hη u₀ u)

/-! ### Choice of a common local time -/

/-- **Choice of a common local time** (`eq:B:common-local-time`): for common bounds `C_S`, `L`
with `C_S R < M`, the bound `min{(M - C_S R) / (C_S L M), δ / (C_S L)}` is positive, and every
`T` below it satisfies the two conditions `con-map_key` of Proposition B.1 with `C_S` and
`L`. -/
@[blueprint "rem:B:common-local-time"
  (title := /-- Choice of a common local time -/)
  (statement := /-- Fix $R,M>0$ and $\delta\in(0,1)$. Suppose that
    \[
      C_{\mathcal A}(T_0)\leq C_S,\quad L_{\mathcal F}(M)\leq L,\quad C_SR<M
    \]
    for some $T_0,C_S,L>0$. Then the conditions
    $C_{\mathcal A}(T)R+TC_{\mathcal A}(T)L_{\mathcal F}(M)M\le M$ and
    $TC_{\mathcal A}(T)L_{\mathcal F}(M)\le\delta$ of Proposition \ref{prop:ass_app} hold
    whenever
    \[
      0<T\leq\min\left\{T_0,\,\frac{M-C_SR}{C_SLM},\,\frac{\delta}{C_SL}\right\}.
    \]
    Thus, these common bounds give a common local time for all equations in the class.
    If $L_{\mathcal F}(M)=0$, any $0<T\leq T_0$ is allowed. If the semigroups are
    $L^\infty$-contractive, we can take $C_S=1$, so the condition $C_SR<M$ becomes $R<M$.

    \emph{Formalization.} For real numbers $C_S,L,M>0$, $\delta>0$ and $R$ with $C_SR<M$:
    the minimum of $(M-C_SR)/(C_SLM)$ and $\delta/(C_SL)$ is positive, and every real $T$
    below it satisfies $C_SR+TC_SLM\le M$ and $TC_SL\le\delta$. These are the conditions of
    the formal Proposition \ref{prop:ass_app}, which is stated with upper bounds $C$, $L$ in
    place of $C_{\mathcal A}(T)$, $L_{\mathcal F}(M)$; the bound $T\le T_0$ is used only for
    $C_{\mathcal A}(T)\le C_{\mathcal A}(T_0)$
    (Corollary \ref{cor:no-common-local-time-class}). The positivity of $C_S$, $L$ and $M$
    excludes a division by zero; the case $L=0$ is
    Lemma \ref{lem:no-common-local-time-zero}. -/)]
theorem rem_common_local_time {CS L R M δ : ℝ} (hCS : 0 < CS) (hL : 0 < L) (hM : 0 < M)
    (hR : CS * R < M) (hδ : 0 < δ) :
    0 < min ((M - CS * R) / (CS * L * M)) (δ / (CS * L)) ∧
      ∀ T : ℝ, T ≤ min ((M - CS * R) / (CS * L * M)) (δ / (CS * L)) →
        CS * R + T * CS * L * M ≤ M ∧ T * CS * L ≤ δ := by
  have h1 : 0 < CS * L * M := mul_pos (mul_pos hCS hL) hM
  have h2 : 0 < CS * L := mul_pos hCS hL
  /-- Step 1. Both quotients are positive, because $M-C_SR>0$, $\delta>0$ and
  $C_S,L,M>0$. -/
  refine ⟨lt_min (div_pos (sub_pos.2 hR) h1) (div_pos hδ h2), fun T hT => ⟨?_, ?_⟩⟩
  · /-- Step 2. $T\le(M-C_SR)/(C_SLM)$ gives $TC_SLM\le M-C_SR$. -/
    have h := (le_div_iff₀ h1).1 (hT.trans (min_le_left _ _))
    linarith
  · /-- Step 3. $T\le\delta/(C_SL)$ gives $TC_SL\le\delta$. -/
    have h := (le_div_iff₀ h2).1 (hT.trans (min_le_right _ _))
    linarith

/-- The case `L = 0` of the choice of a common local time: if the nonlinearities are constant
on `[-M, M]` (`L_𝓕(M) = 0`), the two conditions `con-map_key` hold for every `T`. -/
@[blueprint "lem:no-common-local-time-zero"
  (title := /-- Common local time, the case $L=0$ -/)
  (statement := /-- If $L_{\mathcal F}(M)=0$, any $0<T\leq T_0$ is allowed.

    \emph{Formalization.} If $C_SR\le M$ and $\delta\ge0$, then for $L=0$ and every real
    $T$, $C_SR+TC_SLM\le M$ and $TC_SL\le\delta$. -/)]
theorem rem_common_local_time_zero {CS R M δ : ℝ} (hR : CS * R ≤ M) (hδ : 0 ≤ δ) (T : ℝ) :
    CS * R + T * CS * 0 * M ≤ M ∧ T * CS * 0 ≤ δ := by
  /-- Both terms with the factor $L=0$ vanish. -/
  simpa using ⟨hR, hδ⟩

/-- **The semilinear class of a common local time**: common bounds `C` (for the linear parts,
on `[0, T₀]`) and `L` (for the nonlinearities) with `C R < M` give the hypotheses of
Proposition B.1 for every `0 ≤ T ≤ min{T₀, (M - C R) / (C L M), δ / (C L)}`. -/
@[blueprint "cor:no-common-local-time-class"
  (title := /-- The equation class of a common local time -/)
  (statement := /-- Let $T_0\in\mathbb R$, $C,L>0$, $M>0$, $R$ with $CR<M$ and
    $0<\delta<1$. Assume that every $(S_\omega(t))_t$ is a family of bounded operators on
    $C(X,\mathbb R)$ that is bounded by $C$ and strongly continuous on $[0,T_0]$, and that
    every $F_\omega$ satisfies $F_\omega(0)=0$ and ${\rm Lip}_{[-M,M]}(F_\omega)\le L$. Then
    for every
    \[
      0\le T\le\min\left\{T_0,\,\frac{M-CR}{CLM},\,\frac{\delta}{CL}\right\}
    \]
    the class satisfies the hypotheses of Proposition \ref{prop:ass_app} with the constants
    $T$, $R$, $M$, $C$, $L$, $\delta$; in particular it is an abstract Picard system with
    $C_S=C$. The bound on $T$ is positive (Remark \ref{rem:B:common-local-time}). -/)]
theorem IsSemilinearClass.of_common_local_time {T₀ : ℝ} (hC : 0 < C) (hL : 0 < L)
    (hM : 0 < M) (hfamily : ∀ ω, Duhamel.IsBoundedStronglyContinuous (S ω) T₀ C)
    (hF0 : ∀ ω, F ω 0 = 0) (hFL : ∀ ω, LipschitzOnWith L (F ω) (Icc (-M) M))
    (hR : (C : ℝ) * R < M) (hδ : 0 < δ) (hδ1 : δ < 1) (hT : 0 ≤ T) (hT₀ : T ≤ T₀)
    (hTmin : T ≤ min ((M - C * R) / (C * L * M)) ((δ : ℝ) / (C * L))) :
    IsSemilinearClass S F T R M C L δ := by
  /-- The two conditions on $T$ are Remark \ref{rem:B:common-local-time}; boundedness and
  strong continuity on $[0,T_0]$ restrict to $[0,T]$. -/
  have h := (rem_common_local_time (NNReal.coe_pos.2 hC) (NNReal.coe_pos.2 hL) hM hR
    (NNReal.coe_pos.2 hδ)).2 T hTmin
  exact ⟨hT, hM.le, fun ω => (hfamily ω).mono hT₀ le_rfl, hF0, hFL, h.1, h.2, hδ1⟩

end Proposition

/-! ### Continuity and measurability on the concrete carrier -/

section Carrier

/-- The point evaluation `(u, (x, t)) ↦ u(t)(x)` is jointly continuous on `U_M × Q_T`. -/
@[blueprint "lem:no-eval-continuous"
  (title := /-- Joint continuity of the point evaluation -/)
  (statement := /-- The map $U_M\times Q_T\to\mathbb R$, $(u,(x,t))\mapsto u(t)(x)$, is
    continuous ($U_M$ with the sup norm). -/)]
theorem SolutionSpace.continuous_eval :
    Continuous fun p : SolutionSpace X T M × QuerySpace X T => p.1.eval p.2 := by
  /-- The evaluation maps $C([0,T];C(X))\times[0,T]\to C(X)$ and
  $C(X)\times X\to\mathbb R$ are continuous because $[0,T]$ and $X$ are compact (Mathlib:
  `ContinuousEval.continuous\_eval`); compose them. -/
  have h1 : Continuous fun p : SolutionSpace X T M × QuerySpace X T => (p.1.val p.2.2) :=
    ContinuousEval.continuous_eval.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  exact ContinuousEval.continuous_eval.comp (h1.prodMk (continuous_fst.comp continuous_snd))

variable (P : PicardSystem Ω (InitialData X R) (SolutionSpace X T M) (QuerySpace X T))

/-- On the concrete carrier with point evaluation, the Picard model
`(u₀, z) ↦ b_{ω,ℓ}(u₀)(z)` is jointly continuous on `U_{0,R} × Q_T`. -/
@[blueprint "lem:no-picard-model-continuous"
  (title := /-- Joint continuity of the Picard models -/)
  (statement := /-- Let $\mathcal T$ be a Picard system on the concrete carrier
    $(U_{0,R},U_M,Q_T)$ with the point evaluation. Then for every $\omega$ and $\ell$ the
    function $(u_0,z)\mapsto b_{\omega,\ell}(u_0,z)=(\mathcal T^{[\ell]}_{\omega,u_0}[0])(z)$
    is continuous on $U_{0,R}\times Q_T$, and so is
    $(u_0,z)\mapsto\mathcal G_\omega(u_0)(z)$. -/)]
theorem continuous_uncurry_b (hP : P.eval = SolutionSpace.eval) (ω : Ω) (ℓ : ℕ) :
    Continuous (Function.uncurry (P.b ω ℓ)) := by
  /-- $u_0\mapsto\mathcal T^{[\ell]}_{\omega,u_0}[0]$ is Lipschitz from $U_{0,R}$ to $U_M$
  (Lemma \ref{lem:no-picard-init-lipschitz}), hence continuous; compose with the jointly
  continuous point evaluation. -/
  have hit : Continuous (P.iterate ω ℓ) := by
    refine LipschitzWith.continuous (K := Real.toNNReal
      ((1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * (P.CS : ℝ))) ?_
    refine LipschitzWith.of_dist_le_mul fun v v' => ?_
    refine (dist_iterate_init_le P ω ℓ v v').trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg
  have h : Function.uncurry (P.b ω ℓ) =
      fun p : InitialData X R × QuerySpace X T => (P.iterate ω ℓ p.1).eval p.2 := by
    funext p
    simp only [Function.uncurry, PicardSystem.b, hP]
  rw [h]
  exact SolutionSpace.continuous_eval.comp ((hit.comp continuous_fst).prodMk continuous_snd)

/-- On the concrete carrier with point evaluation, the values of the solution operator
`(u₀, z) ↦ 𝒢_ω(u₀)(z)` are jointly continuous on `U_{0,R} × Q_T`. -/
@[blueprint "lem:no-picard-model-continuous"
  (statement := /-- (Solution operator.) $(u_0,z)\mapsto\mathcal G_\omega(u_0)(z)$ is
    continuous on $U_{0,R}\times Q_T$. -/)]
theorem continuous_uncurry_solutionEval (hP : P.eval = SolutionSpace.eval) (ω : Ω) :
    Continuous (Function.uncurry (P.solutionEval ω)) := by
  /-- $\mathcal G_\omega$ is $C_S/(1-\delta)$-Lipschitz from $U_{0,R}$ to $U_M$
  (Proposition \ref{prop:LWP} (i)), hence continuous; compose with the jointly continuous
  point evaluation. -/
  have hsol : Continuous (P.solution ω) := by
    refine LipschitzWith.continuous (K := Real.toNNReal ((P.CS : ℝ) / (1 - (P.δ : ℝ)))) ?_
    refine LipschitzWith.of_dist_le_mul fun v v' => ?_
    refine ((prop_LWP_i P ω).2.2 v v').trans ?_
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg
  have h : Function.uncurry (P.solutionEval ω) =
      fun p : InitialData X R × QuerySpace X T => (P.solution ω p.1).eval p.2 := by
    funext p
    simp only [Function.uncurry, PicardSystem.solutionEval, hP]
  rw [h]
  exact SolutionSpace.continuous_eval.comp ((hsol.comp continuous_fst).prodMk continuous_snd)

variable [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- On the concrete carrier with point evaluation, the Picard models are jointly measurable
for the Borel σ-algebra of `U_{0,R}` and the product σ-algebra of `Q_T = X × [0, T]` (`X` a
second-countable compact space with a σ-algebra containing the open sets). This is the
hypothesis `hb_meas` of the theorems of Sections 4 and 5. -/
@[blueprint "lem:no-picard-model-measurable"
  (title := /-- Joint measurability of the Picard models -/)
  (statement := /-- Let $X$ be a second-countable compact space with its Borel
    $\sigma$-algebra, $U_{0,R}\subset C(X)$ with the Borel $\sigma$-algebra of the sup norm,
    and $Q_T=X\times[0,T]$ with the product (Borel) $\sigma$-algebra. For a Picard system on
    $(U_{0,R},U_M,Q_T)$ with the point evaluation, the functions
    $(u_0,z)\mapsto b_{\omega,\ell}(u_0,z)$ and $(u_0,z)\mapsto\mathcal G_\omega(u_0)(z)$ are
    measurable on $U_{0,R}\times Q_T$. -/)]
theorem measurable_uncurry_b (hP : P.eval = SolutionSpace.eval) (ω : Ω) (ℓ : ℕ) :
    Measurable (Function.uncurry (P.b ω ℓ)) :=
  /- The function is continuous on `U_{0,R} × Q_T`, and the product σ-algebra contains the
  open sets because `Q_T` is second countable (`Prod.opensMeasurableSpace`). -/
  (continuous_uncurry_b P hP ω ℓ).measurable

/-- On the concrete carrier with point evaluation, the values of the solution operator are
jointly measurable. This is the hypothesis `hG_meas` of the theorems of Sections 4 and 5. -/
@[blueprint "lem:no-picard-model-measurable"
  (statement := /-- (Solution operator.) $(u_0,z)\mapsto\mathcal G_\omega(u_0)(z)$ is
    measurable on $U_{0,R}\times Q_T$. -/)]
theorem measurable_uncurry_solutionEval (hP : P.eval = SolutionSpace.eval) (ω : Ω) :
    Measurable (Function.uncurry (P.solutionEval ω)) :=
  (continuous_uncurry_solutionEval P hP ω).measurable

end Carrier

end NeuralOperator
