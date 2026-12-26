import Mathlib
import Architect

/-!
# The abstract Picard system (Assumption 3.1) and the Picard classes

Definition module for Sections 3.1 and 4 of the paper: the uniform Picard contraction
assumption (`ass:contraction`), the Picard iterates, the solution operator, the abstract Picard
classes `b_{ω,ℓ}` and `b_{ω,E,ℓ}`, and the parameter distance `d_Ω`. It imports Mathlib only.

## Encoding

The paper works with `U_{0,R} ⊂ C(D)`, `U_M ⊂ C([0,T]; C(D))`, `Q_T = (0,T) × D` and a family
of Picard maps `𝒯_{ω,u₀} : U_M → U_M` indexed by equation specifications `ω ∈ Ω_eq`. The
statements of Sections 3 to 6 use only the metric structure, so the main object is abstract:

* `Ω` is the index type of the equations (the paper's `Ω_eq = 𝒜 × ℱ`; no product structure);
* `V` is the space of initial data (the paper's `U_{0,R}`), a pseudo-metric space;
* `U` is the state space (the paper's `U_M`), a metric space, complete wherever the fixed point
  is used (`[CompleteSpace U]` is an argument of `PicardSystem.solution`, not of the structure);
* `Z` is the space of query points (the paper's `Q_T`);
* `PicardSystem Ω V U Z` bundles the Picard map `T : Ω → V → U → U`, the base point `base : U`
  (the paper's `0 ∈ U_M`), the evaluation `eval : U → Z → ℝ` (the paper's `u ↦ u(z)`) and the
  constants `δ`, `C_S`, `M`.

The second half of the file gives the paper's concrete carrier: for a compact space `X` and real
numbers `T`, `R`, `M`, the types `InitialData X R` (`U_{0,R}`), `SolutionSpace X T M` (`U_M`),
`QuerySpace X T` (`Q_T`), and the constructor `PicardSystem.ofConcrete`, which turns a family of
maps `U_{0,R} → U_M → U_M` satisfying the two inequalities of Assumption 3.1 into a
`PicardSystem`. So the abstract structure is instantiable by exactly the data of the paper.
`PicardSystem.stationary` (the equation `∂ₜ u = 0`) and `PicardSystem.trivial` are examples.

## Deviations from the paper

* **Quantifiers of Assumption 3.1.** The paper says "there exist `R, M, T, C_S > 0` and
  `δ ∈ (0,1)`", although `R, M, T` already fix the spaces. Here the constants are fields of the
  structure; `R` and `T` do not occur in the abstract structure (they are parameters of the
  concrete carrier).
* **Ranges of the constants.** `δ : ℝ≥0` with `δ < 1` (the paper: `0 < δ < 1`), `C_S : ℝ≥0` (the
  paper: `C_S > 0`), `0 ≤ M` (the paper: `M > 0`). The degenerate values are harmless.
* **Self-map.** `𝒯_{ω,u₀}(U_M) ⊂ U_M` is implicit in the paper; here it is the type of `T`.
* **The bound `M`.** The proofs use the radius of `U_M` twice: `‖𝒯_{ω,u₀}[0]‖ ≤ M` (field
  `dist_T_base_le`) and `|u(z)| ≤ M` (field `abs_eval_le`). The norm `‖·‖_{L^∞(Q_T)}` of the
  paper is the distance of `U`; the evaluation is `1`-Lipschitz (field `eval_lipschitz`).
* **Closed time interval, compact `X`.** The concrete carrier uses `C(X, ℝ)` for a compact space
  `X` (the closure of `D`, or the torus) and the closed interval `[0,T]`, so that the sup norm
  is defined and the spaces are complete. The paper writes `C(D)` and `Q_T = (0,T) × D`, with
  query points `z = (t,x)`; `QuerySpace X T` is `X × [0,T]`, with points `(x,t)`.
* **`d_Ω` is `ℝ≥0∞`-valued** (`PicardSystem.paramEDist`): a supremum of distances over all
  initial data and all states. The type synonym `PicardSystem.Param` carries it as a
  pseudo-extended-metric, so that Mathlib's `Metric.coveringNumber` and
  `TopologicalSpace.SeparableSpace` apply to `(Ω_eq, d_Ω)`.
* **Classes are indexed by parameters.** `b ω ℓ` and `bObs ω E ℓ` are functions of the parameter;
  the classes `𝓑_ℓ`, `𝓑_{m,ℓ}` of the paper are the ranges of these families. The map
  `ω ↦ b_{ω,ℓ}` is not injective, so nothing is indexed by the functions themselves.
-/

open scoped NNReal ENNReal
open Function

namespace NeuralOperator

/-- The uniform Picard contraction assumption (Assumption 3.1 of the paper) in abstract form:
a family of `δ`-contractions `T ω v : U → U` of a metric space `U`, indexed by equations `ω` and
initial data `v`, depending `C_S`-Lipschitz-continuously on `v`, together with a base point and an
evaluation map bounded by `M`. -/
@[blueprint "ass:contraction"
  (title := /-- Uniform Picard contraction -/)
  (statement := /-- Let $U_{0,R}:=\{u_0\in C(D):\|u_0\|_{L^\infty(D)}\le R\}$ and
    $U_M:=\{u\in C([0,T]; C(D)):\|u\|_{L^\infty(Q_T)}\le M\}$, and for
    $\omega=(A,F)\in\Omega_{\rm eq}$ and $u_0\in U_{0,R}$ let
    \[
      \mathcal T_{\omega,u_0}[v](t):=S_A(t)u_0+\int_0^t S_A(t-\tau)F(v(\tau))\,d\tau
    \]
    be the Picard map.
    There exist $R,M,T,C_S>0$ and $\delta \in (0,1)$ such that, for any
    $\omega=(A,F)\in\Omega_{\rm eq}$ and $u_0\in U_{0,R}$, the conditions (a) and (b) hold:
    \begin{enumerate}
    \item[(a)] The map $\mathcal T_{\omega,u_0} : U_M \to U_M$ is $\delta$-contractive, i.e.,
    \[
      \|\mathcal T_{\omega,u_0} [u] - \mathcal T_{\omega,u_0}[v]\|_{L^\infty(Q_T)}
      \le \delta \|u-v\|_{L^\infty(Q_T)}
    \]
    for any $u,v \in U_M$.
    \item[(b)] The map $\mathcal T_{\omega,u_0}$ is Lipschitz continuous with respect to
    $u_0$, i.e.,
    \[
      \|\mathcal T_{\omega,u_0} [u] - \mathcal T_{\omega,v_0}[u]\|_{L^\infty(Q_T)}
      \le C_S \|u_0-v_0\|_{L^\infty(D)}
    \]
    for any $u_0,v_0 \in U_{0,R}$ and $u \in U_M$.
    \end{enumerate}

    \emph{Formalization.} The assumption is a structure over abstract spaces: an index type
    $\Omega$ for $\Omega_{\rm eq}$, a pseudo-metric space $V$ for $U_{0,R}$, a metric space $U$
    for $U_M$ with a base point (the function $0$), a set $Z$ of query points for $Q_T$, and
    an evaluation $U\times Z\to\mathbb R$, $(u,z)\mapsto u(z)$, which is $1$-Lipschitz in $u$
    and bounded by $M$. The fields used by the proofs are the conditions (a) and (b),
    $\delta<1$, $\|\mathcal T_{\omega,u_0}[0]\|\le M$ and $|u(z)|\le M$. -/)]
structure PicardSystem (Ω V U Z : Type*) [PseudoMetricSpace V] [MetricSpace U] where
  /-- The Picard map `𝒯_{ω,u₀} : U_M → U_M`. -/
  T : Ω → V → U → U
  /-- The base point of the iteration (the paper's `0 ∈ U_M`). -/
  base : U
  /-- Evaluation of a state at a query point (the paper's `u ↦ u(z)`, `z ∈ Q_T`). -/
  eval : U → Z → ℝ
  /-- The contraction constant `δ`. -/
  δ : ℝ≥0
  /-- The Lipschitz constant `C_S` of the dependence on the initial datum. -/
  CS : ℝ≥0
  /-- The radius `M` of the state space. -/
  M : ℝ
  /-- `δ < 1`. -/
  δ_lt_one : δ < 1
  /-- `0 ≤ M`. -/
  M_nonneg : 0 ≤ M
  /-- `𝒯_{ω,u₀}` is a `δ`-contraction of `U_M`, uniformly in `ω` and `u₀`. -/
  contracting : ∀ ω v, ContractingWith δ (T ω v)
  /-- `u₀ ↦ 𝒯_{ω,u₀}[u]` is `C_S`-Lipschitz, uniformly in `ω` and `u`. -/
  lipschitz_init : ∀ ω u, LipschitzWith CS fun v => T ω v u
  /-- `‖𝒯_{ω,u₀}[0]‖ ≤ M` (in the paper: `𝒯_{ω,u₀}[0] ∈ U_M`). -/
  dist_T_base_le : ∀ ω v, dist (T ω v base) base ≤ M
  /-- `|u(z) - u'(z)| ≤ ‖u - u'‖`. -/
  eval_lipschitz : ∀ z, LipschitzWith 1 fun u => eval u z
  /-- `|u(z)| ≤ M` for `u ∈ U_M`. -/
  abs_eval_le : ∀ u z, |eval u z| ≤ M

namespace PicardSystem

variable {Ω V U Z : Type*} [PseudoMetricSpace V] [MetricSpace U] (P : PicardSystem Ω V U Z)

/-! ### Iterates, solution operator, Picard classes -/

/-- The Picard iterate `u^{(ℓ)} = 𝒯_{ω,u₀}^{[ℓ]}[0]`. -/
@[blueprint "def:no-picard-iterate"
  (statement := /-- For $\omega\in\Omega_{\rm eq}$ and $u_0\in U_{0,R}$, the Picard iteration is
    $u^{(\ell)} := \mathcal T_{\omega,u_0}^{[\ell]}[0]
    = (\mathcal T_{\omega,u_0} \circ \cdots \circ \mathcal T_{\omega,u_0})[0]$
    ($\ell = 0,1,2,\cdots$). -/)]
def iterate (ω : Ω) (ℓ : ℕ) (v : V) : U :=
  (P.T ω v)^[ℓ] P.base

@[simp]
theorem iterate_zero (ω : Ω) (v : V) : P.iterate ω 0 v = P.base := rfl

theorem iterate_succ (ω : Ω) (ℓ : ℕ) (v : V) :
    P.iterate ω (ℓ + 1) v = P.T ω v (P.iterate ω ℓ v) :=
  Function.iterate_succ_apply' _ _ _

/-- The solution operator `𝒢_ω : U_{0,R} → U_M`: `𝒢_ω(u₀)` is the unique fixed point of the
contraction `𝒯_{ω,u₀}` (see `prop_LWP_i`). -/
@[blueprint "def:no-solution-operator"
  (statement := /-- For $\omega\in\Omega_{\rm eq}$ and $u_0\in U_{0,R}$, the solution
    $\mathcal G_\omega(u_0)\in U_M$ of the mild formulation
    $u(t) = S_A(t) u_0 + \int_0^t S_A(t-\tau) F(u(\tau))\, d\tau$
    is the unique fixed point of the Picard map $\mathcal T_{\omega,u_0}$ in $U_M$
    (Banach's fixed point theorem). The unknown target operator is
    $\mathcal G_\ast = \mathcal G_{\omega_\ast}$ for some $\omega_\ast\in\Omega_{\rm eq}$. -/)]
noncomputable def solution [CompleteSpace U] (ω : Ω) (v : V) : U :=
  haveI : Nonempty U := ⟨P.base⟩
  ContractingWith.fixedPoint (P.T ω v) (P.contracting ω v)

/-- The solution operator evaluated at query points: `(u₀, z) ↦ 𝒢_ω(u₀)(z)`. With `ω = ω_*`
this is the regression target of the risks. -/
@[blueprint "def:no-solution-eval"
  (statement := /-- The values of the solution operator at the query points:
    $(u_0,z)\mapsto \mathcal G_\omega(u_0)(z)$, $u_0\in U_{0,R}$, $z\in Q_T$. -/)]
noncomputable def solutionEval [CompleteSpace U] (ω : Ω) (v : V) (z : Z) : ℝ :=
  P.eval (P.solution ω v) z

/-- The `ℓ`-step Picard transition model `b_{ω,ℓ}(v,z) = (𝒯_{ω,v}^{[ℓ]}[0])(z)`. The abstract
Picard class `𝓑_ℓ^{Ω_eq}` is the family `fun ω => P.b ω ℓ`. -/
@[blueprint "def:no-picard-class"
  (title := /-- Abstract Picard class -/)
  (statement := /-- Define the state space $X:=U_{0,R}\times Q_T\times U_M$. For $(v,z,u)\in X$,
    where $z=(t,x)\in Q_T$, define $f_{\omega}(v,z,u):=(v,z,\mathcal T_{\omega,v}[u])$,
    $J(v,z):=(v,z,0)$, and $h(v,z,u):=u(z)$, where $f_{\omega}$ is the transition, $J$ is the
    initial embedding, and $h$ is the readout. Then the $\ell$-step Picard transition model is
    $$b_{\omega, \ell}(v,z):=h\circ f_{\omega}^{[\ell]}\circ J(v,z)
      =(\mathcal T_{\omega,v}^{[\ell]}[0])(z).$$
    We define the abstract Picard class by
    $\mathcal B^{\Omega_{\rm eq}}_{\ell}:=\{b_{\omega,\ell} : \omega\in\Omega_{\rm eq}\}$.

    \emph{Formalization.} The class is the family $\omega\mapsto b_{\omega,\ell}$ indexed by the
    parameter (the map $\omega\mapsto b_{\omega,\ell}$ is not injective). -/)]
def b (ω : Ω) (ℓ : ℕ) (v : V) (z : Z) : ℝ :=
  P.eval (P.iterate ω ℓ v) z

/-- The `ℓ`-step finite-observation Picard transition model
`b_{ω,E,ℓ}(a,z) = (𝒯_{ω,E(a)}^{[ℓ]}[0])(z)` for a reconstruction map `E : A → V` on the
observation space `A` (the paper's `ℝ^m`). The abstract finite-observation Picard class
`𝓑_{m,ℓ}^{Ω_eq}` is the family `fun i : Ω × 𝓔 => P.bObs i.1 i.2 ℓ` for a set `𝓔` of
reconstruction maps. -/
@[blueprint "def:no-fo-picard-class"
  (title := /-- Abstract finite-observation Picard class -/)
  (statement := /-- We consider the case where the learner observes only $P_m u_0$. Let
    $\mathcal E_m\subset\{E:\mathbb R^m\to U_{0}\}$ be a class of reconstruction maps. For
    $E\in\mathcal E_m$, define the state space $X_m:=\mathbb R^m\times Q_T\times U_M$. For
    $(a,z,u) \in X_m$, define $f_{\omega,E}(a,z,u):=(a,z,\mathcal T_{\omega,E(a)}[u])$,
    $J_m(a,z):=(a,z,0)$, and $h_m(a,z,u):=u(z)$. Hence, the $\ell$-step finite-observation
    Picard transition model is
    $$b_{\omega,E,\ell}(a,z):=h_m\circ f_{\omega,E}^{[\ell]}\circ J_m(a,z)
      =(\mathcal T_{\omega, E(a)}^{[\ell]}[0])(z).$$
    We define the abstract finite-observation Picard class by
    $\mathcal B^{\Omega_{\rm eq}}_{m,\ell}
      :=\{b_{\omega,E,\ell}:\omega\in \Omega_{\rm eq}, E\in\mathcal E_m\}$.

    \emph{Formalization.} The observation space is an arbitrary type (the paper's
    $\mathbb R^m$), a reconstruction map is any map into $U_{0,R}$, and the class is the family
    indexed by the pairs $(\omega,E)$. -/)]
def bObs {A : Type*} (ω : Ω) (E : A → V) (ℓ : ℕ) (a : A) (z : Z) : ℝ :=
  P.b ω ℓ (E a) z

theorem bObs_apply {A : Type*} (ω : Ω) (E : A → V) (ℓ : ℕ) (a : A) (z : Z) :
    P.bObs ω E ℓ a z = P.eval ((P.T ω (E a))^[ℓ] P.base) z := rfl

/-! ### The parameter distance `d_Ω` -/

/-- The parameter distance
`d_Ω(ω, ω') = sup_{u₀ ∈ U_{0,R}} sup_{u ∈ U_M} ‖𝒯_{ω,u₀}[u] - 𝒯_{ω',u₀}[u]‖`, with values in
`ℝ≥0∞`. -/
@[blueprint "def:no-param-dist"
  (title := /-- Parameter distance -/)
  (statement := /-- Let
    $d_\Omega(\omega,\omega'):=\sup_{u_0\in U_{0,R}}\sup_{u\in U_M}
      \|\mathcal T_{\omega,u_0}[u]-\mathcal T_{\omega',u_0}[u]\|_{L^\infty(Q_T)}$.

    \emph{Formalization.} The supremum is taken in $[0,\infty]$. -/)]
noncomputable def paramEDist (ω ω' : Ω) : ℝ≥0∞ :=
  ⨆ (v : V) (u : U), edist (P.T ω v u) (P.T ω' v u)

theorem edist_T_le_paramEDist (ω ω' : Ω) (v : V) (u : U) :
    edist (P.T ω v u) (P.T ω' v u) ≤ P.paramEDist ω ω' :=
  le_iSup₂ (f := fun v u => edist (P.T ω v u) (P.T ω' v u)) v u

/-- The parameter set `Ω_eq` as a type of its own, carrying `d_Ω` as a pseudo-extended-metric:
`edist ω ω' = P.paramEDist ω ω'`. Covering numbers and separability of `(Ω_eq, d_Ω)` are those
of this type. -/
@[blueprint "def:no-param-space"
  (statement := /-- The parameter space $(\Omega_{\rm eq}, d_\Omega)$: the set $\Omega_{\rm eq}$
    with the pseudo-metric $d_\Omega$ (with values in $[0,\infty]$). Its covering numbers are
    $N(\Omega_{\rm eq},d_\Omega,\varepsilon)$. -/)]
def Param (_P : PicardSystem Ω V U Z) : Type _ := Ω

/-- The identity map from `Ω` to the type synonym `P.Param`. -/
def toParam : Ω ≃ P.Param := Equiv.refl Ω

noncomputable instance : PseudoEMetricSpace P.Param where
  edist ω ω' := P.paramEDist (P.toParam.symm ω) (P.toParam.symm ω')
  edist_self ω := by simp [paramEDist]
  edist_comm ω ω' := by simp only [paramEDist, edist_comm]
  edist_triangle ω₁ ω₂ ω₃ := by
    refine iSup₂_le fun v u => (edist_triangle _ (P.T (P.toParam.symm ω₂) v u) _).trans ?_
    exact add_le_add (P.edist_T_le_paramEDist _ _ v u) (P.edist_T_le_paramEDist _ _ v u)

theorem edist_toParam (ω ω' : Ω) : edist (P.toParam ω) (P.toParam ω') = P.paramEDist ω ω' := rfl

/-- The covering number `N(Ω_eq, d_Ω, ε)` (internal, closed balls; Mathlib's
`Metric.coveringNumber`), with values in `ℕ∞`. -/
@[blueprint "def:no-param-covering"
  (statement := /-- $N(\Omega_{\rm eq},d_\Omega,\varepsilon)$ is the smallest cardinality of a
    subset $C\subset\Omega_{\rm eq}$ such that every $\omega\in\Omega_{\rm eq}$ satisfies
    $d_\Omega(\omega,\omega')\le\varepsilon$ for some $\omega'\in C$ (possibly $\infty$). -/)]
noncomputable def paramCoveringNumber (ε : ℝ≥0) : ℕ∞ :=
  Metric.coveringNumber ε (Set.univ : Set P.Param)

/-! ### A trivial example -/

/-- The trivial Picard system: every Picard map is constant. It shows that `PicardSystem` is
inhabited over any spaces with a point of `U`. -/
def trivial (Ω V U Z : Type*) [PseudoMetricSpace V] [MetricSpace U] (u₀ : U) :
    PicardSystem Ω V U Z where
  T _ _ _ := u₀
  base := u₀
  eval _ _ := 0
  δ := 0
  CS := 0
  M := 0
  δ_lt_one := zero_lt_one
  M_nonneg := le_rfl
  contracting _ _ := ⟨zero_lt_one, LipschitzWith.const u₀⟩
  lipschitz_init _ _ := LipschitzWith.const u₀
  dist_T_base_le _ _ := by simp
  eval_lipschitz _ := (LipschitzWith.const 0).weaken zero_le_one
  abs_eval_le _ _ := by simp

instance [Inhabited U] : Inhabited (PicardSystem Ω V U Z) :=
  ⟨trivial Ω V U Z default⟩

end PicardSystem

/-! ### The concrete carrier of the paper -/

section Concrete

variable (X : Type*) [TopologicalSpace X] [CompactSpace X]

/-- The space of initial data `U_{0,R} = {u₀ ∈ C(X) : ‖u₀‖_∞ ≤ R}`. -/
@[blueprint "def:no-initial-data"
  (statement := /-- The initial-data space is
    $U_{0,R}:=\{u_0\in C(D):\|u_0\|_{L^\infty(D)}\le R\}$.

    \emph{Formalization.} $D$ is replaced by a compact space $X$ (the closure of $D$, or the
    torus), and $U_{0,R}$ is the closed ball of radius $R$ of $C(X,\mathbb R)$ with the sup
    norm. -/)]
abbrev InitialData (R : ℝ) : Type _ :=
  ↥(Metric.closedBall (0 : C(X, ℝ)) R)

/-- The solution space `U_M = {u ∈ C([0,T]; C(X)) : ‖u‖_∞ ≤ M}`. -/
@[blueprint "def:no-solution-space"
  (statement := /-- The solution space is
    $U_M:=\{u\in C([0,T]; C(D)):\|u\|_{L^\infty(Q_T)}\le M\}$.

    \emph{Formalization.} $U_M$ is the closed ball of radius $M$ of
    $C([0,T]; C(X,\mathbb R))$ with the sup norm; it is a complete metric space. -/)]
abbrev SolutionSpace (T M : ℝ) : Type _ :=
  ↥(Metric.closedBall (0 : C(Set.Icc (0 : ℝ) T, C(X, ℝ))) M)

/-- The set of query points `Q_T = X × [0,T]`. -/
@[blueprint "def:no-query-space"
  (statement := /-- The set of query points is $Q_T := (0,T)\times D$.

    \emph{Formalization.} $X\times[0,T]$ with the compact space $X$ and the closed interval;
    the query points are the pairs $(x,t)$ (the paper writes $z=(t,x)$). -/)]
abbrev QuerySpace (T : ℝ) : Type _ :=
  X × Set.Icc (0 : ℝ) T

variable {X}

instance SolutionSpace.instCompleteSpace (T M : ℝ) : CompleteSpace (SolutionSpace X T M) :=
  Metric.isClosed_closedBall.completeSpace_coe

instance InitialData.instCompleteSpace (R : ℝ) : CompleteSpace (InitialData X R) :=
  Metric.isClosed_closedBall.completeSpace_coe

/-- The zero function, as an element of `U_M` (for `0 ≤ M`). -/
def SolutionSpace.zero (T : ℝ) {M : ℝ} (hM : 0 ≤ M) : SolutionSpace X T M :=
  ⟨0, Metric.mem_closedBall_self hM⟩

/-- Point evaluation `u ↦ u(x,t)` on `U_M`, for `z = (x,t) ∈ Q_T`. -/
@[blueprint "def:no-point-eval"
  (statement := /-- For $u\in U_M$ and $z=(t,x)\in Q_T$, the point evaluation is
    $u(z):=u(t)(x)$. It satisfies $|u(z)-v(z)|\le\|u-v\|_{L^\infty(Q_T)}$ and
    $|u(z)|\le M$. -/)]
def SolutionSpace.eval {T M : ℝ} (u : SolutionSpace X T M) (z : QuerySpace X T) : ℝ :=
  u.val z.2 z.1

theorem SolutionSpace.dist_eval_le {T M : ℝ} (u u' : SolutionSpace X T M) (z : QuerySpace X T) :
    dist (u.eval z) (u'.eval z) ≤ dist u u' :=
  calc dist (u.val z.2 z.1) (u'.val z.2 z.1) ≤ dist (u.val z.2) (u'.val z.2) :=
        ContinuousMap.dist_apply_le_dist _
    _ ≤ dist u.val u'.val := ContinuousMap.dist_apply_le_dist _

theorem SolutionSpace.abs_eval_le {T M : ℝ} (u : SolutionSpace X T M) (z : QuerySpace X T) :
    |u.eval z| ≤ M :=
  calc |u.val z.2 z.1| = ‖u.val z.2 z.1‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖u.val z.2‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ ‖u.val‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ M := (dist_zero_right u.val).ge.trans (Metric.mem_closedBall.1 u.property)

/-- The observation map `P_m u₀ = (u₀(ξ₁), …, u₀(ξ_m))` for sensor locations `ξ₁, …, ξ_m`. -/
@[blueprint "obser_map"
  (title := /-- Observation map -/)
  (statement := /-- Given sensor locations $\Xi_m:=\{\xi_1,\dots,\xi_m\}\subset D$, we define
    the observation map $P_m : H^{s_0}(D) \to \mathbb R^m$ by
    \[
      P_m u_0:=(u_0(\xi_1),\cdots,u_0(\xi_m))\in\mathbb R^m.
    \]

    \emph{Formalization.} $P_m$ is defined on $U_{0,R}\subset C(X,\mathbb R)$, which contains
    the support $U_0$ of the data distribution. -/)]
def sensorMap {R : ℝ} {m : ℕ} (ξ : Fin m → X) (u₀ : InitialData X R) : Fin m → ℝ :=
  fun i => u₀.val (ξ i)

/-- A concrete family of Picard maps `𝒯_{ω,u₀} : U_M → U_M`, `u₀ ∈ U_{0,R}`, satisfying the two
inequalities of Assumption 3.1 is a `PicardSystem` on the carrier
`(U_{0,R}, U_M, Q_T) = (InitialData X R, SolutionSpace X T M, QuerySpace X T)`, with base point
the zero function and point evaluation. -/
@[blueprint "def:no-picard-concrete"
  (title := /-- Assumption 3.1 on the concrete carrier -/)
  (statement := /-- Let $X$ be a compact space, $M\ge0$, and let
    $\mathcal T_{\omega,u_0} : U_M \to U_M$ ($\omega\in\Omega_{\rm eq}$, $u_0\in U_{0,R}$) be
    maps with
    $\|\mathcal T_{\omega,u_0} [u] - \mathcal T_{\omega,u_0}[v]\|_{L^\infty(Q_T)}
      \le \delta \|u-v\|_{L^\infty(Q_T)}$ and
    $\|\mathcal T_{\omega,u_0} [u] - \mathcal T_{\omega,v_0}[u]\|_{L^\infty(Q_T)}
      \le C_S \|u_0-v_0\|_{L^\infty(D)}$, where $\delta<1$.
    Then $(U_{0,R},U_M,Q_T)$ with the base point $0$ and the point evaluation
    $u\mapsto u(t)(x)$ is an abstract Picard system: the abstract form of Assumption 3.1 is
    satisfied by exactly the data of the paper. -/)]
def PicardSystem.ofConcrete {Ω : Type*} {T R M : ℝ} (hM : 0 ≤ M)
    (𝒯 : Ω → InitialData X R → SolutionSpace X T M → SolutionSpace X T M)
    (δ CS : ℝ≥0) (hδ : δ < 1)
    (hcontr : ∀ ω u₀ u v, dist (𝒯 ω u₀ u) (𝒯 ω u₀ v) ≤ δ * dist u v)
    (hinit : ∀ ω u₀ v₀ u, dist (𝒯 ω u₀ u) (𝒯 ω v₀ u) ≤ CS * dist u₀ v₀) :
    PicardSystem Ω (InitialData X R) (SolutionSpace X T M) (QuerySpace X T) where
  T := 𝒯
  base := SolutionSpace.zero T hM
  eval := SolutionSpace.eval
  δ := δ
  CS := CS
  M := M
  δ_lt_one := hδ
  M_nonneg := hM
  contracting ω u₀ := ⟨hδ, LipschitzWith.of_dist_le_mul (hcontr ω u₀)⟩
  lipschitz_init ω u := LipschitzWith.of_dist_le_mul fun u₀ v₀ => hinit ω u₀ v₀ u
  dist_T_base_le ω u₀ := Metric.mem_closedBall.1 (𝒯 ω u₀ (SolutionSpace.zero T hM)).property
  eval_lipschitz z := LipschitzWith.of_dist_le_mul fun u u' => by
    simpa using SolutionSpace.dist_eval_le u u' z
  abs_eval_le u z := SolutionSpace.abs_eval_le u z

/-- The stationary equation `∂ₜ u = 0` (that is `A = 0`, `F = 0`): the Picard map sends every
state to the function that is constantly `u₀` in time. For `R ≤ M` it satisfies Assumption 3.1
with `δ = 0` and `C_S = 1`; this instantiates `PicardSystem.ofConcrete` for every compact `X`,
every `T` and every `0 ≤ R ≤ M`. -/
def PicardSystem.stationary (Ω : Type*) (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (T : ℝ) {R M : ℝ} (hR : 0 ≤ R) (hRM : R ≤ M) :
    PicardSystem Ω (InitialData X R) (SolutionSpace X T M) (QuerySpace X T) :=
  PicardSystem.ofConcrete (hR.trans hRM)
    (fun _ u₀ _ => ⟨ContinuousMap.const _ u₀.val, Metric.mem_closedBall.2 <|
      (dist_zero_right (ContinuousMap.const (Set.Icc (0 : ℝ) T) u₀.val)).trans_le <|
        (ContinuousMap.norm_le _ (hR.trans hRM)).2 fun _ =>
          ((dist_zero_right u₀.val).ge.trans (Metric.mem_closedBall.1 u₀.property)).trans hRM⟩)
    0 1 zero_lt_one
    (fun _ _ _ _ => by simp)
    (fun _ u₀ v₀ _ => by
      rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Subtype.dist_eq]
      exact (ContinuousMap.dist_le dist_nonneg).2 fun _ => le_rfl)

end Concrete

end NeuralOperator
