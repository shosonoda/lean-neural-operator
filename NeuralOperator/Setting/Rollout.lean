import NeuralOperator.Setting.Risk

/-!
# Long-time prediction by local rollout: definitions

Definition module for Section 6 (and Appendix E) of the paper: the terminal trace `ψ`, the
transition `Φ_* = ψ ∘ 𝒢_*`, the clipping `P_R`, the exact states `v_j`, the approximate states
`v̂_j`, the admissible set `U₀^{[κ]}`, the conditional law `Π_κ`, the block-wise risk
`L_j^block` and the rollout-relevant local error `ε_loc` (`local_error`; in the body of the
paper the equation is `local_error_1`, in Appendix E `local_error`).

## Encoding

The paper has `ψ : U_M → L^∞(D)`, `ψ(u) = u(T, ·)`, the pointwise clipping
`P_R : C(D) → U_{0,R}` and the inclusion `U_{0,R} ⊂ C(D)`. In the abstract setting these are
the fields of a structure `TerminalTrace V U E` over an ambient pseudo-metric space `E` (the
paper's `C(D) ⊂ L^∞(D)`; `C(X, ℝ)` on the concrete carrier): `ψ : U → E` (`L_ψ`-Lipschitz),
`incl : V → E` (an isometry), `clip : E → V` (`1`-Lipschitz, with `clip (incl v) = v`).
`terminalTrace` is the instance on the concrete carrier of `NeuralOperator.Setting.Picard`
(evaluation at `t = T`, pointwise clipping to `[-R, R]`, `L_ψ = 1`).

## Deviations from the paper

* **Total functions.** The paper defines `v_{j+1} = Φ_*(v_j)`, which makes sense only while
  `Φ_*(v_j) ∈ U_{0,R}`. Here the exact states are defined for every initial datum by
  `v_{j+1} = P_R(Φ_*(v_j))` (`trueState`); on the admissible set `U₀^{[κ]}` no clipping takes
  place for `j < κ`, and `incl v_{j+1} = Φ_*(v_j)`.
* **The admissible set** is `{u₀ ∈ U₀ : Φ_*(v_j(u₀)) ∈ U_{0,R} for all j < κ}`
  (`admissibleSet`); this is the paper's condition `Φ_*^j(u₀) ∈ U_{0,R}` for `j = 0, …, κ`
  (the case `j = 0` is `u₀ ∈ U₀ ⊂ U_{0,R}`). `U₀` is an arbitrary subset of `V`.
* **The learned model** is a map `Γ̂ : V → U`: it is defined on all of `U_{0,R}` (the
  approximate states `v̂_j` leave `U₀` in general) and takes values in `U_M` (needed for the
  terminal trace). This is the paper's standing assumption of Section 6 (`Γ̂_ℓ`, initially
  defined on `U₀`, extends to a map `U_{0,R} → U_M`). The definitions do not use that `Γ̂` was
  learned.
* **The local error** `localError` is a supremum in `ℝ≥0∞` of the distances
  `‖Γ̂[v] - 𝒢_*[v]‖` over the rollout states. The theorem is stated for an arbitrary real upper
  bound `ε` of these distances; the paper's form, with `ε_loc` itself, is a corollary under
  `localError ≠ ⊤`.
* **`Π_κ`** is Mathlib's `ProbabilityTheory.cond`, the zero measure when `Π(U₀^{[κ]}) = 0`. The
  theorem assumes `Π(U₀^{[κ]}) ≠ 0` and measurability of `U₀^{[κ]}`.
* The law of the initial data is called `ν` in the Lean code (`Π` is a reserved token).
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace NeuralOperator

/-- The terminal trace `ψ : U_M → L^∞(D)`, the inclusion `U_{0,R} ⊂ C(D)` and the clipping
`P_R : C(D) → U_{0,R}`, over an abstract ambient pseudo-metric space `E`. -/
@[blueprint "def:no-terminal-trace"
  (title := /-- Terminal trace and clipping -/)
  (statement := /-- Define $\psi:U_M\to L^\infty(D)$ by $\psi(u):=u(T,\cdot)$, and assume that
    $\|\psi(u)-\psi(v)\|_{L^\infty(D)}\le L_\psi\|u-v\|_{L^\infty(Q_T)}$. Note that
    $L_{\psi} \le 1$. Let $\mathcal P_R:C(D)\to U_{0,R}$ be the pointwise clipping map;
    it is nonexpansive, $\|\mathcal P_R f-\mathcal P_R g\|_{L^\infty(D)}\le\|f-g\|_{L^\infty(D)}$,
    and $\mathcal P_R v=v$ for $v\in U_{0,R}$.

    \emph{Formalization.} A structure over an ambient pseudo-metric space $E$ (the paper's
    $C(D)$, which contains the values of $\psi$ and $U_{0,R}$) with $\psi:U_M\to E$, the
    isometric inclusion $U_{0,R}\to E$ and $\mathcal P_R:E\to U_{0,R}$. -/)]
structure TerminalTrace (V U E : Type*) [PseudoMetricSpace V] [PseudoMetricSpace U]
    [PseudoMetricSpace E] where
  /-- The terminal trace `ψ(u) = u(T, ·)`. -/
  ψ : U → E
  /-- The inclusion `U_{0,R} ⊂ C(D)`. -/
  incl : V → E
  /-- The clipping `P_R : C(D) → U_{0,R}`. -/
  clip : E → V
  /-- The Lipschitz constant `L_ψ` of the terminal trace. -/
  Lψ : ℝ≥0
  /-- `‖ψ(u) - ψ(v)‖ ≤ L_ψ ‖u - v‖`. -/
  lipschitz_ψ : LipschitzWith Lψ ψ
  /-- The inclusion is isometric. -/
  isometry_incl : Isometry incl
  /-- The clipping is nonexpansive. -/
  lipschitz_clip : LipschitzWith 1 clip
  /-- `P_R v = v` for `v ∈ U_{0,R}`. -/
  clip_incl : ∀ v, clip (incl v) = v

namespace PicardSystem

variable {Ω V U Z E : Type*} [PseudoMetricSpace V] [MetricSpace U] [PseudoMetricSpace E]
  (P : PicardSystem Ω V U Z) (τ : TerminalTrace V U E)

section Exact

variable [CompleteSpace U] (ωstar : Ω)

/-- The exact transition `Φ_* = ψ ∘ 𝒢_* : U_{0,R} → L^∞(D)`, with `𝒢_* = 𝒢_{ω_*}`. -/
@[blueprint "def:no-rollout-transition"
  (statement := /-- Let $\Phi_\ast:=\psi\circ\mathcal G_\ast$, the map that sends an initial
    datum to the terminal value of the solution on $[0,T]$. -/)]
noncomputable def trueTransition (v : V) : E :=
  τ.ψ (P.solution ωstar v)

/-- The exact states `v₀ = u₀`, `v_{j+1} = Φ_*(v_j)`, as elements of `U_{0,R}`: the transition
is followed by the clipping `P_R`, which does nothing while `Φ_*(v_j) ∈ U_{0,R}` (in particular
for `u₀ ∈ U₀^{[κ]}` and `j < κ`). -/
@[blueprint "def:no-rollout-true-state"
  (title := /-- Exact states -/)
  (statement := /-- For $u_0\in U_0^{[\kappa]}$, define the exact states by $v_0=u_0$ and
    $v_{j+1}=\Phi_\ast(v_j)$. The exact solution on the $j$-th block is $\mathcal G_\ast[v_j]$
    after the time shift $t=jT+s$, $s\in[0,T]$.

    \emph{Formalization.} For every $u_0\in U_{0,R}$ the states are defined by
    $v_{j+1}=\mathcal P_R(\Phi_\ast(v_j))$; for $u_0\in U_0^{[\kappa]}$ and $j<\kappa$ this is
    $\Phi_\ast(v_j)$. -/)]
noncomputable def trueState (j : ℕ) (u₀ : V) : V :=
  (fun v => τ.clip (P.trueTransition τ ωstar v))^[j] u₀

@[simp]
theorem trueState_zero (u₀ : V) : P.trueState τ ωstar 0 u₀ = u₀ := rfl

theorem trueState_succ (j : ℕ) (u₀ : V) :
    P.trueState τ ωstar (j + 1) u₀ =
      τ.clip (P.trueTransition τ ωstar (P.trueState τ ωstar j u₀)) :=
  Function.iterate_succ_apply' _ _ _

/-- The admissible set
`U₀^{[κ]} = {u₀ ∈ U₀ : Φ_*^j(u₀) ∈ U_{0,R} for j = 0, …, κ}`: the initial data whose exact
states stay in `U_{0,R}` for `κ` blocks. -/
@[blueprint "def:no-rollout-admissible"
  (title := /-- Admissible initial data -/)
  (statement := /-- For $\kappa\in\mathbb N$, define
    $U_0^{[\kappa]}:=\{u_0\in U_0:\Phi_\ast^j(u_0)\in U_{0,R}\text{ for }j=0,\ldots,\kappa\}$.
    This condition ensures that the same local solution theory can be applied on each time
    block.

    \emph{Formalization.} $u_0\in U_0$ and $\Phi_\ast(v_j(u_0))\in U_{0,R}$ for every
    $j<\kappa$, where $U_0$ is any subset of $U_{0,R}$. -/)]
def admissibleSet (U₀ : Set V) (κ : ℕ) : Set V :=
  {u₀ | u₀ ∈ U₀ ∧ ∀ j < κ, P.trueTransition τ ωstar (P.trueState τ ωstar j u₀) ∈ Set.range τ.incl}

/-- On the admissible set the clipping in the definition of the exact states does nothing:
`v_{j+1} = Φ_*(v_j)` for `j < κ`. -/
theorem incl_trueState_succ {U₀ : Set V} {κ : ℕ} {u₀ : V}
    (hu₀ : u₀ ∈ P.admissibleSet τ ωstar U₀ κ) {j : ℕ} (hj : j < κ) :
    τ.incl (P.trueState τ ωstar (j + 1) u₀) =
      P.trueTransition τ ωstar (P.trueState τ ωstar j u₀) := by
  obtain ⟨w, hw⟩ := hu₀.2 j hj
  rw [trueState_succ, ← hw, τ.clip_incl]

end Exact

section Learned

variable (Γhat : V → U)

/-- The approximate transition `Φ̂ = P_R ∘ ψ ∘ Γ̂ : U_{0,R} → U_{0,R}` of a learned local model
`Γ̂ : U_{0,R} → U_M`. -/
@[blueprint "def:no-rollout-learned-transition"
  (statement := /-- Define the approximate transition by
    $\widehat\Phi_\ell:=\mathcal P_R\circ\psi\circ\widehat\Gamma_\ell$, where
    $\mathcal P_R:C(D)\to U_{0,R}$ is the pointwise clipping map.

    \emph{Formalization.} $\widehat\Gamma_\ell$ is any map $U_{0,R}\to U_M$ (the paper
    assumes that the learned local model extends to such a map). -/)]
def learnedTransition (τ : TerminalTrace V U E) (Γhat : V → U) (v : V) : V :=
  τ.clip (τ.ψ (Γhat v))

/-- The approximate states `v̂₀ = u₀`, `v̂_{j+1} = Φ̂(v̂_j)`. -/
@[blueprint "def:no-rollout-learned-state"
  (title := /-- Approximate states -/)
  (statement := /-- The approximate states are $\widehat v_0=u_0$ and
    $\widehat v_{j+1}=\widehat\Phi_\ell(\widehat v_j)$. Thus the model prediction on the $j$-th
    block is $\widehat\Gamma_\ell[\widehat v_j]$. -/)]
def learnedState (τ : TerminalTrace V U E) (Γhat : V → U) (j : ℕ) (u₀ : V) : V :=
  (learnedTransition τ Γhat)^[j] u₀

@[simp]
theorem learnedState_zero (u₀ : V) : learnedState τ Γhat 0 u₀ = u₀ := rfl

theorem learnedState_succ (j : ℕ) (u₀ : V) :
    learnedState τ Γhat (j + 1) u₀ = τ.clip (τ.ψ (Γhat (learnedState τ Γhat j u₀))) :=
  Function.iterate_succ_apply' _ _ _

end Learned

section Risk

variable [CompleteSpace U] (ωstar : Ω) [MeasurableSpace V] [MeasurableSpace Z]

/-- The conditional law `Π_κ = Π(· | U₀^{[κ]})` of the initial data given admissibility. It is a
probability measure when `Π(U₀^{[κ]}) ≠ 0` (and the zero measure otherwise). -/
@[blueprint "def:no-rollout-cond"
  (statement := /-- We assume $\Pi(U_0^{[\kappa]})>0$ and write
    $\Pi_\kappa:=\Pi(\cdot\mid U_0^{[\kappa]})$. -/)]
noncomputable def condLaw (ν : Measure V) (U₀ : Set V) (κ : ℕ) : Measure V :=
  ProbabilityTheory.cond ν (P.admissibleSet τ ωstar U₀ κ)

/-- The block-wise risk
`L_j^block[Γ̂] = 𝔼_{u₀ ∼ Π_κ, z ∼ μ} |Γ̂[v̂_j](z) - 𝒢_*[v_j](z)|²`. A Bochner integral. -/
@[blueprint "def:no-rollout-block-risk"
  (title := /-- Block-wise risk -/)
  (statement := /-- For $j=0,\ldots,\kappa-1$, define the block-wise risk by
    \[
      L_j^{\rm block}[\widehat\Gamma_\ell]:=\mathbb E_{u_0\sim\Pi_\kappa,\ z\sim\mu}
        \left[\left|\widehat\Gamma_\ell[\widehat v_j](z)-\mathcal G_\ast[v_j](z)\right|^2\right].
    \] -/)]
noncomputable def blockRisk (ν : Measure V) (μ : Measure Z) (U₀ : Set V) (κ : ℕ) (Γhat : V → U)
    (j : ℕ) : ℝ :=
  ∫ p : V × Z, sqLoss (P.eval (Γhat (learnedState τ Γhat j p.1)) p.2)
      (P.eval (P.solution ωstar (P.trueState τ ωstar j p.1)) p.2)
    ∂((P.condLaw τ ωstar ν U₀ κ).prod μ)

end Risk

section LocalError

variable [CompleteSpace U] (ωstar : Ω)

/-- The set `𝒱_κ(Γ̂) = {v_j(u₀), v̂_j(u₀) : u₀ ∈ U₀^{[κ]}, j = 0, …, κ}` of the states visited by
the exact and the approximate rollouts. -/
@[blueprint "def:no-rollout-states"
  (statement := /-- Let
    $\mathcal V_\kappa(\widehat\Gamma_\ell):=\{v_j(u_0),\widehat v_j(u_0):
      u_0\in U_0^{[\kappa]},\ j=0,\ldots,\kappa\}\subset U_{0,R}$. -/)]
def rolloutStates (U₀ : Set V) (κ : ℕ) (Γhat : V → U) : Set V :=
  {v | ∃ u₀ ∈ P.admissibleSet τ ωstar U₀ κ, ∃ j ≤ κ,
    v = P.trueState τ ωstar j u₀ ∨ v = learnedState τ Γhat j u₀}

/-- The rollout-relevant local error
`ε_loc^{[κ]} = sup_{v ∈ 𝒱_κ(Γ̂)} ‖Γ̂[v] - 𝒢_*[v]‖_{L^∞(Q_T)}` (`local_error`), with values in
`ℝ≥0∞`. -/
@[blueprint "local_error"
  (title := /-- Rollout-relevant local error -/)
  (statement := /-- Define the rollout-relevant local error by
    \[
      \varepsilon_{\mathrm{loc},\ell}^{[\kappa]}:=\sup_{v\in\mathcal V_\kappa(\widehat\Gamma_\ell)}
        \left\|\widehat\Gamma_\ell[v]-\mathcal G_\ast[v]\right\|_{L^\infty(Q_T)} .
    \]

    \emph{Formalization.} The supremum is taken in $[0,\infty]$. -/)]
noncomputable def localError (U₀ : Set V) (κ : ℕ) (Γhat : V → U) : ℝ≥0∞ :=
  ⨆ v ∈ P.rolloutStates τ ωstar U₀ κ Γhat, edist (Γhat v) (P.solution ωstar v)

theorem edist_le_localError {U₀ : Set V} {κ : ℕ} {Γhat : V → U} {v : V}
    (hv : v ∈ P.rolloutStates τ ωstar U₀ κ Γhat) :
    edist (Γhat v) (P.solution ωstar v) ≤ P.localError τ ωstar U₀ κ Γhat :=
  le_iSup₂ (f := fun v (_ : v ∈ P.rolloutStates τ ωstar U₀ κ Γhat) =>
    edist (Γhat v) (P.solution ωstar v)) v hv

end LocalError

end PicardSystem

/-! ### The terminal trace on the concrete carrier -/

section Concrete

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The pointwise clipping `P_R f = max(-R, min(f, R))` of a continuous function to `[-R, R]`,
as a map `C(X) → U_{0,R}` (for `0 ≤ R`). -/
@[blueprint "def:no-clip"
  (title := /-- Pointwise clipping -/)
  (statement := /-- $\mathcal P_R:C(D)\to U_{0,R}$ is the pointwise clipping map,
    $(\mathcal P_R f)(x):=\max\{-R,\min\{f(x),R\}\}$.

    \emph{Formalization.} $\mathcal P_R$ is defined on $C(X,\mathbb R)$ for the compact
    space $X$ of the concrete carrier. -/)]
def clipMap {R : ℝ} (hR : 0 ≤ R) (f : C(X, ℝ)) : InitialData X R :=
  ⟨⟨fun x => max (-R) (min (f x) R), by fun_prop⟩,
    Metric.mem_closedBall.2 <| (dist_zero_right _).trans_le <|
      (ContinuousMap.norm_le _ hR).2 fun x =>
        abs_le.2 ⟨le_max_left _ _, max_le ((neg_nonpos.2 hR).trans hR) (min_le_right _ _)⟩⟩

@[simp]
theorem clipMap_apply {R : ℝ} (hR : 0 ≤ R) (f : C(X, ℝ)) (x : X) :
    (clipMap hR f).val x = max (-R) (min (f x) R) := rfl

theorem lipschitzWith_clipMap {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (clipMap (X := X) hR) := by
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq]
  refine (ContinuousMap.dist_le dist_nonneg).2 fun x => ?_
  have h := ((LipschitzWith.id.min_const R).const_max (-R)).dist_le_mul (f x) (g x)
  rw [NNReal.coe_one, one_mul] at h
  exact h.trans (ContinuousMap.dist_apply_le_dist x)

theorem clipMap_val {R : ℝ} (hR : 0 ≤ R) (v : InitialData X R) : clipMap hR v.val = v := by
  refine Subtype.ext (ContinuousMap.ext fun x => ?_)
  have h : |v.val x| ≤ R :=
    (ContinuousMap.norm_coe_le_norm v.val x).trans
      ((dist_zero_right v.val).ge.trans (Metric.mem_closedBall.1 v.property))
  rw [clipMap_apply, min_eq_left (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

/-- The terminal trace on the concrete carrier: `ψ(u) = u(T) ∈ C(X)`, the inclusion
`U_{0,R} ⊂ C(X)` and the pointwise clipping, with `L_ψ = 1`. It shows that `TerminalTrace` is
instantiable by exactly the data of the paper. -/
@[blueprint "def:no-terminal-trace-concrete"
  (title := /-- Terminal trace on the concrete carrier -/)
  (statement := /-- On $U_M=\{u\in C([0,T];C(X)):\|u\|\le M\}$ the terminal trace is
    $\psi(u):=u(T,\cdot)$; it satisfies
    $\|\psi(u)-\psi(v)\|_{L^\infty}\le\|u-v\|_{L^\infty(Q_T)}$, so $L_\psi=1$. Together with
    the inclusion $U_{0,R}\subset C(X)$ and the pointwise clipping $\mathcal P_R$ it satisfies
    the abstract terminal trace conditions. -/)]
def terminalTrace (X : Type*) [TopologicalSpace X] [CompactSpace X] {T R : ℝ} (M : ℝ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) :
    TerminalTrace (InitialData X R) (SolutionSpace X T M) C(X, ℝ) where
  ψ u := u.val ⟨T, hT, le_rfl⟩
  incl := Subtype.val
  clip := clipMap hR
  Lψ := 1
  lipschitz_ψ := LipschitzWith.of_dist_le_mul fun u v => by
    rw [NNReal.coe_one, one_mul]
    exact ContinuousMap.dist_apply_le_dist _
  isometry_incl := isometry_subtypeVal
  lipschitz_clip := lipschitzWith_clipMap hR
  clip_incl := clipMap_val hR

end Concrete

end NeuralOperator
