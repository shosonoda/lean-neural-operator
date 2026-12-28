import NeuralOperator.Torus.RolloutDefs
import NeuralOperator.Torus.Implementation
import NeuralOperator.Rollout.Blockwise

/-!
# Long-time rollout of the Picard-type FNO (Appendix F.6)

Theorem module for `thm:F:long-time-fno` and for the local error of the oracle implementation
on a set of initial data (`lem:F:oracle-local-error-on-compact`): the specialization of the
block-wise long-time error propagation (`thm_blockwise_long_time`, Theorem 6.1) to the torus
Picard system and a Picard-type FNO local model.

## Statements

* `dist_torusTrace_ψ_le` (`eq:F:terminal-trace-lipschitz`): `ψ(u) = u(T)` is `1`-Lipschitz;
  `dist_solution_le` (`eq:F:torus-solution-lipschitz-for-rollout`): `𝒢_F` is
  `1/(1-δ)`-Lipschitz on `U_{0,R}`; `rolloutFactor_eq`: `L_ψ C_S/(1-δ) = 1/(1-δ)`.
* Hypotheses of Theorem 6.1 that hold on the torus: `measurableSet_admissibleSet`
  (`U₀^{[κ]}` is measurable if `U₀` is), `localError_le` (`ε_loc^{[κ]} ≤ 2M < ∞`),
  `measurable_blockIntegrand`, `integrable_blockIntegrand` (the integrand of `L_j^block` is
  measurable and integrable if `Γ̂` is measurable).
* `thm_F_long_time_fno_of_le` (`eq:F:long-time-fno-bound`): for every Borel measurable local
  model `Γ̂ : U_{0,R} → U_M`, every measurable `U₀`, every `κ` with `Π(U₀^{[κ]}) ≠ 0`, every
  `j < κ` and every real `ε` that bounds `‖Γ̂(v) - 𝒢_*(v)‖` on `𝒱_κ(Γ̂)`,
  `L_j^block[Γ̂] ≤ (∑_{r=0}^{j} (1/(1-δ))^r)² ε²`.
* `thm_F_long_time_fno` (`thm:F:long-time-fno`): the same with `ε = ε_loc^{[κ]}`, the paper's
  statement; `thm_F_long_time_fno_reluClass`: the corollary for the Picard-type FNO
  `Γ^FNO_{N,ℓ,ρ}`, `ρ ∈ 𝒩^ReLU_{H,M,L}`, which is continuous in the initial datum.
* `zero_mem_admissibleSet` and an `example`: the hypotheses are satisfiable for every `κ`
  (the zero initial datum is admissible because `F_*(0) = 0`).
* `dist_fno_solution_le`, `localError_fno_oracle_le`, `blockRisk_fno_oracle_le`,
  `rem_F_oracle_long_time_local_error` (`lem:F:oracle-local-error-on-compact`): for a network
  `ρ` that approximates `F_*` within `η` and a set `K` of initial data,
  `‖Γ^FNO_{N,ℓ,ρ}(v) - 𝒢_*(v)‖ ≤ M δ^ℓ + (1-δ^ℓ)/(1-δ) T η + a_{N,K}(ℓ)` for `v ∈ K`,
  with `a_{N,K}(ℓ) = fourierError d h K ℓ N → 0` if `K` is compact; if the rollout-relevant
  states lie in `K`, the block-wise risk is at most
  `(∑_{r=0}^{j} (1/(1-δ))^r)² (M δ^ℓ + (1-δ^ℓ)/(1-δ) T η + a_{N,K}(ℓ))²`. These are the two
  displays of the remark on the oracle local error (Remark F.13), with the set `K` that
  contains the rollout-relevant states as a hypothesis; the remark itself constructs such a
  compact set, a ball of Hölder functions.

## Encoding and deviations

* The rollout objects are the abstract ones of `NeuralOperator/Setting/Rollout.lean` for
  `Torus.picardSystem d h` and `Torus.torusTrace d h` (the dictionary is in
  `NeuralOperator/Torus/RolloutDefs.lean`); the deviations listed in the abstract module apply
  (total exact states through `𝒫_R`, `Π_κ` as `ProbabilityTheory.cond`, `ε_loc` in `ℝ≥0∞`).
* **The local model** is any Borel measurable map `Γ̂ : U_{0,R} → U_M`. The paper says "a
  Picard-type FNO local model"; nothing of the FNO is used except that the block-wise risk is
  an integral, for which measurability is needed. For `Γ^FNO_{N,ℓ,ρ}` it holds.
* **`U₀`** is any measurable subset of `U_{0,R}` (the paper: a Sobolev ball, compact in
  `C(𝕋^d)`, hence closed and measurable). Measurability of `U₀^{[κ]}` is proved: the exact
  states depend continuously on `u₀` and `U_{0,R}` is closed in `C(𝕋^d)`.
* **`Π(U₀^{[κ]}) > 0`** is assumed in the text of the paper before the theorem; here it is a
  hypothesis of the theorem (it cannot be proved: it depends on `Π`).
* **The local error** is finite on the torus (`≤ 2M`), so `ε_loc^{[κ]}` enters as a real number
  (`ENNReal.toReal`) without a finiteness hypothesis.
* **Realizability**: `𝒢_* = 𝒢_{F_*}` with `F_* ∈ 𝓕_{M,L}` is explicit.
* **The oracle local error.** The network is any `ρ` with `IsReLUApprox L η F_* ρ`. The
  Fourier error is `a_{N,K}(ℓ) = fourierError d h K ℓ N`, the supremum over `G ∈ 𝓕_{M,L}` and
  `u₀ ∈ K` of `‖u^{(ℓ)}_{N,G,u₀} - u^{(ℓ)}_{G,u₀}‖`; it depends on `K` and `ℓ` only (not on
  `η`, `ρ`, `F_*`). `K` is any subset of `U_{0,R}` for the inequalities and compact for
  `a_{N,K}(ℓ) → 0`. The hypothesis "the rollout-relevant states are contained in `K`" is
  `𝒱_κ(Γ^FNO_{N,ℓ,ρ}) ⊆ K`, for the `N` under consideration. The Picard truncation term is
  `M δ^ℓ`: the Picard iterate is compared directly with the fixed point, which lies within `M`
  of the base point `0`.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace NeuralOperator

namespace Torus

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-! ### The constants `L_ψ = 1` and `C_S = 1` -/

/-- **The terminal trace is `1`-Lipschitz** (`eq:F:terminal-trace-lipschitz`):
`‖ψ(u) - ψ(v)‖_{L^∞(𝕋^d)} ≤ ‖u - v‖_{L^∞(Q_T)}`. -/
@[blueprint "eq:F:terminal-trace-lipschitz"
  (title := /-- The terminal trace is $1$-Lipschitz -/)
  (statement := /-- The terminal trace map $\psi:U_M\to C(\mathbb T^d)$, $\psi(u):=u(T)$, is
    $1$-Lipschitz with respect to the $L^\infty$ norms:
    \[
      \|\psi(u)-\psi(v)\|_{L^\infty(\mathbb T^d)}\le\|u-v\|_{L^\infty(Q_T)} .
    \]
    Thus, in the notation of Theorem \ref{thm:blockwise-long-time}, we have $L_\psi=1$ and
    $C_S=1$. -/)]
theorem dist_torusTrace_ψ_le (h : KeyPara R M L T δ)
    (u v : SolutionSpace (UnitAddTorus (Fin d)) T M) :
    dist ((torusTrace d h).ψ u) ((torusTrace d h).ψ v) ≤ dist u v := by
  /-- $\psi(u)-\psi(v)$ is the value at $t=T$ of $u-v$, and the sup norm over $[0,T]$
  dominates the norm of each value. -/
  have h1 := (torusTrace d h).lipschitz_ψ.dist_le_mul u v
  rwa [torusTrace_Lψ, NNReal.coe_one, one_mul] at h1

/-- **Lipschitz continuity of the solution operator in the initial datum**
(`eq:F:torus-solution-lipschitz-for-rollout`):
`‖𝒢_F(u₀) - 𝒢_F(v₀)‖_{L^∞(Q_T)} ≤ 1/(1-δ) ‖u₀ - v₀‖_{L^∞(𝕋^d)}`. -/
@[blueprint "eq:F:torus-solution-lipschitz-for-rollout"
  (title := /-- Lipschitz continuity of the torus solution operator -/)
  (statement := /-- Assume \eqref{key_para}. By \eqref{eq:F:initial-data-lipschitz}, the local
    solution operator satisfies
    \[
      \|\mathcal G_\ast(u_0)-\mathcal G_\ast(v_0)\|_{L^\infty(Q_T)}
      \le\frac1{1-\delta}\|u_0-v_0\|_{L^\infty(\mathbb T^d)}
    \]
    for all $u_0,v_0\in U_{0,R}$. This is the continuous dependence on the initial data of
    Proposition \ref{prop:LWP} with $C_S=1$.

    \emph{Formalization.} For $\mathcal G_F$ with any $F\in\mathcal F_{M,L}$. -/)]
theorem dist_solution_le (h : KeyPara R M L T δ) (F : lipClass M L)
    (u₀ v₀ : InitialData (UnitAddTorus (Fin d)) R) :
    dist ((picardSystem d h).solution F u₀) ((picardSystem d h).solution F v₀) ≤
      1 / (1 - (δ : ℝ)) * dist u₀ v₀ := by
  /-- Proposition \ref{prop:LWP} (i) for the torus Picard system, whose constants are
  $\delta$ and $C_S=1$ (Proposition \ref{prop:torus-contraction}). -/
  have h1 := (prop_LWP_i (picardSystem d h) F).2.2 u₀ v₀
  rwa [picardSystem_CS, picardSystem_δ, NNReal.coe_one] at h1

/-- The stability factor of Theorem 6.1 on the torus: `L_ψ C_S/(1-δ) = 1/(1-δ)`. -/
@[blueprint "lem:no-torus-rollout-factor"
  (title := /-- Stability factor on the torus -/)
  (statement := /-- On the torus $L_\psi=1$ by \eqref{eq:F:terminal-trace-lipschitz} and
    $C_S=1$. Hence the stability factor in Theorem \ref{thm:blockwise-long-time} becomes
    \[
      L_\psi\frac{C_S}{1-\delta}=\frac1{1-\delta}.
    \] -/)]
theorem rolloutFactor_eq (h : KeyPara R M L T δ) :
    ((torusTrace d h).Lψ : ℝ) *
        (((picardSystem d h).CS : ℝ) / (1 - ((picardSystem d h).δ : ℝ))) =
      1 / (1 - (δ : ℝ)) := by
  rw [torusTrace_Lψ, picardSystem_CS, picardSystem_δ, NNReal.coe_one, one_mul]

/-! ### Hypotheses of Theorem 6.1 that hold on the torus -/

/-- The solution operator `𝒢_F : U_{0,R} → U_M` of the torus is continuous. -/
@[blueprint "lem:no-torus-rollout-continuous"
  (statement := /-- (Solution operator.) Assume \eqref{key_para}. For
    $F\in\mathcal F_{M,L}$, $\mathcal G_F:U_{0,R}\to U_M$ is continuous (sup norms). -/)]
theorem continuous_solution (h : KeyPara R M L T δ) (F : lipClass M L) :
    Continuous ((picardSystem d h).solution F) := by
  /-- $\mathcal G_F$ is $\frac1{1-\delta}$-Lipschitz
  (\eqref{eq:F:torus-solution-lipschitz-for-rollout}). -/
  have hL : LipschitzWith (Real.toNNReal (1 / (1 - (δ : ℝ)))) ((picardSystem d h).solution F) :=
    LipschitzWith.of_dist_le_mul fun v v' => (dist_solution_le d h F v v').trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  exact hL.continuous

/-- The exact transition `Φ_* = ψ ∘ 𝒢_* : U_{0,R} → C(𝕋^d)` of the torus is continuous. -/
@[blueprint "lem:no-torus-rollout-continuous"
  (statement := /-- (Exact transition.) $\Phi_\ast=\psi\circ\mathcal G_\ast:
    U_{0,R}\to C(\mathbb T^d)$ is continuous. -/)]
theorem continuous_trueTransition (h : KeyPara R M L T δ) (F : lipClass M L) :
    Continuous ((picardSystem d h).trueTransition (torusTrace d h) F) :=
  (torusTrace d h).lipschitz_ψ.continuous.comp (continuous_solution d h F)

/-- The exact states `u₀ ↦ v_j(u₀)` of the torus are continuous on `U_{0,R}`. -/
@[blueprint "lem:no-torus-rollout-continuous"
  (title := /-- Continuity of the exact rollout -/)
  (statement := /-- Assume \eqref{key_para} and let $F_\ast\in\mathcal F_{M,L}$. For every
    $j$, the exact state $u_0\mapsto v_j(u_0)$ (defined on $U_{0,R}$ by
    $v_{j+1}=\mathcal P_R\Phi_\ast(v_j)$) is continuous from $U_{0,R}$ to $U_{0,R}$: it is a
    composition of the maps $\mathcal G_\ast$ ($\frac1{1-\delta}$-Lipschitz), $\psi$ and
    $\mathcal P_R$ ($1$-Lipschitz). -/)]
theorem continuous_trueState (h : KeyPara R M L T δ) (F : lipClass M L) (j : ℕ) :
    Continuous ((picardSystem d h).trueState (torusTrace d h) F j) :=
  ((torusTrace d h).lipschitz_clip.continuous.comp
    (continuous_trueTransition d h F)).iterate j

/-- The admissible set of the torus in terms of norms:
`u₀ ∈ U₀^{[κ]}` iff `u₀ ∈ U₀` and `‖Φ_*(v_j(u₀))‖_{L^∞(𝕋^d)} ≤ R` for all `j < κ`. -/
@[blueprint "lem:no-torus-rollout-admissible"
  (statement := /-- (Membership.) For $U_0\subset U_{0,R}$ and $\kappa\in\mathbb N$,
    $u_0\in U_0^{[\kappa]}$ if and only if $u_0\in U_0$ and
    $\|\Phi_\ast(v_j(u_0))\|_{L^\infty(\mathbb T^d)}\le R$ for $j=0,\ldots,\kappa-1$; that is,
    $\Phi_\ast^j(u_0)\in U_{0,R}$ for $j=0,\ldots,\kappa$. -/)]
theorem mem_admissibleSet_iff (h : KeyPara R M L T δ) (F : lipClass M L)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} {κ : ℕ}
    {u₀ : InitialData (UnitAddTorus (Fin d)) R} :
    u₀ ∈ (picardSystem d h).admissibleSet (torusTrace d h) F U₀ κ ↔
      u₀ ∈ U₀ ∧ ∀ j < κ, ‖(picardSystem d h).trueTransition (torusTrace d h) F
        ((picardSystem d h).trueState (torusTrace d h) F j u₀)‖ ≤ R := by
  have hrange : range (torusTrace d h).incl =
      closedBall (0 : C(UnitAddTorus (Fin d), ℝ)) R := Subtype.range_coe
  simp only [PicardSystem.admissibleSet, mem_ofPred_eq, hrange, mem_closedBall_zero_iff]

/-- The set of the initial data whose exact transitions stay in `U_{0,R}` for `κ` blocks is
closed in `U_{0,R}`. -/
@[blueprint "lem:no-torus-rollout-admissible"
  (statement := /-- (Closed condition.) The set
    $\{u_0\in U_{0,R}:\|\Phi_\ast(v_j(u_0))\|_{L^\infty(\mathbb T^d)}\le R
      \text{ for }j=0,\ldots,\kappa-1\}$ is closed in $U_{0,R}$. -/)]
theorem isClosed_setOf_norm_trueTransition_le (h : KeyPara R M L T δ) (F : lipClass M L)
    (κ : ℕ) :
    IsClosed {u₀ : InitialData (UnitAddTorus (Fin d)) R |
      ∀ j < κ, ‖(picardSystem d h).trueTransition (torusTrace d h) F
        ((picardSystem d h).trueState (torusTrace d h) F j u₀)‖ ≤ R} := by
  /-- It is the intersection over $j<\kappa$ of the sets
  $\{u_0:\|\Phi_\ast(v_j(u_0))\|\le R\}$, which are closed because
  $u_0\mapsto\Phi_\ast(v_j(u_0))$ is continuous
  (Lemma \ref{lem:no-torus-rollout-continuous}). -/
  simp only [ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le
    (continuous_norm.comp ((continuous_trueTransition d h F).comp
      (continuous_trueState d h F j))) continuous_const

@[blueprint "lem:no-torus-rollout-admissible"
  (statement := /-- (Intersection.) $U_0^{[\kappa]}=U_0\cap
    \{u_0\in U_{0,R}:\|\Phi_\ast(v_j(u_0))\|_{L^\infty(\mathbb T^d)}\le R
      \text{ for }j=0,\ldots,\kappa-1\}$. -/)]
theorem admissibleSet_eq_inter (h : KeyPara R M L T δ) (F : lipClass M L)
    (U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)) (κ : ℕ) :
    (picardSystem d h).admissibleSet (torusTrace d h) F U₀ κ =
      U₀ ∩ {u₀ : InitialData (UnitAddTorus (Fin d)) R |
        ∀ j < κ, ‖(picardSystem d h).trueTransition (torusTrace d h) F
          ((picardSystem d h).trueState (torusTrace d h) F j u₀)‖ ≤ R} := by
  ext u₀
  exact mem_admissibleSet_iff d h F

/-- **The admissible set is measurable** if `U₀` is: the hypothesis `hadm` of Theorem 6.1. -/
@[blueprint "lem:no-torus-rollout-admissible"
  (title := /-- Measurability of the admissible set -/)
  (statement := /-- Assume \eqref{key_para} and let $F_\ast\in\mathcal F_{M,L}$. If
    $U_0\subset U_{0,R}$ is a Borel set, then for every $\kappa\in\mathbb N$ the set
    \[
      U_0^{[\kappa]}=\left\{u_0\in U_0:\Phi_\ast^j(u_0)\in U_{0,R}
        \text{ for }j=0,\ldots,\kappa\right\}
    \]
    is a Borel subset of $U_{0,R}$; if $U_0$ is closed (for instance compact), then
    $U_0^{[\kappa]}$ is closed. Hence $\Pi(U_0^{[\kappa]})$ and
    $\Pi_\kappa=\Pi(\cdot\mid U_0^{[\kappa]})$ are well defined. -/)]
theorem measurableSet_admissibleSet (h : KeyPara R M L T δ) (F : lipClass M L)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : MeasurableSet U₀) (κ : ℕ) :
    MeasurableSet ((picardSystem d h).admissibleSet (torusTrace d h) F U₀ κ) := by
  /-- $U_0^{[\kappa]}$ is the intersection of $U_0$ with a closed set (the exact states
  depend continuously on $u_0$, and $U_{0,R}$ is closed in $C(\mathbb T^d)$). -/
  rw [admissibleSet_eq_inter]
  exact hU₀.inter (isClosed_setOf_norm_trueTransition_le d h F κ).measurableSet

/-- The admissible set is closed if `U₀` is closed. -/
@[blueprint "lem:no-torus-rollout-admissible"
  (statement := /-- (Closedness.) If $U_0$ is closed in $U_{0,R}$, then $U_0^{[\kappa]}$ is
    closed. -/)]
theorem isClosed_admissibleSet (h : KeyPara R M L T δ) (F : lipClass M L)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsClosed U₀) (κ : ℕ) :
    IsClosed ((picardSystem d h).admissibleSet (torusTrace d h) F U₀ κ) := by
  rw [admissibleSet_eq_inter]
  exact hU₀.inter (isClosed_setOf_norm_trueTransition_le d h F κ)

/-- Two elements of `U_M` are at distance at most `2M`. -/
@[blueprint "lem:no-torus-rollout-local-error"
  (statement := /-- (Diameter.) $\|u-v\|_{L^\infty(Q_T)}\le2M$ for $u,v\in U_M$. -/)]
theorem dist_solutionSpace_le (u v : SolutionSpace (UnitAddTorus (Fin d)) T M) :
    dist u v ≤ 2 * M := by
  have h1 := u.norm_le
  have h2 := v.norm_le
  have h3 := dist_le_norm_add_norm u.val v.val
  rw [Subtype.dist_eq]
  linarith

/-- **The rollout-relevant local error is finite on the torus**: `ε_loc^{[κ]} ≤ 2M`, for every
local model `Γ̂ : U_{0,R} → U_M`. This is the hypothesis `hfin` of Theorem 6.1 in the form with
`ε_loc`. -/
@[blueprint "lem:no-torus-rollout-local-error"
  (title := /-- The local error is finite on the torus -/)
  (statement := /-- For every map $\widehat\Gamma:U_{0,R}\to U_M$, every
    $F_\ast\in\mathcal F_{M,L}$, $U_0\subset U_{0,R}$ and $\kappa\in\mathbb N$, the
    rollout-relevant local error \eqref{local_error} satisfies
    \[
      \varepsilon_{\rm loc}^{[\kappa]}
      =\sup_{v\in\mathcal V_\kappa(\widehat\Gamma)}
      \left\|\widehat\Gamma(v)-\mathcal G_\ast(v)\right\|_{L^\infty(Q_T)}\le2M<\infty,
    \]
    because $\widehat\Gamma(v),\mathcal G_\ast(v)\in U_M$. -/)]
theorem localError_le (h : KeyPara R M L T δ) (F : lipClass M L)
    (U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)) (κ : ℕ)
    (Γhat : InitialData (UnitAddTorus (Fin d)) R → SolutionSpace (UnitAddTorus (Fin d)) T M) :
    (picardSystem d h).localError (torusTrace d h) F U₀ κ Γhat ≤ ENNReal.ofReal (2 * M) := by
  refine iSup₂_le fun v _ => ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (dist_solutionSpace_le d _ _)

@[blueprint "lem:no-torus-rollout-local-error"
  (statement := /-- (Finiteness.) $\varepsilon_{\rm loc}^{[\kappa]}<\infty$. -/)]
theorem localError_ne_top (h : KeyPara R M L T δ) (F : lipClass M L)
    (U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)) (κ : ℕ)
    (Γhat : InitialData (UnitAddTorus (Fin d)) R → SolutionSpace (UnitAddTorus (Fin d)) T M) :
    (picardSystem d h).localError (torusTrace d h) F U₀ κ Γhat ≠ ⊤ :=
  ((localError_le d h F U₀ κ Γhat).trans_lt ENNReal.ofReal_lt_top).ne

/-- The local error bounds the distance `‖Γ̂(v) - 𝒢_*(v)‖` on the rollout states, as a real
number. -/
@[blueprint "lem:no-torus-rollout-local-error"
  (statement := /-- (Upper bound.) For $v\in\mathcal V_\kappa(\widehat\Gamma)$,
    $\|\widehat\Gamma(v)-\mathcal G_\ast(v)\|_{L^\infty(Q_T)}
      \le\varepsilon_{\rm loc}^{[\kappa]}$ (a real number). -/)]
theorem dist_le_localError (h : KeyPara R M L T δ) (F : lipClass M L)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} {κ : ℕ}
    {Γhat : InitialData (UnitAddTorus (Fin d)) R → SolutionSpace (UnitAddTorus (Fin d)) T M}
    {v : InitialData (UnitAddTorus (Fin d)) R}
    (hv : v ∈ (picardSystem d h).rolloutStates (torusTrace d h) F U₀ κ Γhat) :
    dist (Γhat v) ((picardSystem d h).solution F v) ≤
      ((picardSystem d h).localError (torusTrace d h) F U₀ κ Γhat).toReal := by
  rw [dist_edist]
  exact ENNReal.toReal_mono (localError_ne_top d h F U₀ κ Γhat)
    ((picardSystem d h).edist_le_localError (torusTrace d h) F hv)

/-- The approximate states `u₀ ↦ v̂_j(u₀)` of a measurable local model are measurable. -/
@[blueprint "lem:no-torus-rollout-measurable"
  (statement := /-- (Approximate states.) If $\widehat\Gamma:U_{0,R}\to U_M$ is Borel
    measurable, then $u_0\mapsto\widehat v_j(u_0)$ is Borel measurable for every $j$:
    $\widehat\Phi=\mathcal P_R\circ\psi\circ\widehat\Gamma$ with $\mathcal P_R\circ\psi$
    continuous. -/)]
theorem measurable_learnedState (h : KeyPara R M L T δ)
    {Γhat : InitialData (UnitAddTorus (Fin d)) R → SolutionSpace (UnitAddTorus (Fin d)) T M}
    (hΓ : Measurable Γhat) (j : ℕ) :
    Measurable (PicardSystem.learnedState (torusTrace d h) Γhat j) :=
  (((torusTrace d h).lipschitz_clip.continuous.comp
    (torusTrace d h).lipschitz_ψ.continuous).measurable.comp hΓ).iterate j

/-- **The integrand of the block-wise risk is measurable** on `U_{0,R} × Q_T` if the local
model is Borel measurable: the hypothesis `hmeas` of Theorem 6.1. -/
@[blueprint "lem:no-torus-rollout-measurable"
  (title := /-- Measurability of the integrand of the block-wise risk -/)
  (statement := /-- Assume \eqref{key_para}, let $F_\ast\in\mathcal F_{M,L}$ and let
    $\widehat\Gamma:U_{0,R}\to U_M$ be Borel measurable (sup norms). Then for every $j$ the
    function
    \[
      (u_0,z)\mapsto\left|\widehat\Gamma(\widehat v_j(u_0))(z)
        -\mathcal G_\ast(v_j(u_0))(z)\right|^2
    \]
    is measurable on $U_{0,R}\times Q_T$. Since it is bounded by $4M^2$, it is integrable
    with respect to $\Pi_\kappa\otimes\mu$: the block-wise risk $L_j^{\rm block}$ is a
    genuine expectation. -/)]
theorem measurable_blockIntegrand (h : KeyPara R M L T δ) (F : lipClass M L)
    {Γhat : InitialData (UnitAddTorus (Fin d)) R → SolutionSpace (UnitAddTorus (Fin d)) T M}
    (hΓ : Measurable Γhat) (j : ℕ) :
    Measurable fun p : InitialData (UnitAddTorus (Fin d)) R × QuerySpace (UnitAddTorus (Fin d)) T =>
      sqLoss ((picardSystem d h).eval
          (Γhat (PicardSystem.learnedState (torusTrace d h) Γhat j p.1)) p.2)
        ((picardSystem d h).eval ((picardSystem d h).solution F
          ((picardSystem d h).trueState (torusTrace d h) F j p.1)) p.2) := by
  /-- The point evaluation $(u,z)\mapsto u(z)$ is continuous on $U_M\times Q_T$, hence
  measurable for the product $\sigma$-algebra ($Q_T$ is second countable). The maps
  $u_0\mapsto\widehat\Gamma(\widehat v_j(u_0))$ and $u_0\mapsto\mathcal G_\ast(v_j(u_0))$ are
  measurable (the second one is continuous); compose and take the square of the
  difference. -/
  have hev : Measurable fun q : SolutionSpace (UnitAddTorus (Fin d)) T M ×
      QuerySpace (UnitAddTorus (Fin d)) T => q.1.eval q.2 :=
    SolutionSpace.continuous_eval.measurable
  have h1 : Measurable fun p : InitialData (UnitAddTorus (Fin d)) R ×
      QuerySpace (UnitAddTorus (Fin d)) T =>
      (Γhat (PicardSystem.learnedState (torusTrace d h) Γhat j p.1), p.2) :=
    (hΓ.comp ((measurable_learnedState d h hΓ j).comp measurable_fst)).prodMk measurable_snd
  have h2 : Measurable fun p : InitialData (UnitAddTorus (Fin d)) R ×
      QuerySpace (UnitAddTorus (Fin d)) T =>
      ((picardSystem d h).solution F
        ((picardSystem d h).trueState (torusTrace d h) F j p.1), p.2) :=
    ((((continuous_solution d h F).comp (continuous_trueState d h F j)).measurable).comp
      measurable_fst).prodMk measurable_snd
  exact ((hev.comp h1).sub (hev.comp h2)).pow_const 2

/-- The integrand of the block-wise risk is integrable with respect to `Π_κ ⊗ μ`: the
block-wise risk of a measurable local model is a genuine expectation. -/
@[blueprint "lem:no-torus-rollout-measurable"
  (statement := /-- (Integrability.) If $\widehat\Gamma$ is Borel measurable and $\mu$ is a
    finite measure on $Q_T$, then the integrand of $L_j^{\rm block}[\widehat\Gamma]$ is
    integrable with respect to $\Pi_\kappa\otimes\mu$: it is measurable and bounded by
    $4M^2$. -/)]
theorem integrable_blockIntegrand (h : KeyPara R M L T δ) (F : lipClass M L)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R))
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsFiniteMeasure μ]
    (U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)) (κ : ℕ)
    {Γhat : InitialData (UnitAddTorus (Fin d)) R → SolutionSpace (UnitAddTorus (Fin d)) T M}
    (hΓ : Measurable Γhat) (j : ℕ) :
    Integrable (fun p : InitialData (UnitAddTorus (Fin d)) R ×
        QuerySpace (UnitAddTorus (Fin d)) T =>
      sqLoss ((picardSystem d h).eval
          (Γhat (PicardSystem.learnedState (torusTrace d h) Γhat j p.1)) p.2)
        ((picardSystem d h).eval ((picardSystem d h).solution F
          ((picardSystem d h).trueState (torusTrace d h) F j p.1)) p.2))
      (((picardSystem d h).condLaw (torusTrace d h) F ν U₀ κ).prod μ) := by
  have : IsFiniteMeasure ((picardSystem d h).condLaw (torusTrace d h) F ν U₀ κ) := by
    unfold PicardSystem.condLaw
    infer_instance
  refine Integrable.of_bound (measurable_blockIntegrand d h F hΓ j).aestronglyMeasurable
    (4 * M ^ 2) (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (sqLoss_nonneg _ _)]
  exact sqLoss_le ((picardSystem d h).abs_eval_le _ _) ((picardSystem d h).abs_eval_le _ _)

/-- The Picard-type FNO `Γ^FNO_{N,ℓ,ρ} : U_{0,R} → U_M` is continuous. -/
@[blueprint "lem:no-torus-rollout-measurable"
  (statement := /-- (The Picard-type FNO.) Assume \eqref{key_para}. For
    $\rho\in\mathcal N^{\rm ReLU}_{H,M,L}$, the map
    $\Gamma^{\rm FNO}_{N,\ell,\rho}:U_{0,R}\to U_M$ is continuous (it is
    $\frac{1-\delta^\ell}{1-\delta}$-Lipschitz), hence Borel measurable. -/)]
theorem continuous_fno (N ℓ : ℕ) (h : KeyPara R M L T δ) {H : ℕ} {ρ : ShallowReLU H}
    (hρ : ρ ∈ reluClass H M L) :
    Continuous (fno d N ℓ (R := R) (T := T) h.M_nonneg ρ) := by
  have hL : LipschitzWith (Real.toNNReal ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ))))
      (fno d N ℓ (R := R) (T := T) h.M_nonneg ρ) :=
    LipschitzWith.of_dist_le_mul fun v v' => (dist_fno_init_le d N ℓ h hρ v v').trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  exact hL.continuous

/-! ### Theorem `thm:F:long-time-fno` -/

/-- The deterministic bound on the torus: for an admissible initial datum and `j ≤ κ`,
`‖Γ̂(v̂_j) - 𝒢_*(v_j)‖_{L^∞(Q_T)} ≤ ε ∑_{r=0}^{j} (1/(1-δ))^r`. -/
@[blueprint "lem:no-torus-rollout-pointwise"
  (title := /-- Prediction error on a block, on the torus -/)
  (statement := /-- Assume \eqref{key_para}, let $F_\ast\in\mathcal F_{M,L}$,
    $\widehat\Gamma:U_{0,R}\to U_M$, and let $\varepsilon$ bound
    $\|\widehat\Gamma(v)-\mathcal G_\ast(v)\|_{L^\infty(Q_T)}$ for
    $v\in\mathcal V_\kappa(\widehat\Gamma)$. Then for $u_0\in U_0^{[\kappa]}$ and
    $j=0,\ldots,\kappa$,
    \[
      \left\|\widehat\Gamma(\widehat v_j)-\mathcal G_\ast(v_j)\right\|_{L^\infty(Q_T)}
      \le\varepsilon\sum_{r=0}^{j}\left(\frac1{1-\delta}\right)^r .
    \] -/)]
theorem dist_rollout_torus_le (h : KeyPara R M L T δ) (Fstar : lipClass M L)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} {κ : ℕ}
    {Γhat : InitialData (UnitAddTorus (Fin d)) R → SolutionSpace (UnitAddTorus (Fin d)) T M}
    {ε : ℝ}
    (hε : ∀ v ∈ (picardSystem d h).rolloutStates (torusTrace d h) Fstar U₀ κ Γhat,
      dist (Γhat v) ((picardSystem d h).solution Fstar v) ≤ ε)
    {u₀ : InitialData (UnitAddTorus (Fin d)) R}
    (hu₀ : u₀ ∈ (picardSystem d h).admissibleSet (torusTrace d h) Fstar U₀ κ) {j : ℕ}
    (hj : j ≤ κ) :
    dist (Γhat (PicardSystem.learnedState (torusTrace d h) Γhat j u₀))
        ((picardSystem d h).solution Fstar
          ((picardSystem d h).trueState (torusTrace d h) Fstar j u₀)) ≤
      (∑ r ∈ Finset.range (j + 1), (1 / (1 - (δ : ℝ))) ^ r) * ε := by
  /-- Lemma \ref{lem:no-rollout-pointwise} with $A_G=L_\psi\frac{C_S}{1-\delta}
  =\frac1{1-\delta}$ (Lemma \ref{lem:no-torus-rollout-factor}). -/
  have h1 := NeuralOperator.dist_rollout_le (picardSystem d h) (torusTrace d h) Fstar
    hε hu₀ hj
  rwa [rolloutFactor_eq] at h1

/-- **Theorem `thm:F:long-time-fno`, for an arbitrary upper bound `ε` of the local errors**
(`eq:F:long-time-fno-bound`): `L_j^block[Γ̂] ≤ (∑_{r=0}^{j} (1/(1-δ))^r)² ε²` for `j < κ`. -/
@[blueprint "eq:F:long-time-fno-bound"
  (title := /-- Long-time rollout bound on the torus -/)
  (statement := /-- Assume \eqref{key_para}. Let $F_\ast\in\mathcal F_{M,L}$,
    $\mathcal G_\ast=\mathcal G_{F_\ast}$, let $\Pi$ and $\mu$ be probability measures on
    $U_{0,R}$ and $Q_T$, $U_0\subset U_{0,R}$ a Borel set, $\kappa\in\mathbb N$ with
    $\Pi(U_0^{[\kappa]})>0$, and $\widehat\Gamma:U_{0,R}\to U_M$ a Borel measurable local
    model. If $\varepsilon\in\mathbb R$ satisfies
    $\|\widehat\Gamma(v)-\mathcal G_\ast(v)\|_{L^\infty(Q_T)}\le\varepsilon$ for all
    $v\in\mathcal V_\kappa(\widehat\Gamma)$, then for every $j=0,\ldots,\kappa-1$,
    \[
      L_j^{\rm block}\left[\widehat\Gamma\right]
      \le\left(\sum_{r=0}^j\left(\frac1{1-\delta}\right)^r\right)^2\varepsilon^2 .
    \] -/)]
theorem thm_F_long_time_fno_of_le (h : KeyPara R M L T δ) (Fstar : lipClass M L)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : MeasurableSet U₀) (κ : ℕ)
    {Γhat : InitialData (UnitAddTorus (Fin d)) R → SolutionSpace (UnitAddTorus (Fin d)) T M}
    (hΓ : Measurable Γhat)
    (hpos : ν ((picardSystem d h).admissibleSet (torusTrace d h) Fstar U₀ κ) ≠ 0) {ε : ℝ}
    (hε : ∀ v ∈ (picardSystem d h).rolloutStates (torusTrace d h) Fstar U₀ κ Γhat,
      dist (Γhat v) ((picardSystem d h).solution Fstar v) ≤ ε)
    {j : ℕ} (hj : j < κ) :
    (picardSystem d h).blockRisk (torusTrace d h) Fstar ν μ U₀ κ Γhat j ≤
      (∑ r ∈ Finset.range (j + 1), (1 / (1 - (δ : ℝ))) ^ r) ^ 2 * ε ^ 2 := by
  /-- Step 1. This is Theorem \ref{thm:blockwise-long-time} applied to the torus Picard
  system (Assumption \ref{ass:contraction} holds by Proposition \ref{prop:torus-contraction})
  and the terminal trace of the torus. Its hypotheses hold: $U_0^{[\kappa]}$ is measurable
  (Lemma \ref{lem:no-torus-rollout-admissible}), and the integrand of $L_j^{\rm block}$ is
  measurable (Lemma \ref{lem:no-torus-rollout-measurable}). -/
  have h1 := thm_blockwise_long_time (picardSystem d h) (torusTrace d h) Fstar ν μ U₀ κ Γhat
    (measurableSet_admissibleSet d h Fstar hU₀ κ) hpos hε hj
    (measurable_blockIntegrand d h Fstar hΓ j).aestronglyMeasurable
  /-- Step 2. By \eqref{eq:F:torus-solution-lipschitz-for-rollout} and
  \eqref{eq:F:terminal-trace-lipschitz}, $C_S=1$ and $L_\psi=1$, so the stability factor is
  $L_\psi\frac{C_S}{1-\delta}=\frac1{1-\delta}$. -/
  rwa [rolloutFactor_eq] at h1

/-- **Theorem `thm:F:long-time-fno` (long-time rollout of the Picard-type FNO)**: for a
measurable local model `Γ̂ : U_{0,R} → U_M` on the torus and `j < κ`,
`L_j^block[Γ̂] ≤ (∑_{r=0}^{j} (1/(1-δ))^r)² (ε_loc^{[κ]})²`. -/
@[blueprint "thm:F:long-time-fno"
  (title := /-- Long-time rollout of the Picard-type FNO -/)
  (statement := /-- Assume the setting of Appendix F.1 (in particular \eqref{key_para})
    and let $\widehat\Gamma^{\rm FNO}_{N,\ell,\eta}:U_{0,R}\to U_M$ be a Picard-type FNO local
    model. Then, for any $\kappa\in\mathbb N$ and every $j=0,\ldots,\kappa-1$,
    \[
      L_j^{\rm block}\left[\widehat\Gamma^{\rm FNO}_{N,\ell,\eta}\right]
      \le\left(\sum_{r=0}^j\left(\frac1{1-\delta}\right)^r\right)^2
      \left(\varepsilon_{{\rm loc},N,\ell,\eta}^{[\kappa]}\right)^2 .
    \]
    In particular, the rollout step introduces no additional Rademacher complexity term. The
    block index $j$ appears only through the deterministic stability factor in
    \eqref{eq:F:long-time-fno-bound}.

    \emph{Formalization.} The local model is any Borel measurable map
    $\widehat\Gamma:U_{0,R}\to U_M$ (for the Picard-type FNO see
    Lemma \ref{lem:no-torus-long-time-fno-relu});
    $\mathcal G_\ast=\mathcal G_{F_\ast}$ with $F_\ast\in\mathcal F_{M,L}$; $\Pi$ and $\mu$
    are probability measures on $U_{0,R}$ and $Q_T$; $U_0\subset U_{0,R}$ is a Borel set and
    $\Pi(U_0^{[\kappa]})>0$. The local error $\varepsilon_{\rm loc}^{[\kappa]}$ is finite
    (at most $2M$). -/)]
theorem thm_F_long_time_fno (h : KeyPara R M L T δ) (Fstar : lipClass M L)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : MeasurableSet U₀) (κ : ℕ)
    {Γhat : InitialData (UnitAddTorus (Fin d)) R → SolutionSpace (UnitAddTorus (Fin d)) T M}
    (hΓ : Measurable Γhat)
    (hpos : ν ((picardSystem d h).admissibleSet (torusTrace d h) Fstar U₀ κ) ≠ 0)
    {j : ℕ} (hj : j < κ) :
    (picardSystem d h).blockRisk (torusTrace d h) Fstar ν μ U₀ κ Γhat j ≤
      (∑ r ∈ Finset.range (j + 1), (1 / (1 - (δ : ℝ))) ^ r) ^ 2 *
        ((picardSystem d h).localError (torusTrace d h) Fstar U₀ κ Γhat).toReal ^ 2 := by
  /-- The local error $\varepsilon_{\rm loc}^{[\kappa]}$ is finite on the torus
  (Lemma \ref{lem:no-torus-rollout-local-error}), so it is a real upper bound of
  $\|\widehat\Gamma(v)-\mathcal G_\ast(v)\|_{L^\infty(Q_T)}$ on
  $\mathcal V_\kappa(\widehat\Gamma)$; apply the bound \eqref{eq:F:long-time-fno-bound} with
  $\varepsilon=\varepsilon_{\rm loc}^{[\kappa]}$. -/
  exact thm_F_long_time_fno_of_le d h Fstar ν μ hU₀ κ hΓ hpos
    (fun v hv => dist_le_localError d h Fstar hv) hj

/-- **Theorem `thm:F:long-time-fno` for the Picard-type FNO** `Γ^FNO_{N,ℓ,ρ}`,
`ρ ∈ 𝒩^ReLU_{H,M,L}`: the hypothesis on the local model is discharged. -/
@[blueprint "lem:no-torus-long-time-fno-relu"
  (title := /-- Long-time rollout of the Picard-type FNO of a ReLU network -/)
  (statement := /-- (Theorem \ref{thm:F:long-time-fno} for the Picard-type FNO.) Assume
    \eqref{key_para}. Let
    $\rho\in\mathcal N^{\rm ReLU}_{H,M,L}$, $N,\ell\in\mathbb N$,
    $F_\ast\in\mathcal F_{M,L}$, let $\Pi$ and $\mu$ be probability measures on $U_{0,R}$ and
    $Q_T$, $U_0\subset U_{0,R}$ a Borel set and $\kappa\in\mathbb N$ with
    $\Pi(U_0^{[\kappa]})>0$. Then, for every $j=0,\ldots,\kappa-1$,
    \[
      L_j^{\rm block}\left[\Gamma^{\rm FNO}_{N,\ell,\rho}\right]
      \le\left(\sum_{r=0}^j\left(\frac1{1-\delta}\right)^r\right)^2
      \left(\varepsilon_{{\rm loc},N,\ell,\rho}^{[\kappa]}\right)^2,
      \qquad
      \varepsilon_{{\rm loc},N,\ell,\rho}^{[\kappa]}
      =\sup_{v\in\mathcal V_\kappa(\Gamma^{\rm FNO}_{N,\ell,\rho})}
      \left\|\Gamma^{\rm FNO}_{N,\ell,\rho}(v)-\mathcal G_\ast(v)\right\|_{L^\infty(Q_T)} .
    \] -/)]
theorem thm_F_long_time_fno_reluClass (h : KeyPara R M L T δ) (Fstar : lipClass M L)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : MeasurableSet U₀) (κ N ℓ : ℕ)
    {H : ℕ} {ρ : ShallowReLU H} (hρ : ρ ∈ reluClass H M L)
    (hpos : ν ((picardSystem d h).admissibleSet (torusTrace d h) Fstar U₀ κ) ≠ 0)
    {j : ℕ} (hj : j < κ) :
    (picardSystem d h).blockRisk (torusTrace d h) Fstar ν μ U₀ κ
        (fno d N ℓ h.M_nonneg ρ) j ≤
      (∑ r ∈ Finset.range (j + 1), (1 / (1 - (δ : ℝ))) ^ r) ^ 2 *
        ((picardSystem d h).localError (torusTrace d h) Fstar U₀ κ
          (fno d N ℓ h.M_nonneg ρ)).toReal ^ 2 := by
  /-- $\Gamma^{\rm FNO}_{N,\ell,\rho}:U_{0,R}\to U_M$ is continuous
  (Lemma \ref{lem:no-fno-continuous}), hence Borel measurable; apply
  Theorem \ref{thm:F:long-time-fno}. -/
  exact thm_F_long_time_fno d h Fstar ν μ hU₀ κ (continuous_fno d N ℓ h hρ).measurable hpos hj

/-! ### Non-vacuity: the zero initial datum is admissible -/

/-- The solution with zero initial datum is zero (`F(0) = 0`). -/
@[blueprint "lem:no-torus-rollout-zero"
  (statement := /-- (Zero solution.) Assume \eqref{key_para}. For $F\in\mathcal F_{M,L}$,
    $\mathcal G_F(0)=0$, because $F(0)=0$. -/)]
theorem solution_zero (h : KeyPara R M L T δ) (F : lipClass M L) :
    (picardSystem d h).solution F ⟨0, mem_closedBall_self h.R_nonneg⟩ =
      SolutionSpace.zero T h.M_nonneg := by
  /-- The zero function satisfies the mild formulation with $u_0=0$:
  $e^{t\Delta}0+\int_0^te^{(t-\tau)\Delta}F(0)\,d\tau=0$; conclude by uniqueness
  (Lemma \ref{lem:no-torus-mild}). -/
  refine (solution_unique d h F _ _ fun t => ?_).symm
  have h0 : ∀ τ : ℝ, Duhamel.superposition (extend F.val)
      (IccExtend h.T_nonneg (SolutionSpace.zero (X := UnitAddTorus (Fin d)) T h.M_nonneg).val τ) =
        0 := fun τ => Duhamel.superposition_zero (extend_zero F.property)
  simp only [h0, map_zero, intervalIntegral.integral_zero, add_zero]
  rfl

/-- The exact states of the zero initial datum are zero. -/
@[blueprint "lem:no-torus-rollout-zero"
  (statement := /-- (Exact states.) $v_j(0)=0$ for every $j$. -/)]
theorem trueState_zero_datum (h : KeyPara R M L T δ) (F : lipClass M L) (j : ℕ) :
    (picardSystem d h).trueState (torusTrace d h) F j ⟨0, mem_closedBall_self h.R_nonneg⟩ =
      ⟨0, mem_closedBall_self h.R_nonneg⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [PicardSystem.trueState_succ, ih, PicardSystem.trueTransition, solution_zero]
    exact (torusTrace d h).clip_incl ⟨0, mem_closedBall_self h.R_nonneg⟩

/-- **The zero initial datum is admissible** for every `κ`, if it belongs to `U₀`. -/
@[blueprint "lem:no-torus-rollout-zero"
  (title := /-- The zero initial datum is admissible -/)
  (statement := /-- Assume \eqref{key_para} and let $F_\ast\in\mathcal F_{M,L}$. If
    $0\in U_0$, then $0\in U_0^{[\kappa]}$ for every $\kappa\in\mathbb N$: since
    $F_\ast(0)=0$, the solution with initial datum $0$ is $0$, so $\Phi_\ast^j(0)=0\in U_{0,R}$
    for all $j$. In particular the hypotheses of Theorem \ref{thm:F:long-time-fno} are
    satisfiable for every $\kappa$ (take $\Pi=\delta_0$ and $U_0=U_{0,R}$). -/)]
theorem zero_mem_admissibleSet (h : KeyPara R M L T δ) (F : lipClass M L)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)}
    (h0 : (⟨0, mem_closedBall_self h.R_nonneg⟩ : InitialData (UnitAddTorus (Fin d)) R) ∈ U₀)
    (κ : ℕ) :
    (⟨0, mem_closedBall_self h.R_nonneg⟩ : InitialData (UnitAddTorus (Fin d)) R) ∈
      (picardSystem d h).admissibleSet (torusTrace d h) F U₀ κ := by
  refine ⟨h0, fun j _ => ⟨⟨0, mem_closedBall_self h.R_nonneg⟩, ?_⟩⟩
  rw [trueState_zero_datum, PicardSystem.trueTransition, solution_zero]
  rfl

/-- Non-vacuity of the hypotheses of `thm_F_long_time_fno`: for every `κ` there are probability
measures `ν`, `μ`, a measurable `U₀` and a measurable local model with `ν (U₀^{[κ]}) ≠ 0`
(the Dirac measure at the zero initial datum, `U₀ = U_{0,R}`, the zero model). -/
example (h : KeyPara R M L T δ) (Fstar : lipClass M L) (κ : ℕ) :
    ∃ (ν : Measure (InitialData (UnitAddTorus (Fin d)) R))
      (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T))
      (U₀ : Set (InitialData (UnitAddTorus (Fin d)) R))
      (Γhat : InitialData (UnitAddTorus (Fin d)) R → SolutionSpace (UnitAddTorus (Fin d)) T M),
      IsProbabilityMeasure ν ∧ IsProbabilityMeasure μ ∧ MeasurableSet U₀ ∧ Measurable Γhat ∧
        ν ((picardSystem d h).admissibleSet (torusTrace d h) Fstar U₀ κ) ≠ 0 := by
  refine ⟨Measure.dirac ⟨0, mem_closedBall_self h.R_nonneg⟩,
    Measure.dirac (0, ⟨0, left_mem_Icc.2 h.T_nonneg⟩), univ,
    fun _ => SolutionSpace.zero T h.M_nonneg, inferInstance, inferInstance, MeasurableSet.univ,
    measurable_const, ?_⟩
  rw [Measure.dirac_apply_of_mem (zero_mem_admissibleSet d h Fstar (mem_univ _) κ)]
  exact one_ne_zero

/-! ### The local error of the oracle implementation on a set of initial data

The two displays of the remark on the oracle local error (Remark F.13), for a set `K` of initial
data that contains the rollout-relevant states. -/

/-- **The sup bound of the oracle implementation**: if the network `ρ` approximates
`F ∈ 𝓕_{M,L}` within `η`, then for every `v ∈ K`
`‖Γ^FNO_{N,ℓ,ρ}(v) - 𝒢_F(v)‖ ≤ M δ^ℓ + (1-δ^ℓ)/(1-δ) T η + a_{N,K}(ℓ)`. -/
@[blueprint "lem:no-torus-oracle-sup-bound"
  (title := /-- Sup bound of the oracle implementation on a set of initial data -/)
  (statement := /-- Assume \eqref{key_para}. Let $F\in\mathcal F_{M,L}$, let the ReLU
    network $\rho_F$ satisfy \eqref{eq:F:rho-F-approx} with $\eta$, and let
    $K\subset U_{0,R}$. Then for all $\ell$, $N$ and $v\in K$,
    \[
      \left\|\Gamma^{\rm FNO}_{N,\ell,\rho_F}(v)-\mathcal G_F(v)\right\|_{L^\infty(Q_T)}
      \le M\delta^\ell+\frac{1-\delta^\ell}{1-\delta}\,T\eta
        +a_{N,K}(\ell),
    \]
    where $a_{N,K}(\ell)$ is the Fourier truncation error
    \eqref{eq:F:a-N-ell-definition} with $U_0$ replaced by $K$. -/)]
theorem dist_fno_solution_le (h : KeyPara R M L T δ)
    {K : Set (InitialData (UnitAddTorus (Fin d)) R)} (ℓ N : ℕ) {H : ℕ} {η : ℝ}
    {F : lipClass M L} {ρ : ShallowReLU H} (hρ : IsReLUApprox L η F.val ρ)
    {v : InitialData (UnitAddTorus (Fin d)) R} (hv : v ∈ K) :
    dist (fno d N ℓ h.M_nonneg ρ v) ((picardSystem d h).solution F v) ≤
      M * (δ : ℝ) ^ ℓ + (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η +
        fourierError d h K ℓ N := by
  /-- Triangle inequality through the exact Picard iterate $u^{(\ell)}_{F,v}$: the first
  term is at most $\frac{1-\delta^\ell}{1-\delta}T\eta+a_{N,K}(\ell)$ by
  \eqref{eq:F:implementation-sup-error} with $U_0$ replaced by $K$, and the second
  one is the Picard truncation error
  $\|u^{(\ell)}_{F,v}-\mathcal G_F(v)\|\le M\delta^\ell$
  (\eqref{eq:F:picard-truncation-error}, Lemma \ref{lem:picard_error1}). -/
  have h1 := dist_fno_iterate_le d h ℓ N hρ hv
  have h2 := picard_truncation_error d h F ℓ v
  have h3 := dist_triangle (fno d N ℓ h.M_nonneg ρ v) ((picardSystem d h).iterate F ℓ v)
    ((picardSystem d h).solution F v)
  linarith

/-- The rollout-relevant local error of the oracle Picard-type FNO: if the rollout-relevant
states lie in `K`, then
`ε_loc^{[κ]} ≤ M δ^ℓ + (1-δ^ℓ)/(1-δ) T η + a_{N,K}(ℓ)`. -/
@[blueprint "lem:no-torus-oracle-local-error"
  (title := /-- Rollout-relevant local error of the oracle implementation -/)
  (statement := /-- Assume \eqref{key_para}. Let
    $F_\ast\in\mathcal F_{M,L}$, let $\rho_{F_\ast}$ satisfy \eqref{eq:F:rho-F-approx} for
    $F_\ast$ with $\eta$, and assume
    $\mathcal V_\kappa(\Gamma^{\rm FNO}_{N,\ell,\rho_{F_\ast}})\subset K$. Then
    \[
      \varepsilon_{{\rm loc},N,\ell,\eta}^{[\kappa]}
      \le M\delta^\ell+\frac{1-\delta^\ell}{1-\delta}\,T\eta
        +a_{N,K}(\ell) .
    \] -/)]
theorem localError_fno_oracle_le (h : KeyPara R M L T δ) (Fstar : lipClass M L)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (κ N ℓ : ℕ) {H : ℕ} {η : ℝ}
    {ρ : ShallowReLU H} (hρ : IsReLUApprox L η Fstar.val ρ)
    {K : Set (InitialData (UnitAddTorus (Fin d)) R)}
    (hK : (picardSystem d h).rolloutStates (torusTrace d h) Fstar U₀ κ
      (fno d N ℓ h.M_nonneg ρ) ⊆ K) :
    ((picardSystem d h).localError (torusTrace d h) Fstar U₀ κ
        (fno d N ℓ h.M_nonneg ρ)).toReal ≤
      M * (δ : ℝ) ^ ℓ + (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η +
        fourierError d h K ℓ N := by
  /-- The right-hand side is a nonnegative real number that bounds
  $\|\Gamma^{\rm FNO}_{N,\ell,\rho_{F_\ast}}(v)-\mathcal G_\ast(v)\|_{L^\infty(Q_T)}$ for
  every $v\in K$ (Lemma \ref{lem:no-torus-oracle-sup-bound}), hence for every
  rollout-relevant state; take the supremum. -/
  have hM := h.M_nonneg
  have h0 : (0 : ℝ) ∈ Icc (-M) M := ⟨by linarith, hM⟩
  have hη : 0 ≤ η := (abs_nonneg _).trans (hρ.approx ⟨0, h0⟩)
  have hc : 0 ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) := (picardSystem d h).geomFactor_nonneg ℓ
  have ha := fourierError_nonneg d h K ℓ N
  have hnn : 0 ≤ M * (δ : ℝ) ^ ℓ + (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η +
      fourierError d h K ℓ N := by
    have h1 : 0 ≤ M * (δ : ℝ) ^ ℓ := mul_nonneg hM (pow_nonneg δ.coe_nonneg ℓ)
    have h2 : 0 ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η :=
      mul_nonneg (mul_nonneg hc h.T_nonneg) hη
    linarith
  refine ENNReal.toReal_le_of_le_ofReal hnn (iSup₂_le fun v hv => ?_)
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (dist_fno_solution_le d h ℓ N hρ (hK hv))

/-- **The block-wise risk of the oracle implementation**: if the network `ρ` approximates
`F_*` within `η` and the rollout-relevant states lie in `K`, then
`L_j^block[Γ^FNO_{N,ℓ,ρ}] ≤
  (∑_{r=0}^{j} (1/(1-δ))^r)² (M δ^ℓ + (1-δ^ℓ)/(1-δ) T η + a_{N,K}(ℓ))²`. -/
@[blueprint "lem:no-torus-oracle-block-risk"
  (title := /-- Block-wise risk of the oracle implementation -/)
  (statement := /-- Assume \eqref{key_para}. Let
    $F_\ast\in\mathcal F_{M,L}$, let $\rho_{F_\ast}$ satisfy \eqref{eq:F:rho-F-approx} for
    $F_\ast$ with $\eta$, let $\Pi$, $\mu$ be probability measures on $U_{0,R}$ and $Q_T$,
    $U_0\subset U_{0,R}$ a Borel set and $\Pi(U_0^{[\kappa]})>0$. If
    $\mathcal V_\kappa(\Gamma^{\rm FNO}_{N,\ell,\rho_{F_\ast}})\subset K$, then for
    every $j=0,\ldots,\kappa-1$,
    \[
      L_j^{\rm block}\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{F_\ast}}\right]
      \le\left(\sum_{r=0}^j\left(\frac1{1-\delta}\right)^r\right)^2
      \left(M\delta^\ell+\frac{1-\delta^\ell}{1-\delta}\,T\eta
        +a_{N,K}(\ell)\right)^2 .
    \] -/)]
theorem blockRisk_fno_oracle_le (h : KeyPara R M L T δ) (Fstar : lipClass M L)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : MeasurableSet U₀) (κ N ℓ : ℕ)
    {H : ℕ} {η : ℝ} {ρ : ShallowReLU H} (hρ : IsReLUApprox L η Fstar.val ρ)
    {K : Set (InitialData (UnitAddTorus (Fin d)) R)}
    (hK : (picardSystem d h).rolloutStates (torusTrace d h) Fstar U₀ κ
      (fno d N ℓ h.M_nonneg ρ) ⊆ K)
    (hpos : ν ((picardSystem d h).admissibleSet (torusTrace d h) Fstar U₀ κ) ≠ 0)
    {j : ℕ} (hj : j < κ) :
    (picardSystem d h).blockRisk (torusTrace d h) Fstar ν μ U₀ κ
        (fno d N ℓ h.M_nonneg ρ) j ≤
      (∑ r ∈ Finset.range (j + 1), (1 / (1 - (δ : ℝ))) ^ r) ^ 2 *
        (M * (δ : ℝ) ^ ℓ + (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η +
          fourierError d h K ℓ N) ^ 2 := by
  /-- By the sup bound (Lemma \ref{lem:no-torus-oracle-sup-bound}),
  $\varepsilon:=M\delta^\ell+\frac{1-\delta^\ell}{1-\delta}T\eta+a_{N,K}(\ell)$ bounds
  $\|\Gamma^{\rm FNO}_{N,\ell,\rho_{F_\ast}}(v)-\mathcal G_\ast(v)\|_{L^\infty(Q_T)}$ on
  $K\supset\mathcal V_\kappa$; apply \eqref{eq:F:long-time-fno-bound} to the
  continuous local model $\Gamma^{\rm FNO}_{N,\ell,\rho_{F_\ast}}$. -/
  exact thm_F_long_time_fno_of_le d h Fstar ν μ hU₀ κ (continuous_fno d N ℓ h hρ.mem).measurable
    hpos (fun v hv => dist_fno_solution_le d h ℓ N hρ (hK hv)) hj

/-- **The oracle local error on a compact set of initial data**
(`lem:F:oracle-local-error-on-compact`; the two displays of the remark on the oracle local
error, Remark F.13). Let `K ⊂ U_{0,R}` be compact and `ℓ` fixed. There is a sequence
`a_{N,K}(ℓ) → 0` such that for every `N`, every `η` and every network `ρ` that approximates
`F_*` within `η`: (a) the sup bound over `K` holds, and (b) whenever the rollout-relevant states
of `Γ^FNO_{N,ℓ,ρ}` lie in `K`, the block-wise risks satisfy the long-time bound. -/
@[blueprint "lem:F:oracle-local-error-on-compact"
  (title := /-- Oracle local error on a compact set of initial data -/)
  (statement := /-- Assume \eqref{key_para}. Consider the oracle implementation
    $\Gamma^{\rm FNO}_{N,\ell,\rho_{F_\ast}}$ of
    Theorem \ref{thm:F:implementation-error-restated} and let $K\subset U_{0,R}$ be compact.
    Define $a_{N,K}(\ell)$ as $a_N(\ell)$ with $U_0$ replaced by $K$; then
    $a_{N,K}(\ell)\to0$ as $N\to\infty$. Combining the implementation and Picard truncation
    bounds gives
    \[
      \sup_{v\in K}
      \left\|\Gamma^{\rm FNO}_{N,\ell,\rho_{F_\ast}}(v)-\mathcal G_\ast(v)
      \right\|_{L^\infty(Q_T)}
      \le M\delta^\ell+\frac{1-\delta^\ell}{1-\delta}\,T\eta
        +a_{N,K}(\ell).
    \]
    Consequently, if all rollout states of this oracle Picard-type FNO, including the exact
    states, lie in $K$, then
    \[
      L_j^{\rm block}\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{F_\ast}}\right]
      \le\left(\sum_{r=0}^j\left(\frac1{1-\delta}\right)^r\right)^2
      \left(M\delta^\ell+\frac{1-\delta^\ell}{1-\delta}\,T\eta
        +a_{N,K}(\ell)\right)^2 .
    \]
    These are the two displays of Remark \ref{rem:F:oracle-long-time-local-error}, in which
    $K$ is a ball of H\"older functions that is shown to contain all rollout states.

    \emph{Formalization.} $\rho_{F_\ast}$ is any one-hidden-layer network with
    \eqref{eq:F:rho-F-approx} for $F_\ast$ and $\eta$, and $a_{N,K}(\ell)$ is the supremum
    \eqref{eq:F:a-N-ell-definition} over $K$, which depends on $K$ and $\ell$ only. The
    second bound holds for every $N$, every probability measures $\Pi$, $\mu$, every Borel
    set $U_0$ and every $\kappa$, $j<\kappa$ with $\Pi(U_0^{[\kappa]})>0$ and
    $\mathcal V_\kappa(\Gamma^{\rm FNO}_{N,\ell,\rho_{F_\ast}})\subset K$; that the
    rollout-relevant states lie in $K$ is a hypothesis here. -/)]
theorem rem_F_oracle_long_time_local_error (h : KeyPara R M L T δ) (Fstar : lipClass M L)
    {K : Set (InitialData (UnitAddTorus (Fin d)) R)} (hK : IsCompact K) (ℓ : ℕ) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      ∀ (N H : ℕ) (η : ℝ) (ρ : ShallowReLU H), IsReLUApprox L η Fstar.val ρ →
        (∀ v ∈ K, dist (fno d N ℓ h.M_nonneg ρ v) ((picardSystem d h).solution Fstar v) ≤
          M * (δ : ℝ) ^ ℓ + (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a N) ∧
        ∀ (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
          (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
          (U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)) (κ j : ℕ),
          MeasurableSet U₀ →
          (picardSystem d h).rolloutStates (torusTrace d h) Fstar U₀ κ
            (fno d N ℓ h.M_nonneg ρ) ⊆ K →
          ν ((picardSystem d h).admissibleSet (torusTrace d h) Fstar U₀ κ) ≠ 0 → j < κ →
          (picardSystem d h).blockRisk (torusTrace d h) Fstar ν μ U₀ κ
              (fno d N ℓ h.M_nonneg ρ) j ≤
            (∑ r ∈ Finset.range (j + 1), (1 / (1 - (δ : ℝ))) ^ r) ^ 2 *
              (M * (δ : ℝ) ^ ℓ + (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a N) ^ 2 := by
  /-- Step 1. Take $a_{N,K}(\ell)$ as in \eqref{eq:F:a-N-ell-definition} with $U_0$
  replaced by $K$; it tends to $0$ because $K$ is compact
  (\eqref{eq:F:fourier-error-recursion}). -/
  refine ⟨fun N => fourierError d h K ℓ N, tendsto_fourierError d h hK ℓ,
    fun N H η ρ hρ => ⟨fun v hv => dist_fno_solution_le d h ℓ N hρ hv, ?_⟩⟩
  /-- Step 2. The sup bound is the triangle inequality with the Picard truncation error;
  the bound of the block-wise risk follows from \eqref{eq:F:long-time-fno-bound}. -/
  intro ν _ μ _ U₀ κ j hU₀ hsub hpos hj
  exact blockRisk_fno_oracle_le d h Fstar ν μ hU₀ κ N ℓ hρ hsub hpos hj

end Torus

end NeuralOperator
