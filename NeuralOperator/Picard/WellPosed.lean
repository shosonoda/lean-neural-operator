import NeuralOperator.Setting.Picard

/-!
# Local well-posedness (Proposition 3.2)

Theorem module for `prop:LWP`: under the uniform Picard contraction assumption, the solution
operator `𝒢_ω` exists, is unique and `C_S / (1 - δ)`-Lipschitz, and the Picard iteration
converges to it at the rate `δ^ℓ / (1 - δ)`.

## Statements and deviations from the paper

* `prop_LWP_i`: for every `ω`, (a) `𝒢_ω(u₀)` is a fixed point of `𝒯_{ω,u₀}`, (b) every fixed
  point of `𝒯_{ω,u₀}` in `U_M` equals `𝒢_ω(u₀)`, (c) the estimate (CDoI). In the paper "the
  solution operator to (P')" is the map `u₀ ↦` the fixed point of the Picard map; (a) and (b)
  make existence and uniqueness explicit, pointwise in `u₀` (which is stronger than uniqueness
  of the operator).
* `prop_LWP_ii`: convergence and the rate (picard-rate). The rate is stated for all `ℓ ≥ 0`
  (the paper: `ℓ ≥ 1`), with `d(u^{(1)}, 0)` the distance of `𝒯_{ω,u₀}[0]` to the base point.
* The state space must be complete (`[CompleteSpace U]`); this is implicit in the paper (the
  concrete `U_M` is a closed ball of a Banach space).
-/

open Filter Topology
open scoped NNReal

namespace NeuralOperator

variable {Ω V U Z : Type*} [PseudoMetricSpace V] [MetricSpace U] [CompleteSpace U]
  (P : PicardSystem Ω V U Z)

/-- **Proposition 3.2 (i)**: the solution operator `𝒢_ω : U_{0,R} → U_M` exists, is unique, and
is `C_S / (1 - δ)`-Lipschitz. -/
@[blueprint "prop:LWP"
  (title := /-- Local well-posedness -/)
  (statement := /-- Suppose Assumption \ref{ass:contraction} holds. Then the following
    statements hold:
    \begin{enumerate}
    \item[\rm (i)] For any $\omega=(A,F)\in\Omega_{\rm eq}$, there exists a unique solution
    operator $\mathcal G_{\omega} : U_{0,R} \to U_M$ to the mild formulation such that
    \[
      \|\mathcal G_{\omega} (u_0) - \mathcal G_{\omega}(v_0)\|_{L^\infty(Q_T)}
      \le \frac{C_S}{1-\delta} \|u_0 - v_0\|_{L^\infty(D)}
    \]
    for any $u_0, v_0 \in U_{0,R}$.
    \item[\rm (ii)] For each $\omega=(A,F)\in\Omega_{\rm eq}$ and $u_0 \in U_{0,R}$, the Picard
    iteration
    \[
      u^{(\ell)} := \mathcal T_{\omega,u_0}^{[\ell]}[0] =
      (\underbrace{\mathcal T_{\omega,u_0}\circ\cdots\circ \mathcal T_{\omega,u_0}}_{
        \ell\text{ times}})[0],\quad \ell =1,2,\cdots,
    \]
    converges to the solution $u := \mathcal G_{\omega} (u_0)$ in
    $L^\infty(Q_T)$ as $\ell \to \infty$ with
    \[
      \mathrm{d}(u^{(\ell)}, u) \le \frac{\delta^\ell}{1-\delta} \mathrm{d}(u^{(1)}, 0),
      \quad \ell = 1,2,\cdots.
    \]
    \end{enumerate}

    \emph{Formalization.} In (i), $\mathcal G_\omega(u_0)$ is a fixed point of
    $\mathcal T_{\omega,u_0}$ and every fixed point of $\mathcal T_{\omega,u_0}$ in $U_M$
    equals $\mathcal G_\omega(u_0)$. In (ii) the rate is stated for all $\ell\ge0$. The state
    space $U_M$ is complete. -/)]
theorem prop_LWP_i (ω : Ω) :
    (∀ v, P.T ω v (P.solution ω v) = P.solution ω v) ∧
    (∀ v u, P.T ω v u = u → u = P.solution ω v) ∧
    ∀ v v', dist (P.solution ω v) (P.solution ω v') ≤
      (P.CS : ℝ) / (1 - (P.δ : ℝ)) * dist v v' := by
  /-- Step 1 (existence and uniqueness). For fixed $\omega$ and $u_0$, the map
  $\mathcal T_{\omega,u_0}$ is a $\delta$-contraction of the complete metric space $U_M$ with
  $\delta<1$; by Banach's fixed point theorem it has exactly one fixed point, which is
  $\mathcal G_\omega(u_0)$. -/
  /-- Step 2 (continuous dependence). The maps $\mathcal T_{\omega,u_0}$ and
  $\mathcal T_{\omega,v_0}$ are $\delta$-contractions at uniform distance
  $\le C_S\|u_0-v_0\|$, so their fixed points are at distance
  $\le C_S\|u_0-v_0\|/(1-\delta)$: for $u=\mathcal G_\omega(u_0)$, $v=\mathcal G_\omega(v_0)$,
  $d(u,v)\le d(\mathcal T_{\omega,u_0}u,\mathcal T_{\omega,u_0}v)
    +d(\mathcal T_{\omega,u_0}v,\mathcal T_{\omega,v_0}v)\le\delta d(u,v)+C_S\|u_0-v_0\|$. -/
  have : Nonempty U := ⟨P.base⟩
  refine ⟨fun v => (P.contracting ω v).fixedPoint_isFixedPt,
    fun v u hu => (P.contracting ω v).fixedPoint_unique hu, fun v v' => ?_⟩
  have h : dist (P.solution ω v) (P.solution ω v') ≤
      (P.CS : ℝ) * dist v v' / (1 - (P.δ : ℝ)) :=
    (P.contracting ω v).fixedPoint_lipschitz_in_map (P.contracting ω v')
      fun u => (P.lipschitz_init ω u).dist_le_mul v v'
  calc dist (P.solution ω v) (P.solution ω v')
      ≤ (P.CS : ℝ) * dist v v' / (1 - (P.δ : ℝ)) := h
    _ = (P.CS : ℝ) / (1 - (P.δ : ℝ)) * dist v v' := by ring

/-- **Proposition 3.2 (ii)**: the Picard iteration `u^{(ℓ)} = 𝒯_{ω,u₀}^{[ℓ]}[0]` converges to
`𝒢_ω(u₀)`, with `d(u^{(ℓ)}, u) ≤ δ^ℓ / (1 - δ) · d(u^{(1)}, 0)`. -/
@[blueprint "prop:LWP"
  (statement := /-- Part (ii) of the proposition: convergence of the Picard iteration with the
    rate $\mathrm{d}(u^{(\ell)}, u) \le \frac{\delta^\ell}{1-\delta} \mathrm{d}(u^{(1)}, 0)$. -/)]
theorem prop_LWP_ii (ω : Ω) (v : V) :
    Tendsto (fun ℓ => P.iterate ω ℓ v) atTop (𝓝 (P.solution ω v)) ∧
    ∀ ℓ, dist (P.iterate ω ℓ v) (P.solution ω v) ≤
      (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) * dist (P.iterate ω 1 v) P.base := by
  /-- Step 1. The iterates of a contraction converge to its fixed point (Banach's fixed point
  theorem). -/
  /-- Step 2 (a priori estimate). $d(u^{(r+1)},u^{(r)})\le\delta^r d(u^{(1)},u^{(0)})$, hence
  $d(u^{(N)},u^{(\ell)})\le\sum_{r=\ell}^{N-1}\delta^r d(u^{(1)},u^{(0)})
    \le\frac{\delta^\ell}{1-\delta}d(u^{(1)},u^{(0)})$ for $N>\ell$; let $N\to\infty$. -/
  have : Nonempty U := ⟨P.base⟩
  refine ⟨(P.contracting ω v).tendsto_iterate_fixedPoint P.base, fun ℓ => ?_⟩
  have h : dist (P.iterate ω ℓ v) (P.solution ω v) ≤
      dist P.base (P.T ω v P.base) * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) :=
    (P.contracting ω v).apriori_dist_iterate_fixedPoint_le P.base ℓ
  have h1 : P.iterate ω 1 v = P.T ω v P.base := rfl
  calc dist (P.iterate ω ℓ v) (P.solution ω v)
      ≤ dist P.base (P.T ω v P.base) * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) := h
    _ = (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) * dist (P.iterate ω 1 v) P.base := by
        rw [h1, dist_comm P.base]; ring

end NeuralOperator
