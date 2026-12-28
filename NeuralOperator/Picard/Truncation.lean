import NeuralOperator.Setting.Risk
import NeuralOperator.Picard.WellPosed
import NeuralOperator.ToMathlib.ContractingIterate

/-!
# Picard truncation errors (Lemmas 4.1 and 4.2)

Theorem module for `lem:picard_error1` and `lem:picard_error2`: the distance of the `ℓ`-step
Picard models to the solution operator, and the oracle bounds for the risks.

## Statements

* `PicardSystem.dist_iterate_solution_le`: the truncation error contracts,
  `d(𝒯_{ω,v}^{[ℓ]}[0], 𝒢_ω[v]) ≤ δ^ℓ d(0, 𝒢_ω[v])`, with no hypothesis beyond Assumption 3.1.
* `lem_picard_error1` (state space), `lem_picard_error1_eval` (query points): the pointwise
  part of Lemma 4.1, `‖b_{ω,ℓ}(v,·) - 𝒢_ω[v]‖ ≤ M δ^ℓ`. `lem_picard_error1_risk`: the risk of
  `b_{ω_*,ℓ}`. `lem_picard_error1_oracle`: the paper's form `inf_{b ∈ 𝓑_ℓ} L[b] ≤ M² δ^{2ℓ}`.
* `PicardSystem.dist_iterate_perturbed_le`: Picard iterates with two initial data and two
  starting points.
* `lem_picard_error2`, `lem_picard_error2_eval`: the pointwise part of Lemma 4.2,
  `‖b_{ω,E,ℓ}(P_m u₀,·) - 𝒢_ω[u₀]‖ ≤ M δ^ℓ + C_S / (1 - δ) · ‖E(P_m u₀) - u₀‖`.
  `lem_picard_error2_risk`: the risk of `b_{ω_*,E,ℓ}` for a **fixed** reconstruction map `E`
  (the main statement). `lem_picard_error2_oracle`: the paper's form with `inf_E` on both sides
  (a corollary), `inf_{b ∈ 𝓑_{m,ℓ}} L_m[b] ≤ 2M² δ^{2ℓ} + 2C_S² ε_rec²(m) / (1 - δ)²`.
* The a posteriori forms `lem_picard_error1_geom`, `lem_picard_error1_geom_eval`,
  `lem_picard_error1_geom_risk`, `lem_picard_error1_geom_oracle`, `lem_picard_error2_geom`,
  `lem_picard_error2_geom_eval`, `lem_picard_error2_geom_risk`, `lem_picard_error2_geom_oracle`:
  the same statements with `M δ^ℓ / (1 - δ)` in place of `M δ^ℓ` (and
  `M² δ^{2ℓ} / (1 - δ)²` in place of `M² δ^{2ℓ}`), without the hypothesis on the solution
  described below. `PicardSystem.truncation_le_geom`: the terms `M δ^ℓ`, `M² δ^{2ℓ}` are at
  most the a posteriori ones.
* `SolutionSpace.dist_zero_le`: on the concrete carrier of the paper, `U_M` is the closed ball
  of radius `M` around the zero function.

## The two bounds

Write `u^{(ℓ)} = 𝒯_{ω,v}^{[ℓ]}[0]` and `u = 𝒢_ω[v]`.

* Since `u = 𝒯_{ω,v}^{[ℓ]}[u]` and `𝒯_{ω,v}^{[ℓ]}` is `δ^ℓ`-Lipschitz,
  `d(u^{(ℓ)}, u) ≤ δ^ℓ d(0, u)`. In the paper `U_M` is the closed ball of radius `M` around
  `0`, hence `d(0, u) ≤ M` and the truncation error is at most `M δ^ℓ`. This is Lemma 4.1.
* The a posteriori estimate of Proposition 3.2 (ii),
  `d(u^{(ℓ)}, u) ≤ δ^ℓ / (1 - δ) · d(u^{(1)}, u^{(0)})`, and `d(u^{(1)}, u^{(0)}) ≤ M` give
  `M δ^ℓ / (1 - δ)`. This uses only `‖𝒯_{ω,v}[0]‖ ≤ M`.

## Deviations from the paper

* **The hypothesis on the solution.** The abstract `PicardSystem` records `‖𝒯_{ω,v}[0]‖ ≤ M`
  and `|u(z)| ≤ M`, but not that the state space is the ball of radius `M` around the base
  point. The statements with `M δ^ℓ` therefore assume `d(𝒢_ω[v], 0) ≤ M` for the solutions
  concerned (hypothesis `hsol`). It follows from `∀ u, dist u P.base ≤ P.M`, and it holds on
  the concrete carrier `SolutionSpace X T M` (`SolutionSpace.dist_zero_le`), hence for every
  system built by `PicardSystem.ofConcrete`: in the setting of the paper it is no restriction.
  In the abstract setting it cannot be dropped, and the bound `M δ^ℓ` cannot be improved (the
  examples `exists_picardSystem_truncation_eq_paper` and `exists_picardSystem_truncation_eq`
  of `NeuralOperator.Extensions.TruncationOptimality`). In Lemma 4.2 the hypothesis is on the
  solution `𝒢_ω[u₀]` for the true datum `u₀`: the paper applies Lemma 4.1 to the reconstructed
  datum `E(P_m u₀)` and then the continuous dependence on the datum, which needs the bound for
  `𝒢_ω[E(P_m u₀)]`; here the iterates for the two data are compared directly
  (`PicardSystem.dist_iterate_perturbed_le`).
* **Suprema as universal statements.** `sup_{v ∈ U_{0,R}} ‖b_{ω,ℓ}(v,·) - 𝒢_ω[v]‖ ≤ c` is
  stated as "for all `v`" in the state space `U_M` (`lem_picard_error1`) and "for all `v`, `z`"
  for the values (`lem_picard_error1_eval`); in the paper `b_{ω,ℓ}(v,·)` is the state
  `𝒯_{ω,v}^{[ℓ]}[0]` itself.
* **Realizability** `𝒢_* = 𝒢_{ω_*}`, `ω_* ∈ Ω_eq`, is explicit in the oracle parts.
* **Measurability.** The risks are Bochner integrals. The oracle parts assume joint
  measurability of the model and of the target (then the integrands are integrable by
  `integrable_sqLoss`, so the risks are genuine expectations). The inequalities
  `lem_picard_error1_risk` and `lem_picard_error1_oracle` would hold without these hypotheses,
  but only because a non-integrable integral is `0`.
* **Lemma 4.2, oracle part.** For a fixed `E`, integrability of
  `u₀ ↦ ‖E(P_m u₀) - u₀‖²` is assumed (otherwise the right-hand side is the junk value of the
  integral and the inequality can fail). The form with `ε_rec²(m)` assumes that the class of
  reconstruction maps is nonempty and that this integrability holds for every member.
* The probability measure of the initial data is any probability measure on `U_{0,R}`; the
  reconstruction maps take values in `U_{0,R}` (the paper: in `U₀ ⊂ U_{0,R}`); `u₀` ranges over
  `U_{0,R}` (the paper: `U₀`).

The pointwise parts follow from `prop_LWP_i` and `prop_LWP_ii` (module `Picard.WellPosed`).
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace NeuralOperator

variable {Ω V U Z A : Type*} [PseudoMetricSpace V] [MetricSpace U] [CompleteSpace U]
  (P : PicardSystem Ω V U Z)

omit [CompleteSpace U] in
/-- The evaluation at a query point is `1`-Lipschitz: `|u(z) - u'(z)| ≤ d(u, u')`. -/
theorem PicardSystem.abs_eval_sub_le (u u' : U) (z : Z) :
    |P.eval u z - P.eval u' z| ≤ dist u u' := by
  have h := (P.eval_lipschitz z).dist_le_mul u u'
  rwa [NNReal.coe_one, one_mul, Real.dist_eq] at h

/-- If `|r - y| ≤ c` then the squared loss is at most `c ^ 2`. -/
theorem sqLoss_le_sq {r y c : ℝ} (h : |r - y| ≤ c) : sqLoss r y ≤ c ^ 2 := by
  unfold sqLoss
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

omit [PseudoMetricSpace V] in
/-- The finite-observation risk is nonnegative. -/
theorem riskObs_nonneg [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V) (μ : Measure Z)
    (obs : V → A) (g : V → Z → ℝ) (Γm : A → Z → ℝ) : 0 ≤ riskObs ν μ obs g Γm :=
  integral_nonneg fun _ => sqLoss_nonneg _ _

/-! ### Lemma 4.1 -/

/-- **The truncation error contracts**: `d(u^{(ℓ)}, 𝒢_ω(v)) ≤ δ^ℓ · d(0, 𝒢_ω(v))` for all `ω`,
`ℓ`, `v`. No hypothesis beyond Assumption 3.1. -/
@[blueprint "lem:no-truncation-contraction"
  (title := /-- Contraction of the truncation error -/)
  (statement := /-- Suppose that Assumption \ref{ass:contraction} holds. Then for any
    $\omega\in\Omega_{\rm eq}$, $\ell\in\mathbb N$ and $v\in U_{0,R}$,
    \[
      \left\|\mathcal T_{\omega,v}^{[\ell]}[0]-\mathcal G_\omega[v]\right\|_{L^\infty(Q_T)}
      \le\delta^\ell\left\|0-\mathcal G_\omega[v]\right\|_{L^\infty(Q_T)}
      =\delta^\ell\left\|\mathcal G_\omega[v]\right\|_{L^\infty(Q_T)} .
    \]
    (In the abstract setting the norms are the distances of the state space and $0$ is the
    base point.) -/)]
theorem PicardSystem.dist_iterate_solution_le (ω : Ω) (ℓ : ℕ) (v : V) :
    dist (P.iterate ω ℓ v) (P.solution ω v) ≤
      (P.δ : ℝ) ^ ℓ * dist P.base (P.solution ω v) := by
  /-- Step 1. By Proposition \ref{prop:LWP} (i), $\mathcal G_\omega[v]$ is a fixed point of
  $\mathcal T_{\omega,v}$, hence
  $\mathcal G_\omega[v]=\mathcal T_{\omega,v}^{[\ell]}[\mathcal G_\omega[v]]$. -/
  have hfix : (P.T ω v)^[ℓ] (P.solution ω v) = P.solution ω v :=
    Function.iterate_fixed ((prop_LWP_i P ω).1 v) ℓ
  /-- Step 2. $\mathcal T_{\omega,v}$ is $\delta$-Lipschitz, so $\mathcal T_{\omega,v}^{[\ell]}$
  is $\delta^\ell$-Lipschitz; apply this to the points $0$ and $\mathcal G_\omega[v]$. -/
  have h := ((P.contracting ω v).toLipschitzWith.iterate ℓ).dist_le_mul P.base (P.solution ω v)
  rw [hfix, NNReal.coe_pow] at h
  exact h

/-- **Lemma 4.1**, pointwise part in the state space:
`‖𝒯_{ω,v}^{[ℓ]}[0] - 𝒢_ω[v]‖ ≤ M δ^ℓ` whenever `d(𝒢_ω[v], 0) ≤ M` (in the paper: always,
because `U_M` is the closed ball of radius `M` around `0`). -/
@[blueprint "lem:picard_error1"
  (title := /-- Picard truncation error -/)
  (statement := /-- Suppose that Assumption \ref{ass:contraction} holds. Then,
    for any $\omega\in\Omega_{\rm eq}$ and $\ell \in \mathbb N$, we have
    \[
      \sup_{v\in U_{0,R}} \|b_{\omega, \ell}(v,\cdot)-\mathcal G_{\omega}[v]\|_{L^\infty(Q_T)}
      \le M\delta^\ell.
    \]
    Consequently,
    $\inf_{b \in \mathcal B^{\Omega_{\rm eq}}_{\ell}} L[b]\le M^2\delta^{2\ell}$.

    \emph{Formalization.} The first part is stated for every $v\in U_{0,R}$, in the state
    space $U_M$ and at every query point, under the hypothesis
    $d(\mathcal G_\omega[v],0)\le M$. In the paper $U_M$ is the closed ball of radius $M$
    around $0$ and the hypothesis always holds (Lemma \ref{lem:no-carrier-ball}); the
    abstract form of Assumption \ref{ass:contraction} does not contain this, and without the
    hypothesis the bound is $M\delta^\ell/(1-\delta)$ (Lemma \ref{lem:picard-error1-geom}).
    The second part assumes the hypothesis for $\omega_\ast$ and every $v$, realizability
    $\mathcal G_\ast=\mathcal G_{\omega_\ast}$ with $\omega_\ast\in\Omega_{\rm eq}$ and joint
    measurability of $(u_0,z)\mapsto b_{\omega,\ell}(u_0,z)$ and
    $(u_0,z)\mapsto\mathcal G_\ast(u_0)(z)$; it is proved in the form
    $L[b_{\omega_\ast,\ell}]\le M^2\delta^{2\ell}$. -/)]
theorem lem_picard_error1 (ω : Ω) (ℓ : ℕ) (v : V)
    (hsol : dist (P.solution ω v) P.base ≤ P.M) :
    dist (P.iterate ω ℓ v) (P.solution ω v) ≤ P.M * (P.δ : ℝ) ^ ℓ := by
  /-- Step 1. Fix $\omega\in\Omega_{\rm eq}$ and $v\in U_{0,R}$. By
  Proposition~\ref{prop:LWP} (i), $u:=\mathcal G_\omega[v]\in U_M$ is a fixed point of
  $\mathcal T_{\omega,v}$. Assumption~\ref{ass:contraction} (a) therefore gives
  (Lemma \ref{lem:no-truncation-contraction})
  $\|b_{\omega,\ell}(v,\cdot)-u\|_\infty
    =\|\mathcal T_{\omega,v}^{[\ell]}[0]-\mathcal T_{\omega,v}^{[\ell]}[u]\|_\infty
    \le\delta^\ell\|u\|_\infty$. -/
  have h1 := P.dist_iterate_solution_le ω ℓ v
  /-- Step 2. Since $u\in U_M$, $\|u\|_\infty\le M$; hence
  $\|b_{\omega,\ell}(v,\cdot)-u\|_\infty\le M\delta^\ell$. Taking the supremum over
  $v\in U_{0,R}$ gives the first part. -/
  rw [dist_comm] at hsol
  have h2 : (P.δ : ℝ) ^ ℓ * dist P.base (P.solution ω v) ≤ (P.δ : ℝ) ^ ℓ * P.M :=
    mul_le_mul_of_nonneg_left hsol (pow_nonneg P.δ.coe_nonneg ℓ)
  linarith

/-- **Lemma 4.1**, pointwise part at the query points:
`|b_{ω,ℓ}(v,z) - 𝒢_ω[v](z)| ≤ M δ^ℓ` for all `z`, whenever `d(𝒢_ω[v], 0) ≤ M`. -/
@[blueprint "lem:picard_error1"
  (statement := /-- The first part of the lemma at the query points:
    $|b_{\omega,\ell}(v,z)-\mathcal G_\omega[v](z)|\le M\delta^\ell$ for all
    $v\in U_{0,R}$ and $z\in Q_T$. -/)]
theorem lem_picard_error1_eval (ω : Ω) (ℓ : ℕ) (v : V) (z : Z)
    (hsol : dist (P.solution ω v) P.base ≤ P.M) :
    |P.b ω ℓ v z - P.solutionEval ω v z| ≤ P.M * (P.δ : ℝ) ^ ℓ := by
  /-- The evaluation at a query point is $1$-Lipschitz on $U_M$; apply the estimate in the
  state space. -/
  exact (P.abs_eval_sub_le _ _ z).trans (lem_picard_error1 P ω ℓ v hsol)

/-- **Lemma 4.1**, oracle part for the true parameter: `L[b_{ω_*,ℓ}] ≤ M² δ^{2ℓ}` when
`d(𝒢_{ω_*}[v], 0) ≤ M` for all `v`. -/
@[blueprint "lem:picard_error1"
  (statement := /-- The oracle part of the lemma for the true parameter:
    $L[b_{\omega_\ast,\ell}]\le M^2\delta^{2\ell}$. -/)]
theorem lem_picard_error1_risk [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ] (ωstar : Ω) (ℓ : ℕ)
    (hb : Measurable (Function.uncurry (P.b ωstar ℓ)))
    (hG : Measurable (Function.uncurry (P.solutionEval ωstar)))
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M) :
    risk ν μ (P.solutionEval ωstar) (P.b ωstar ℓ) ≤ P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) := by
  /-- Let $\omega_\ast\in\Omega_{\rm eq}$ be such that
  $\mathcal G_\ast=\mathcal G_{\omega_\ast}$. By the first part,
  $|b_{\omega_\ast,\ell}(u_0,z)-\mathcal G_{\omega_\ast}[u_0](z)|^2
    \le\left(M\delta^\ell\right)^2$ for all $u_0$ and $z$; integrate with
  respect to the probability measure $\Pi\otimes\mu$ (the integrand is integrable by
  boundedness and joint measurability). -/
  have hint : Integrable
      (fun p : V × Z => sqLoss (P.b ωstar ℓ p.1 p.2) (P.solutionEval ωstar p.1 p.2)) (ν.prod μ) :=
    integrable_sqLoss ν μ hb hG (fun v z => P.abs_eval_le _ z) (fun v z => P.abs_eval_le _ z)
  calc risk ν μ (P.solutionEval ωstar) (P.b ωstar ℓ)
      ≤ ∫ _ : V × Z, (P.M * (P.δ : ℝ) ^ ℓ) ^ 2 ∂(ν.prod μ) :=
        integral_mono hint (integrable_const _) fun p =>
          sqLoss_le_sq (lem_picard_error1_eval P ωstar ℓ p.1 p.2 (hsol p.1))
    _ = P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) := by
        rw [integral_const, probReal_univ, one_smul]
        ring

/-- **Lemma 4.1**, oracle part: `inf_{b ∈ 𝓑_ℓ} L[b] ≤ M² δ^{2ℓ}`. -/
@[blueprint "lem:picard_error1"
  (statement := /-- The oracle part of the lemma:
    $\inf_{b \in \mathcal B^{\Omega_{\rm eq}}_{\ell}} L[b]\le M^2\delta^{2\ell}$. -/)]
theorem lem_picard_error1_oracle [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ] (ωstar : Ω) (ℓ : ℕ)
    (hb : ∀ ω, Measurable (Function.uncurry (P.b ω ℓ)))
    (hG : Measurable (Function.uncurry (P.solutionEval ωstar)))
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M) :
    ⨅ ω, risk ν μ (P.solutionEval ωstar) (P.b ω ℓ) ≤ P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) := by
  /-- Since $b_{\omega_\ast,\ell}\in\mathcal B^{\Omega_{\rm eq}}_\ell$ and the risks are
  bounded below by $0$,
  $\inf_{b\in\mathcal B^{\Omega_{\rm eq}}_\ell} L[b]\le L[b_{\omega_\ast,\ell}]$; conclude by
  the bound for the true parameter. -/
  have hbdd : BddBelow (Set.range fun ω => risk ν μ (P.solutionEval ωstar) (P.b ω ℓ)) :=
    ⟨0, by rintro _ ⟨ω, rfl⟩; exact risk_nonneg ν μ _ _⟩
  exact (ciInf_le hbdd ωstar).trans (lem_picard_error1_risk P ν μ ωstar ℓ (hb ωstar) hG hsol)

/-! ### Lemma 4.2 -/

omit [CompleteSpace U] in
/-- Picard iterates with two initial data and two starting points:
`d(𝒯_{ω,v}^{[ℓ]}[u], 𝒯_{ω,v'}^{[ℓ]}[u']) ≤ δ^ℓ d(u, u') + (1 - δ^ℓ) / (1 - δ) · C_S d(v, v')`. -/
@[blueprint "lem:no-perturbed-iterate"
  (title := /-- Picard iterates with perturbed initial data -/)
  (statement := /-- Suppose that Assumption \ref{ass:contraction} holds. Then for any
    $\omega\in\Omega_{\rm eq}$, $\ell\in\mathbb N$, $v,v'\in U_{0,R}$ and $u,u'\in U_M$,
    \[
      \left\|\mathcal T_{\omega,v}^{[\ell]}[u]-\mathcal T_{\omega,v'}^{[\ell]}[u']\right\|
      \le\delta^\ell\|u-u'\|+\frac{1-\delta^\ell}{1-\delta}\,C_S\|v-v'\| .
    \] -/)]
theorem PicardSystem.dist_iterate_perturbed_le (ω : Ω) (ℓ : ℕ) (v v' : V) (u u' : U) :
    dist ((P.T ω v)^[ℓ] u) ((P.T ω v')^[ℓ] u') ≤
      (P.δ : ℝ) ^ ℓ * dist u u' +
        (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * ((P.CS : ℝ) * dist v v') := by
  /-- The map $\mathcal T_{\omega,v}$ is $\delta$-Lipschitz and
  $\|\mathcal T_{\omega,v}[a]-\mathcal T_{\omega,v'}[a]\|\le C_S\|v-v'\|$ for every $a$;
  apply the perturbation lemma for iterates of two nearby maps
  (Lemma \ref{lem:tm-iterate-perturb}) and sum the geometric series
  $\sum_{i<\ell}\delta^i=\frac{1-\delta^\ell}{1-\delta}$. -/
  have h := (P.contracting ω v).toLipschitzWith.dist_iterate_iterate_le
    (fun a => (P.lipschitz_init ω a).dist_le_mul v v') u u' ℓ
  rwa [NNReal.geom_sum_eq_of_lt_one P.δ_lt_one] at h

/-- **Lemma 4.2**, pointwise part in the state space:
`‖𝒯_{ω,E(P_m u₀)}^{[ℓ]}[0] - 𝒢_ω[u₀]‖ ≤ M δ^ℓ + C_S / (1 - δ) · ‖E(P_m u₀) - u₀‖` whenever
`d(𝒢_ω[u₀], 0) ≤ M` (in the paper: always). -/
@[blueprint "lem:picard_error2"
  (title := /-- Picard truncation error, finite observations -/)
  (statement := /-- Suppose that Assumption \ref{ass:contraction} holds. Then,
    for any $\omega\in\Omega_{\rm eq}$, $E\in\mathcal E_m$, $u_0 \in U_0$ and
    $\ell \in \mathbb N$, we have
    \[
      \|b_{\omega,E,\ell}(P_m u_0,\cdot)-\mathcal G_{\omega}[u_0]\|_{L^\infty(Q_T)}
      \le M\delta^\ell+\frac{C_S}{1-\delta}\|E(P_m u_0)-u_0\|_{L^\infty(D)}.
    \]
    Consequently,
    $\inf_{b \in \mathcal B^{\Omega_{\rm eq}}_{m,\ell}} L_m(b)
      \le 2M^2\delta^{2\ell} + 2C_S^2\varepsilon_{\rm rec}^2(m)/(1-\delta)^2$.

    \emph{Formalization.} The first part holds for every map $E:\mathbb R^m\to U_{0,R}$ and
    every $u_0\in U_{0,R}$ with $d(\mathcal G_\omega[u_0],0)\le M$; in the paper $U_M$ is the
    closed ball of radius $M$ around $0$ and this always holds
    (Lemma \ref{lem:no-carrier-ball}), and without it the first term is
    $M\delta^\ell/(1-\delta)$ (Lemma \ref{lem:picard-error2-geom}). The second part assumes
    the hypothesis for $\omega_\ast$ and every $u_0$ and is proved for a fixed $E$, in the form
    $L_m[b_{\omega_\ast,E,\ell}]\le 2M^2\delta^{2\ell}
      +\frac{2C_S^2}{(1-\delta)^2}\mathbb E_{u_0\sim\Pi}\|E(P_m u_0)-u_0\|^2_{L^\infty(D)}$,
    assuming realizability, joint measurability of the model and of the target, and
    integrability of $u_0\mapsto\|E(P_m u_0)-u_0\|^2$; the form with
    $\varepsilon_{\rm rec}^2(m)$ follows for a nonempty class $\mathcal E_m$. -/)]
theorem lem_picard_error2 (ω : Ω) (E : A → V) (obs : V → A) (u₀ : V) (ℓ : ℕ)
    (hsol : dist (P.solution ω u₀) P.base ≤ P.M) :
    dist (P.iterate ω ℓ (E (obs u₀))) (P.solution ω u₀) ≤
      P.M * (P.δ : ℝ) ^ ℓ + (P.CS : ℝ) / (1 - (P.δ : ℝ)) * dist (E (obs u₀)) u₀ := by
  /-- Step 1. Fix $\omega\in\Omega_{\rm eq}$, $E\in\mathcal E_m$ and $u_0\in U_0$, and put
  $\widetilde u_0:=E(P_m u_0)\in U_{0,R}$. By the definition of the finite-observation
  Picard model,
  $b_{\omega,E,\ell}(P_m u_0,\cdot)=\mathcal T_{\omega,\widetilde u_0}^{[\ell]}[0]$, and
  $u:=\mathcal G_\omega[u_0]=\mathcal T_{\omega,u_0}^{[\ell]}[u]$ by
  Proposition \ref{prop:LWP} (i). -/
  have hδ : 0 < 1 - (P.δ : ℝ) := sub_pos.2 (NNReal.coe_lt_one.2 P.δ_lt_one)
  have hpow : 0 ≤ (P.δ : ℝ) ^ ℓ := pow_nonneg P.δ.coe_nonneg ℓ
  have hx : 0 ≤ (P.CS : ℝ) / (1 - (P.δ : ℝ)) * dist (E (obs u₀)) u₀ :=
    mul_nonneg (div_nonneg P.CS.coe_nonneg hδ.le) dist_nonneg
  have hfix : (P.T ω u₀)^[ℓ] (P.solution ω u₀) = P.solution ω u₀ :=
    Function.iterate_fixed ((prop_LWP_i P ω).1 u₀) ℓ
  /-- Step 2. By the two conditions of Assumption \ref{ass:contraction}
  (Lemma \ref{lem:no-perturbed-iterate} with the initial data $\widetilde u_0$, $u_0$ and the
  starting points $0$, $u$),
  $\|b_{\omega,E,\ell}(P_m u_0,\cdot)-u\|
    \le\delta^\ell\|u\|+\frac{1-\delta^\ell}{1-\delta}\,C_S\|\widetilde u_0-u_0\|$.
  (The paper passes through $\mathcal G_\omega[\widetilde u_0]$: by
  Lemma \ref{lem:picard_error1} with initial data $\widetilde u_0$ and the continuous
  dependence on initial data of Proposition \ref{prop:LWP}; this uses
  $\|\mathcal G_\omega[\widetilde u_0]\|\le M$ in place of $\|u\|\le M$.) -/
  have h1 := P.dist_iterate_perturbed_le ω ℓ (E (obs u₀)) u₀ P.base (P.solution ω u₀)
  rw [hfix] at h1
  have h2 : dist (P.iterate ω ℓ (E (obs u₀))) (P.solution ω u₀) ≤
      (P.δ : ℝ) ^ ℓ * dist P.base (P.solution ω u₀) +
        (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * ((P.CS : ℝ) * dist (E (obs u₀)) u₀) := h1
  /-- Step 3. Since $\|u\|\le M$ and $0\le1-\delta^\ell\le1$, the right-hand side is at most
  $M\delta^\ell+\frac{C_S}{1-\delta}\|E(P_m u_0)-u_0\|_{L^\infty(D)}$. -/
  rw [dist_comm] at hsol
  have h3 : (P.δ : ℝ) ^ ℓ * dist P.base (P.solution ω u₀) ≤ (P.δ : ℝ) ^ ℓ * P.M :=
    mul_le_mul_of_nonneg_left hsol hpow
  have h4 : (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * ((P.CS : ℝ) * dist (E (obs u₀)) u₀) =
      (1 - (P.δ : ℝ) ^ ℓ) * ((P.CS : ℝ) / (1 - (P.δ : ℝ)) * dist (E (obs u₀)) u₀) := by
    field_simp
  rw [h4] at h2
  nlinarith

/-- **Lemma 4.2**, pointwise part at the query points. -/
@[blueprint "lem:picard_error2"
  (statement := /-- The first part of the lemma at the query points:
    $|b_{\omega,E,\ell}(P_m u_0,z)-\mathcal G_{\omega}[u_0](z)|
      \le M\delta^\ell+\frac{C_S}{1-\delta}\|E(P_m u_0)-u_0\|_{L^\infty(D)}$
    for all $z\in Q_T$. -/)]
theorem lem_picard_error2_eval (ω : Ω) (E : A → V) (obs : V → A) (u₀ : V) (ℓ : ℕ) (z : Z)
    (hsol : dist (P.solution ω u₀) P.base ≤ P.M) :
    |P.bObs ω E ℓ (obs u₀) z - P.solutionEval ω u₀ z| ≤
      P.M * (P.δ : ℝ) ^ ℓ + (P.CS : ℝ) / (1 - (P.δ : ℝ)) * dist (E (obs u₀)) u₀ := by
  /-- The evaluation at a query point is $1$-Lipschitz on $U_M$; apply the estimate in the
  state space. -/
  exact (P.abs_eval_sub_le _ _ z).trans (lem_picard_error2 P ω E obs u₀ ℓ hsol)

/-- **Lemma 4.2**, oracle part for a fixed reconstruction map `E` and the true parameter:
`L_m[b_{ω_*,E,ℓ}] ≤ 2M² δ^{2ℓ} + 2C_S² / (1 - δ)² · 𝔼 ‖E(P_m u₀) - u₀‖²` when
`d(𝒢_{ω_*}[v], 0) ≤ M` for all `v`. -/
@[blueprint "lem:picard_error2"
  (statement := /-- The oracle part of the lemma for a fixed reconstruction map $E$:
    $L_m[b_{\omega_\ast,E,\ell}]\le 2M^2\delta^{2\ell}
      +\frac{2C_S^2}{(1-\delta)^2}
      \mathbb E_{u_0\sim\Pi}\left[\|E(P_m u_0)-u_0\|_{L^\infty(D)}^2\right]$. -/)]
theorem lem_picard_error2_risk [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ] (ωstar : Ω) (E : A → V)
    (obs : V → A) (ℓ : ℕ)
    (hb : Measurable (Function.uncurry (lift obs (P.bObs ωstar E ℓ))))
    (hG : Measurable (Function.uncurry (P.solutionEval ωstar)))
    (hE : Integrable (fun v => dist (E (obs v)) v ^ 2) ν)
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M) :
    riskObs ν μ obs (P.solutionEval ωstar) (P.bObs ωstar E ℓ) ≤
      2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
        2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSq ν obs E := by
  /-- Let $\omega_\ast\in\Omega_{\rm eq}$ be such that
  $\mathcal G_\ast=\mathcal G_{\omega_\ast}$. The first part and $(a+b)^2\le2a^2+2b^2$ give
  $\left|b_{\omega_\ast,E,\ell}(P_m u_0,z)-\mathcal G_\ast[u_0](z)\right|^2
    \le2\left(M\delta^\ell\right)^2
    +2\left(\frac{C_S}{1-\delta}\right)^2\|E(P_m u_0)-u_0\|_{L^\infty(D)}^2$
  for any $u_0$ and $z$. Take the expectation with respect to $u_0\sim\Pi$ and $z\sim\mu$;
  the right-hand side is integrable by hypothesis and does not depend on $z$. -/
  have hint : Integrable (fun p : V × Z =>
      sqLoss (P.bObs ωstar E ℓ (obs p.1) p.2) (P.solutionEval ωstar p.1 p.2)) (ν.prod μ) :=
    integrable_sqLoss ν μ hb hG (fun v z => P.abs_eval_le _ z) (fun v z => P.abs_eval_le _ z)
  have hint' : Integrable (fun p : V × Z =>
      2 * (P.M * (P.δ : ℝ) ^ ℓ) ^ 2 +
        2 * ((P.CS : ℝ) / (1 - (P.δ : ℝ))) ^ 2 * dist (E (obs p.1)) p.1 ^ 2) (ν.prod μ) :=
    (integrable_const _).add ((hE.comp_fst μ).const_mul _)
  have hpt : ∀ p : V × Z,
      sqLoss (P.bObs ωstar E ℓ (obs p.1) p.2) (P.solutionEval ωstar p.1 p.2) ≤
        2 * (P.M * (P.δ : ℝ) ^ ℓ) ^ 2 +
          2 * ((P.CS : ℝ) / (1 - (P.δ : ℝ))) ^ 2 * dist (E (obs p.1)) p.1 ^ 2 := by
    intro p
    refine (sqLoss_le_sq (lem_picard_error2_eval P ωstar E obs p.1 ℓ p.2 (hsol p.1))).trans ?_
    nlinarith [sq_nonneg (P.M * (P.δ : ℝ) ^ ℓ -
      (P.CS : ℝ) / (1 - (P.δ : ℝ)) * dist (E (obs p.1)) p.1)]
  calc riskObs ν μ obs (P.solutionEval ωstar) (P.bObs ωstar E ℓ)
      ≤ ∫ p : V × Z, (2 * (P.M * (P.δ : ℝ) ^ ℓ) ^ 2 +
          2 * ((P.CS : ℝ) / (1 - (P.δ : ℝ))) ^ 2 * dist (E (obs p.1)) p.1 ^ 2) ∂(ν.prod μ) :=
        integral_mono hint hint' hpt
    _ = 2 * (P.M * (P.δ : ℝ) ^ ℓ) ^ 2 +
          2 * ((P.CS : ℝ) / (1 - (P.δ : ℝ))) ^ 2 * recErrorSq ν obs E := by
        rw [integral_add (integrable_const _) ((hE.comp_fst μ).const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul,
          integral_fun_fst (fun v => dist (E (obs v)) v ^ 2), probReal_univ, one_smul, recErrorSq]
    _ = 2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
          2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSq ν obs E := by
        generalize 1 - (P.δ : ℝ) = d
        ring

/-- **Lemma 4.2**, oracle part:
`inf_{b ∈ 𝓑_{m,ℓ}} L_m[b] ≤ 2M² δ^{2ℓ} + 2C_S² ε_rec²(m) / (1 - δ)²`. -/
@[blueprint "lem:picard_error2"
  (statement := /-- The oracle part of the lemma:
    $\inf_{b \in \mathcal B^{\Omega_{\rm eq}}_{m,\ell}} L_m(b)
      \le 2M^2\delta^{2\ell} + 2C_S^2\varepsilon_{\rm rec}^2(m)/(1-\delta)^2$. -/)]
theorem lem_picard_error2_oracle [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ] (ωstar : Ω)
    (𝓔 : Set (A → V)) (h𝓔 : 𝓔.Nonempty) (obs : V → A) (ℓ : ℕ)
    (hb : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG : Measurable (Function.uncurry (P.solutionEval ωstar)))
    (hE : ∀ E ∈ 𝓔, Integrable (fun v => dist (E (obs v)) v ^ 2) ν)
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M) :
    ⨅ i : Ω × 𝓔, riskObs ν μ obs (P.solutionEval ωstar) (P.bObs i.1 i.2.val ℓ) ≤
      2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
        2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSqInf ν obs 𝓔 := by
  /-- Since $b_{\omega_\ast,E,\ell}\in\mathcal B^{\Omega_{\rm eq}}_{m,\ell}$ for each
  $E\in\mathcal E_m$ and the risks are bounded below by $0$,
  $\inf_{b\in\mathcal B^{\Omega_{\rm eq}}_{m,\ell}} L_m[b]
    \le\inf_{E\in\mathcal E_m} L_m[b_{\omega_\ast,E,\ell}]
    \le2M^2\delta^{2\ell}+\frac{2C_S^2}{(1-\delta)^2}
    \inf_{E\in\mathcal E_m}\mathbb E_{u_0\sim\Pi}\left[\|E(P_m u_0)-u_0\|^2\right]$,
  by the bound for a fixed $E$; the last infimum is $\varepsilon_{\rm rec}^2(m)$ (the class
  is nonempty and $2C_S^2/(1-\delta)^2\ge0$). -/
  have : Nonempty 𝓔 := h𝓔.to_subtype
  have hK : 0 ≤ 2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 := by positivity
  have hbdd : BddBelow (Set.range fun i : Ω × 𝓔 =>
      riskObs ν μ obs (P.solutionEval ωstar) (P.bObs i.1 i.2.val ℓ)) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact riskObs_nonneg ν μ obs _ _⟩
  rw [recErrorSqInf, Real.mul_iInf_of_nonneg hK, ← sub_le_iff_le_add']
  refine le_ciInf fun E => ?_
  rw [sub_le_iff_le_add']
  exact (ciInf_le hbdd (ωstar, E)).trans
    (lem_picard_error2_risk P ν μ ωstar E.val obs ℓ (hb ωstar E.val E.property) hG
      (hE E.val E.property) hsol)

/-! ### The a posteriori forms: `M δ^ℓ / (1 - δ)`, without the hypothesis on the solution -/

omit [CompleteSpace U] in
/-- The truncation terms of Lemmas 4.1 and 4.2 are at most the a posteriori ones:
`M δ^ℓ ≤ M δ^ℓ / (1 - δ)` and `M² δ^{2ℓ} ≤ M² δ^{2ℓ} / (1 - δ)²`. -/
@[blueprint "lem:no-truncation-le-geom"
  (title := /-- The truncation terms are at most the a posteriori ones -/)
  (statement := /-- For $0\le\delta<1$, $M\ge0$ and $\ell\in\mathbb N$,
    $M\delta^\ell\le\frac{M\delta^\ell}{1-\delta}$ and
    $M^2\delta^{2\ell}\le\frac{M^2\delta^{2\ell}}{(1-\delta)^2}$. -/)]
theorem PicardSystem.truncation_le_geom (ℓ : ℕ) :
    P.M * (P.δ : ℝ) ^ ℓ ≤ P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) ∧
      P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) ≤
        P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) / (1 - (P.δ : ℝ)) ^ 2 := by
  /-- Both numerators are nonnegative and $0<1-\delta\le1$. -/
  have hδ0 : 0 ≤ (P.δ : ℝ) := P.δ.coe_nonneg
  have hδ : 0 < 1 - (P.δ : ℝ) := sub_pos.2 (NNReal.coe_lt_one.2 P.δ_lt_one)
  have h1 : 0 ≤ P.M * (P.δ : ℝ) ^ ℓ := mul_nonneg P.M_nonneg (pow_nonneg hδ0 ℓ)
  have h2 : 0 ≤ P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) := mul_nonneg (sq_nonneg _) (pow_nonneg hδ0 _)
  have h3 : (1 - (P.δ : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ hδ.le (by linarith)
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hδ]
    nlinarith
  · rw [le_div_iff₀ (pow_pos hδ 2)]
    nlinarith

/-- **A posteriori form of Lemma 4.1**, pointwise part in the state space:
`‖𝒯_{ω,v}^{[ℓ]}[0] - 𝒢_ω[v]‖ ≤ M δ^ℓ / (1 - δ)` for all `ω`, `ℓ`, `v`, with no hypothesis on
the solution. -/
@[blueprint "lem:picard-error1-geom"
  (title := /-- Picard truncation error, a posteriori form -/)
  (statement := /-- Suppose that Assumption \ref{ass:contraction} holds. Then,
    for any $\omega\in\Omega_{\rm eq}$ and $\ell \in \mathbb N$, we have
    \[
      \sup_{v\in U_{0,R}} \|b_{\omega, \ell}(v,\cdot)-\mathcal G_{\omega}[v]\|_{L^\infty(Q_T)}
      \le \frac{M\delta^\ell}{1-\delta}.
    \]
    Consequently,
    $\inf_{b \in \mathcal B^{\Omega_{\rm eq}}_{\ell}} L[b]\le M^2\delta^{2\ell}/(1-\delta)^2$.

    This is the a posteriori form of Lemma \ref{lem:picard_error1}, with
    $M\delta^\ell/(1-\delta)$ in place of $M\delta^\ell$; it is what an earlier version of the
    paper stated. It uses only $\|\mathcal T_{\omega,v}[0]\|\le M$ and is valid without the
    hypothesis $d(\mathcal G_\omega[v],0)\le M$ of the formal
    Lemma \ref{lem:picard_error1}. Under that hypothesis it is weaker than
    Lemma \ref{lem:picard_error1} (Lemma \ref{lem:no-truncation-le-geom}).

    \emph{Formalization.} The first part is stated for every $v\in U_{0,R}$, in the state
    space $U_M$ and at every query point. The second part assumes realizability
    $\mathcal G_\ast=\mathcal G_{\omega_\ast}$ with $\omega_\ast\in\Omega_{\rm eq}$ and joint
    measurability of $(u_0,z)\mapsto b_{\omega,\ell}(u_0,z)$ and
    $(u_0,z)\mapsto\mathcal G_\ast(u_0)(z)$; it is proved in the form
    $L[b_{\omega_\ast,\ell}]\le M^2\delta^{2\ell}/(1-\delta)^2$. -/)]
theorem lem_picard_error1_geom (ω : Ω) (ℓ : ℕ) (v : V) :
    dist (P.iterate ω ℓ v) (P.solution ω v) ≤ P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) := by
  /-- Step 1. Fix $\omega$ and $v$, set $u^{(0)}:=0$ and
  $u^{(\ell+1)}:=\mathcal T_{\omega,v}[u^{(\ell)}]$, so that
  $b_{\omega,\ell}(v,\cdot)=u^{(\ell)}$, and let $u:=\mathcal G_\omega[v]$. By
  Proposition \ref{prop:LWP} (ii),
  $d(u^{(\ell)},u)\le\frac{\delta^\ell}{1-\delta}d(u^{(1)},u^{(0)})$. -/
  /-- Step 2. Since $u^{(1)}=\mathcal T_{\omega,v}[0]\in U_M$ and $u^{(0)}=0$, we have
  $d(u^{(1)},u^{(0)})=\|u^{(1)}\|_{L^\infty(Q_T)}\le M$. -/
  have hδ : 0 < 1 - (P.δ : ℝ) := sub_pos.2 (NNReal.coe_lt_one.2 P.δ_lt_one)
  have h1 : dist (P.iterate ω 1 v) P.base ≤ P.M := P.dist_T_base_le ω v
  calc dist (P.iterate ω ℓ v) (P.solution ω v)
      ≤ (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) * dist (P.iterate ω 1 v) P.base :=
        (prop_LWP_ii P ω v).2 ℓ
    _ ≤ (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) * P.M := by gcongr
    _ = P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) := by ring

/-- **A posteriori form of Lemma 4.1**, pointwise part at the query points:
`|b_{ω,ℓ}(v,z) - 𝒢_ω[v](z)| ≤ M δ^ℓ / (1 - δ)` for all `ω`, `ℓ`, `v`, `z`. -/
@[blueprint "lem:picard-error1-geom"
  (statement := /-- The first part of the lemma at the query points:
    $|b_{\omega,\ell}(v,z)-\mathcal G_\omega[v](z)|\le M\delta^\ell/(1-\delta)$ for all
    $v\in U_{0,R}$ and $z\in Q_T$. -/)]
theorem lem_picard_error1_geom_eval (ω : Ω) (ℓ : ℕ) (v : V) (z : Z) :
    |P.b ω ℓ v z - P.solutionEval ω v z| ≤ P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) := by
  /-- The evaluation at a query point is $1$-Lipschitz on $U_M$; apply the estimate in the
  state space. -/
  exact (P.abs_eval_sub_le _ _ z).trans (lem_picard_error1_geom P ω ℓ v)

/-- **A posteriori form of Lemma 4.1**, oracle part for the true parameter:
`L[b_{ω_*,ℓ}] ≤ M² δ^{2ℓ} / (1 - δ)²`. -/
@[blueprint "lem:picard-error1-geom"
  (statement := /-- The oracle part of the lemma for the true parameter:
    $L[b_{\omega_\ast,\ell}]\le M^2\delta^{2\ell}/(1-\delta)^2$. -/)]
theorem lem_picard_error1_geom_risk [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ] (ωstar : Ω) (ℓ : ℕ)
    (hb : Measurable (Function.uncurry (P.b ωstar ℓ)))
    (hG : Measurable (Function.uncurry (P.solutionEval ωstar))) :
    risk ν μ (P.solutionEval ωstar) (P.b ωstar ℓ) ≤
      P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) / (1 - (P.δ : ℝ)) ^ 2 := by
  /-- Let $\omega_\ast\in\Omega_{\rm eq}$ be such that
  $\mathcal G_\ast=\mathcal G_{\omega_\ast}$. By the first part,
  $|b_{\omega_\ast,\ell}(u_0,z)-\mathcal G_{\omega_\ast}[u_0](z)|^2
    \le\left(\frac{M\delta^\ell}{1-\delta}\right)^2$ for all $u_0$ and $z$; integrate with
  respect to the probability measure $\Pi\otimes\mu$. -/
  have hint : Integrable
      (fun p : V × Z => sqLoss (P.b ωstar ℓ p.1 p.2) (P.solutionEval ωstar p.1 p.2)) (ν.prod μ) :=
    integrable_sqLoss ν μ hb hG (fun v z => P.abs_eval_le _ z) (fun v z => P.abs_eval_le _ z)
  calc risk ν μ (P.solutionEval ωstar) (P.b ωstar ℓ)
      ≤ ∫ _ : V × Z, (P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ))) ^ 2 ∂(ν.prod μ) :=
        integral_mono hint (integrable_const _) fun p =>
          sqLoss_le_sq (lem_picard_error1_geom_eval P ωstar ℓ p.1 p.2)
    _ = P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) / (1 - (P.δ : ℝ)) ^ 2 := by
        rw [integral_const, probReal_univ, one_smul]
        generalize 1 - (P.δ : ℝ) = d
        ring

/-- **A posteriori form of Lemma 4.1**, oracle part:
`inf_{b ∈ 𝓑_ℓ} L[b] ≤ M² δ^{2ℓ} / (1 - δ)²`. -/
@[blueprint "lem:picard-error1-geom"
  (statement := /-- The oracle part of the lemma:
    $\inf_{b \in \mathcal B^{\Omega_{\rm eq}}_{\ell}} L[b]\le M^2\delta^{2\ell}/(1-\delta)^2$. -/)]
theorem lem_picard_error1_geom_oracle [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ] (ωstar : Ω) (ℓ : ℕ)
    (hb : ∀ ω, Measurable (Function.uncurry (P.b ω ℓ)))
    (hG : Measurable (Function.uncurry (P.solutionEval ωstar))) :
    ⨅ ω, risk ν μ (P.solutionEval ωstar) (P.b ω ℓ) ≤
      P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) / (1 - (P.δ : ℝ)) ^ 2 := by
  /-- Since $b_{\omega_\ast,\ell}\in\mathcal B^{\Omega_{\rm eq}}_\ell$ and the risks are
  bounded below by $0$,
  $\inf_{b\in\mathcal B^{\Omega_{\rm eq}}_\ell} L[b]\le L[b_{\omega_\ast,\ell}]$; conclude by
  the bound for the true parameter. -/
  have hbdd : BddBelow (Set.range fun ω => risk ν μ (P.solutionEval ωstar) (P.b ω ℓ)) :=
    ⟨0, by rintro _ ⟨ω, rfl⟩; exact risk_nonneg ν μ _ _⟩
  exact (ciInf_le hbdd ωstar).trans (lem_picard_error1_geom_risk P ν μ ωstar ℓ (hb ωstar) hG)

/-- **A posteriori form of Lemma 4.2**, pointwise part in the state space:
`‖𝒯_{ω,E(P_m u₀)}^{[ℓ]}[0] - 𝒢_ω[u₀]‖ ≤ M δ^ℓ / (1 - δ) + C_S / (1 - δ) · ‖E(P_m u₀) - u₀‖`,
with no hypothesis on the solution. -/
@[blueprint "lem:picard-error2-geom"
  (title := /-- Picard truncation error, finite observations, a posteriori form -/)
  (statement := /-- Suppose that Assumption \ref{ass:contraction} holds. Then,
    for any $\omega\in\Omega_{\rm eq}$, $E\in\mathcal E_m$, $u_0 \in U_0$ and
    $\ell \in \mathbb N$, we have
    \[
      \|b_{\omega,E,\ell}(P_m u_0,\cdot)-\mathcal G_{\omega}[u_0]\|_{L^\infty(Q_T)}
      \le \frac{M\delta^\ell}{1-\delta}
        +\frac{C_S}{1-\delta}\|E(P_m u_0)-u_0\|_{L^\infty(D)}.
    \]
    Consequently,
    $\inf_{b \in \mathcal B^{\Omega_{\rm eq}}_{m,\ell}} L_m(b)
      \le 2M^2\delta^{2\ell}/(1-\delta)^2 + 2C_S^2\varepsilon_{\rm rec}^2(m)/(1-\delta)^2$.

    This is the a posteriori form of Lemma \ref{lem:picard_error2}, with
    $M\delta^\ell/(1-\delta)$ in place of $M\delta^\ell$; it is what an earlier version of the
    paper stated. It is valid without the hypothesis $d(\mathcal G_\omega[u_0],0)\le M$ of
    the formal Lemma \ref{lem:picard_error2}.

    \emph{Formalization.} The first part holds for every map $E:\mathbb R^m\to U_{0,R}$ and
    every $u_0\in U_{0,R}$. The second part is proved for a fixed $E$, in the form
    $L_m[b_{\omega_\ast,E,\ell}]\le \frac{2M^2\delta^{2\ell}}{(1-\delta)^2}
      +\frac{2C_S^2}{(1-\delta)^2}\mathbb E_{u_0\sim\Pi}\|E(P_m u_0)-u_0\|^2_{L^\infty(D)}$,
    assuming realizability, joint measurability of the model and of the target, and
    integrability of $u_0\mapsto\|E(P_m u_0)-u_0\|^2$; the form with
    $\varepsilon_{\rm rec}^2(m)$ follows for a nonempty class $\mathcal E_m$. -/)]
theorem lem_picard_error2_geom (ω : Ω) (E : A → V) (obs : V → A) (u₀ : V) (ℓ : ℕ) :
    dist (P.iterate ω ℓ (E (obs u₀))) (P.solution ω u₀) ≤
      P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) +
        (P.CS : ℝ) / (1 - (P.δ : ℝ)) * dist (E (obs u₀)) u₀ := by
  /-- Step 1. Put $\widetilde u_0:=E(P_m u_0)\in U_{0,R}$. By the definition of the
  finite-observation Picard model,
  $b_{\omega,E,\ell}(P_m u_0,\cdot)=\mathcal T_{\omega,\widetilde u_0}^{[\ell]}[0]$, and
  Lemma \ref{lem:picard-error1-geom} with initial data $\widetilde u_0$ gives
  $\|b_{\omega,E,\ell}(P_m u_0,\cdot)-\mathcal G_\omega[\widetilde u_0]\|
    \le\frac{M\delta^\ell}{1-\delta}$. -/
  /-- Step 2. By the continuous dependence on initial data in Proposition \ref{prop:LWP},
  $\|\mathcal G_\omega[\widetilde u_0]-\mathcal G_\omega[u_0]\|
    \le\frac{C_S}{1-\delta}\|\widetilde u_0-u_0\|$. Conclude by the triangle inequality. -/
  calc dist (P.iterate ω ℓ (E (obs u₀))) (P.solution ω u₀)
      ≤ dist (P.iterate ω ℓ (E (obs u₀))) (P.solution ω (E (obs u₀))) +
          dist (P.solution ω (E (obs u₀))) (P.solution ω u₀) := dist_triangle _ _ _
    _ ≤ P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) +
          (P.CS : ℝ) / (1 - (P.δ : ℝ)) * dist (E (obs u₀)) u₀ :=
        add_le_add (lem_picard_error1_geom P ω ℓ (E (obs u₀))) ((prop_LWP_i P ω).2.2 _ _)

/-- **A posteriori form of Lemma 4.2**, pointwise part at the query points. -/
@[blueprint "lem:picard-error2-geom"
  (statement := /-- The first part of the lemma at the query points:
    $|b_{\omega,E,\ell}(P_m u_0,z)-\mathcal G_{\omega}[u_0](z)|
      \le \frac{M\delta^\ell}{1-\delta}+\frac{C_S}{1-\delta}\|E(P_m u_0)-u_0\|_{L^\infty(D)}$
    for all $z\in Q_T$. -/)]
theorem lem_picard_error2_geom_eval (ω : Ω) (E : A → V) (obs : V → A) (u₀ : V) (ℓ : ℕ)
    (z : Z) :
    |P.bObs ω E ℓ (obs u₀) z - P.solutionEval ω u₀ z| ≤
      P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) +
        (P.CS : ℝ) / (1 - (P.δ : ℝ)) * dist (E (obs u₀)) u₀ := by
  /-- The evaluation at a query point is $1$-Lipschitz on $U_M$; apply the estimate in the
  state space. -/
  exact (P.abs_eval_sub_le _ _ z).trans (lem_picard_error2_geom P ω E obs u₀ ℓ)

/-- **A posteriori form of Lemma 4.2**, oracle part for a fixed reconstruction map `E` and the
true parameter:
`L_m[b_{ω_*,E,ℓ}] ≤ 2M² δ^{2ℓ} / (1 - δ)² + 2C_S² / (1 - δ)² · 𝔼 ‖E(P_m u₀) - u₀‖²`. -/
@[blueprint "lem:picard-error2-geom"
  (statement := /-- The oracle part of the lemma for a fixed reconstruction map $E$:
    $L_m[b_{\omega_\ast,E,\ell}]\le \frac{2M^2\delta^{2\ell}}{(1-\delta)^2}
      +\frac{2C_S^2}{(1-\delta)^2}
      \mathbb E_{u_0\sim\Pi}\left[\|E(P_m u_0)-u_0\|_{L^\infty(D)}^2\right]$. -/)]
theorem lem_picard_error2_geom_risk [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ] (ωstar : Ω) (E : A → V)
    (obs : V → A) (ℓ : ℕ)
    (hb : Measurable (Function.uncurry (lift obs (P.bObs ωstar E ℓ))))
    (hG : Measurable (Function.uncurry (P.solutionEval ωstar)))
    (hE : Integrable (fun v => dist (E (obs v)) v ^ 2) ν) :
    riskObs ν μ obs (P.solutionEval ωstar) (P.bObs ωstar E ℓ) ≤
      2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) / (1 - (P.δ : ℝ)) ^ 2 +
        2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSq ν obs E := by
  /-- Let $\omega_\ast\in\Omega_{\rm eq}$ be such that
  $\mathcal G_\ast=\mathcal G_{\omega_\ast}$. The first part and $(a+b)^2\le2a^2+2b^2$ give
  $\left|b_{\omega_\ast,E,\ell}(P_m u_0,z)-\mathcal G_\ast[u_0](z)\right|^2
    \le2\left(\frac{M\delta^\ell}{1-\delta}\right)^2
    +2\left(\frac{C_S}{1-\delta}\right)^2\|E(P_m u_0)-u_0\|_{L^\infty(D)}^2$
  for any $u_0$ and $z$. Take the expectation with respect to $u_0\sim\Pi$ and $z\sim\mu$;
  the right-hand side is integrable by hypothesis and does not depend on $z$. -/
  have hint : Integrable (fun p : V × Z =>
      sqLoss (P.bObs ωstar E ℓ (obs p.1) p.2) (P.solutionEval ωstar p.1 p.2)) (ν.prod μ) :=
    integrable_sqLoss ν μ hb hG (fun v z => P.abs_eval_le _ z) (fun v z => P.abs_eval_le _ z)
  have hint' : Integrable (fun p : V × Z =>
      2 * (P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ))) ^ 2 +
        2 * ((P.CS : ℝ) / (1 - (P.δ : ℝ))) ^ 2 * dist (E (obs p.1)) p.1 ^ 2) (ν.prod μ) :=
    (integrable_const _).add ((hE.comp_fst μ).const_mul _)
  have hpt : ∀ p : V × Z,
      sqLoss (P.bObs ωstar E ℓ (obs p.1) p.2) (P.solutionEval ωstar p.1 p.2) ≤
        2 * (P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ))) ^ 2 +
          2 * ((P.CS : ℝ) / (1 - (P.δ : ℝ))) ^ 2 * dist (E (obs p.1)) p.1 ^ 2 := by
    intro p
    refine (sqLoss_le_sq (lem_picard_error2_geom_eval P ωstar E obs p.1 ℓ p.2)).trans ?_
    nlinarith [sq_nonneg (P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) -
      (P.CS : ℝ) / (1 - (P.δ : ℝ)) * dist (E (obs p.1)) p.1)]
  calc riskObs ν μ obs (P.solutionEval ωstar) (P.bObs ωstar E ℓ)
      ≤ ∫ p : V × Z, (2 * (P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ))) ^ 2 +
          2 * ((P.CS : ℝ) / (1 - (P.δ : ℝ))) ^ 2 * dist (E (obs p.1)) p.1 ^ 2) ∂(ν.prod μ) :=
        integral_mono hint hint' hpt
    _ = 2 * (P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ))) ^ 2 +
          2 * ((P.CS : ℝ) / (1 - (P.δ : ℝ))) ^ 2 * recErrorSq ν obs E := by
        rw [integral_add (integrable_const _) ((hE.comp_fst μ).const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul,
          integral_fun_fst (fun v => dist (E (obs v)) v ^ 2), probReal_univ, one_smul, recErrorSq]
    _ = 2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) / (1 - (P.δ : ℝ)) ^ 2 +
          2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSq ν obs E := by
        generalize 1 - (P.δ : ℝ) = d
        ring

/-- **A posteriori form of Lemma 4.2**, oracle part:
`inf_{b ∈ 𝓑_{m,ℓ}} L_m[b] ≤ 2M² δ^{2ℓ} / (1 - δ)² + 2C_S² ε_rec²(m) / (1 - δ)²`. -/
@[blueprint "lem:picard-error2-geom"
  (statement := /-- The oracle part of the lemma:
    $\inf_{b \in \mathcal B^{\Omega_{\rm eq}}_{m,\ell}} L_m(b)
      \le 2M^2\delta^{2\ell}/(1-\delta)^2 + 2C_S^2\varepsilon_{\rm rec}^2(m)/(1-\delta)^2$. -/)]
theorem lem_picard_error2_geom_oracle [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ] (ωstar : Ω)
    (𝓔 : Set (A → V)) (h𝓔 : 𝓔.Nonempty) (obs : V → A) (ℓ : ℕ)
    (hb : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG : Measurable (Function.uncurry (P.solutionEval ωstar)))
    (hE : ∀ E ∈ 𝓔, Integrable (fun v => dist (E (obs v)) v ^ 2) ν) :
    ⨅ i : Ω × 𝓔, riskObs ν μ obs (P.solutionEval ωstar) (P.bObs i.1 i.2.val ℓ) ≤
      2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) / (1 - (P.δ : ℝ)) ^ 2 +
        2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSqInf ν obs 𝓔 := by
  /-- Since $b_{\omega_\ast,E,\ell}\in\mathcal B^{\Omega_{\rm eq}}_{m,\ell}$ for each
  $E\in\mathcal E_m$ and the risks are bounded below by $0$,
  $\inf_{b\in\mathcal B^{\Omega_{\rm eq}}_{m,\ell}} L_m[b]
    \le\inf_{E\in\mathcal E_m} L_m[b_{\omega_\ast,E,\ell}]
    \le\frac{2M^2\delta^{2\ell}}{(1-\delta)^2}+\frac{2C_S^2}{(1-\delta)^2}
    \inf_{E\in\mathcal E_m}\mathbb E_{u_0\sim\Pi}\left[\|E(P_m u_0)-u_0\|^2\right]$,
  by the bound for a fixed $E$; the last infimum is $\varepsilon_{\rm rec}^2(m)$ (the class
  is nonempty and $2C_S^2/(1-\delta)^2\ge0$). -/
  have : Nonempty 𝓔 := h𝓔.to_subtype
  have hK : 0 ≤ 2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 := by positivity
  have hbdd : BddBelow (Set.range fun i : Ω × 𝓔 =>
      riskObs ν μ obs (P.solutionEval ωstar) (P.bObs i.1 i.2.val ℓ)) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact riskObs_nonneg ν μ obs _ _⟩
  rw [recErrorSqInf, Real.mul_iInf_of_nonneg hK, ← sub_le_iff_le_add']
  refine le_ciInf fun E => ?_
  rw [sub_le_iff_le_add']
  exact (ciInf_le hbdd (ωstar, E)).trans
    (lem_picard_error2_geom_risk P ν μ ωstar E.val obs ℓ (hb ωstar E.val E.property) hG
      (hE E.val E.property))

/-! ### The concrete carrier: the hypothesis on the solution holds -/

/-- On the concrete carrier, `U_M` is the closed ball of radius `M` around the zero function:
`‖u - 0‖ ≤ M` for every `u ∈ U_M`. Hence every Picard system built by
`PicardSystem.ofConcrete` (base point `0`, radius `M`) satisfies the hypothesis `hsol` of
`lem_picard_error1` and `lem_picard_error2` for all `ω` and `v`. -/
@[blueprint "lem:no-carrier-ball"
  (title := /-- The solution space is the ball around the base point -/)
  (statement := /-- For every $u\in U_M=\{u\in C([0,T];C(X)):\|u\|_{L^\infty(Q_T)}\le M\}$,
    $\|u-0\|_{L^\infty(Q_T)}\le M$. Hence every Picard system on the concrete carrier
    $(U_{0,R},U_M,Q_T)$ with the base point $0$ and the radius $M$ satisfies the hypothesis
    $d(\mathcal G_\omega[v],0)\le M$ of the formal Lemmas \ref{lem:picard_error1} and
    \ref{lem:picard_error2} for all $\omega$ and $v$. -/)]
theorem SolutionSpace.dist_zero_le {X : Type*} [TopologicalSpace X] [CompactSpace X] {T M : ℝ}
    (hM : 0 ≤ M) (u : SolutionSpace X T M) : dist u (SolutionSpace.zero T hM) ≤ M :=
  Metric.mem_closedBall.1 u.property

end NeuralOperator
