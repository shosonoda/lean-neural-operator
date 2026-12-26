import NeuralOperator.Setting.Risk
import NeuralOperator.Picard.WellPosed

/-!
# Picard truncation errors (Lemmas 4.1 and 4.2)

Theorem module for `lem:picard_error1` and `lem:picard_error2`: the distance of the `ℓ`-step
Picard models to the solution operator, and the oracle bounds for the risks.

## Statements

* `lem_picard_error1` (state space), `lem_picard_error1_eval` (query points): the pointwise
  part of Lemma 4.1. `lem_picard_error1_risk`: the risk of `b_{ω_*,ℓ}`.
  `lem_picard_error1_oracle`: the paper's form `inf_{b ∈ 𝓑_ℓ} L[b] ≤ M² δ^{2ℓ} / (1 - δ)²`.
* `lem_picard_error2`, `lem_picard_error2_eval`: the pointwise part of Lemma 4.2.
  `lem_picard_error2_risk`: the risk of `b_{ω_*,E,ℓ}` for a **fixed** reconstruction map `E`
  (the main statement). `lem_picard_error2_oracle`: the paper's form with `inf_E` on both sides
  (a corollary).

## Deviations from the paper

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

/-- **Lemma 4.1**, pointwise part in the state space:
`‖𝒯_{ω,v}^{[ℓ]}[0] - 𝒢_ω[v]‖ ≤ M δ^ℓ / (1 - δ)` for all `ω`, `ℓ`, `v`. -/
@[blueprint "lem:picard_error1"
  (title := /-- Picard truncation error -/)
  (statement := /-- Suppose that Assumption \ref{ass:contraction} holds. Then,
    for any $\omega\in\Omega_{\rm eq}$ and $\ell \in \mathbb N$, we have
    \[
      \sup_{v\in U_{0,R}} \|b_{\omega, \ell}(v,\cdot)-\mathcal G_{\omega}[v]\|_{L^\infty(Q_T)}
      \le \frac{M\delta^\ell}{1-\delta}.
    \]
    Consequently,
    $\inf_{b \in \mathcal B^{\Omega_{\rm eq}}_{\ell}} L[b]\le M^2\delta^{2\ell}/(1-\delta)^2$.

    \emph{Formalization.} The first part is stated for every $v\in U_{0,R}$, in the state
    space $U_M$ and at every query point. The second part assumes realizability
    $\mathcal G_\ast=\mathcal G_{\omega_\ast}$ with $\omega_\ast\in\Omega_{\rm eq}$ and joint
    measurability of $(u_0,z)\mapsto b_{\omega,\ell}(u_0,z)$ and
    $(u_0,z)\mapsto\mathcal G_\ast(u_0)(z)$; it is proved in the form
    $L[b_{\omega_\ast,\ell}]\le M^2\delta^{2\ell}/(1-\delta)^2$. -/)]
theorem lem_picard_error1 (ω : Ω) (ℓ : ℕ) (v : V) :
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

/-- **Lemma 4.1**, pointwise part at the query points:
`|b_{ω,ℓ}(v,z) - 𝒢_ω[v](z)| ≤ M δ^ℓ / (1 - δ)` for all `ω`, `ℓ`, `v`, `z`. -/
@[blueprint "lem:picard_error1"
  (statement := /-- The first part of the lemma at the query points:
    $|b_{\omega,\ell}(v,z)-\mathcal G_\omega[v](z)|\le M\delta^\ell/(1-\delta)$ for all
    $v\in U_{0,R}$ and $z\in Q_T$. -/)]
theorem lem_picard_error1_eval (ω : Ω) (ℓ : ℕ) (v : V) (z : Z) :
    |P.b ω ℓ v z - P.solutionEval ω v z| ≤ P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) := by
  /-- The evaluation at a query point is $1$-Lipschitz on $U_M$; apply the estimate in the
  state space. -/
  exact (P.abs_eval_sub_le _ _ z).trans (lem_picard_error1 P ω ℓ v)

/-- **Lemma 4.1**, oracle part for the true parameter:
`L[b_{ω_*,ℓ}] ≤ M² δ^{2ℓ} / (1 - δ)²`. -/
@[blueprint "lem:picard_error1"
  (statement := /-- The oracle part of the lemma for the true parameter:
    $L[b_{\omega_\ast,\ell}]\le M^2\delta^{2\ell}/(1-\delta)^2$. -/)]
theorem lem_picard_error1_risk [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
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
          sqLoss_le_sq (lem_picard_error1_eval P ωstar ℓ p.1 p.2)
    _ = P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) / (1 - (P.δ : ℝ)) ^ 2 := by
        rw [integral_const, probReal_univ, one_smul]
        generalize 1 - (P.δ : ℝ) = d
        ring

/-- **Lemma 4.1**, oracle part: `inf_{b ∈ 𝓑_ℓ} L[b] ≤ M² δ^{2ℓ} / (1 - δ)²`. -/
@[blueprint "lem:picard_error1"
  (statement := /-- The oracle part of the lemma:
    $\inf_{b \in \mathcal B^{\Omega_{\rm eq}}_{\ell}} L[b]\le M^2\delta^{2\ell}/(1-\delta)^2$. -/)]
theorem lem_picard_error1_oracle [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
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
  exact (ciInf_le hbdd ωstar).trans (lem_picard_error1_risk P ν μ ωstar ℓ (hb ωstar) hG)

/-! ### Lemma 4.2 -/

/-- **Lemma 4.2**, pointwise part in the state space:
`‖𝒯_{ω,E(P_m u₀)}^{[ℓ]}[0] - 𝒢_ω[u₀]‖ ≤ M δ^ℓ / (1 - δ) + C_S / (1 - δ) · ‖E(P_m u₀) - u₀‖`. -/
@[blueprint "lem:picard_error2"
  (title := /-- Picard truncation error, finite observations -/)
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

    \emph{Formalization.} The first part holds for every map $E:\mathbb R^m\to U_{0,R}$ and
    every $u_0\in U_{0,R}$. The second part is proved for a fixed $E$, in the form
    $L_m[b_{\omega_\ast,E,\ell}]\le \frac{2M^2\delta^{2\ell}}{(1-\delta)^2}
      +\frac{2C_S^2}{(1-\delta)^2}\mathbb E_{u_0\sim\Pi}\|E(P_m u_0)-u_0\|^2_{L^\infty(D)}$,
    assuming realizability, joint measurability of the model and of the target, and
    integrability of $u_0\mapsto\|E(P_m u_0)-u_0\|^2$; the form with
    $\varepsilon_{\rm rec}^2(m)$ follows for a nonempty class $\mathcal E_m$. -/)]
theorem lem_picard_error2 (ω : Ω) (E : A → V) (obs : V → A) (u₀ : V) (ℓ : ℕ) :
    dist (P.iterate ω ℓ (E (obs u₀))) (P.solution ω u₀) ≤
      P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) +
        (P.CS : ℝ) / (1 - (P.δ : ℝ)) * dist (E (obs u₀)) u₀ := by
  /-- Step 1. Put $\widetilde u_0:=E(P_m u_0)\in U_{0,R}$. By the definition of the
  finite-observation Picard model,
  $b_{\omega,E,\ell}(P_m u_0,\cdot)=\mathcal T_{\omega,\widetilde u_0}^{[\ell]}[0]$, and
  Lemma \ref{lem:picard_error1} with initial data $\widetilde u_0$ gives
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
        add_le_add (lem_picard_error1 P ω ℓ (E (obs u₀))) ((prop_LWP_i P ω).2.2 _ _)

/-- **Lemma 4.2**, pointwise part at the query points. -/
@[blueprint "lem:picard_error2"
  (statement := /-- The first part of the lemma at the query points:
    $|b_{\omega,E,\ell}(P_m u_0,z)-\mathcal G_{\omega}[u_0](z)|
      \le \frac{M\delta^\ell}{1-\delta}+\frac{C_S}{1-\delta}\|E(P_m u_0)-u_0\|_{L^\infty(D)}$
    for all $z\in Q_T$. -/)]
theorem lem_picard_error2_eval (ω : Ω) (E : A → V) (obs : V → A) (u₀ : V) (ℓ : ℕ) (z : Z) :
    |P.bObs ω E ℓ (obs u₀) z - P.solutionEval ω u₀ z| ≤
      P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) +
        (P.CS : ℝ) / (1 - (P.δ : ℝ)) * dist (E (obs u₀)) u₀ := by
  /-- The evaluation at a query point is $1$-Lipschitz on $U_M$; apply the estimate in the
  state space. -/
  exact (P.abs_eval_sub_le _ _ z).trans (lem_picard_error2 P ω E obs u₀ ℓ)

/-- **Lemma 4.2**, oracle part for a fixed reconstruction map `E` and the true parameter:
`L_m[b_{ω_*,E,ℓ}] ≤ 2M² δ^{2ℓ} / (1 - δ)² + 2C_S² / (1 - δ)² · 𝔼 ‖E(P_m u₀) - u₀‖²`. -/
@[blueprint "lem:picard_error2"
  (statement := /-- The oracle part of the lemma for a fixed reconstruction map $E$:
    $L_m[b_{\omega_\ast,E,\ell}]\le \frac{2M^2\delta^{2\ell}}{(1-\delta)^2}
      +\frac{2C_S^2}{(1-\delta)^2}
      \mathbb E_{u_0\sim\Pi}\left[\|E(P_m u_0)-u_0\|_{L^\infty(D)}^2\right]$. -/)]
theorem lem_picard_error2_risk [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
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
    refine (sqLoss_le_sq (lem_picard_error2_eval P ωstar E obs p.1 ℓ p.2)).trans ?_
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

/-- **Lemma 4.2**, oracle part:
`inf_{b ∈ 𝓑_{m,ℓ}} L_m[b] ≤ 2M² δ^{2ℓ} / (1 - δ)² + 2C_S² ε_rec²(m) / (1 - δ)²`. -/
@[blueprint "lem:picard_error2"
  (statement := /-- The oracle part of the lemma:
    $\inf_{b \in \mathcal B^{\Omega_{\rm eq}}_{m,\ell}} L_m(b)
      \le 2M^2\delta^{2\ell}/(1-\delta)^2 + 2C_S^2\varepsilon_{\rm rec}^2(m)/(1-\delta)^2$. -/)]
theorem lem_picard_error2_oracle [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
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
    (lem_picard_error2_risk P ν μ ωstar E.val obs ℓ (hb ωstar E.val E.property) hG
      (hE E.val E.property))

end NeuralOperator
