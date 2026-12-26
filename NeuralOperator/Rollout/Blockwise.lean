import NeuralOperator.Setting.Rollout
import NeuralOperator.ToMathlib.ContractingIterate
import NeuralOperator.Picard.WellPosed

/-!
# Block-wise long-time error propagation (Theorem 6.1)

Theorem module for `thm:blockwise-long-time` (Theorem 6.1 = Theorem E.1 of the paper).

## Statements

* `dist_apply_solution_le`: the one-block estimate
  `‖Γ̂[v] - 𝒢_*[v']‖ ≤ ε + C_S / (1 - δ) ‖v - v'‖` when the local error at `v` is at most `ε`;
* `dist_learnedState_trueState_le`: the state error
  `e_j = ‖v̂_j - v_j‖ ≤ L_ψ ε ∑_{r<j} A_G^r`, with `A_G = L_ψ C_S / (1 - δ)`;
* `dist_rollout_le`: the deterministic bound
  `‖Γ̂[v̂_j] - 𝒢_*[v_j]‖ ≤ ε ∑_{r≤j} A_G^r` for every admissible initial datum;
* `thm_blockwise_long_time`: the bound for the block-wise risk, for every real `ε` that bounds
  the local errors on the rollout states;
* `thm_blockwise_long_time_localError`: the paper's form, with
  `ε = ε_loc^{[κ]} = sup_{v ∈ 𝒱_κ} ‖Γ̂[v] - 𝒢_*[v]‖`, assumed finite.

## Deviations from the paper

* `Γ̂ : U_{0,R} → U_M` is an arbitrary map: defined on all of `U_{0,R}`, with values in `U_M`.
  The theorem is deterministic in `Γ̂` and does not use that it was learned.
* `ε` is any real number with `‖Γ̂[v] - 𝒢_*[v]‖ ≤ ε` for `v ∈ 𝒱_κ(Γ̂)`. In the abstract setting
  the supremum `ε_loc` may be infinite; in the form with `ε_loc` it is assumed finite (on the
  concrete carrier it is at most `2M`).
* `Π(U₀^{[κ]}) ≠ 0` (assumed in the text of the paper) and measurability of `U₀^{[κ]}` are
  hypotheses; without them `Π_κ` is the zero measure, or not concentrated on `U₀^{[κ]}`.
* The integrand of the block-wise risk is assumed almost everywhere strongly measurable for
  `Π_κ ⊗ μ`. It is bounded by `4M²`, so it is then integrable and the risk is a genuine
  expectation. (The inequality would hold without this hypothesis, but only because a
  non-integrable integral is `0`.)
* The exact states are the clipped ones (`PicardSystem.trueState`); on the admissible set they
  are the paper's `v_{j+1} = Φ_*(v_j)` (`PicardSystem.incl_trueState_succ`).
* The realizability `𝒢_* = 𝒢_{ω_*}` is explicit. The hypothesis `L_ψ ≤ 1` is not needed.
* The proof does not use that the clipping does nothing on the exact states: both state
  sequences are defined through `P_R`, which is nonexpansive. Of the rollout states only the
  approximate ones `v̂_j` are used (the local error at the exact states `v_j` is not needed).

The proofs use the continuous dependence on the initial datum (`prop_LWP_i`) and the geometric
recursion `le_pow_mul_add_geom_sum_of_succ_le`.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace NeuralOperator

variable {Ω V U Z E : Type*} [PseudoMetricSpace V] [MetricSpace U] [CompleteSpace U]
  [PseudoMetricSpace E] (P : PicardSystem Ω V U Z) (τ : TerminalTrace V U E) (ωstar : Ω)

/-- The one-block estimate: if the local error of `Γ̂` at `v` is at most `ε`, then
`‖Γ̂[v] - 𝒢_*[v']‖ ≤ ε + C_S / (1 - δ) · ‖v - v'‖` for every `v'` (triangle inequality and the
continuous dependence on the initial datum, `prop_LWP_i`). -/
@[blueprint "lem:no-rollout-one-block"
  (title := /-- One-block estimate -/)
  (statement := /-- Let $L_G:=\frac{C_S}{1-\delta}$. If
    $\|\widehat\Gamma_\ell[v]-\mathcal G_\ast[v]\|_{L^\infty(Q_T)}\le\varepsilon$ for some
    $v\in U_{0,R}$, then for every $v'\in U_{0,R}$,
    \[
      \left\|\widehat\Gamma_\ell[v]-\mathcal G_\ast[v']\right\|_{L^\infty(Q_T)}
      \le\varepsilon+L_G\|v-v'\|_{L^\infty(D)} .
    \] -/)]
theorem dist_apply_solution_le {Γhat : V → U} {ε : ℝ} {v : V}
    (hv : dist (Γhat v) (P.solution ωstar v) ≤ ε) (v' : V) :
    dist (Γhat v) (P.solution ωstar v') ≤ ε + (P.CS : ℝ) / (1 - (P.δ : ℝ)) * dist v v' := by
  /-- Triangle inequality through $\mathcal G_\ast[v]$, and the continuous dependence on
  initial data in Proposition \ref{prop:LWP}:
  $\|\mathcal G_\ast[v]-\mathcal G_\ast[v']\|\le L_G\|v-v'\|$. -/
  exact (dist_triangle _ (P.solution ωstar v) _).trans
    (add_le_add hv ((prop_LWP_i P ωstar).2.2 v v'))

/-- The state error of the rollout: for an admissible initial datum and `j ≤ κ`,
`‖v̂_j - v_j‖ ≤ L_ψ ε ∑_{r<j} A_G^r` with `A_G = L_ψ C_S / (1 - δ)`. -/
@[blueprint "lem:no-rollout-state-error"
  (title := /-- State error of the rollout -/)
  (statement := /-- Let $A_G:=L_\psi\frac{C_S}{1-\delta}$ and let $\varepsilon$ bound the local
    errors $\|\widehat\Gamma_\ell[v]-\mathcal G_\ast[v]\|_{L^\infty(Q_T)}$,
    $v\in\mathcal V_\kappa(\widehat\Gamma_\ell)$. Then for $u_0\in U_0^{[\kappa]}$ the state
    error $e_j:=\|\widehat v_j-v_j\|_{L^\infty(D)}$ satisfies $e_0=0$,
    $e_{j+1}\le L_\psi\varepsilon+A_Ge_j$, and hence
    $e_j\le L_\psi\varepsilon\sum_{r=0}^{j-1}A_G^r$ for $j=0,\ldots,\kappa$. -/)]
theorem dist_learnedState_trueState_le {U₀ : Set V} {κ : ℕ} {Γhat : V → U} {ε : ℝ}
    (hε : ∀ v ∈ P.rolloutStates τ ωstar U₀ κ Γhat, dist (Γhat v) (P.solution ωstar v) ≤ ε)
    {u₀ : V} (hu₀ : u₀ ∈ P.admissibleSet τ ωstar U₀ κ) {j : ℕ} (hj : j ≤ κ) :
    dist (PicardSystem.learnedState τ Γhat j u₀) (P.trueState τ ωstar j u₀) ≤
      (∑ r ∈ Finset.range j, ((τ.Lψ : ℝ) * ((P.CS : ℝ) / (1 - (P.δ : ℝ)))) ^ r) *
        ((τ.Lψ : ℝ) * ε) := by
  /-- Step 1 (recursion). Write $L_G:=\frac{C_S}{1-\delta}$, $A_G:=L_\psi L_G$. Since
  $\mathcal P_R$ is nonexpansive and $\psi$ is $L_\psi$-Lipschitz,
  $e_{j+1}=\|\mathcal P_R\psi(\widehat\Gamma_\ell[\widehat v_j])
    -\mathcal P_R\psi(\mathcal G_\ast[v_j])\|
    \le L_\psi\|\widehat\Gamma_\ell[\widehat v_j]-\mathcal G_\ast[v_j]\|$
  (the exact states are $v_{j+1}=\mathcal P_R\Phi_\ast(v_j)$ by definition, which is
  $\Phi_\ast(v_j)$ on the admissible set). Adding and subtracting
  $\mathcal G_\ast[\widehat v_j]$, the first term is at most $\varepsilon$ because
  $\widehat v_j\in\mathcal V_\kappa(\widehat\Gamma_\ell)$, and the second is at most $L_Ge_j$
  by the continuous dependence on initial data in Proposition \ref{prop:LWP}. Hence
  $e_{j+1}\le L_\psi\varepsilon+A_Ge_j$ for $j<\kappa$. -/
  have hδ : (0 : ℝ) < 1 - (P.δ : ℝ) := sub_pos.2 (by exact_mod_cast P.δ_lt_one)
  have ha : (0 : ℝ) ≤ (τ.Lψ : ℝ) * ((P.CS : ℝ) / (1 - (P.δ : ℝ))) :=
    mul_nonneg τ.Lψ.coe_nonneg (div_nonneg P.CS.coe_nonneg hδ.le)
  have hrec : ∀ i < κ,
      dist (PicardSystem.learnedState τ Γhat (i + 1) u₀) (P.trueState τ ωstar (i + 1) u₀) ≤
        (τ.Lψ : ℝ) * ((P.CS : ℝ) / (1 - (P.δ : ℝ))) *
            dist (PicardSystem.learnedState τ Γhat i u₀) (P.trueState τ ωstar i u₀) +
          (τ.Lψ : ℝ) * ε := by
    intro i hi
    have hmem : PicardSystem.learnedState τ Γhat i u₀ ∈ P.rolloutStates τ ωstar U₀ κ Γhat :=
      ⟨u₀, hu₀, i, hi.le, Or.inr rfl⟩
    rw [PicardSystem.learnedState_succ, PicardSystem.trueState_succ,
      PicardSystem.trueTransition]
    calc dist (τ.clip (τ.ψ (Γhat (PicardSystem.learnedState τ Γhat i u₀))))
          (τ.clip (τ.ψ (P.solution ωstar (P.trueState τ ωstar i u₀))))
        ≤ dist (τ.ψ (Γhat (PicardSystem.learnedState τ Γhat i u₀)))
            (τ.ψ (P.solution ωstar (P.trueState τ ωstar i u₀))) := by
          simpa using τ.lipschitz_clip.dist_le_mul
            (τ.ψ (Γhat (PicardSystem.learnedState τ Γhat i u₀)))
            (τ.ψ (P.solution ωstar (P.trueState τ ωstar i u₀)))
      _ ≤ (τ.Lψ : ℝ) * dist (Γhat (PicardSystem.learnedState τ Γhat i u₀))
            (P.solution ωstar (P.trueState τ ωstar i u₀)) := τ.lipschitz_ψ.dist_le_mul _ _
      _ ≤ (τ.Lψ : ℝ) * (ε + (P.CS : ℝ) / (1 - (P.δ : ℝ)) *
            dist (PicardSystem.learnedState τ Γhat i u₀) (P.trueState τ ωstar i u₀)) :=
          mul_le_mul_of_nonneg_left (dist_apply_solution_le P ωstar (hε _ hmem) _)
            τ.Lψ.coe_nonneg
      _ = _ := by ring
  /-- Step 2. $e_0=0$, and the geometric recursion gives
  $e_j\le L_\psi\varepsilon\sum_{r=0}^{j-1}A_G^r$ for $j\le\kappa$. -/
  have h := le_pow_mul_add_geom_sum_of_succ_le
    (e := fun i => dist (PicardSystem.learnedState τ Γhat i u₀) (P.trueState τ ωstar i u₀))
    ha hrec hj
  simp only [PicardSystem.learnedState_zero, PicardSystem.trueState_zero, dist_self, mul_zero,
    zero_add] at h
  exact h

/-- The deterministic bound of Theorem 6.1: for an admissible initial datum and `j ≤ κ`,
`‖Γ̂[v̂_j] - 𝒢_*[v_j]‖ ≤ ε ∑_{r≤j} A_G^r`. -/
@[blueprint "lem:no-rollout-pointwise"
  (title := /-- Prediction error on a block -/)
  (statement := /-- Under the same hypotheses, for $u_0\in U_0^{[\kappa]}$ and
    $j=0,\ldots,\kappa$,
    \[
      \left\|\widehat\Gamma_\ell[\widehat v_j]-\mathcal G_\ast[v_j]\right\|_{L^\infty(Q_T)}
      \le\varepsilon\sum_{r=0}^{j}A_G^r .
    \] -/)]
theorem dist_rollout_le {U₀ : Set V} {κ : ℕ} {Γhat : V → U} {ε : ℝ}
    (hε : ∀ v ∈ P.rolloutStates τ ωstar U₀ κ Γhat, dist (Γhat v) (P.solution ωstar v) ≤ ε)
    {u₀ : V} (hu₀ : u₀ ∈ P.admissibleSet τ ωstar U₀ κ) {j : ℕ} (hj : j ≤ κ) :
    dist (Γhat (PicardSystem.learnedState τ Γhat j u₀))
        (P.solution ωstar (P.trueState τ ωstar j u₀)) ≤
      (∑ r ∈ Finset.range (j + 1), ((τ.Lψ : ℝ) * ((P.CS : ℝ) / (1 - (P.δ : ℝ)))) ^ r) * ε := by
  /-- By the triangle inequality, the local error bound at $\widehat v_j$ and the continuous
  dependence on initial data,
  $\|\widehat\Gamma_\ell[\widehat v_j]-\mathcal G_\ast[v_j]\|\le\varepsilon+L_Ge_j
    \le\varepsilon+L_GL_\psi\varepsilon\sum_{r=0}^{j-1}A_G^r
    =\varepsilon\bigl(1+A_G\sum_{r=0}^{j-1}A_G^r\bigr)=\varepsilon\sum_{r=0}^{j}A_G^r$. -/
  have hδ : (0 : ℝ) < 1 - (P.δ : ℝ) := sub_pos.2 (by exact_mod_cast P.δ_lt_one)
  have hLG : (0 : ℝ) ≤ (P.CS : ℝ) / (1 - (P.δ : ℝ)) := div_nonneg P.CS.coe_nonneg hδ.le
  have hmem : PicardSystem.learnedState τ Γhat j u₀ ∈ P.rolloutStates τ ωstar U₀ κ Γhat :=
    ⟨u₀, hu₀, j, hj, Or.inr rfl⟩
  have h1 := dist_apply_solution_le P ωstar (hε _ hmem) (P.trueState τ ωstar j u₀)
  have h2 := dist_learnedState_trueState_le P τ ωstar hε hu₀ hj
  rw [geom_sum_succ]
  calc dist (Γhat (PicardSystem.learnedState τ Γhat j u₀))
        (P.solution ωstar (P.trueState τ ωstar j u₀))
      ≤ ε + (P.CS : ℝ) / (1 - (P.δ : ℝ)) *
          dist (PicardSystem.learnedState τ Γhat j u₀) (P.trueState τ ωstar j u₀) := h1
    _ ≤ ε + (P.CS : ℝ) / (1 - (P.δ : ℝ)) *
          ((∑ r ∈ Finset.range j, ((τ.Lψ : ℝ) * ((P.CS : ℝ) / (1 - (P.δ : ℝ)))) ^ r) *
            ((τ.Lψ : ℝ) * ε)) := by gcongr
    _ = _ := by ring

/-- **Theorem 6.1 (block-wise long-time error propagation)**, for an arbitrary upper bound `ε`
of the local errors on the rollout states:
`L_j^block[Γ̂] ≤ (∑_{r=0}^{j} (L_ψ C_S / (1 - δ))^r)² ε²` for `j < κ`. -/
@[blueprint "thm:blockwise-long-time"
  (title := /-- Block-wise long-time error propagation -/)
  (statement := /-- Suppose that Assumption~\ref{ass:contraction} holds. Then, for every
    $j=0,\ldots,\kappa-1$,
    \[
      L_j^{\rm block}[\widehat\Gamma_\ell]\le
      \left(\sum_{r=0}^{j}\left(L_\psi\frac{C_S}{1-\delta}\right)^r\right)^2
      \left(\varepsilon_{\mathrm{loc},\ell}^{[\kappa]}\right)^2 .
    \]

    \emph{Formalization.} $\widehat\Gamma_\ell$ is any map $U_{0,R}\to U_M$;
    $\mathcal G_\ast=\mathcal G_{\omega_\ast}$ with $\omega_\ast\in\Omega_{\rm eq}$;
    $U_0^{[\kappa]}$ is measurable with $\Pi(U_0^{[\kappa]})>0$; the integrand of
    $L_j^{\rm block}$ is measurable. The bound is proved for every real $\varepsilon$ with
    $\|\widehat\Gamma_\ell[v]-\mathcal G_\ast[v]\|_{L^\infty(Q_T)}\le\varepsilon$ on
    $\mathcal V_\kappa(\widehat\Gamma_\ell)$, and for
    $\varepsilon=\varepsilon_{\mathrm{loc},\ell}^{[\kappa]}$ when this supremum is finite. -/)]
theorem thm_blockwise_long_time [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ] (U₀ : Set V) (κ : ℕ)
    (Γhat : V → U)
    (hadm : MeasurableSet (P.admissibleSet τ ωstar U₀ κ))
    (hpos : ν (P.admissibleSet τ ωstar U₀ κ) ≠ 0)
    {ε : ℝ}
    (hε : ∀ v ∈ P.rolloutStates τ ωstar U₀ κ Γhat, dist (Γhat v) (P.solution ωstar v) ≤ ε)
    {j : ℕ} (hj : j < κ)
    (hmeas : AEStronglyMeasurable
      (fun p : V × Z => sqLoss (P.eval (Γhat (PicardSystem.learnedState τ Γhat j p.1)) p.2)
        (P.eval (P.solution ωstar (P.trueState τ ωstar j p.1)) p.2))
      ((P.condLaw τ ωstar ν U₀ κ).prod μ)) :
    P.blockRisk τ ωstar ν μ U₀ κ Γhat j ≤
      (∑ r ∈ Finset.range (j + 1), ((τ.Lψ : ℝ) * ((P.CS : ℝ) / (1 - (P.δ : ℝ)))) ^ r) ^ 2 *
        ε ^ 2 := by
  /-- Step 1. For every $u_0\in U_0^{[\kappa]}$ and every $z\in Q_T$, the deterministic bound
  and the $1$-Lipschitz evaluation give
  $\left|\widehat\Gamma_\ell[\widehat v_j](z)-\mathcal G_\ast[v_j](z)\right|^2
    \le\left(\sum_{r=0}^{j}A_G^r\right)^2\varepsilon^2$. -/
  have hbound : ∀ u₀ ∈ P.admissibleSet τ ωstar U₀ κ, ∀ z : Z,
      sqLoss (P.eval (Γhat (PicardSystem.learnedState τ Γhat j u₀)) z)
          (P.eval (P.solution ωstar (P.trueState τ ωstar j u₀)) z) ≤
        (∑ r ∈ Finset.range (j + 1), ((τ.Lψ : ℝ) * ((P.CS : ℝ) / (1 - (P.δ : ℝ)))) ^ r) ^ 2 *
          ε ^ 2 := by
    intro u₀ hu₀ z
    have h1 := dist_rollout_le P τ ωstar hε hu₀ hj.le
    have h2 : |P.eval (Γhat (PicardSystem.learnedState τ Γhat j u₀)) z -
          P.eval (P.solution ωstar (P.trueState τ ωstar j u₀)) z| ≤
        dist (Γhat (PicardSystem.learnedState τ Γhat j u₀))
          (P.solution ωstar (P.trueState τ ωstar j u₀)) := by
      simpa [Real.dist_eq] using (P.eval_lipschitz z).dist_le_mul
        (Γhat (PicardSystem.learnedState τ Γhat j u₀))
        (P.solution ωstar (P.trueState τ ωstar j u₀))
    rw [sqLoss, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h2.trans h1) 2
  /-- Step 2. $\Pi_\kappa$ is a probability measure concentrated on the measurable set
  $U_0^{[\kappa]}$ (because $\Pi(U_0^{[\kappa]})>0$), so the bound holds
  $\Pi_\kappa\otimes\mu$-almost everywhere; the integrand is measurable and bounded, hence
  integrable, and the expectation with respect to $u_0\sim\Pi_\kappa$ and $z\sim\mu$ of the
  constant on the right-hand side is the constant. -/
  have : IsProbabilityMeasure (P.condLaw τ ωstar ν U₀ κ) :=
    ProbabilityTheory.cond_isProbabilityMeasure hpos
  have hae : ∀ᵐ p ∂((P.condLaw τ ωstar ν U₀ κ).prod μ),
      sqLoss (P.eval (Γhat (PicardSystem.learnedState τ Γhat j p.1)) p.2)
          (P.eval (P.solution ωstar (P.trueState τ ωstar j p.1)) p.2) ≤
        (∑ r ∈ Finset.range (j + 1), ((τ.Lψ : ℝ) * ((P.CS : ℝ) / (1 - (P.δ : ℝ)))) ^ r) ^ 2 *
          ε ^ 2 := by
    have hmem : ∀ᵐ u₀ ∂(P.condLaw τ ωstar ν U₀ κ), u₀ ∈ P.admissibleSet τ ωstar U₀ κ :=
      ProbabilityTheory.ae_cond_mem hadm
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmem] with p hp
    exact hbound p.1 hp p.2
  have hint : Integrable
      (fun p : V × Z => sqLoss (P.eval (Γhat (PicardSystem.learnedState τ Γhat j p.1)) p.2)
        (P.eval (P.solution ωstar (P.trueState τ ωstar j p.1)) p.2))
      ((P.condLaw τ ωstar ν U₀ κ).prod μ) :=
    Integrable.of_bound hmeas _ (hae.mono fun p hp => by
      rwa [Real.norm_of_nonneg (sqLoss_nonneg _ _)])
  calc P.blockRisk τ ωstar ν μ U₀ κ Γhat j
      ≤ ∫ _ : V × Z,
          (∑ r ∈ Finset.range (j + 1), ((τ.Lψ : ℝ) * ((P.CS : ℝ) / (1 - (P.δ : ℝ)))) ^ r) ^ 2 *
            ε ^ 2 ∂((P.condLaw τ ωstar ν U₀ κ).prod μ) :=
        integral_mono_ae hint (integrable_const _) hae
    _ = _ := by simp

/-- **Theorem 6.1** in the paper's form, with the rollout-relevant local error
`ε_loc^{[κ]} = sup_{v ∈ 𝒱_κ(Γ̂)} ‖Γ̂[v] - 𝒢_*[v]‖`, assumed finite. -/
@[blueprint "thm:blockwise-long-time"
  (statement := /-- The theorem with
    $\varepsilon=\varepsilon_{\mathrm{loc},\ell}^{[\kappa]}<\infty$. -/)]
theorem thm_blockwise_long_time_localError [MeasurableSpace V] [MeasurableSpace Z]
    (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ]
    (U₀ : Set V) (κ : ℕ) (Γhat : V → U)
    (hadm : MeasurableSet (P.admissibleSet τ ωstar U₀ κ))
    (hpos : ν (P.admissibleSet τ ωstar U₀ κ) ≠ 0)
    (hfin : P.localError τ ωstar U₀ κ Γhat ≠ ⊤)
    {j : ℕ} (hj : j < κ)
    (hmeas : AEStronglyMeasurable
      (fun p : V × Z => sqLoss (P.eval (Γhat (PicardSystem.learnedState τ Γhat j p.1)) p.2)
        (P.eval (P.solution ωstar (P.trueState τ ωstar j p.1)) p.2))
      ((P.condLaw τ ωstar ν U₀ κ).prod μ)) :
    P.blockRisk τ ωstar ν μ U₀ κ Γhat j ≤
      (∑ r ∈ Finset.range (j + 1), ((τ.Lψ : ℝ) * ((P.CS : ℝ) / (1 - (P.δ : ℝ)))) ^ r) ^ 2 *
        (P.localError τ ωstar U₀ κ Γhat).toReal ^ 2 := by
  /-- Since $\varepsilon_{\mathrm{loc},\ell}^{[\kappa]}<\infty$, it is a real upper bound of the
  local errors on $\mathcal V_\kappa(\widehat\Gamma_\ell)$; apply the theorem with
  $\varepsilon=\varepsilon_{\mathrm{loc},\ell}^{[\kappa]}$. -/
  refine thm_blockwise_long_time P τ ωstar ν μ U₀ κ Γhat hadm hpos (fun v hv => ?_) hj hmeas
  rw [dist_edist]
  exact ENNReal.toReal_mono hfin (P.edist_le_localError τ ωstar hv)

end NeuralOperator
