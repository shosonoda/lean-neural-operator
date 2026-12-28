/-
Comparator solution: the statements of `comparator/Challenge.lean`, verbatim, each proved by
the corresponding theorem of the libraries `NeuralOperator` (first paper) and `LongTime`
(second manuscript); see `comparator/README.md` for the mapping. Every proof is the
application of the library theorem to the explicit binders of the statement, in order: there
is no mathematics in this file.
-/
import Mathlib
import NeuralOperator
import LongTime

/-!
## First paper (library `NeuralOperator`)

"Generalization Error Bounds for Picard-Type Operator Learning in Nonlinear Parabolic PDEs".
The labels and the numbers are those of the final camera-ready version; a "blueprint label"
is a label of the blueprint of the formalization that the paper does not have.
-/

namespace NeuralOperator.Challenge

/-! ### `NeuralOperator/Picard/WellPosed.lean` -/

section WellPosed

open Filter Topology
open scoped NNReal

variable {Ω V U Z : Type*} [PseudoMetricSpace V] [MetricSpace U] [CompleteSpace U]
  (P : PicardSystem Ω V U Z)

/-- `prop:LWP` (Proposition 3.2 (i), local well-posedness): existence, uniqueness and Lipschitz
dependence on the initial datum of the solution operator. Mirrors `NeuralOperator.prop_LWP_i`. -/
theorem prop_LWP_i (ω : Ω) :
    (∀ v, P.T ω v (P.solution ω v) = P.solution ω v) ∧
    (∀ v u, P.T ω v u = u → u = P.solution ω v) ∧
    ∀ v v', dist (P.solution ω v) (P.solution ω v') ≤
      (P.CS : ℝ) / (1 - (P.δ : ℝ)) * dist v v' :=
  NeuralOperator.prop_LWP_i P ω

/-- `prop:LWP` (Proposition 3.2 (ii), local well-posedness): convergence of the Picard iteration and
its rate. Mirrors `NeuralOperator.prop_LWP_ii`. -/
theorem prop_LWP_ii (ω : Ω) (v : V) :
    Tendsto (fun ℓ => P.iterate ω ℓ v) atTop (𝓝 (P.solution ω v)) ∧
    ∀ ℓ, dist (P.iterate ω ℓ v) (P.solution ω v) ≤
      (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) * dist (P.iterate ω 1 v) P.base :=
  NeuralOperator.prop_LWP_ii P ω v

end WellPosed

/-! ### `NeuralOperator/Picard/Truncation.lean` -/

section Truncation

open MeasureTheory
open scoped NNReal ENNReal

variable {Ω V U Z A : Type*} [PseudoMetricSpace V] [MetricSpace U] [CompleteSpace U]
  (P : PicardSystem Ω V U Z)

/-- `lem:picard_error1` (Lemma 4.1, Picard truncation error), the pointwise part in the state space:
`d(𝒯_{ω,v}^{[ℓ]}[0], 𝒢_ω[v]) ≤ M δ^ℓ`, for a solution within distance `M` of the base point of the
iteration (hypothesis `hsol`: `d(𝒢_ω[v], 0) ≤ M`, where `0` is `P.base`; in the paper `U_M` is the
closed ball of radius `M` about `0`). Mirrors `NeuralOperator.lem_picard_error1`. -/
theorem lem_picard_error1 (ω : Ω) (ℓ : ℕ) (v : V)
    (hsol : dist (P.solution ω v) P.base ≤ P.M) :
    dist (P.iterate ω ℓ v) (P.solution ω v) ≤ P.M * (P.δ : ℝ) ^ ℓ :=
  NeuralOperator.lem_picard_error1 P ω ℓ v hsol

/-- `lem:picard_error1` (Lemma 4.1, Picard truncation error), the pointwise part at the query
points: `|b_{ω,ℓ}(v, z) - 𝒢_ω[v](z)| ≤ M δ^ℓ`, under the hypothesis `hsol` of `lem_picard_error1`.
Mirrors `NeuralOperator.lem_picard_error1_eval`. -/
theorem lem_picard_error1_eval (ω : Ω) (ℓ : ℕ) (v : V) (z : Z)
    (hsol : dist (P.solution ω v) P.base ≤ P.M) :
    |P.b ω ℓ v z - P.solutionEval ω v z| ≤ P.M * (P.δ : ℝ) ^ ℓ :=
  NeuralOperator.lem_picard_error1_eval P ω ℓ v z hsol

/-- `lem:picard_error1` (Lemma 4.1, Picard truncation error), the oracle part for the true
parameter: `L[b_{ω_*,ℓ}] ≤ M² δ^{2ℓ}`, if `d(𝒢_{ω_*}[v], 0) ≤ M` for all `v` (hypothesis `hsol`).
Mirrors `NeuralOperator.lem_picard_error1_risk`. -/
theorem lem_picard_error1_risk [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ] (ωstar : Ω) (ℓ : ℕ)
    (hb : Measurable (Function.uncurry (P.b ωstar ℓ)))
    (hG : Measurable (Function.uncurry (P.solutionEval ωstar)))
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M) :
    risk ν μ (P.solutionEval ωstar) (P.b ωstar ℓ) ≤ P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) :=
  NeuralOperator.lem_picard_error1_risk P ν μ ωstar ℓ hb hG hsol

/-- `lem:picard_error1` (Lemma 4.1, Picard truncation error), the oracle part: `inf_{b ∈ 𝓑_ℓ} L[b] ≤
M² δ^{2ℓ}`, if `d(𝒢_{ω_*}[v], 0) ≤ M` for all `v` (hypothesis `hsol`). Mirrors
`NeuralOperator.lem_picard_error1_oracle`. -/
theorem lem_picard_error1_oracle [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ] (ωstar : Ω) (ℓ : ℕ)
    (hb : ∀ ω, Measurable (Function.uncurry (P.b ω ℓ)))
    (hG : Measurable (Function.uncurry (P.solutionEval ωstar)))
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M) :
    ⨅ ω, risk ν μ (P.solutionEval ωstar) (P.b ω ℓ) ≤ P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) :=
  NeuralOperator.lem_picard_error1_oracle P ν μ ωstar ℓ hb hG hsol

/-- `lem:picard_error2` (Lemma 4.2, Picard truncation error, finite observations), the pointwise
part in the state space: the iterate started from the reconstruction `E(P_m u₀)` is within `M δ^ℓ +
C_S/(1-δ) · d(E(P_m u₀), u₀)` of `𝒢_ω[u₀]`, if `d(𝒢_ω[u₀], 0) ≤ M` (hypothesis `hsol`). Mirrors
`NeuralOperator.lem_picard_error2`. -/
theorem lem_picard_error2 (ω : Ω) (E : A → V) (obs : V → A) (u₀ : V) (ℓ : ℕ)
    (hsol : dist (P.solution ω u₀) P.base ≤ P.M) :
    dist (P.iterate ω ℓ (E (obs u₀))) (P.solution ω u₀) ≤
      P.M * (P.δ : ℝ) ^ ℓ + (P.CS : ℝ) / (1 - (P.δ : ℝ)) * dist (E (obs u₀)) u₀ :=
  NeuralOperator.lem_picard_error2 P ω E obs u₀ ℓ hsol

/-- `lem:picard_error2` (Lemma 4.2, Picard truncation error, finite observations), the pointwise
part at the query points, with the bound `M δ^ℓ + C_S/(1-δ) · d(E(P_m u₀), u₀)` and the hypothesis
`hsol` of `lem_picard_error2`. Mirrors `NeuralOperator.lem_picard_error2_eval`. -/
theorem lem_picard_error2_eval (ω : Ω) (E : A → V) (obs : V → A) (u₀ : V) (ℓ : ℕ) (z : Z)
    (hsol : dist (P.solution ω u₀) P.base ≤ P.M) :
    |P.bObs ω E ℓ (obs u₀) z - P.solutionEval ω u₀ z| ≤
      P.M * (P.δ : ℝ) ^ ℓ + (P.CS : ℝ) / (1 - (P.δ : ℝ)) * dist (E (obs u₀)) u₀ :=
  NeuralOperator.lem_picard_error2_eval P ω E obs u₀ ℓ z hsol

/-- `lem:picard_error2` (Lemma 4.2, Picard truncation error, finite observations), the oracle part
for a fixed reconstruction map `E` and the true parameter: the risk is at most `2M² δ^{2ℓ} +
2C_S²/(1-δ)² · 𝔼 d(E(P_m u₀), u₀)²`, if `d(𝒢_{ω_*}[v], 0) ≤ M` for all `v` (hypothesis `hsol`).
Mirrors `NeuralOperator.lem_picard_error2_risk`. -/
theorem lem_picard_error2_risk [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ] (ωstar : Ω) (E : A → V)
    (obs : V → A) (ℓ : ℕ)
    (hb : Measurable (Function.uncurry (lift obs (P.bObs ωstar E ℓ))))
    (hG : Measurable (Function.uncurry (P.solutionEval ωstar)))
    (hE : Integrable (fun v => dist (E (obs v)) v ^ 2) ν)
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M) :
    riskObs ν μ obs (P.solutionEval ωstar) (P.bObs ωstar E ℓ) ≤
      2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
        2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSq ν obs E :=
  NeuralOperator.lem_picard_error2_risk P ν μ ωstar E obs ℓ hb hG hE hsol

/-- `lem:picard_error2` (Lemma 4.2, Picard truncation error, finite observations), the oracle part:
the infimum of the risk over the class is at most `2M² δ^{2ℓ} + 2C_S²/(1-δ)² · ε_rec²(m)`, if
`d(𝒢_{ω_*}[v], 0) ≤ M` for all `v` (hypothesis `hsol`). Mirrors
`NeuralOperator.lem_picard_error2_oracle`. -/
theorem lem_picard_error2_oracle [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ] (ωstar : Ω)
    (𝓔 : Set (A → V)) (h𝓔 : 𝓔.Nonempty) (obs : V → A) (ℓ : ℕ)
    (hb : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG : Measurable (Function.uncurry (P.solutionEval ωstar)))
    (hE : ∀ E ∈ 𝓔, Integrable (fun v => dist (E (obs v)) v ^ 2) ν)
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M) :
    ⨅ i : Ω × 𝓔, riskObs ν μ obs (P.solutionEval ωstar) (P.bObs i.1 i.2.val ℓ) ≤
      2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
        2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSqInf ν obs 𝓔 :=
  NeuralOperator.lem_picard_error2_oracle P ν μ ωstar 𝓔 h𝓔 obs ℓ hb hG hE hsol

end Truncation

/-! ### `NeuralOperator/Generalization/UniformDeviation.lean` -/

section UniformDeviation

open MeasureTheory
open scoped NNReal ENNReal

/-- `rem:uniform-deviation` (Remark D.1, uniform deviation estimate), with explicit constants.
Mirrors `NeuralOperator.rem_uniform_deviation`. -/
theorem rem_uniform_deviation {W 𝒳 Z ι : Type*} [MeasurableSpace W] [MeasurableSpace Z]
    (ν : Measure W) [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ]
    {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {M : ℝ}
    (inp : W → 𝒳) (y : W → Z → ℝ) (b : ι → 𝒳 → Z → ℝ)
    (hy : ∀ w z, |y w z| ≤ M) (hb : ∀ i a z, |b i a z| ≤ M)
    (hy_meas : Measurable (Function.uncurry y))
    (hb_meas : ∀ i, Measurable (Function.uncurry (lift inp (b i))))
    (hsep : IsSupSeparable b)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q W Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ i,
        |riskObs ν μ inp y (b i) - empRiskObs inp y (b i) S| ≤
          16 * M * empRademacher b (S.mapInput inp) +
            12 * M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) :=
  NeuralOperator.rem_uniform_deviation ν μ hn hq inp y b hy hb hy_meas hb_meas hsep hζ hζ1

/-- `rem:uniform-deviation` (Remark D.1), in the form of the paper: the deviation term is `C M²
√(log(2/ζ)/n)` with `C = 16`. Mirrors `NeuralOperator.rem_uniform_deviation_paper`. -/
theorem rem_uniform_deviation_paper {W 𝒳 Z ι : Type*} [MeasurableSpace W] [MeasurableSpace Z]
    (ν : Measure W) [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ]
    {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {M : ℝ}
    (inp : W → 𝒳) (y : W → Z → ℝ) (b : ι → 𝒳 → Z → ℝ)
    (hy : ∀ w z, |y w z| ≤ M) (hb : ∀ i a z, |b i a z| ≤ M)
    (hy_meas : Measurable (Function.uncurry y))
    (hb_meas : ∀ i, Measurable (Function.uncurry (lift inp (b i))))
    (hsep : IsSupSeparable b)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q W Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ i,
        |riskObs ν μ inp y (b i) - empRiskObs inp y (b i) S| ≤
          16 * M * empRademacher b (S.mapInput inp) +
            16 * M ^ 2 * √(Real.log (2 / ζ) / n) :=
  NeuralOperator.rem_uniform_deviation_paper ν μ hn hq inp y b hy hb hy_meas hb_meas hsep hζ hζ1

end UniformDeviation

/-! ### `NeuralOperator/Generalization/Main.lean`, section `Picard` -/

section Generalization

open MeasureTheory
open scoped NNReal ENNReal

variable {Ω V U Z : Type*} [PseudoMetricSpace V] [MetricSpace U] [CompleteSpace U]
  (P : PicardSystem Ω V U Z) [MeasurableSpace V] [MeasurableSpace Z]

/-- `thm:generalization` (Theorem 5.1, generalization error bound), part (i) alone (full
information; blueprint label `thm:generalization-i`), on its own event and with explicit constants:
`16 M` times the empirical Rademacher complexity and `16 M² √(log(4/ζ)/(2n))`. The event is a
measurable set of samples of probability at least `1 - ζ`; the implementation maps are quantified
after it, and the bound holds for every `η`-approximate empirical risk minimizer, with the
additional term `η`. The target satisfies `hsol` (see `lem_picard_error1_risk`). Mirrors
`NeuralOperator.thm_generalization_i`. -/
theorem thm_generalization_i (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (ωstar : Ω) (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, Measurable (Function.uncurry (P.b ω ℓ)))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    [TopologicalSpace.SeparableSpace P.Param]
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ embed : Ω → V → Z → ℝ, (∀ ω v z, |embed ω v z| ≤ P.M) →
        (∀ ω, Measurable (Function.uncurry (embed ω))) →
        ∀ (η : ℝ) (ωhat : Ω),
        IsApproxERM (P.solutionEval ωstar) (fun ω => P.b ω ℓ) S η ωhat →
        risk ν μ (P.solutionEval ωstar) (embed ωhat) ≤
          implError ν μ (P.solutionEval ωstar) (fun ω => P.b ω ℓ) embed +
            P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
            16 * P.M * empRademacher (fun ω => P.b ω ℓ) S +
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η :=
  NeuralOperator.thm_generalization_i P ν μ ωstar ℓ hn hq hb_meas hG_meas hsol hζ hζ1

variable {A : Type*}

/-- `thm:generalization` (Theorem 5.1), part (ii) alone (finite observations), with the
reconstruction error of one fixed comparison map `E₀` of the class in the place of `ε_rec²(m)`
(blueprint label `thm:generalization-ii-fixed`), on its own event and with explicit constants: `16
M` times the empirical Rademacher complexity and `16 M² √(log(4/ζ)/(2n))`. The event is a measurable
set of samples of probability at least `1 - ζ`; the implementation maps are quantified after it, and
the bound holds for every `η`-approximate empirical risk minimizer, with the additional term `η`.
Mirrors `NeuralOperator.thm_generalization_ii`. -/
theorem thm_generalization_ii (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω) (ℓ : ℕ) {n q : ℕ}
    (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    [TopologicalSpace.SeparableSpace P.Param] (h𝓔 : IsUniformlySeparable 𝓔)
    (E₀ : A → V) (hE₀ : E₀ ∈ 𝓔) (hE₀_int : Integrable (fun v => dist (E₀ (obs v)) v ^ 2) ν)
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ embed : Ω × 𝓔 → A → Z → ℝ, (∀ i a z, |embed i a z| ≤ P.M) →
        (∀ i, Measurable (Function.uncurry (lift obs (embed i)))) →
        ∀ (η : ℝ) (ihat : Ω × 𝓔),
        IsApproxERM (P.solutionEval ωstar)
          (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val ℓ)) S η ihat →
        riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
          implErrorObs ν μ obs (P.solutionEval ωstar)
              (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
            2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
            2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSq ν obs E₀ +
            16 * P.M * empRademacher (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ)
              (S.mapInput obs) +
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η :=
  NeuralOperator.thm_generalization_ii P ν μ obs 𝓔 ωstar ℓ hn hq hb_meas hG_meas h𝓔 E₀ hE₀ hE₀_int
    hsol hζ hζ1

/-- `thm:generalization` (Theorem 5.1), part (ii) alone (finite observations) with `ε_rec²(m)`
(blueprint label `thm:generalization-ii`), on its own event and with explicit constants: `16 M`
times the empirical Rademacher complexity and `16 M² √(log(4/ζ)/(2n))`. The event is a measurable
set of samples of probability at least `1 - ζ`; the implementation maps are quantified after it, and
the bound holds for every `η`-approximate empirical risk minimizer, with the additional term `η`.
Mirrors `NeuralOperator.thm_generalization_ii_rec`. -/
theorem thm_generalization_ii_rec (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω) (ℓ : ℕ) {n q : ℕ}
    (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    [TopologicalSpace.SeparableSpace P.Param] (h𝓔 : IsUniformlySeparable 𝓔)
    (h𝓔_ne : 𝓔.Nonempty) (h𝓔_int : ∀ E ∈ 𝓔, Integrable (fun v => dist (E (obs v)) v ^ 2) ν)
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ embed : Ω × 𝓔 → A → Z → ℝ, (∀ i a z, |embed i a z| ≤ P.M) →
        (∀ i, Measurable (Function.uncurry (lift obs (embed i)))) →
        ∀ (η : ℝ) (ihat : Ω × 𝓔),
        IsApproxERM (P.solutionEval ωstar)
          (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val ℓ)) S η ihat →
        riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
          implErrorObs ν μ obs (P.solutionEval ωstar)
              (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
            2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
            2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSqInf ν obs 𝓔 +
            16 * P.M * empRademacher (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ)
              (S.mapInput obs) +
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η :=
  NeuralOperator.thm_generalization_ii_rec P ν μ obs 𝓔 ωstar ℓ hn hq hb_meas hG_meas h𝓔 h𝓔_ne
    h𝓔_int hsol hζ hζ1

/-- `thm:generalization` (Theorem 5.1), part (i) alone, on its own event, with one constant `C = 16`
and the confidence term `√(log(2/ζ)/n)` (blueprint label `thm:generalization-paper-i`). The event is
a measurable set of samples of probability at least `1 - ζ`; the implementation maps are quantified
after it, and the bound holds for every `η`-approximate empirical risk minimizer, with the
additional term `η`. Mirrors `NeuralOperator.thm_generalization_i_paper`. -/
theorem thm_generalization_i_paper (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (ωstar : Ω) (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, Measurable (Function.uncurry (P.b ω ℓ)))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    [TopologicalSpace.SeparableSpace P.Param]
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ embed : Ω → V → Z → ℝ, (∀ ω v z, |embed ω v z| ≤ P.M) →
        (∀ ω, Measurable (Function.uncurry (embed ω))) →
        ∀ (η : ℝ) (ωhat : Ω),
        IsApproxERM (P.solutionEval ωstar) (fun ω => P.b ω ℓ) S η ωhat →
        risk ν μ (P.solutionEval ωstar) (embed ωhat) ≤
          implError ν μ (P.solutionEval ωstar) (fun ω => P.b ω ℓ) embed +
            P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
            16 * P.M * empRademacher (fun ω => P.b ω ℓ) S +
            16 * P.M ^ 2 * √(Real.log (2 / ζ) / n) + η :=
  NeuralOperator.thm_generalization_i_paper P ν μ ωstar ℓ hn hq hb_meas hG_meas hsol hζ hζ1

/-- `thm:generalization` (Theorem 5.1), part (ii) alone for a fixed comparison reconstruction map,
on its own event, with `C = 16` and `√(log(2/ζ)/n)` (blueprint label `thm:generalization-paper-ii`).
The event is a measurable set of samples of probability at least `1 - ζ`; the implementation maps
are quantified after it, and the bound holds for every `η`-approximate empirical risk minimizer,
with the additional term `η`. Mirrors `NeuralOperator.thm_generalization_ii_paper`. -/
theorem thm_generalization_ii_paper (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω) (ℓ : ℕ) {n q : ℕ}
    (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    [TopologicalSpace.SeparableSpace P.Param] (h𝓔 : IsUniformlySeparable 𝓔)
    (E₀ : A → V) (hE₀ : E₀ ∈ 𝓔) (hE₀_int : Integrable (fun v => dist (E₀ (obs v)) v ^ 2) ν)
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ embed : Ω × 𝓔 → A → Z → ℝ, (∀ i a z, |embed i a z| ≤ P.M) →
        (∀ i, Measurable (Function.uncurry (lift obs (embed i)))) →
        ∀ (η : ℝ) (ihat : Ω × 𝓔),
        IsApproxERM (P.solutionEval ωstar)
          (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val ℓ)) S η ihat →
        riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
          implErrorObs ν μ obs (P.solutionEval ωstar)
              (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
            2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
            2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSq ν obs E₀ +
            16 * P.M * empRademacher (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ)
              (S.mapInput obs) +
            16 * P.M ^ 2 * √(Real.log (2 / ζ) / n) + η :=
  NeuralOperator.thm_generalization_ii_paper P ν μ obs 𝓔 ωstar ℓ hn hq hb_meas hG_meas h𝓔 E₀ hE₀
    hE₀_int hsol hζ hζ1

/-- `thm:generalization` (Theorem 5.1), part (ii) alone with `ε_rec²(m)`, on its own event, with `C
= 16` and `√(log(2/ζ)/n)` (blueprint label `thm:generalization-paper-ii-rec`). The event is a
measurable set of samples of probability at least `1 - ζ`; the implementation maps are quantified
after it, and the bound holds for every `η`-approximate empirical risk minimizer, with the
additional term `η`. Mirrors `NeuralOperator.thm_generalization_ii_rec_paper`. -/
theorem thm_generalization_ii_rec_paper (ν : Measure V) [IsProbabilityMeasure ν]
    (μ : Measure Z) [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω)
    (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    [TopologicalSpace.SeparableSpace P.Param] (h𝓔 : IsUniformlySeparable 𝓔)
    (h𝓔_ne : 𝓔.Nonempty) (h𝓔_int : ∀ E ∈ 𝓔, Integrable (fun v => dist (E (obs v)) v ^ 2) ν)
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ embed : Ω × 𝓔 → A → Z → ℝ, (∀ i a z, |embed i a z| ≤ P.M) →
        (∀ i, Measurable (Function.uncurry (lift obs (embed i)))) →
        ∀ (η : ℝ) (ihat : Ω × 𝓔),
        IsApproxERM (P.solutionEval ωstar)
          (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val ℓ)) S η ihat →
        riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
          implErrorObs ν μ obs (P.solutionEval ωstar)
              (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
            2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
            2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSqInf ν obs 𝓔 +
            16 * P.M * empRademacher (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ)
              (S.mapInput obs) +
            16 * P.M ^ 2 * √(Real.log (2 / ζ) / n) + η :=
  NeuralOperator.thm_generalization_ii_rec_paper P ν μ obs 𝓔 ωstar ℓ hn hq hb_meas hG_meas h𝓔 h𝓔_ne
    h𝓔_int hsol hζ hζ1

/-- `thm:generalization` (Theorem 5.1, generalization error bound), the statement of the paper: one
measurable event of probability at least `1 - ζ` on which part (i) (full information) and part (ii)
(finite observations, with `ε_rec²(m)`) both hold, with the universal constant `C = 20` in both
terms of both parts and the confidence term `√(log(2/ζ)/n)`. The implementation maps of both parts
are quantified after the event, and the bounds hold for every `η`-approximate empirical risk
minimizer with the additional term `η` (`η = 0`: the minimizers of the paper). The target is
`𝒢_{ω_*}` with `d(𝒢_{ω_*}[v], 0) ≤ M` for all `v` (hypothesis `hsol`). Mirrors
`NeuralOperator.thm_generalization`. -/
theorem thm_generalization (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω) (ℓ : ℕ) {n q : ℕ}
    (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, Measurable (Function.uncurry (P.b ω ℓ)))
    (hbObs_meas : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    [TopologicalSpace.SeparableSpace P.Param] (h𝓔 : IsUniformlySeparable 𝓔)
    (h𝓔_ne : 𝓔.Nonempty) (h𝓔_int : ∀ E ∈ 𝓔, Integrable (fun v => dist (E (obs v)) v ^ 2) ν)
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G,
        (∀ embed : Ω → V → Z → ℝ, (∀ ω v z, |embed ω v z| ≤ P.M) →
          (∀ ω, Measurable (Function.uncurry (embed ω))) →
          ∀ (η : ℝ) (ωhat : Ω),
          IsApproxERM (P.solutionEval ωstar) (fun ω => P.b ω ℓ) S η ωhat →
          risk ν μ (P.solutionEval ωstar) (embed ωhat) ≤
            implError ν μ (P.solutionEval ωstar) (fun ω => P.b ω ℓ) embed +
              P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
              20 * P.M * empRademacher (fun ω => P.b ω ℓ) S +
              20 * P.M ^ 2 * √(Real.log (2 / ζ) / n) + η) ∧
        (∀ embed : Ω × 𝓔 → A → Z → ℝ, (∀ i a z, |embed i a z| ≤ P.M) →
          (∀ i, Measurable (Function.uncurry (lift obs (embed i)))) →
          ∀ (η : ℝ) (ihat : Ω × 𝓔),
          IsApproxERM (P.solutionEval ωstar)
            (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val ℓ)) S η ihat →
          riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
            implErrorObs ν μ obs (P.solutionEval ωstar)
                (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
              2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
              2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSqInf ν obs 𝓔 +
              20 * P.M * empRademacher (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ)
                (S.mapInput obs) +
              20 * P.M ^ 2 * √(Real.log (2 / ζ) / n) + η) :=
  NeuralOperator.thm_generalization P ν μ obs 𝓔 ωstar ℓ hn hq hb_meas hbObs_meas hG_meas h𝓔 h𝓔_ne
    h𝓔_int hsol hζ hζ1

end Generalization

/-! ### `NeuralOperator/Generalization/Scaling.lean`, section `Picard` -/

section Scaling

open MeasureTheory
open scoped NNReal ENNReal

variable {Ω V U Z : Type*} [PseudoMetricSpace V] [MetricSpace U] [CompleteSpace U]
  (P : PicardSystem Ω V U Z) [MeasurableSpace V] [MeasurableSpace Z]

/-- Entropy form of part (i) of `thm:generalization` (Theorem 5.1 with the entropy integral in the
place of the Rademacher complexity, the first display of the paragraph "A more explicit form";
blueprint label `lem:no-generalization-entropy`): the terms `192 M/√n · I_Ω` and `16 M²
√(log(4/ζ)/(2n))`, on its own event. The event is a measurable set of samples of probability at
least `1 - ζ`; the implementation maps are quantified after it, and the bound holds for every
`η`-approximate empirical risk minimizer, with the additional term `η`. Mirrors
`NeuralOperator.thm_generalization_i_entropy`. -/
theorem thm_generalization_i_entropy (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (ωstar : Ω) (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, Measurable (Function.uncurry (P.b ω ℓ)))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    {H : ℝ → ℝ} (hfin : ∀ ε : ℝ≥0, 0 < ε → P.paramCoveringNumber ε ≠ ⊤)
    (hH : ∀ ε : ℝ, 0 < ε → P.paramEntropy ε ≤ H ε)
    (hint : IntervalIntegrable (fun ε => √(H ((1 - (P.δ : ℝ)) * ε))) volume 0 (2 * P.M))
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ embed : Ω → V → Z → ℝ, (∀ ω v z, |embed ω v z| ≤ P.M) →
        (∀ ω, Measurable (Function.uncurry (embed ω))) →
        ∀ (η : ℝ) (ωhat : Ω),
        IsApproxERM (P.solutionEval ωstar) (fun ω => P.b ω ℓ) S η ωhat →
        risk ν μ (P.solutionEval ωstar) (embed ωhat) ≤
          implError ν μ (P.solutionEval ωstar) (fun ω => P.b ω ℓ) embed +
            P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
            192 * P.M / √(n : ℝ) * P.entropyIntegral H 1 +
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η :=
  NeuralOperator.thm_generalization_i_entropy P ν μ ωstar ℓ hn hq hb_meas hG_meas hfin hH hint hsol
    hζ hζ1

/-- `cor:practical-scaling` (Corollary 5.3, practical depth and sensor scaling), the
full-information bound alone (blueprint label `cor:practical-scaling-i`), on its own event, for
every depth `ℓ ≥ log n/(4|log δ|)` and with an explicit constant in every term. The event is a
measurable set of samples of probability at least `1 - ζ`; the implementation maps are quantified
after it, and the bound holds for every `η`-approximate empirical risk minimizer, with the
additional term `η`. Mirrors `NeuralOperator.cor_practical_scaling_i`. -/
theorem cor_practical_scaling_i (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (ωstar : Ω) (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, Measurable (Function.uncurry (P.b ω ℓ)))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    {H : ℝ → ℝ} (hfin : ∀ ε : ℝ≥0, 0 < ε → P.paramCoveringNumber ε ≠ ⊤)
    (hH : ∀ ε : ℝ, 0 < ε → P.paramEntropy ε ≤ H ε)
    (hint : IntervalIntegrable (fun ε => √(H ((1 - (P.δ : ℝ)) * ε))) volume 0 (2 * P.M))
    (hδ : 0 < P.δ) (hℓ : Real.log n / (4 * |Real.log (P.δ : ℝ)|) ≤ ℓ)
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ embed : Ω → V → Z → ℝ, (∀ ω v z, |embed ω v z| ≤ P.M) →
        (∀ ω, Measurable (Function.uncurry (embed ω))) →
        ∀ (η : ℝ) (ωhat : Ω),
        IsApproxERM (P.solutionEval ωstar) (fun ω => P.b ω ℓ) S η ωhat →
        risk ν μ (P.solutionEval ωstar) (embed ωhat) ≤
          implError ν μ (P.solutionEval ωstar) (fun ω => P.b ω ℓ) embed +
            P.M ^ 2 / √(n : ℝ) +
            192 * P.M / √(n : ℝ) * P.entropyIntegral H 1 +
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η :=
  NeuralOperator.cor_practical_scaling_i P ν μ ωstar ℓ hn hq hb_meas hG_meas hfin hH hint hδ hℓ
    hsol hζ hζ1

variable {A : Type*}

/-- Entropy form of part (ii) of `thm:generalization` (Theorem 5.1 with the entropy integral in the
place of the Rademacher complexity, the second display of the paragraph "A more explicit form";
blueprint label `lem:no-generalization-entropy-obs`): the terms `192 M/√n · I_{Ω,m}` and `16 M²
√(log(4/ζ)/(2n))`, on its own event. The event is a measurable set of samples of probability at
least `1 - ζ`; the implementation maps are quantified after it, and the bound holds for every
`η`-approximate empirical risk minimizer, with the additional term `η`. Mirrors
`NeuralOperator.thm_generalization_ii_entropy`. -/
theorem thm_generalization_ii_entropy (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω) (ℓ : ℕ) {n q : ℕ}
    (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    (h𝓔 : IsUniformlySeparable 𝓔)
    (h𝓔_ne : 𝓔.Nonempty) (h𝓔_int : ∀ E ∈ 𝓔, Integrable (fun v => dist (E (obs v)) v ^ 2) ν)
    {H : ℝ → ℝ} (hfin : ∀ ε : ℝ≥0, 0 < ε → P.obsParamCoveringNumber 𝓔 ε ≠ ⊤)
    (hH : ∀ ε : ℝ, 0 < ε → P.obsParamEntropy 𝓔 ε ≤ H ε)
    (hint : IntervalIntegrable (fun ε => √(H ((1 - (P.δ : ℝ)) * ε))) volume 0 (2 * P.M))
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ embed : Ω × 𝓔 → A → Z → ℝ, (∀ i a z, |embed i a z| ≤ P.M) →
        (∀ i, Measurable (Function.uncurry (lift obs (embed i)))) →
        ∀ (η : ℝ) (ihat : Ω × 𝓔),
        IsApproxERM (P.solutionEval ωstar)
          (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val ℓ)) S η ihat →
        riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
          implErrorObs ν μ obs (P.solutionEval ωstar)
              (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
            2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
            2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSqInf ν obs 𝓔 +
            192 * P.M / √(n : ℝ) * P.obsEntropyIntegral H +
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η :=
  NeuralOperator.thm_generalization_ii_entropy P ν μ obs 𝓔 ωstar ℓ hn hq hb_meas hG_meas h𝓔 h𝓔_ne
    h𝓔_int hfin hH hint hsol hζ hζ1

/-- `cor:practical-scaling` (Corollary 5.3, practical depth and sensor scaling), the
finite-observation bound alone (blueprint label `cor:practical-scaling-ii`), on its own event, for
every depth `ℓ ≥ log n/(4|log δ|)` and every `m` with `c₁ n^{1/(2(2β+α))} ≤ m ≤ c₂ n^{1/(2(2β+α))}`,
with an explicit constant in every term. The event is a measurable set of samples of probability at
least `1 - ζ`; the implementation maps are quantified after it, and the bound holds for every
`η`-approximate empirical risk minimizer, with the additional term `η`. Mirrors
`NeuralOperator.cor_practical_scaling_ii`. -/
theorem cor_practical_scaling_ii (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω) (ℓ : ℕ) {n q : ℕ}
    (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    (h𝓔 : IsUniformlySeparable 𝓔)
    (h𝓔_ne : 𝓔.Nonempty) (h𝓔_int : ∀ E ∈ 𝓔, Integrable (fun v => dist (E (obs v)) v ^ 2) ν)
    {H : ℝ → ℝ} (hfin : ∀ ε : ℝ≥0, 0 < ε → P.obsParamCoveringNumber 𝓔 ε ≠ ⊤)
    (hH : ∀ ε : ℝ, 0 < ε → P.obsParamEntropy 𝓔 ε ≤ H ε)
    (hint : IntervalIntegrable (fun ε => √(H ((1 - (P.δ : ℝ)) * ε))) volume 0 (2 * P.M))
    (hδ : 0 < P.δ) (hℓ : Real.log n / (4 * |Real.log (P.δ : ℝ)|) ≤ ℓ)
    (m : ℕ) {α β Crec CI c₁ c₂ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hrec : recErrorSqInf ν obs 𝓔 ≤ Crec ^ 2 * (m : ℝ) ^ (-2 * β))
    (hI : P.obsEntropyIntegral H ≤ CI * (m : ℝ) ^ α)
    (hm₁ : c₁ * (n : ℝ) ^ (1 / (2 * (2 * β + α))) ≤ m)
    (hm₂ : (m : ℝ) ≤ c₂ * (n : ℝ) ^ (1 / (2 * (2 * β + α))))
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ embed : Ω × 𝓔 → A → Z → ℝ, (∀ i a z, |embed i a z| ≤ P.M) →
        (∀ i, Measurable (Function.uncurry (lift obs (embed i)))) →
        ∀ (η : ℝ) (ihat : Ω × 𝓔),
        IsApproxERM (P.solutionEval ωstar)
          (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val ℓ)) S η ihat →
        riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
          implErrorObs ν μ obs (P.solutionEval ωstar)
              (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
            (2 * P.M ^ 2 +
              2 * (P.CS : ℝ) ^ 2 * Crec ^ 2 * c₁ ^ (-2 * β) / (1 - (P.δ : ℝ)) ^ 2 +
              192 * P.M * CI * c₂ ^ α) * (n : ℝ) ^ (-(β / (2 * β + α))) +
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η :=
  NeuralOperator.cor_practical_scaling_ii P ν μ obs 𝓔 ωstar ℓ hn hq hb_meas hG_meas h𝓔 h𝓔_ne h𝓔_int
    hfin hH hint hδ hℓ m hα hβ hc₁ hrec hI hm₁ hm₂ hsol hζ hζ1

/-- `cor:practical-scaling` (Corollary 5.3), the full-information bound alone for the depth `ℓ_n =
⌈log n/(4|log δ|)⌉` (`PicardSystem.practicalDepth`), on its own event, in the form of the paper: one
constant `C = 192` and `√(log(2/ζ)/n)` (blueprint label `cor:practical-scaling-paper-i`). The event
is a measurable set of samples of probability at least `1 - ζ`; the implementation maps are
quantified after it, and the bound holds for every `η`-approximate empirical risk minimizer, with
the additional term `η`. Mirrors `NeuralOperator.cor_practical_scaling_i_paper`. -/
theorem cor_practical_scaling_i_paper (ν : Measure V) [IsProbabilityMeasure ν]
    (μ : Measure Z) [IsProbabilityMeasure μ] (ωstar : Ω) {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, Measurable (Function.uncurry (P.b ω (P.practicalDepth n))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    {H : ℝ → ℝ} (hfin : ∀ ε : ℝ≥0, 0 < ε → P.paramCoveringNumber ε ≠ ⊤)
    (hH : ∀ ε : ℝ, 0 < ε → P.paramEntropy ε ≤ H ε)
    (hint : IntervalIntegrable (fun ε => √(H ((1 - (P.δ : ℝ)) * ε))) volume 0 (2 * P.M))
    (hδ : 0 < P.δ) (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ embed : Ω → V → Z → ℝ, (∀ ω v z, |embed ω v z| ≤ P.M) →
        (∀ ω, Measurable (Function.uncurry (embed ω))) →
        ∀ (η : ℝ) (ωhat : Ω),
        IsApproxERM (P.solutionEval ωstar) (fun ω => P.b ω (P.practicalDepth n)) S η ωhat →
        risk ν μ (P.solutionEval ωstar) (embed ωhat) ≤
          implError ν μ (P.solutionEval ωstar) (fun ω => P.b ω (P.practicalDepth n)) embed +
            192 * (P.M ^ 2 / √(n : ℝ) +
              P.M * P.entropyIntegral H 1 / √(n : ℝ) +
              P.M ^ 2 * √(Real.log (2 / ζ) / n)) + η :=
  NeuralOperator.cor_practical_scaling_i_paper P ν μ ωstar hn hq hb_meas hG_meas hfin hH hint hδ
    hsol hζ hζ1

/-- `cor:practical-scaling` (Corollary 5.3), the finite-observation bound alone for the depth `ℓ_n`,
on its own event, in the form of the paper: the constant `C = 16 + 2M² + 2C_S²C_rec²c₁^{-2β}/(1-δ)²
+ 192 M C_I c₂^α` and `√(log(2/ζ)/n)` (blueprint label `cor:practical-scaling-paper-ii`). The event
is a measurable set of samples of probability at least `1 - ζ`; the implementation maps are
quantified after it, and the bound holds for every `η`-approximate empirical risk minimizer, with
the additional term `η`. Mirrors `NeuralOperator.cor_practical_scaling_ii_paper`. -/
theorem cor_practical_scaling_ii_paper (ν : Measure V) [IsProbabilityMeasure ν]
    (μ : Measure Z) [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω)
    {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, ∀ E ∈ 𝓔,
      Measurable (Function.uncurry (lift obs (P.bObs ω E (P.practicalDepth n)))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    (h𝓔 : IsUniformlySeparable 𝓔)
    (h𝓔_ne : 𝓔.Nonempty) (h𝓔_int : ∀ E ∈ 𝓔, Integrable (fun v => dist (E (obs v)) v ^ 2) ν)
    {H : ℝ → ℝ} (hfin : ∀ ε : ℝ≥0, 0 < ε → P.obsParamCoveringNumber 𝓔 ε ≠ ⊤)
    (hH : ∀ ε : ℝ, 0 < ε → P.obsParamEntropy 𝓔 ε ≤ H ε)
    (hint : IntervalIntegrable (fun ε => √(H ((1 - (P.δ : ℝ)) * ε))) volume 0 (2 * P.M))
    (hδ : 0 < P.δ)
    (m : ℕ) {α β Crec CI c₁ c₂ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hrec : recErrorSqInf ν obs 𝓔 ≤ Crec ^ 2 * (m : ℝ) ^ (-2 * β))
    (hI : P.obsEntropyIntegral H ≤ CI * (m : ℝ) ^ α)
    (hm₁ : c₁ * (n : ℝ) ^ (1 / (2 * (2 * β + α))) ≤ m)
    (hm₂ : (m : ℝ) ≤ c₂ * (n : ℝ) ^ (1 / (2 * (2 * β + α))))
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ embed : Ω × 𝓔 → A → Z → ℝ, (∀ i a z, |embed i a z| ≤ P.M) →
        (∀ i, Measurable (Function.uncurry (lift obs (embed i)))) →
        ∀ (η : ℝ) (ihat : Ω × 𝓔),
        IsApproxERM (P.solutionEval ωstar)
          (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val (P.practicalDepth n))) S η ihat →
        riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
          implErrorObs ν μ obs (P.solutionEval ωstar)
              (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val (P.practicalDepth n)) embed +
            (16 + (2 * P.M ^ 2 +
              2 * (P.CS : ℝ) ^ 2 * Crec ^ 2 * c₁ ^ (-2 * β) / (1 - (P.δ : ℝ)) ^ 2 +
              192 * P.M * CI * c₂ ^ α)) *
              ((n : ℝ) ^ (-(β / (2 * β + α))) + P.M ^ 2 * √(Real.log (2 / ζ) / n)) + η :=
  NeuralOperator.cor_practical_scaling_ii_paper P ν μ obs 𝓔 ωstar hn hq hb_meas hG_meas h𝓔 h𝓔_ne
    h𝓔_int hfin hH hint hδ m hα hβ hc₁ hrec hI hm₁ hm₂ hsol hζ hζ1

/-- `cor:practical-scaling` (Corollary 5.3, practical depth and sensor scaling), the statement of
the paper: for the depth `ℓ_n = ⌈log n/(4|log δ|)⌉` and `c₁ n^{1/(2(2β+α))} ≤ m ≤ c₂
n^{1/(2(2β+α))}`, the full-information bound and the finite-observation bound hold on one measurable
event of probability at least `1 - ζ`, for all implementation maps and all `η`-approximate empirical
risk minimizers (additional term `η`). The constant of the first bound is `C = 192`, that of the
second is `C = 20 + 2M² + 2C_S²C_rec²c₁^{-2β}/(1-δ)² + 192 M C_I c₂^α`. The target satisfies `hsol`,
as in `thm_generalization`. Mirrors `NeuralOperator.cor_practical_scaling`. -/
theorem cor_practical_scaling (ν : Measure V) [IsProbabilityMeasure ν]
    (μ : Measure Z) [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω)
    {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hb_meas : ∀ ω, Measurable (Function.uncurry (P.b ω (P.practicalDepth n))))
    (hbObs_meas : ∀ ω, ∀ E ∈ 𝓔,
      Measurable (Function.uncurry (lift obs (P.bObs ω E (P.practicalDepth n)))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    (h𝓔 : IsUniformlySeparable 𝓔)
    (h𝓔_ne : 𝓔.Nonempty) (h𝓔_int : ∀ E ∈ 𝓔, Integrable (fun v => dist (E (obs v)) v ^ 2) ν)
    {H : ℝ → ℝ} (hfin : ∀ ε : ℝ≥0, 0 < ε → P.paramCoveringNumber ε ≠ ⊤)
    (hH : ∀ ε : ℝ, 0 < ε → P.paramEntropy ε ≤ H ε)
    (hint : IntervalIntegrable (fun ε => √(H ((1 - (P.δ : ℝ)) * ε))) volume 0 (2 * P.M))
    {Hm : ℝ → ℝ} (hfin_m : ∀ ε : ℝ≥0, 0 < ε → P.obsParamCoveringNumber 𝓔 ε ≠ ⊤)
    (hH_m : ∀ ε : ℝ, 0 < ε → P.obsParamEntropy 𝓔 ε ≤ Hm ε)
    (hint_m : IntervalIntegrable (fun ε => √(Hm ((1 - (P.δ : ℝ)) * ε))) volume 0 (2 * P.M))
    (hδ : 0 < P.δ)
    (m : ℕ) {α β Crec CI c₁ c₂ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hrec : recErrorSqInf ν obs 𝓔 ≤ Crec ^ 2 * (m : ℝ) ^ (-2 * β))
    (hI : P.obsEntropyIntegral Hm ≤ CI * (m : ℝ) ^ α)
    (hm₁ : c₁ * (n : ℝ) ^ (1 / (2 * (2 * β + α))) ≤ m)
    (hm₂ : (m : ℝ) ≤ c₂ * (n : ℝ) ^ (1 / (2 * (2 * β + α))))
    (hsol : ∀ v, dist (P.solution ωstar v) P.base ≤ P.M)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G,
        (∀ embed : Ω → V → Z → ℝ, (∀ ω v z, |embed ω v z| ≤ P.M) →
          (∀ ω, Measurable (Function.uncurry (embed ω))) →
          ∀ (η : ℝ) (ωhat : Ω),
          IsApproxERM (P.solutionEval ωstar) (fun ω => P.b ω (P.practicalDepth n)) S η ωhat →
          risk ν μ (P.solutionEval ωstar) (embed ωhat) ≤
            implError ν μ (P.solutionEval ωstar) (fun ω => P.b ω (P.practicalDepth n)) embed +
              192 * (P.M ^ 2 / √(n : ℝ) +
                P.M * P.entropyIntegral H 1 / √(n : ℝ) +
                P.M ^ 2 * √(Real.log (2 / ζ) / n)) + η) ∧
        (∀ embed : Ω × 𝓔 → A → Z → ℝ, (∀ i a z, |embed i a z| ≤ P.M) →
          (∀ i, Measurable (Function.uncurry (lift obs (embed i)))) →
          ∀ (η : ℝ) (ihat : Ω × 𝓔),
          IsApproxERM (P.solutionEval ωstar)
            (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val (P.practicalDepth n))) S η ihat →
          riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
            implErrorObs ν μ obs (P.solutionEval ωstar)
                (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val (P.practicalDepth n)) embed +
              (20 + (2 * P.M ^ 2 +
                2 * (P.CS : ℝ) ^ 2 * Crec ^ 2 * c₁ ^ (-2 * β) / (1 - (P.δ : ℝ)) ^ 2 +
                192 * P.M * CI * c₂ ^ α)) *
                ((n : ℝ) ^ (-(β / (2 * β + α))) + P.M ^ 2 * √(Real.log (2 / ζ) / n)) +
              η) :=
  NeuralOperator.cor_practical_scaling P ν μ obs 𝓔 ωstar hn hq hb_meas hbObs_meas hG_meas h𝓔 h𝓔_ne
    h𝓔_int hfin hH hint hfin_m hH_m hint_m hδ m hα hβ hc₁ hrec hI hm₁ hm₂ hsol hζ hζ1

end Scaling

/-! ### `NeuralOperator/Rollout/Blockwise.lean` -/

section Blockwise

open MeasureTheory
open scoped NNReal ENNReal

variable {Ω V U Z E : Type*} [PseudoMetricSpace V] [MetricSpace U] [CompleteSpace U]
  [PseudoMetricSpace E] (P : PicardSystem Ω V U Z) (τ : TerminalTrace V U E) (ωstar : Ω)

/-- `thm:blockwise-long-time` (Theorem 6.1, block-wise long-time error propagation), for an
arbitrary upper bound `ε` of the local errors on the rollout states. Mirrors
`NeuralOperator.thm_blockwise_long_time`. -/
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
        ε ^ 2 :=
  NeuralOperator.thm_blockwise_long_time P τ ωstar ν μ U₀ κ Γhat hadm hpos hε hj hmeas

/-- `thm:blockwise-long-time` (Theorem 6.1, block-wise long-time error propagation), in the form of
the paper with the rollout-relevant local error `ε_loc^{[κ]}`. Mirrors
`NeuralOperator.thm_blockwise_long_time_localError`. -/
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
        (P.localError τ ωstar U₀ κ Γhat).toReal ^ 2 :=
  NeuralOperator.thm_blockwise_long_time_localError P τ ωstar ν μ U₀ κ Γhat hadm hpos hfin hj hmeas

end Blockwise

/-! ### `NeuralOperator/Picard/Semilinear.lean`, section `Proposition` -/

section Semilinear

open Set Metric MeasureTheory
open scoped NNReal ENNReal

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {Ω : Type*} {T R M : ℝ}

variable {S : Ω → ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)} {F : Ω → ℝ → ℝ} {C L δ : ℝ≥0}

/-- `prop:ass_app` (Proposition B.1, a sufficient condition for Assumption 3.1): the semilinear
Picard maps form a Picard system with the constants `δ`, `C_S = C`, `M`. Mirrors
`NeuralOperator.prop_ass_app`. -/
theorem prop_ass_app (h : IsSemilinearClass S F T R M C L δ) :
    ∃ P : PicardSystem Ω (InitialData X R) (SolutionSpace X T M) (QuerySpace X T),
      P.δ = δ ∧ P.CS = C ∧ P.M = M ∧ P.base = SolutionSpace.zero T h.M_nonneg ∧
      P.eval = SolutionSpace.eval ∧
      ∀ (ω : Ω) (u₀ : InitialData X R) (u : SolutionSpace X T M) (t : Icc (0 : ℝ) T),
        (P.T ω u₀ u).val t = S ω t u₀.val + ∫ τ in (0 : ℝ)..t,
          S ω (t - τ) (Duhamel.superposition (F ω) (IccExtend h.T_nonneg u.val τ)) :=
  NeuralOperator.prop_ass_app h

/-- `rem:B:common-time` (Remark B.2, choice of a common local time; blueprint label
`rem:B:common-local-time`): if `C_S R < M`, every `T ≤ min{(M - C_S R)/(C_S L M), δ/(C_S L)}`
satisfies the two conditions `C_S R + T C_S L M ≤ M` and `T C_S L ≤ δ` of `prop:ass_app`. Mirrors
`NeuralOperator.rem_common_local_time`. -/
theorem rem_common_local_time {CS L R M δ : ℝ} (hCS : 0 < CS) (hL : 0 < L) (hM : 0 < M)
    (hR : CS * R < M) (hδ : 0 < δ) :
    0 < min ((M - CS * R) / (CS * L * M)) (δ / (CS * L)) ∧
      ∀ T : ℝ, T ≤ min ((M - CS * R) / (CS * L * M)) (δ / (CS * L)) →
        CS * R + T * CS * L * M ≤ M ∧ T * CS * L ≤ δ :=
  NeuralOperator.rem_common_local_time hCS hL hM hR hδ

end Semilinear

/-! ### `NeuralOperator/Torus/Contraction.lean` -/

section Torus

-- The library theorems of this section and of the following ones are in
-- `namespace NeuralOperator.Torus`; the namespace is opened so that `KeyPara`, `picardMap`,
-- `picardSystem`, ... resolve to the same constants.

open NeuralOperator.Torus

open Set Metric
open scoped NNReal ENNReal

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-- The nonlinear term of equation `picard-torus` (blueprint label `lem:no-torus-picard-map-apply`):
for `F ∈ C([-M, M])` the total definition `Duhamel.superposition` applied to the clamped extension
of `F` is the pointwise composition `F(f)(x) = F(f(x))`. Mirrors
`NeuralOperator.Torus.superposition_extend_apply`. -/
theorem superposition_extend_apply (F : C(Icc (-M) M, ℝ)) (f : C(UnitAddTorus (Fin d), ℝ))
    (x : UnitAddTorus (Fin d)) :
    Duhamel.superposition (extend F) f x = extend F (f x) :=
  NeuralOperator.Torus.superposition_extend_apply d F f x

/-- Equation `picard-torus` (blueprint label `lem:no-torus-picard-map-apply`): under `key_para` the
torus Picard map has the Duhamel form `e^{tΔ} u₀ + ∫₀ᵗ e^{(t-τ)Δ} F(u(τ)) dτ`, so the total
definition `Torus.picardMap` is the map of the paper. Mirrors
`NeuralOperator.Torus.picardMap_apply`. -/
theorem picardMap_apply (h : KeyPara R M L T δ) {F : C(Icc (-M) M, ℝ)} (hF : F ∈ lipClass M L)
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) (u : SolutionSpace (UnitAddTorus (Fin d)) T M)
    (t : Icc (0 : ℝ) T) :
    (picardMap d F u₀ u).val t =
      UnitAddTorus.heatSemigroup (Fin d) t u₀.val + ∫ τ in (0 : ℝ)..t,
        UnitAddTorus.heatSemigroup (Fin d) (t - τ)
          (Duhamel.superposition (extend F) (IccExtend h.T_nonneg u.val τ)) :=
  NeuralOperator.Torus.picardMap_apply d h hF u₀ u t

/-- Assumption 3.1 on the torus with `C_S = 1` (Appendix F.1: the displays after
`eq:F:small-time-conditions` together with `eq:F:initial-data-lipschitz`; blueprint label
`prop:torus-contraction`): under `key_para` the torus Picard maps of the class `𝓕_{M,L}` form a
Picard family with the constants `δ` and `1`. Mirrors
`NeuralOperator.Torus.prop_torus_contraction`. -/
theorem prop_torus_contraction (h : KeyPara R M L T δ) :
    IsPicardFamily (fun F : lipClass M L => picardMap d (R := R) (T := T) F.val) δ 1 :=
  NeuralOperator.Torus.prop_torus_contraction d h

/-- Blueprint label `lem:no-torus-picard-system-maps`: under `key_para` the Picard maps of the
guarded definition `Torus.picardSystem` are the torus Picard maps (the guard is passed), so the
statements about `Torus.picardSystem` are statements about the system of the paper. Mirrors
`NeuralOperator.Torus.picardSystem_T`. -/
theorem picardSystem_T (h : KeyPara R M L T δ) (F : lipClass M L) :
    (picardSystem d h).T F = picardMap d F.val :=
  NeuralOperator.Torus.picardSystem_T d h F

/-- Equation `eq:F:picard-truncation-error` (Appendix F.1, the Picard truncation error on the
torus): `‖u^{(ℓ)}_{F,u₀} - 𝒢_F(u₀)‖_{L^∞(Q_T)} ≤ M δ^ℓ` for all `F ∈ 𝓕_{M,L}`, `u₀ ∈ U_{0,R}` and
`ℓ`; the hypothesis `hsol` of `lem_picard_error1` holds on the torus. Mirrors
`NeuralOperator.Torus.picard_truncation_error`. -/
theorem picard_truncation_error (h : KeyPara R M L T δ) (F : lipClass M L) (ℓ : ℕ)
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) :
    dist ((picardSystem d h).iterate F ℓ u₀) ((picardSystem d h).solution F u₀) ≤
      M * (δ : ℝ) ^ ℓ :=
  NeuralOperator.Torus.picard_truncation_error d h F ℓ u₀

/-- The equation metric on the torus (display of Appendix F.1; blueprint label `lem:d-omega-torus`):
`d_Ω(F, G) ≤ T ‖F - G‖_{L^∞([-M,M])}`. Mirrors `NeuralOperator.Torus.lem_d_omega_torus`. -/
theorem lem_d_omega_torus (h : KeyPara R M L T δ) (F G : lipClass M L) :
    (picardSystem d h).paramEDist F G ≤ ENNReal.ofReal (T * dist F G) :=
  NeuralOperator.Torus.lem_d_omega_torus d h F G

/-- The oracle bound on the torus (display of Appendix F.1 after the definition of the Picard class;
blueprint label `lem:no-torus-truncation-oracle`): `inf_{b ∈ 𝓑_ℓ^{Ω_eq}} L[b] ≤ M² δ^{2ℓ}` for the
target `𝒢_{F_*}`, `F_* ∈ 𝓕_{M,L}`, and all probability measures `ν`, `μ`. Mirrors
`NeuralOperator.Torus.iInf_risk_b_le`. -/
theorem iInf_risk_b_le (h : KeyPara R M L T δ)
    (ν : MeasureTheory.Measure (InitialData (UnitAddTorus (Fin d)) R))
    [MeasureTheory.IsProbabilityMeasure ν]
    (μ : MeasureTheory.Measure (QuerySpace (UnitAddTorus (Fin d)) T))
    [MeasureTheory.IsProbabilityMeasure μ] (Fstar : lipClass M L) (ℓ : ℕ) :
    ⨅ F : lipClass M L,
        risk ν μ ((picardSystem d h).solutionEval Fstar) ((picardSystem d h).b F ℓ) ≤
      M ^ 2 * (δ : ℝ) ^ (2 * ℓ) :=
  NeuralOperator.Torus.iInf_risk_b_le d h ν μ Fstar ℓ

end Torus

/-! ### `NeuralOperator/Torus/Implementation.lean` -/

section TorusImplementation

open NeuralOperator.Torus

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-- The nonlinear term of the approximate Picard map (equation `eq:F:approx-picard-map`; blueprint
label `lem:no-fno-duhamel-form`): for `ρ` with `ρ(0) = 0` that is `L`-Lipschitz on `[-M, M]` and `u
∈ U_M`, the total definition `Duhamel.superposition` is the pointwise composition `ρ(u(τ))(x) =
ρ(u(τ, x))`. Mirrors `NeuralOperator.Torus.superposition_nonlin_apply`. -/
theorem superposition_nonlin_apply {ρ : ℝ → ℝ} (hρ : ρ ∈ nonlinClass M L)
    (u : SolutionSpace (UnitAddTorus (Fin d)) T M) (τ : Icc (0 : ℝ) T)
    (x : UnitAddTorus (Fin d)) :
    Duhamel.superposition ρ (u.val τ) x = ρ (u.val τ x) :=
  NeuralOperator.Torus.superposition_nonlin_apply d hρ u τ x

/-- Equation `eq:F:approx-picard-map` (blueprint label `lem:no-fno-duhamel-form`): under `key_para`
the approximate Picard map has the form `S_N(t) u₀ + 𝒦_N[ρ(u)](t)`, so the total definition
`Torus.approxPicardMap` (and with it `Torus.fno`, Definition `def:F:picard-type-fno`) is the map of
the paper. Mirrors `NeuralOperator.Torus.approxPicardMap_apply`. -/
theorem approxPicardMap_apply (N : ℕ) (h : KeyPara R M L T δ) {ρ : ℝ → ℝ}
    (hρ : ρ ∈ nonlinClass M L) (u₀ : InitialData (UnitAddTorus (Fin d)) R)
    (u : SolutionSpace (UnitAddTorus (Fin d)) T M) (t : Icc (0 : ℝ) T) :
    (approxPicardMap d N ρ u₀ u).val t =
      truncatedHeatSemigroup d N t u₀.val +
        truncatedDuhamel d N
          (fun τ => Duhamel.superposition ρ (IccExtend h.T_nonneg u.val τ)) t :=
  NeuralOperator.Torus.approxPicardMap_apply d N h hρ u₀ u t

/-- `thm:F:implementation-error-restated` (Theorem F.5, implementation error for the Picard-type
FNO; Theorem 7.2 without the rate), on an arbitrary compact set `U₀` of initial data: a Fourier
truncation error `a_N → 0` that does not depend on `η`, ReLU networks `ρ_F` of width `H ≤ C(1 +
ML/η)` with `C = 3`, the sup error bound `(1-δ^ℓ)/(1-δ) · Tη + a_N` and the bound `4M{...}` of the
implementation error. Mirrors `NeuralOperator.Torus.thm_torus_implementation_error`. -/
theorem thm_torus_implementation_error (h : KeyPara R M L T δ)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsCompact U₀) (ℓ : ℕ) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ η : ℝ, 0 < η →
      ∃ (H : ℕ) (ρF : lipClass M L → ShallowReLU H),
        (H : ℝ) ≤ 3 * (1 + M * L / η) ∧
        (∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F)) ∧
        (∀ (N : ℕ) (F : lipClass M L), ∀ u₀ ∈ U₀,
          dist (fno d N ℓ h.M_nonneg (ρF F) u₀) ((picardSystem d h).iterate F ℓ u₀) ≤
            (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a N) ∧
        ∀ (N : ℕ) (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
          (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ],
          ν U₀ᶜ = 0 → ∀ Fstar : lipClass M L,
            implError ν μ ((picardSystem d h).solutionEval Fstar)
                (fun F : lipClass M L => (picardSystem d h).b F ℓ)
                (fnoEmbed d N ℓ h.M_nonneg ρF) ≤
              4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a N) :=
  NeuralOperator.Torus.thm_torus_implementation_error d h hU₀ ℓ

end TorusImplementation

/-! ### `NeuralOperator/Torus/FourierRate.lean` -/

section TorusFourierRate

open NeuralOperator.Torus

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-- `prop:F:fourier-rate` (Proposition F.6, explicit Fourier truncation rate): on the Sobolev ball
of initial data, `a_N(ℓ) ≤ C_{γ,d,s₀} (1-δ^ℓ)/(1-δ) (R₀ + L M T^{1-γ/2}) (N+1)^{-γ}` for all `ℓ`,
`N`, with the explicit constant `fourierRateConst`. Mirrors
`NeuralOperator.Torus.prop_F_fourier_rate`. -/
theorem prop_F_fourier_rate (h : KeyPara R M L T δ) {s₀ γ R₀ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hγs : γ < s₀ - (d : ℝ) / 2) (hR₀ : 0 ≤ R₀) (ℓ N : ℕ) :
    fourierError d h (sobolevData d R s₀ R₀) ℓ N ≤
      fourierRateConst d s₀ γ * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ))) *
        (R₀ + L * M * T ^ (1 - γ / 2)) * ((N : ℝ) + 1) ^ (-γ) :=
  NeuralOperator.Torus.prop_F_fourier_rate d h hγ0 hγ1 hγs hR₀ ℓ N

/-- `prop:F:fourier-rate` (Proposition F.6) in the form of the paper, with `N^{-γ}`, for `N ≥ 1`
(blueprint label `lem:torus-fourier-rate-pos`). Mirrors
`NeuralOperator.Torus.prop_F_fourier_rate_of_pos`. -/
theorem prop_F_fourier_rate_of_pos (h : KeyPara R M L T δ) {s₀ γ R₀ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hγs : γ < s₀ - (d : ℝ) / 2) (hR₀ : 0 ≤ R₀) (ℓ : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    fourierError d h (sobolevData d R s₀ R₀) ℓ N ≤
      fourierRateConst d s₀ γ * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ))) *
        (R₀ + L * M * T ^ (1 - γ / 2)) * (N : ℝ) ^ (-γ) :=
  NeuralOperator.Torus.prop_F_fourier_rate_of_pos d h hγ0 hγ1 hγs hR₀ ℓ hN

/-- `thm:torus-implementation-error` (Theorem 7.2, implementation error for the Picard-type FNO,
with the rate): for the Sobolev ball `U₀` there is one family `a_N(ℓ)`, independent of `η`, with
`a_N(ℓ) → 0`, `a_N(ℓ) ≤ C_γ N^{-γ}` for `N ≥ 1`, the sup error bound and the bound of the
implementation error. Mirrors `NeuralOperator.Torus.thm_torus_implementation_error_sobolev`. -/
theorem thm_torus_implementation_error_sobolev (h : KeyPara R M L T δ) {s₀ : ℝ}
    (hs : (d : ℝ) / 2 < s₀) (R₀ : ℝ) :
    ∃ a : ℕ → ℕ → ℝ,
      (∀ ℓ : ℕ, Tendsto (a ℓ) atTop (𝓝 0)) ∧
      (∀ γ : ℝ, 0 < γ → γ < 1 → γ < s₀ - (d : ℝ) / 2 →
        ∃ Cγ : ℝ, 0 < Cγ ∧ ∀ ℓ N : ℕ, 1 ≤ N → a ℓ N ≤ Cγ * (N : ℝ) ^ (-γ)) ∧
      ∀ η : ℝ, 0 < η →
        ∃ (H : ℕ) (ρF : lipClass M L → ShallowReLU H),
          (H : ℝ) ≤ 3 * (1 + M * L / η) ∧
          (∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F)) ∧
          (∀ (ℓ N : ℕ) (F : lipClass M L), ∀ u₀ ∈ sobolevData d R s₀ R₀,
            dist (fno d N ℓ h.M_nonneg (ρF F) u₀) ((picardSystem d h).iterate F ℓ u₀) ≤
              (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a ℓ N) ∧
          ∀ (ℓ N : ℕ) (ν : Measure (InitialData (UnitAddTorus (Fin d)) R))
            [IsProbabilityMeasure ν] (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T))
            [IsProbabilityMeasure μ],
            ν (sobolevData d R s₀ R₀)ᶜ = 0 → ∀ Fstar : lipClass M L,
              implError ν μ ((picardSystem d h).solutionEval Fstar)
                  (fun F : lipClass M L => (picardSystem d h).b F ℓ)
                  (fnoEmbed d N ℓ h.M_nonneg ρF) ≤
                4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a ℓ N) :=
  NeuralOperator.Torus.thm_torus_implementation_error_sobolev d h hs R₀

end TorusFourierRate

/-! ### `NeuralOperator/Torus/Rademacher.lean` -/

section TorusRademacher

open NeuralOperator.Torus

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-- `lem:rademacher-torus` (Lemma 7.3; restated as `lem:F:rademacher-torus-restated`, Lemma F.8:
Rademacher complexity of the Picard class on the torus), for every sample, with the constant `24
√(12 log 3) ≤ 88`. Mirrors `NeuralOperator.Torus.lem_rademacher_torus`. -/
theorem lem_rademacher_torus (h : KeyPara R M L T δ) (ℓ : ℕ) {n q : ℕ}
    (S : BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
      (QuerySpace (UnitAddTorus (Fin d)) T)) :
    empRademacher (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ≤
      24 * √(12 * Real.log 3) * M * √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) :=
  NeuralOperator.Torus.lem_rademacher_torus d h ℓ S

end TorusRademacher

/-! ### `NeuralOperator/Torus/Generalization.lean` -/

section TorusGeneralization

open NeuralOperator.Torus

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-- Existence of an empirical risk minimizer on the torus (first paragraph of the proof of
`thm:F:torus-fno-generalization-restated`, Theorem F.9; blueprint label `lem:F:torus-erm-exists`):
under `key_para`, for every target, every depth `ℓ` and every sample, the empirical risk attains its
minimum over the Picard class `{b_{F,ℓ} : F ∈ 𝓕_{M,L}}`, so the `argmin` of Theorem 7.4 is nonempty.
Mirrors `NeuralOperator.Torus.exists_isERM`. -/
theorem exists_isERM (h : KeyPara R M L T δ) {n q : ℕ}
    (g : InitialData (UnitAddTorus (Fin d)) R → QuerySpace (UnitAddTorus (Fin d)) T → ℝ)
    (ℓ : ℕ)
    (S : BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
      (QuerySpace (UnitAddTorus (Fin d)) T)) :
    ∃ Fhat : lipClass M L,
      IsERM g (fun F : lipClass M L => (picardSystem d h).b F ℓ) S Fhat :=
  NeuralOperator.Torus.exists_isERM d h g ℓ S

/-- `thm:torus-fno-generalization` (Theorem 7.4; restated as
`thm:F:torus-fno-generalization-restated`, Theorem F.9: generalization error bound for the
Picard-type FNO), with explicit constants. There is one measurable event of probability at least `1
- ζ` on which the bound holds for all cutoffs `N`, all tolerances `η`, all families `F ↦ ρ_F` of
ReLU networks with `eq:F:rho-F-approx` (of any width) and all `η_erm`-approximate empirical risk
minimizers (additional term `η_erm`), with the statistical terms `16 · 24 √(12 log 3) M²
√(LT(1-δ^ℓ)/((1-δ)n))` and `16 M² √(log(4/ζ)/(2n))`; moreover `a_N(ℓ) → 0`, and for every `η > 0`
such a family of width `H ≤ 3(1 + ML/η)` exists. Mirrors
`NeuralOperator.Torus.thm_torus_fno_generalization`. -/
theorem thm_torus_fno_generalization (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsCompact U₀) (hν : ν U₀ᶜ = 0)
    (Fstar : lipClass M L) (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {ζ : ℝ} (hζ : 0 < ζ)
    (hζ1 : ζ < 1) :
    (∃ G : Set (BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
          (QuerySpace (UnitAddTorus (Fin d)) T)),
        MeasurableSet G ∧ 1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
        ∀ S ∈ G, ∀ (N H : ℕ) (η : ℝ) (ρF : lipClass M L → ShallowReLU H),
          (∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F)) →
          ∀ (ηerm : ℝ) (Fhat : lipClass M L),
          IsApproxERM ((picardSystem d h).solutionEval Fstar)
            (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ηerm Fhat →
          risk ν μ ((picardSystem d h).solutionEval Fstar)
              (fnoEmbed d N ℓ h.M_nonneg ρF Fhat) ≤
            4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + fourierError d h U₀ ℓ N) +
              M ^ 2 * (δ : ℝ) ^ (2 * ℓ) +
              16 * (24 * √(12 * Real.log 3)) * M ^ 2 *
                √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) +
              16 * M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + ηerm) ∧
      Tendsto (fun N : ℕ => fourierError d h U₀ ℓ N) atTop (𝓝 0) ∧
      ∀ η : ℝ, 0 < η → ∃ (H : ℕ) (ρF : lipClass M L → ShallowReLU H),
        (H : ℝ) ≤ 3 * (1 + M * L / η) ∧ ∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F) :=
  NeuralOperator.Torus.thm_torus_fno_generalization d h ν μ hU₀ hν Fstar ℓ hn hq hζ hζ1

/-- `thm:torus-fno-generalization` (Theorem 7.4; Theorem F.9) with the constant of the paper: the
statement of `thm_torus_fno_generalization` with one constant `C = 1408` in both statistical terms
and `√(log(2/ζ)/n)` (blueprint label `thm:torus-fno-generalization-paper`). Mirrors
`NeuralOperator.Torus.thm_torus_fno_generalization_paper`. -/
theorem thm_torus_fno_generalization_paper (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsCompact U₀) (hν : ν U₀ᶜ = 0)
    (Fstar : lipClass M L) (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {ζ : ℝ} (hζ : 0 < ζ)
    (hζ1 : ζ < 1) :
    (∃ G : Set (BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
          (QuerySpace (UnitAddTorus (Fin d)) T)),
        MeasurableSet G ∧ 1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
        ∀ S ∈ G, ∀ (N H : ℕ) (η : ℝ) (ρF : lipClass M L → ShallowReLU H),
          (∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F)) →
          ∀ (ηerm : ℝ) (Fhat : lipClass M L),
          IsApproxERM ((picardSystem d h).solutionEval Fstar)
            (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ηerm Fhat →
          risk ν μ ((picardSystem d h).solutionEval Fstar)
              (fnoEmbed d N ℓ h.M_nonneg ρF Fhat) ≤
            4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + fourierError d h U₀ ℓ N) +
              M ^ 2 * (δ : ℝ) ^ (2 * ℓ) +
              1408 * M ^ 2 * √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) +
              1408 * M ^ 2 * √(Real.log (2 / ζ) / n) + ηerm) ∧
      Tendsto (fun N : ℕ => fourierError d h U₀ ℓ N) atTop (𝓝 0) ∧
      ∀ η : ℝ, 0 < η → ∃ (H : ℕ) (ρF : lipClass M L → ShallowReLU H),
        (H : ℝ) ≤ 3 * (1 + M * L / η) ∧ ∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F) :=
  NeuralOperator.Torus.thm_torus_fno_generalization_paper d h ν μ hU₀ hν Fstar ℓ hn hq hζ hζ1

/-- `thm:torus-fno-generalization` (Theorem 7.4; Theorem F.9) with the empirical risk minimizer of
the paper, explicit constants (blueprint label `thm:torus-fno-generalization-argmin`): a minimizer
`b̂_ℓ ∈ argmin` exists for every sample, and on one measurable event of probability at least `1 - ζ`
the bound holds for every minimizer, all `N`, all `η` and all families of ReLU networks with
`eq:F:rho-F-approx`; moreover `a_N(ℓ) → 0`, and for every `η > 0` such a family of width `H ≤ 3(1 +
ML/η)` exists. Mirrors `NeuralOperator.Torus.thm_torus_fno_generalization_argmin`. -/
theorem thm_torus_fno_generalization_argmin (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsCompact U₀) (hν : ν U₀ᶜ = 0)
    (Fstar : lipClass M L) (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {ζ : ℝ} (hζ : 0 < ζ)
    (hζ1 : ζ < 1) :
    (∀ S : BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
          (QuerySpace (UnitAddTorus (Fin d)) T),
        ∃ Fhat : lipClass M L, IsERM ((picardSystem d h).solutionEval Fstar)
          (fun F : lipClass M L => (picardSystem d h).b F ℓ) S Fhat) ∧
      (∃ G : Set (BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
          (QuerySpace (UnitAddTorus (Fin d)) T)),
        MeasurableSet G ∧ 1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
        ∀ S ∈ G, ∀ (N H : ℕ) (η : ℝ) (ρF : lipClass M L → ShallowReLU H),
          (∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F)) →
          ∀ Fhat : lipClass M L,
          IsERM ((picardSystem d h).solutionEval Fstar)
            (fun F : lipClass M L => (picardSystem d h).b F ℓ) S Fhat →
          risk ν μ ((picardSystem d h).solutionEval Fstar)
              (fnoEmbed d N ℓ h.M_nonneg ρF Fhat) ≤
            4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + fourierError d h U₀ ℓ N) +
              M ^ 2 * (δ : ℝ) ^ (2 * ℓ) +
              16 * (24 * √(12 * Real.log 3)) * M ^ 2 *
                √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) +
              16 * M ^ 2 * √(Real.log (4 / ζ) / (2 * n))) ∧
      Tendsto (fun N : ℕ => fourierError d h U₀ ℓ N) atTop (𝓝 0) ∧
      ∀ η : ℝ, 0 < η → ∃ (H : ℕ) (ρF : lipClass M L → ShallowReLU H),
        (H : ℝ) ≤ 3 * (1 + M * L / η) ∧ ∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F) :=
  NeuralOperator.Torus.thm_torus_fno_generalization_argmin d h ν μ hU₀ hν Fstar ℓ hn hq hζ hζ1

/-- `thm:torus-fno-generalization` (Theorem 7.4; Theorem F.9), the statement of the paper (blueprint
label `thm:torus-fno-generalization-argmin-paper`): a minimizer `b̂_ℓ ∈ argmin` exists for every
sample, and on one measurable event of probability at least `1 - ζ` the bound with the universal
constant `C = 1408` and `√(log(2/ζ)/n)` holds for every minimizer, simultaneously for all `N`, all
`η` and all families of ReLU networks with `eq:F:rho-F-approx`; moreover `a_N(ℓ) → 0`, and for every
`η > 0` such a family of width `H ≤ 3(1 + ML/η)` exists. Mirrors
`NeuralOperator.Torus.thm_torus_fno_generalization_argmin_paper`. -/
theorem thm_torus_fno_generalization_argmin_paper (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsCompact U₀) (hν : ν U₀ᶜ = 0)
    (Fstar : lipClass M L) (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {ζ : ℝ} (hζ : 0 < ζ)
    (hζ1 : ζ < 1) :
    (∀ S : BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
          (QuerySpace (UnitAddTorus (Fin d)) T),
        ∃ Fhat : lipClass M L, IsERM ((picardSystem d h).solutionEval Fstar)
          (fun F : lipClass M L => (picardSystem d h).b F ℓ) S Fhat) ∧
      (∃ G : Set (BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
          (QuerySpace (UnitAddTorus (Fin d)) T)),
        MeasurableSet G ∧ 1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
        ∀ S ∈ G, ∀ (N H : ℕ) (η : ℝ) (ρF : lipClass M L → ShallowReLU H),
          (∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F)) →
          ∀ Fhat : lipClass M L,
          IsERM ((picardSystem d h).solutionEval Fstar)
            (fun F : lipClass M L => (picardSystem d h).b F ℓ) S Fhat →
          risk ν μ ((picardSystem d h).solutionEval Fstar)
              (fnoEmbed d N ℓ h.M_nonneg ρF Fhat) ≤
            4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + fourierError d h U₀ ℓ N) +
              M ^ 2 * (δ : ℝ) ^ (2 * ℓ) +
              1408 * M ^ 2 * √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) +
              1408 * M ^ 2 * √(Real.log (2 / ζ) / n)) ∧
      Tendsto (fun N : ℕ => fourierError d h U₀ ℓ N) atTop (𝓝 0) ∧
      ∀ η : ℝ, 0 < η → ∃ (H : ℕ) (ρF : lipClass M L → ShallowReLU H),
        (H : ℝ) ≤ 3 * (1 + M * L / η) ∧ ∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F) :=
  NeuralOperator.Torus.thm_torus_fno_generalization_argmin_paper d h ν μ hU₀ hν Fstar ℓ hn hq hζ
    hζ1

end TorusGeneralization

/-! ### `NeuralOperator/Torus/ParameterScaling.lean` -/

section TorusParameterScaling

open NeuralOperator.Torus

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-- `cor:F:parameter-scaling` (Corollary F.10, parameter choices for a prescribed risk), on the
Sobolev ball of initial data: `η ≍ ε`, `H = O(ε^{-1})`, `ℓ = O(1 + log ε^{-1})`, `N = O(ε^{-1/γ})`,
`|Λ_N| = O(ε^{-d/γ})` and `n ≥ C_n ε^{-2} log(2/ζ)` give risk at most `ε` with probability at least
`1 - ζ` (at most `ε + η_erm` for an `η_erm`-approximate empirical risk minimizer). Mirrors
`NeuralOperator.Torus.cor_F_parameter_scaling`. -/
theorem cor_F_parameter_scaling (h : KeyPara R M L T δ) {s₀ γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hγs : γ < s₀ - (d : ℝ) / 2) (R₀ : ℝ) :
    ∃ cη CH Cℓ CN Cn CΛ : ℝ, 0 < cη ∧ 0 < CH ∧ 0 < Cℓ ∧ 0 < CN ∧ 0 < Cn ∧ 0 < CΛ ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ (H : ℕ) (ρF : lipClass M L → ShallowReLU H) (ℓ N : ℕ),
          (∀ F : lipClass M L, IsReLUApprox L (cη * ε) F.val (ρF F)) ∧
          (H : ℝ) ≤ CH / ε ∧
          (ℓ : ℝ) ≤ Cℓ * (1 + Real.log (1 / ε)) ∧
          1 ≤ N ∧ (N : ℝ) ≤ CN * ε ^ (-1 / γ) ∧
          ((UnitAddTorus.fejerBox (Fin d) N).card : ℝ) ≤ CΛ * ε ^ (-(d : ℝ) / γ) ∧
          ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ n q : ℕ,
            Cn * Real.log (2 / ζ) / ε ^ 2 ≤ n → 0 < q →
            ∀ (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
              (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ],
              ν (sobolevData d R s₀ R₀)ᶜ = 0 → ∀ Fstar : lipClass M L,
                ∃ G : Set (BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
                    (QuerySpace (UnitAddTorus (Fin d)) T)),
                  MeasurableSet G ∧ 1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
                  ∀ S ∈ G, ∀ (ηerm : ℝ) (Fhat : lipClass M L),
                    IsApproxERM ((picardSystem d h).solutionEval Fstar)
                      (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ηerm Fhat →
                    risk ν μ ((picardSystem d h).solutionEval Fstar)
                        (fnoEmbed d N ℓ h.M_nonneg ρF Fhat) ≤ ε + ηerm :=
  NeuralOperator.Torus.cor_F_parameter_scaling d h hγ0 hγ1 hγs R₀

end TorusParameterScaling

/-! ### `NeuralOperator/Torus/Rollout.lean` -/

section TorusRollout

open NeuralOperator.Torus

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-- `thm:F:long-time-fno` (Theorem F.12, long-time rollout of the Picard-type FNO): the block risk
of the `j`-th block is at most `(∑_{r ≤ j} (1/(1-δ))^r)² ε_loc²`, for every Borel measurable local
model with values in `U_M`. Mirrors `NeuralOperator.Torus.thm_F_long_time_fno`. -/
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
        ((picardSystem d h).localError (torusTrace d h) Fstar U₀ κ Γhat).toReal ^ 2 :=
  NeuralOperator.Torus.thm_F_long_time_fno d h Fstar ν μ hU₀ κ hΓ hpos hj

/-- The two bounds of `rem:F:oracle-long-time-local-error` (Remark F.13, oracle local-error
specialization) on an arbitrary compact set `K` of initial data (blueprint label
`lem:F:oracle-local-error-on-compact`): the oracle FNO is within `M δ^ℓ + (1-δ^ℓ)/(1-δ) · Tη + a_N`
of the solution operator on `K`, with `a_N → 0`, and the block risks are bounded accordingly
whenever the rollout states lie in `K`. Mirrors
`NeuralOperator.Torus.rem_F_oracle_long_time_local_error`. -/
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
              (M * (δ : ℝ) ^ ℓ + (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a N) ^ 2 :=
  NeuralOperator.Torus.rem_F_oracle_long_time_local_error d h Fstar hK ℓ

end TorusRollout

/-! ### `NeuralOperator/Torus/RolloutHolder.lean`, section `OracleLocalError` -/

section TorusRolloutHolder

open NeuralOperator.Torus

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-- `rem:F:oracle-long-time-local-error` (Remark F.13, oracle local-error specialization), with the
common compact set of the paper: for `0 < γ < min{s₀ - d/2, 1}` there are `B` and `C_γ` such that
the Hölder ball `K = {v ∈ U_{0,R} : [v]_{C^{0,γ}} ≤ B}` (`Torus.holderData`) is compact, contains
the Sobolev ball `U₀` and all rollout states of the oracle FNO from `U₀`, for all `N`, `ℓ`, `η` and
`κ`; `a_{N,K}(ℓ) ≤ C_γ N^{-γ}` for `N ≥ 1` (and `≤ C_γ (N+1)^{-γ}` for all `N`), uniformly in `ℓ`;
and the sup bound on `K`, the bound of the local error and the bound of the block risks hold with `M
δ^ℓ + (1-δ^ℓ)/(1-δ) · Tη + a_{N,K}(ℓ)`. Mirrors
`NeuralOperator.Torus.rem_F_oracle_long_time_local_error_holder`. -/
theorem rem_F_oracle_long_time_local_error_holder (h : KeyPara R M L T δ) {s₀ γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hγs : γ < s₀ - (d : ℝ) / 2) (R₀ : ℝ) :
    ∃ B Cγ : ℝ, 0 ≤ B ∧ 0 < Cγ ∧
      IsCompact (holderData d R γ B) ∧
      sobolevData d R s₀ R₀ ⊆ holderData d R γ B ∧
      (∀ ℓ N : ℕ, fourierError d h (holderData d R γ B) ℓ N ≤ Cγ * ((N : ℝ) + 1) ^ (-γ)) ∧
      (∀ ℓ N : ℕ, 1 ≤ N → fourierError d h (holderData d R γ B) ℓ N ≤ Cγ * (N : ℝ) ^ (-γ)) ∧
      ∀ (Fstar : lipClass M L) (N ℓ H : ℕ) (η : ℝ) (ρ : ShallowReLU H),
        IsReLUApprox L η Fstar.val ρ →
        (∀ κ : ℕ, (picardSystem d h).rolloutStates (torusTrace d h) Fstar
            (sobolevData d R s₀ R₀) κ (fno d N ℓ h.M_nonneg ρ) ⊆ holderData d R γ B) ∧
        (∀ v ∈ holderData d R γ B,
          dist (fno d N ℓ h.M_nonneg ρ v) ((picardSystem d h).solution Fstar v) ≤
            M * (δ : ℝ) ^ ℓ + (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η +
              fourierError d h (holderData d R γ B) ℓ N) ∧
        (∀ κ : ℕ, ((picardSystem d h).localError (torusTrace d h) Fstar
            (sobolevData d R s₀ R₀) κ (fno d N ℓ h.M_nonneg ρ)).toReal ≤
          M * (δ : ℝ) ^ ℓ + (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η +
            fourierError d h (holderData d R γ B) ℓ N) ∧
        ∀ (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
          (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
          (κ j : ℕ),
          ν ((picardSystem d h).admissibleSet (torusTrace d h) Fstar
            (sobolevData d R s₀ R₀) κ) ≠ 0 → j < κ →
          (picardSystem d h).blockRisk (torusTrace d h) Fstar ν μ (sobolevData d R s₀ R₀) κ
              (fno d N ℓ h.M_nonneg ρ) j ≤
            (∑ r ∈ Finset.range (j + 1), (1 / (1 - (δ : ℝ))) ^ r) ^ 2 *
              (M * (δ : ℝ) ^ ℓ + (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η +
                fourierError d h (holderData d R γ B) ℓ N) ^ 2 :=
  NeuralOperator.Torus.rem_F_oracle_long_time_local_error_holder d h hγ0 hγ1 hγs R₀

end TorusRolloutHolder

end NeuralOperator.Challenge

/-!
## Second manuscript (library `LongTime`)

Long-time prediction with learned solution operators (a draft; the labels are those of the
draft).
-/

namespace LongTime.Challenge

/-! ### `LongTime/Deterministic/Propagation.lean` -/

section Propagation

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

variable {U : Type*} [PseudoMetricSpace U]

/-- `prop:propagation` (finite-time error propagation), for one input and for a class of inputs.
Mirrors `LongTime.prop_propagation`. -/
theorem prop_propagation (Φstar Φhat : U → U) (C : Set U) {J : ℕ} {K : ℕ → ℝ≥0}
    (hK : ∀ k < J, LipschitzWith (K k) Φhat^[k]) :
    (∀ u : U, rolloutError Φhat Φstar J u ≤
      ∑ j ∈ Finset.range J, (K (J - 1 - j) : ℝ) * rolloutError Φhat Φstar 1 (Φstar^[j] u)) ∧
    supRolloutError Φhat Φstar C J ≤
      ∑ j ∈ Finset.range J,
        (K (J - 1 - j) : ℝ≥0∞) * supRolloutError Φhat Φstar (Φstar^[j] '' C) 1 :=
  LongTime.prop_propagation Φstar Φhat C hK

end Propagation

/-! ### `LongTime/Deterministic/Local.lean`, section `FixedPoint` -/

section LocalFixedPoint

open MeasureTheory Filter Topology Metric Function
open scoped ENNReal NNReal

variable {U : Type*}

variable [MetricSpace U] [CompleteSpace U] {Φstar Φhat : U → U} {C : Set U} {ustar : U}
  {R : ℝ} {J₀ : ℕ} {δstar δhat : ℝ≥0}

/-- `thm:local` (error near a stable fixed point). Mirrors `LongTime.thm_local`. -/
theorem thm_local (h : LocalAssumption Φstar Φhat C ustar R J₀ δstar δhat) (hC : C.Nonempty) :
    (∀ J, J₀ ≤ J → supRolloutError Φhat Φstar C J ≤
      ENNReal.ofReal (localBound R δstar δhat (dist (Φhat ustar) ustar) (J - J₀))) ∧
    Antitone (localBound R δstar δhat (dist (Φhat ustar) ustar)) ∧
    ∃ uhat : U,
      (uhat ∈ closedBall ustar R ∧ IsFixedPt Φhat uhat ∧
        ∀ v ∈ closedBall ustar R, IsFixedPt Φhat v → v = uhat) ∧
      (∀ J, J₀ ≤ J → ∀ u ∈ C, |rolloutError Φhat Φstar J u - dist uhat ustar| ≤
        2 * R * (δhat : ℝ) ^ (J - J₀) + R * (δstar : ℝ) ^ (J - J₀)) ∧
      TendstoUniformlyOn (fun J u => rolloutError Φhat Φstar J u) (fun _ => dist uhat ustar)
        atTop C ∧
      Tendsto (fun J => supRolloutError Φhat Φstar C J) atTop (𝓝 (edist uhat ustar)) ∧
      dist (Φhat ustar) ustar / (1 + δhat) ≤ dist uhat ustar ∧
      dist uhat ustar ≤ dist (Φhat ustar) ustar / (1 - δhat) ∧
      (Tendsto (fun J => supRolloutError Φhat Φstar C J) atTop (𝓝 0) ↔
        Φhat ustar = ustar) :=
  LongTime.thm_local h hC

end LocalFixedPoint

/-! ### `LongTime/Deterministic/Local.lean`, section `Known` -/

section LocalKnown

open MeasureTheory Filter Topology Metric Function
open scoped ENNReal NNReal

variable {U : Type*}

variable [PseudoMetricSpace U] {Φstar Φhat : U → U} {C : Set U} {ustar : U} {R : ℝ}
  {J₀ : ℕ} {δstar δhat : ℝ≥0}

/-- `rem:known` (Remark 3.3, a known equilibrium), deterministic part: if `Φ̂(u_*) = u_*`, then
`e_1(Φ̂; u_*) = 0`, `ass:local` holds and `E_J ≤ R δ_*^{J-J₀} + R δ̂^{J-J₀} → 0`. Mirrors
`LongTime.rem_known`. -/
theorem rem_known (hR : 0 < R) (hδstar : δstar < 1) (hδhat : δhat < 1)
    (hfix : Φstar ustar = ustar)
    (hentry_true : ∀ u ∈ C, Φstar^[J₀] u ∈ closedBall ustar R)
    (hentry_model : ∀ u ∈ C, Φhat^[J₀] u ∈ closedBall ustar R)
    (hlip_true : LipschitzOnWith δstar Φstar (closedBall ustar R))
    (hlip_model : LipschitzOnWith δhat Φhat (closedBall ustar R))
    (hknown : Φhat ustar = ustar) :
    rolloutError Φhat Φstar 1 ustar = 0 ∧
    LocalAssumption Φstar Φhat C ustar R J₀ δstar δhat ∧
    (∀ J, J₀ ≤ J → supRolloutError Φhat Φstar C J ≤
      ENNReal.ofReal (R * (δstar : ℝ) ^ (J - J₀) + R * (δhat : ℝ) ^ (J - J₀))) ∧
    Tendsto (fun J => supRolloutError Φhat Φstar C J) atTop (𝓝 0) :=
  LongTime.rem_known hR hδstar hδhat hfix hentry_true hentry_model hlip_true hlip_model hknown

end LocalKnown

/-! ### `LongTime/Deterministic/Local.lean`, section `Refined` -/

section LocalRefined

open MeasureTheory Filter Topology Metric Function
open scoped ENNReal NNReal

variable {U : Type*}

variable [PseudoMetricSpace U] {Φstar Φhat : U → U} {C : Set U} {ustar : U} {R : ℝ}
  {J₀ : ℕ} {δstar δhat : ℝ≥0}

/-- `prop:refined` (dependence on the error at entry), for the worst-case error of a class of
inputs. Mirrors `LongTime.prop_refined`. -/
theorem prop_refined (h : LocalAssumption Φstar Φhat C ustar R J₀ δstar δhat) {η : ℝ≥0}
    (hη : ∀ u ∈ closedBall ustar R,
      dist (Φhat u) (Φstar u) ≤ dist (Φhat ustar) ustar + η * dist u ustar)
    (k : ℕ) :
    supRolloutError Φhat Φstar C (J₀ + k) ≤
      (δhat : ℝ≥0∞) ^ k * supRolloutError Φhat Φstar C J₀ +
        η * trueRadius Φstar C ustar J₀ *
          ∑ i ∈ Finset.range k, (δhat : ℝ≥0∞) ^ (k - 1 - i) * (δstar : ℝ≥0∞) ^ i +
        ENNReal.ofReal ((1 - (δhat : ℝ) ^ k) / (1 - δhat) * dist (Φhat ustar) ustar) :=
  LongTime.prop_refined h hη k

end LocalRefined

/-! ### `LongTime/Stat/LocalBound.lean` -/

section LocalBound

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

variable {U : Type*} [PseudoMetricSpace U]

/-- `lem:ball` (a local bound: from a mean square to a value at a point). Mirrors
`LongTime.lem_ball`. -/
theorem lem_ball [MeasurableSpace U] [OpensMeasurableSpace U] {P : Measure U}
    [IsFiniteMeasure P] {h : U → ℝ}
    (hint : Integrable (fun w => h w ^ 2) P) {u : U} {r η : ℝ} (hη : 0 ≤ η)
    (hloc : ∀ w ∈ ball u r, h u ≤ h w + η * dist u w) (hpos : 0 < P (ball u r)) :
    h u ≤ η * r + Real.sqrt (∫ w, h w ^ 2 ∂P) / Real.sqrt (P.real (ball u r)) :=
  LongTime.lem_ball hint hη hloc hpos

end LocalBound

/-! ### `LongTime/Stat/Late.lean` -/

section Late

open MeasureTheory Filter Topology Metric Function
open scoped ENNReal NNReal

variable {U : Type*} [MetricSpace U] [CompleteSpace U] [SecondCountableTopology U]
  [MeasurableSpace U] [BorelSpace U]
  {Φstar Φhat : U → U} {ustar : U} {R D : ℝ} {δhat : ℝ≥0}

/-- `thm:late` (limiting test risk), for one fixed measurable map. Mirrors `LongTime.thm_late`. -/
theorem thm_late {Ptest Ptrain : Measure U} [IsProbabilityMeasure Ptest]
    [IsProbabilityMeasure Ptrain] (hstat : StatAssumption Φstar Φhat D)
    (hattr : AttractionAssumption Φstar Φhat Ptest ustar R δhat)
    (hb : dist (Φhat ustar) ustar ≤ (1 - δhat) * R)
    (hentry : ∀ᵐ u ∂Ptest, ∃ j : ℕ, Φhat^[j] u ∈ closedBall ustar R) :
    (∃ uhat : U,
      (uhat ∈ closedBall ustar R ∧ IsFixedPt Φhat uhat ∧
        ∀ v ∈ closedBall ustar R, IsFixedPt Φhat v → v = uhat) ∧
      Tendsto (fun J => Real.sqrt (risk Φhat Φstar Ptest J)) atTop (𝓝 (dist uhat ustar)) ∧
      dist (Φhat ustar) ustar / (1 + δhat) ≤ dist uhat ustar ∧
      dist uhat ustar ≤ dist (Φhat ustar) ustar / (1 - δhat)) ∧
    (ustar ∈ Ptrain.support → ∀ η : ℝ, 0 ≤ η →
      (∀ w ∈ closedBall ustar R,
        dist (Φhat ustar) ustar ≤ dist (Φhat w) (Φstar w) + η * dist w ustar) →
      ∀ r : ℝ, 0 < r → r ≤ R →
        dist (Φhat ustar) ustar ≤
          η * r + Real.sqrt (risk Φhat Φstar Ptrain 1 / Ptrain.real (ball ustar r))) :=
  LongTime.thm_late hstat hattr hb hentry

omit [CompleteSpace U] in
/-- `rem:known` (Remark 3.3, a known equilibrium), statistical part (blueprint label
`rem:known-late`): if `Φ̂(u_*) = u_*`, the test risk `L_J` tends to `0`, without a local mass
condition. Mirrors `LongTime.rem_known_late`. -/
theorem rem_known_late {Ptest : Measure U} [IsProbabilityMeasure Ptest]
    (hstat : StatAssumption Φstar Φhat D)
    (hattr : AttractionAssumption Φstar Φhat Ptest ustar R δhat)
    (hentry : ∀ᵐ u ∂Ptest, ∃ j : ℕ, Φhat^[j] u ∈ closedBall ustar R)
    (hknown : Φhat ustar = ustar) :
    rolloutError Φhat Φstar 1 ustar = 0 ∧
    Tendsto (fun J => risk Φhat Φstar Ptest J) atTop (𝓝 0) :=
  LongTime.rem_known_late hstat hattr hentry hknown

/-- `cor:power` (local training mass). Mirrors `LongTime.cor_power`. -/
theorem cor_power {Ptest Ptrain : Measure U} [IsProbabilityMeasure Ptest]
    [IsProbabilityMeasure Ptrain] (hstat : StatAssumption Φstar Φhat D)
    (hattr : AttractionAssumption Φstar Φhat Ptest ustar R δhat)
    (hb : dist (Φhat ustar) ustar ≤ (1 - δhat) * R)
    (hentry : ∀ᵐ u ∂Ptest, ∃ j : ℕ, Φhat^[j] u ∈ closedBall ustar R)
    {cP α R₀ η ε : ℝ} (hc : 0 < cP) (hα : 0 < α) (hR₀ : 0 < R₀) (hR₀R : R₀ ≤ R)
    (hmass : ∀ r : ℝ, 0 < r → r ≤ R₀ → cP * r ^ α ≤ Ptrain.real (ball ustar r))
    (hη : 0 ≤ η)
    (hH : ∀ w ∈ closedBall ustar R,
      dist (Φhat ustar) ustar ≤ dist (Φhat w) (Φstar w) + η * dist w ustar)
    (hε : 0 ≤ ε) (hgood : risk Φhat Φstar Ptrain 1 ≤ ε ^ 2)
    (hεR : ε ^ (2 / (α + 2)) ≤ R₀) :
    ∃ ℓ : ℝ, Tendsto (fun J => risk Φhat Φstar Ptest J) atTop (𝓝 ℓ) ∧
      ℓ ≤ (η + (Real.sqrt cP)⁻¹) ^ 2 / (1 - δhat) ^ 2 * (ε ^ 2) ^ (2 / (α + 2)) :=
  LongTime.cor_power hstat hattr hb hentry hc hα hR₀ hR₀R hmass hη hH hε hgood hεR

end Late

/-! ### `LongTime/Stat/Direct.lean`, section `Direct` -/

section Direct

open MeasureTheory Filter Topology Metric Function
open scoped ENNReal NNReal

variable {U : Type*}

variable [MetricSpace U] [CompleteSpace U] [SecondCountableTopology U] [MeasurableSpace U]
  [BorelSpace U]

/-- `thm:direct` (direct bound from the empirical risk). Mirrors `LongTime.thm_direct`. -/
theorem thm_direct {n : ℕ} (hn : 0 < n) (Ptrain Ptest : Measure U)
    [IsProbabilityMeasure Ptrain] [IsProbabilityMeasure Ptest] (Φstar : U → U) (ustar : U)
    {R R₀ cP α D : ℝ} {δhat Lstar : ℝ≥0}
    (hR₀ : 0 < R₀) (hR₀R : R₀ ≤ R) (hc : 0 < cP) (hα : 0 < α)
    (hmass : ∀ r : ℝ, 0 < r → r ≤ R₀ → cP * r ^ α ≤ Ptrain.real (ball ustar r))
    (hLstar : LipschitzOnWith Lstar Φstar (closedBall ustar R))
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ A : Set (Fin n → U), MeasurableSet A ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => Ptrain).real A ∧
      ∀ S ∈ A, ∀ Φhat : U → U,
        StatAssumption Φstar Φhat D →
        AttractionAssumption Φstar Φhat Ptest ustar R δhat →
        dist (Φhat ustar) ustar ≤ (1 - δhat) * R →
        (∀ᵐ u ∂Ptest, ∃ j : ℕ, Φhat^[j] u ∈ closedBall ustar R) →
        ∃ ℓ : ℝ, Tendsto (fun J => risk Φhat Φstar Ptest J) atTop (𝓝 ℓ) ∧
          ℓ ≤ Cloc δhat Lstar cP α D R₀ *
            max (empRisk Φhat Φstar S ^ (2 / (α + 2))) ((Real.log (2 / ζ) / n) ^ (2 / α)) :=
  LongTime.thm_direct hn Ptrain Ptest Φstar ustar hR₀ hR₀R hc hα hmass hLstar hζ hζ1

end Direct

/-! ### `LongTime/Stat/Uniform.lean` -/

section Uniform

open MeasureTheory Filter Topology Metric Function
open scoped ENNReal NNReal

variable {U : Type*}

variable [PseudoMetricSpace U] [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]

/-- `eq:tail` (the tail inequality in the proof of `thm:uniform`), for one fixed map and each pair
`J ≥ N ≥ 0`: under `ass:stat` and `ass:attraction` for a probability law `Π_test`, if `b =
d(Φ̂(u_*), u_*) ≤ (1 - δ̂) R`, then `√L_J[Φ̂, Π_test] ≤ (1 + D/R)(√L_N[Φ̂, Π_test] + s_N) + b/(1 -
δ̂) + s_J`, where `s_j` is the root mean square distance of the `j`-th true state to `u_*` under
`Π_test` and `D` bounds the diameter of the state space. The supremum over `J ≥ N` of the draft is
not formed. Mirrors `LongTime.eq_tail`. -/
theorem eq_tail {Φstar Φhat : U → U} {D : ℝ} {Ptest : Measure U} [IsProbabilityMeasure Ptest]
    {ustar : U} {R : ℝ} {δhat : ℝ≥0} (hstat : StatAssumption Φstar Φhat D)
    (hatt : AttractionAssumption Φstar Φhat Ptest ustar R δhat)
    (hb : dist (Φhat ustar) ustar ≤ (1 - δhat) * R) {N J : ℕ} (hNJ : N ≤ J) :
    Real.sqrt (risk Φhat Φstar Ptest J) ≤
      (1 + D / R) * (Real.sqrt (risk Φhat Φstar Ptest N) +
          Real.sqrt (∫ u, dist (Φstar^[N] u) ustar ^ 2 ∂Ptest)) +
        dist (Φhat ustar) ustar / (1 - δhat) +
        Real.sqrt (∫ u, dist (Φstar^[J] u) ustar ^ 2 ∂Ptest) :=
  LongTime.eq_tail hstat hatt hb hNJ

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `eq:fixed-horizon` (fixed horizons, in the proof of `thm:uniform`), for random fits `Φ̂_n(ω)` on
a probability space of training outcomes: if the fits are jointly measurable in the outcome and the
input, `ass:stat` holds for every outcome, for almost every outcome the fits have a common Lipschitz
bound (it may depend on the outcome), `supp Π_j ⊆ supp Π_train` for `j < N`, where `Π_j` is the law
of the `j`-th true state under the finite measure `Π_test`, and `L[Φ̂_n, Π_train] → 0` in
probability, then `max_{J ≤ N} L_J[Φ̂_n, Π_test] → 0` in probability: for every `ε > 0` the
probability that `L_J[Φ̂_n, Π_test] > ε` for some `J ≤ N` tends to `0`. Mirrors
`LongTime.eq_fixed_horizon`. -/
theorem eq_fixed_horizon (μ : Measure Ω) [IsProbabilityMeasure μ] {Φstar : U → U}
    {Φhat : ℕ → Ω → U → U} {D : ℝ} {Ptrain Ptest : Measure U} [IsFiniteMeasure Ptrain]
    [IsFiniteMeasure Ptest] (hmeas : ∀ n, Measurable fun p : Ω × U => Φhat n p.1 p.2)
    (hstat : ∀ n ω, StatAssumption Φstar (Φhat n ω) D)
    (hlip : ∀ᵐ ω ∂μ, ∃ L : ℝ≥0, ∀ n, LipschitzWith L (Φhat n ω))
    {N : ℕ} (hsupp : ∀ j < N, (Ptest.map Φstar^[j]).support ⊆ Ptrain.support)
    (htrain : TendstoInMeasure μ (fun n ω => risk (Φhat n ω) Φstar Ptrain 1) atTop 0) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ∃ J ≤ N, ε < risk (Φhat n ω) Φstar Ptest J}) atTop
      (𝓝 0) :=
  LongTime.eq_fixed_horizon μ hmeas hstat hlip hsupp htrain

/-- `eq:uniform` (the display of `thm:uniform`), with "`L[Φ̂_n, Π_train] → 0` in probability" as the
hypothesis on the training risk: for random fits `Φ̂_n(ω)` on a probability space of training
outcomes that are jointly measurable in the outcome and the input, with `ass:stat` for every outcome
and, for almost every outcome, `ass:attraction` with the same `u_*`, `R`, `δ̂` for all `n` and a
common Lipschitz bound of the fits (it may depend on the outcome), for a probability law `Π_test`, a
finite measure `Π_train` and `supp Π_j ⊆ supp Π_train` for all `j ≥ 0`, the real-valued supremum
`sup_{J ≥ 0} L_J[Φ̂_n, Π_test]` tends to `0` in probability (`MeasureTheory.TendstoInMeasure`).
Mirrors `LongTime.eq_uniform`. -/
theorem eq_uniform (μ : Measure Ω) [IsProbabilityMeasure μ] {Φstar : U → U}
    {Φhat : ℕ → Ω → U → U} {D : ℝ} {Ptrain Ptest : Measure U} [IsFiniteMeasure Ptrain]
    [IsProbabilityMeasure Ptest] {ustar : U} {R : ℝ} {δhat : ℝ≥0}
    (hmeas : ∀ n, Measurable fun p : Ω × U => Φhat n p.1 p.2)
    (hstat : ∀ n ω, StatAssumption Φstar (Φhat n ω) D)
    (hatt : ∀ᵐ ω ∂μ, ∀ n, AttractionAssumption Φstar (Φhat n ω) Ptest ustar R δhat)
    (hlip : ∀ᵐ ω ∂μ, ∃ L : ℝ≥0, ∀ n, LipschitzWith L (Φhat n ω))
    (hsupp : ∀ j : ℕ, (Ptest.map Φstar^[j]).support ⊆ Ptrain.support)
    (htrain : TendstoInMeasure μ (fun n ω => risk (Φhat n ω) Φstar Ptrain 1) atTop 0) :
    TendstoInMeasure μ (fun n ω => ⨆ J, risk (Φhat n ω) Φstar Ptest J) atTop 0 :=
  LongTime.eq_uniform μ hmeas hstat hatt hlip hsupp htrain

/-- `thm:uniform` (uniform consistency), with "`L[Φ̂_n, Π_train] → 0` in probability" as the
hypothesis on the training risk (the draft obtains it from `eq:good`: see `thm_uniform_of_good`).
Under the hypotheses of `eq_uniform` (jointly measurable random fits, `ass:stat` for every outcome,
`ass:attraction` with common `u_*`, `R`, `δ̂` and a common Lipschitz bound for almost every outcome,
a probability law `Π_test`, a finite measure `Π_train`, `supp Π_j ⊆ supp Π_train` for all `j ≥ 0`):
for every `ε > 0` the probability that `L_J[Φ̂_n, Π_test] > ε` for some `J ≥ 0` tends to `0` as `n →
∞`. Mirrors `LongTime.thm_uniform`. -/
theorem thm_uniform (μ : Measure Ω) [IsProbabilityMeasure μ] {Φstar : U → U}
    {Φhat : ℕ → Ω → U → U} {D : ℝ} {Ptrain Ptest : Measure U} [IsFiniteMeasure Ptrain]
    [IsProbabilityMeasure Ptest] {ustar : U} {R : ℝ} {δhat : ℝ≥0}
    (hmeas : ∀ n, Measurable fun p : Ω × U => Φhat n p.1 p.2)
    (hstat : ∀ n ω, StatAssumption Φstar (Φhat n ω) D)
    (hatt : ∀ᵐ ω ∂μ, ∀ n, AttractionAssumption Φstar (Φhat n ω) Ptest ustar R δhat)
    (hlip : ∀ᵐ ω ∂μ, ∃ L : ℝ≥0, ∀ n, LipschitzWith L (Φhat n ω))
    (hsupp : ∀ j : ℕ, (Ptest.map Φstar^[j]).support ⊆ Ptrain.support)
    (htrain : TendstoInMeasure μ (fun n ω => risk (Φhat n ω) Φstar Ptrain 1) atTop 0) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ∃ J, ε < risk (Φhat n ω) Φstar Ptest J}) atTop (𝓝 0) :=
  LongTime.thm_uniform μ hmeas hstat hatt hlip hsupp htrain

/-- `thm:uniform` with the hypotheses of the draft (blueprint label `cor:lt-uniform-good`): in the
setting of `thm_uniform`, in the place of the convergence of the training risk, `eq:good` holds for
every `n` (the probability of `L[Φ̂_n, Π_train] ≤ ε_n²` is at least `1 - ζ_n`) with almost
everywhere measurable `ε_n ≥ 0`, `ε_n → 0` in probability and `ζ_n → 0`. The conclusion has both
forms: the one of `eq_uniform` and the one of `thm_uniform`. Mirrors
`LongTime.thm_uniform_of_good`. -/
theorem thm_uniform_of_good (μ : Measure Ω) [IsProbabilityMeasure μ] {Φstar : U → U}
    {Φhat : ℕ → Ω → U → U} {D : ℝ} {Ptrain Ptest : Measure U} [IsFiniteMeasure Ptrain]
    [IsProbabilityMeasure Ptest] {ustar : U} {R : ℝ} {δhat : ℝ≥0} {ε : ℕ → Ω → ℝ} {ζ : ℕ → ℝ}
    (hmeas : ∀ n, Measurable fun p : Ω × U => Φhat n p.1 p.2)
    (hstat : ∀ n ω, StatAssumption Φstar (Φhat n ω) D)
    (hatt : ∀ᵐ ω ∂μ, ∀ n, AttractionAssumption Φstar (Φhat n ω) Ptest ustar R δhat)
    (hlip : ∀ᵐ ω ∂μ, ∃ L : ℝ≥0, ∀ n, LipschitzWith L (Φhat n ω))
    (hsupp : ∀ j : ℕ, (Ptest.map Φstar^[j]).support ⊆ Ptrain.support)
    (hεm : ∀ n, AEMeasurable (ε n) μ) (hε0 : ∀ n ω, 0 ≤ ε n ω)
    (hgood : ∀ n, 1 - ζ n ≤ μ.real {ω | risk (Φhat n ω) Φstar Ptrain 1 ≤ ε n ω ^ 2})
    (hε : TendstoInMeasure μ ε atTop 0) (hζ : Tendsto ζ atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n ω => ⨆ J, risk (Φhat n ω) Φstar Ptest J) atTop 0 ∧
      ∀ η > 0, Tendsto (fun n => μ {ω | ∃ J, η < risk (Φhat n ω) Φstar Ptest J}) atTop
        (𝓝 0) :=
  LongTime.thm_uniform_of_good μ hmeas hstat hatt hlip hsupp hεm hε0 hgood hε hζ

end Uniform

/-! ### `LongTime/Stat/FiniteHorizon.lean` -/

section FiniteHorizon

open MeasureTheory Filter Topology Metric Function
open scoped ENNReal NNReal

variable {U : Type*}

variable [PseudoMetricSpace U] [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
  {Φstar Φhat : U → U} {D : ℝ}

/-- `thm:finite-risk` (finite horizons), for one fixed measurable map that is `L`-Lipschitz, both
displays: `√L_J[Φ̂, Π_test] ≤ ∑_{j<J} L^{J-1-j} √L[Φ̂, Π_j]`, where `Π_j` is the law of the `j`-th
true state (`eq:risk-propagation`), and, if `Π_j ≤ C_j Π_train` for `j < J` and the one-step
training risk is at most `ε²` (the event of `eq:good`), `√L_J[Φ̂, Π_test] ≤ ε ∑_{j<J} L^{J-1-j}
√C_j` (`eq:density`). Mirrors `LongTime.thm_finite_risk`. -/
theorem thm_finite_risk {Ptest Ptrain : Measure U} [IsFiniteMeasure Ptest]
    [IsFiniteMeasure Ptrain] (hstat : StatAssumption Φstar Φhat D) {L : ℝ≥0}
    (hL : LipschitzWith L Φhat) (J : ℕ) :
    Real.sqrt (risk Φhat Φstar Ptest J) ≤
      ∑ j ∈ Finset.range J,
        (L : ℝ) ^ (J - 1 - j) * Real.sqrt (risk Φhat Φstar (Ptest.map Φstar^[j]) 1) ∧
    ∀ (Cd : ℕ → ℝ≥0) (ε : ℝ),
      (∀ j < J, ∀ B, MeasurableSet B → Ptest.map Φstar^[j] B ≤ Cd j * Ptrain B) →
      0 ≤ ε → risk Φhat Φstar Ptrain 1 ≤ ε ^ 2 →
      Real.sqrt (risk Φhat Φstar Ptest J) ≤
        ε * ∑ j ∈ Finset.range J, (L : ℝ) ^ (J - 1 - j) * Real.sqrt (Cd j) :=
  LongTime.thm_finite_risk hstat hL J

/-- `eq:miss` (fraction outside the ball): under the conditions of `eq:density` for `J₀`, if the
test law is carried by `𝒞` and `R_𝒞(J₀T) < R`, the test mass of the inputs whose prediction at step
`J₀` is outside the closed ball of radius `R` about `u_*` is at most `ε² (∑_{j<J₀} L^{J₀-1-j} √C_j)²
/ (R - R_𝒞(J₀T))²`. Mirrors `LongTime.eq_miss`. -/
theorem eq_miss {Ptest Ptrain : Measure U} [IsFiniteMeasure Ptest] [IsFiniteMeasure Ptrain]
    (hstat : StatAssumption Φstar Φhat D) {L : ℝ≥0} (hL : LipschitzWith L Φhat) {J₀ : ℕ}
    {Cd : ℕ → ℝ≥0}
    (hCd : ∀ j < J₀, ∀ B, MeasurableSet B → Ptest.map Φstar^[j] B ≤ Cd j * Ptrain B)
    {ε : ℝ} (hε : 0 ≤ ε) (hgood : risk Φhat Φstar Ptrain 1 ≤ ε ^ 2)
    {C : Set U} (hC : ∀ᵐ u ∂Ptest, u ∈ C) {ustar : U} {R : ℝ}
    (hR : trueRadius Φstar C ustar J₀ < ENNReal.ofReal R) :
    Ptest.real {u | Φhat^[J₀] u ∉ closedBall ustar R} ≤
      ε ^ 2 * (∑ j ∈ Finset.range J₀, (L : ℝ) ^ (J₀ - 1 - j) * Real.sqrt (Cd j)) ^ 2 /
        (R - (trueRadius Φstar C ustar J₀).toReal) ^ 2 :=
  LongTime.eq_miss hstat hL hCd hε hgood hC hR

/-- `prop:entry` (uniform entry), for one fixed measurable map: with `𝒦 = ⋃_{j<J₀} Φ_*^j(𝒞)`
(`visitedSet`) and `p(r) = inf_{u ∈ 𝒦} Π_train(B_r(u))` (`infBallMass`), if `e_1(Φ̂; u) ≤ e_1(Φ̂; w)
+ η d(u, w)` for `u ∈ 𝒦` and `w ∈ B_r(u)` (in the draft `η = Lip(Φ̂ - Φ_*)`), the one-step training
risk is at most `ε²` (the event of `eq:good`), `p(r) > 0` and `R_𝒞(J₀T) + (η r + ε/√p(r)) ∑_{j<J₀}
L^j ≤ R` (`eq:entry-data`), then `R_𝒞(J₀T) + E_{J₀}[Φ̂, 𝒞] ≤ R` (`eq:entry`). Mirrors
`LongTime.prop_entry`. -/
theorem prop_entry {Ptrain : Measure U} [IsFiniteMeasure Ptrain]
    (hstat : StatAssumption Φstar Φhat D) {L : ℝ≥0} (hL : LipschitzWith L Φhat) (C : Set U)
    (ustar : U) {R : ℝ} (J₀ : ℕ) {η ε r : ℝ} (hη : 0 ≤ η)
    (hH : ∀ u ∈ visitedSet Φstar C J₀, ∀ w ∈ ball u r,
      dist (Φhat u) (Φstar u) ≤ dist (Φhat w) (Φstar w) + η * dist u w)
    (hε : 0 ≤ ε) (hgood : risk Φhat Φstar Ptrain 1 ≤ ε ^ 2)
    (hp : 0 < infBallMass Ptrain (visitedSet Φstar C J₀) r)
    (h : trueRadius Φstar C ustar J₀ +
        ENNReal.ofReal
          ((η * r + ε / Real.sqrt (infBallMass Ptrain (visitedSet Φstar C J₀) r).toReal) *
            ∑ j ∈ Finset.range J₀, (L : ℝ) ^ j) ≤
      ENNReal.ofReal R) :
    trueRadius Φstar C ustar J₀ + supRolloutError Φhat Φstar C J₀ ≤ ENNReal.ofReal R :=
  LongTime.prop_entry hstat hL C ustar J₀ hη hH hε hgood hp h

end FiniteHorizon

/-! ### `LongTime/Stat/Transfer.lean` -/

section Transfer

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

variable {U : Type*} [PseudoMetricSpace U] [MeasurableSpace U] [OpensMeasurableSpace U]

/-- `prop:transfer` (support and transfer of errors): for finite measures `Π`, `Π′` on a bounded
separable metric space, `supp Π′ ⊆ supp Π` if and only if, for every sequence of nonnegative
`1`-Lipschitz functions `h_k`, `‖h_k‖_{L²(Π)} → 0` implies `‖h_k‖_{L²(Π′)} → 0`. Mirrors
`LongTime.prop_transfer`. -/
theorem prop_transfer [SecondCountableTopology U] {P P' : Measure U} [IsFiniteMeasure P]
    [IsFiniteMeasure P'] {D : ℝ} (hD : ∀ u v : U, dist u v ≤ D) :
    P'.support ⊆ P.support ↔
      ∀ h : ℕ → U → ℝ, (∀ k u, 0 ≤ h k u) → (∀ k, LipschitzWith 1 (h k)) →
        Tendsto (fun k => Real.sqrt (∫ u, h k u ^ 2 ∂P)) atTop (𝓝 0) →
        Tendsto (fun k => Real.sqrt (∫ u, h k u ^ 2 ∂P')) atTop (𝓝 0) :=
  LongTime.prop_transfer hD

end Transfer

/-! ### `LongTime/Stat/Dyadic.lean` -/

section Dyadic

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {U : Type*}

/-- `eq:penalty` (evaluating the sum): if `0 ≤ H_k ≤ A₀ + A₁/r_k` for `k ≥ 1`, the series `∑_{k ≥ 1}
r_k² D_k` is summable and `(3c₀/n) ∑_{k ≥ 1} r_k² D_k ≤ (c₀/n) [B² (A₀ + (4/3) log 2 + log(1/ζ)) + 3
B A₁]`. Mirrors `LongTime.eq_penalty`. -/
theorem eq_penalty {B A₀ A₁ ζ : ℝ} {H : ℕ → ℝ} (hH0 : ∀ k, 1 ≤ k → 0 ≤ H k)
    (hH : ∀ k, 1 ≤ k → H k ≤ A₀ + A₁ / dyadicScale B k) (n : ℕ) :
    Summable (fun k : ℕ => dyadicScale B (k + 1) ^ 2 * dyadicD H ζ (k + 1)) ∧
      3 * c₀ / n * dyadicPenalty B H ζ ≤
        c₀ / n * (B ^ 2 * (A₀ + 4 / 3 * Real.log 2 + Real.log (1 / ζ)) + 3 * B * A₁) :=
  LongTime.eq_penalty hH0 hH n

/-- `thm:dyadic` (a bound from uniform covers): for a class `𝓗` of measurable functions with `0 ≤ g
≤ B` on a common measurable set of probability one and finite `r_k/4`-nets `𝓗_k ⊆ 𝓗` in the uniform
norm on this set with `log |𝓗_k| ≤ H_k`, `r_k = B 2^{-k}`, there is a measurable event of samples of
probability at least `1 - ζ` on which every `g ∈ 𝓗` satisfies `Π g² ≤ 16 c₀ Π^{(n)} g² + (3c₀/n)
∑_{k ≥ 1} r_k² D_k`; the series is assumed to be summable (see `eq_penalty`). Mirrors
`LongTime.thm_dyadic`. -/
theorem thm_dyadic [MeasurableSpace U] {n : ℕ} (hn : 0 < n) (P : Measure U)
    [IsProbabilityMeasure P] {V : Set U} (hV : MeasurableSet V) (hPV : P Vᶜ = 0)
    {𝓗 : Set (U → ℝ)} (hmeas : ∀ g ∈ 𝓗, Measurable g) {B : ℝ}
    (hbound : ∀ g ∈ 𝓗, ∀ u ∈ V, 0 ≤ g u ∧ g u ≤ B)
    (net : ℕ → Finset (U → ℝ)) (hsub : ∀ k, 1 ≤ k → ↑(net k) ⊆ 𝓗)
    (hnet : ∀ k, 1 ≤ k → ∀ g ∈ 𝓗, ∃ f ∈ net k, ∀ u ∈ V, |g u - f u| ≤ dyadicScale B k / 4)
    {H : ℕ → ℝ} (hH : ∀ k, 1 ≤ k → Real.log (net k).card ≤ H k)
    {ζ : ℝ} (hζ : 0 < ζ)
    (hsum : Summable fun k : ℕ => dyadicScale B (k + 1) ^ 2 * dyadicD H ζ (k + 1)) :
    ∃ A : Set (Fin n → U), MeasurableSet A ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => P).real A ∧
      ∀ S ∈ A, ∀ g ∈ 𝓗,
        ∫ u, g u ^ 2 ∂P ≤ 16 * c₀ * empMean (fun u => g u ^ 2) S +
          3 * c₀ / n * dyadicPenalty B H ζ :=
  LongTime.thm_dyadic hn P hV hPV hmeas hbound net hsub hnet hH hζ hsum

/-- `eq:sample` (a one-step population bound): under the envelope and covering conditions (`log
|net_k| ≤ A₀ + A₁/r_k`) and for `0 < ζ ≤ 1`, there is a measurable event of samples of probability
at least `1 - ζ` on which every member `Φ` of the class satisfies `L[Φ, Π] ≤ C (L̂_n[Φ] + (1 +
log(1/ζ))/n)`, where `C = sampleConst B A₀ A₁` depends only on `B`, `A₀`, `A₁`: this is `eq:good`
with this `ε_n`, for any fit in the class. Mirrors `LongTime.eq_sample`. -/
theorem eq_sample [PseudoMetricSpace U] [MeasurableSpace U] {Θ : Type*} {n : ℕ}
    (hn : 0 < n) (P : Measure U) [IsProbabilityMeasure P] (Φstar : U → U) (Φ : Θ → U → U)
    {V : Set U} (hV : MeasurableSet V) (hPV : P Vᶜ = 0)
    {M : Set Θ} (hmeas : ∀ θ ∈ M, Measurable fun u => dist (Φ θ u) (Φstar u)) {B : ℝ}
    (hbound : ∀ θ ∈ M, ∀ u ∈ V, dist (Φ θ u) (Φstar u) ≤ B)
    (net : ℕ → Finset Θ) (hsub : ∀ k, 1 ≤ k → ↑(net k) ⊆ M)
    (hnet : ∀ k, 1 ≤ k → ∀ θ ∈ M, ∃ ϑ ∈ net k, ∀ u ∈ V,
      |dist (Φ θ u) (Φstar u) - dist (Φ ϑ u) (Φstar u)| ≤ dyadicScale B k / 4)
    {A₀ A₁ : ℝ} (hcard : ∀ k, 1 ≤ k → Real.log (net k).card ≤ A₀ + A₁ / dyadicScale B k)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    ∃ A : Set (Fin n → U), MeasurableSet A ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => P).real A ∧
      ∀ S ∈ A, ∀ θ ∈ M,
        risk (Φ θ) Φstar P 1 ≤
          sampleConst B A₀ A₁ * (empRisk (Φ θ) Φstar S + (1 + Real.log (1 / ζ)) / n) :=
  LongTime.eq_sample hn P Φstar Φ hV hPV hmeas hbound net hsub hnet hcard hζ hζ1

end Dyadic

/-! ### `LongTime/Order/Limit.lean` -/

section OrderLimit

open MeasureTheory Filter Topology Metric Function Set
open scoped ENNReal NNReal

variable {ι : Type*} [Nonempty ι] {Φ Φstar Φhat : (ι → ℝ) → (ι → ℝ)}
  {y Y Yhat : ℝ → ℝ} {a b z zstar : ℝ}

variable [Fintype ι]

/-- `thm:order-limit` (two constant inputs), in abstract form. Mirrors
`LongTime.thm_order_limit`. -/
theorem thm_order_limit (hstar : OrderScalarMap Φstar Y a b)
    (hhat : OrderScalarMap Φhat Yhat a b) (hz : zstar ∈ Icc a b)
    (hY : ∀ c ∈ Icc a b, Y c = c → c = zstar) :
    MapsTo Φhat (Icc (fun _ => a) (fun _ => b)) (Icc (fun _ => a) (fun _ => b)) ∧
    (∀ (R : ℝ) (J : ℕ),
      (∀ u ∈ Icc (fun _ : ι => a) (fun _ => b),
        Φstar^[J] u ∈ closedBall (fun _ => zstar) R ∧
          Φhat^[J] u ∈ closedBall (fun _ => zstar) R) ↔
      max (endpointRadius Y a b zstar J) (endpointRadius Yhat a b zstar J) ≤ R) ∧
    (∀ J : ℕ,
      supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) J ≤
          ENNReal.ofReal (endpointRadius Yhat a b zstar J) +
            ENNReal.ofReal (endpointRadius Y a b zstar J) ∧
      ENNReal.ofReal (endpointRadius Yhat a b zstar J) ≤
          supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) J +
            ENNReal.ofReal (endpointRadius Y a b zstar J)) ∧
    ∃ m : ℝ, IsGreatest ((fun c => |c - zstar|) '' {c | c ∈ Icc a b ∧ Yhat c = c}) m ∧
      Tendsto (fun J => supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) J) atTop
        (𝓝 (ENNReal.ofReal m)) :=
  LongTime.thm_order_limit hstar hhat hz hY

/-- `cor:ac-tail` (all later steps), in abstract form: the supremum of the later errors is at most
`B_J = R(JT) + R̂(J)` and the gap is between `0` and `2 R(JT)`. Mirrors `LongTime.cor_ac_tail`. -/
theorem cor_ac_tail (hstar : OrderScalarMap Φstar Y a b) (hhat : OrderScalarMap Φhat Yhat a b)
    (hab : a ≤ b) (z : ℝ) (J : ℕ) :
    (⨆ k ≥ J, supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) k) ≤
        ENNReal.ofReal (tailBound Y Yhat a b z J) ∧
    (0 ≤ tailBound Y Yhat a b z J -
          (⨆ k ≥ J, supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) k).toReal ∧
      tailBound Y Yhat a b z J -
          (⨆ k ≥ J, supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) k).toReal ≤
        2 * endpointRadius Y a b z J) ∧
    (∀ r : ℝ, endpointRadius Y a b z J ≤ r →
      tailBound Y Yhat a b z J -
          (⨆ k ≥ J, supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) k).toReal ≤
        2 * r) ∧
    (∀ u ∈ Icc (fun _ : ι => a) (fun _ => b), ∀ j : ℕ,
      tailBound Y Yhat a b z J < rolloutError Φhat Φstar j u →
      ∀ k : ℕ, J ≤ k → rolloutError Φhat Φstar k u < rolloutError Φhat Φstar j u) :=
  LongTime.cor_ac_tail hstar hhat hab z J

end OrderLimit

/-! ### `LongTime/Order/Risk.lean`, section `Order` -/

section OrderRisk

open MeasureTheory Filter Topology Metric Function Set
open scoped ENNReal NNReal

variable {ι : Type*} {Φstar Φhat : (ι → ℝ) → (ι → ℝ)} {Y Yhat : ℝ → ℝ}
  {a b zstar lo hi pl mT : ℝ} {η : ℝ≥0}

variable [Nonempty ι] [Fintype ι]

/-- `thm:order-risk` (from one step to the limit), in abstract form: in the setting of
`thm:order-limit`, with an interval `I = [lo, hi] ∋ z_*`, the mass condition of the training law on
`I` (`ConstantMass`) and `m_T > 0` such that `m_T |c - z_*| ≤ |Y_T(c) - c|` on `I`, if the squared
one-step error is integrable under the training law, every fixed point of `Ŷ_T` lies in `I` and `Ŷ_T
- Y_T` is `η_I`-Lipschitz on `I`, then `E_J[Φ̂, 𝒞]` converges to the largest distance `m` of a fixed
point of `Ŷ_T` from `z_*` and `m ≤ C_I L[Φ̂, Π_train]^{1/3}` with `C_I = max{1, (η_I +
p_lower^{-1/2})/m_T}` (`orderRiskConst`). Mirrors `LongTime.thm_order_risk`. -/
theorem thm_order_risk {Ptrain : Measure (ι → ℝ)} [IsFiniteMeasure Ptrain]
    (hstar : OrderScalarMap Φstar Y a b) (hhat : OrderScalarMap Φhat Yhat a b)
    (hY : ∀ c ∈ Icc a b, Y c = c → c = zstar)
    (hlo : a ≤ lo) (hhi : hi ≤ b) (hzI : zstar ∈ Icc lo hi)
    (hpl : 0 < pl) (hmass : ConstantMass Ptrain lo hi pl)
    (hint : Integrable (fun u => rolloutError Φhat Φstar 1 u ^ 2) Ptrain)
    (hfix : ∀ c ∈ Icc a b, Yhat c = c → c ∈ Icc lo hi)
    (hlip : LipschitzOnWith η (fun c => Yhat c - Y c) (Icc lo hi))
    (hmT : 0 < mT) (hm : ∀ c ∈ Icc lo hi, mT * |c - zstar| ≤ |Y c - c|) :
    ∃ m : ℝ, IsGreatest ((fun c => |c - zstar|) '' {c | c ∈ Icc a b ∧ Yhat c = c}) m ∧
      Tendsto (fun J => supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) J) atTop
        (𝓝 (ENNReal.ofReal m)) ∧
      m ≤ orderRiskConst η pl mT * risk Φhat Φstar Ptrain 1 ^ (1 / 3 : ℝ) :=
  LongTime.thm_order_risk hstar hhat hY hlo hhi hzI hpl hmass hint hfix hlip hmT hm

/-- `prop:several` (an empirical bound for several learned fixed points), in abstract form: with `N
= max{1, ⌈4 η_I/m_T⌉}` (`severalCount`), for `n ≥ 1` i.i.d. training inputs and `0 < ζ < 1` there is
a measurable event of samples of probability at least `1 - ζ` on which every model that satisfies
the conditions of `thm:order-risk` has a limiting worst-case error `m` with `m ≤ max{(16 N
L̂_n[Φ̂]/(p_lower m_T²))^{1/3}, 8 N log(8N/ζ)/(n p_lower)}`, and `limsup_J L_J[Φ̂, Π_test] ≤ m²` for
every test law carried by the box. Mirrors `LongTime.prop_several`. -/
theorem prop_several {n : ℕ} (hn : 0 < n) (Ptrain : Measure (ι → ℝ))
    [IsProbabilityMeasure Ptrain]
    (hstar : OrderScalarMap Φstar Y a b) (hY : ∀ c ∈ Icc a b, Y c = c → c = zstar)
    (hlo : a ≤ lo) (hhi : hi ≤ b) (hzI : zstar ∈ Icc lo hi)
    (hpl : 0 < pl) (hmass : ConstantMass Ptrain lo hi pl)
    (hmT : 0 < mT) (hm : ∀ c ∈ Icc lo hi, mT * |c - zstar| ≤ |Y c - c|)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ A : Set (Fin n → ι → ℝ), MeasurableSet A ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => Ptrain).real A ∧
      ∀ S ∈ A, ∀ (Φhat : (ι → ℝ) → (ι → ℝ)) (Yhat : ℝ → ℝ),
        OrderScalarMap Φhat Yhat a b →
        (∀ c ∈ Icc a b, Yhat c = c → c ∈ Icc lo hi) →
        LipschitzOnWith η (fun c => Yhat c - Y c) (Icc lo hi) →
        ∃ m : ℝ, IsGreatest ((fun c => |c - zstar|) '' {c | c ∈ Icc a b ∧ Yhat c = c}) m ∧
          Tendsto (fun J => supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) J)
            atTop (𝓝 (ENNReal.ofReal m)) ∧
          m ≤ max ((16 * severalCount η mT * empRisk Φhat Φstar S / (pl * mT ^ 2)) ^
              (1 / 3 : ℝ))
            (8 * severalCount η mT * Real.log (8 * severalCount η mT / ζ) / (n * pl)) ∧
          ∀ Ptest : Measure (ι → ℝ), IsProbabilityMeasure Ptest →
            (∀ᵐ u ∂Ptest, u ∈ Icc (fun _ : ι => a) (fun _ => b)) →
            limsup (fun J => risk Φhat Φstar Ptest J) atTop ≤ m ^ 2 :=
  LongTime.prop_several hn Ptrain hstar hY hlo hhi hzI hpl hmass hmT hm hζ hζ1

end OrderRisk

/-! ### `LongTime/PicardGrid/Equivalence.lean` -/

section GridEquivalence

open Function

variable {ι : Type*} [Fintype ι]

/-- `prop:fno-equivalence` (equivalence on the time grid of the Picard-type model and the ETD1
model). Mirrors `LongTime.prop_fno_equivalence`. -/
theorem prop_fno_equivalence (S B : Matrix ι ι ℝ) (ρ : ℝ → ℝ) :
    (∀ (u₀ : ι → ℝ) (k i : ℕ), i ≤ k →
      picardStage S B ρ u₀ k i = (etdStep S B ρ)^[i] u₀) ∧
    (∀ M K : ℕ, M ≤ K →
      (∀ (u₀ : ι → ℝ) (i : ℕ), i ≤ M →
        picardStage S B ρ u₀ K i = (etdStep S B ρ)^[i] u₀) ∧
      picardMap S B ρ M K = etdMap S B ρ M ∧
      ∀ J : ℕ, (picardMap S B ρ M K)^[J] = (etdMap S B ρ M)^[J]) :=
  LongTime.prop_fno_equivalence S B ρ

end GridEquivalence

/-! ### `LongTime/PicardGrid/Order.lean` -/

section GridOrder

open Function Set
open scoped Matrix NNReal

variable {ι : Type*} [Fintype ι]

/-- `prop:rd-order` (order at every iteration), for a globally Lipschitz reaction. Mirrors
`LongTime.prop_rd_order`. -/
theorem prop_rd_order [DecidableEq ι] {S B : Matrix ι ι ℝ} {ρ : ℝ → ℝ} {γ : ℝ} {L : ℝ≥0}
    {M : ℕ} (hS : ∀ x y, 0 ≤ S x y) (hB : ∀ x y, 0 ≤ B x y) (hγ : 0 ≤ γ)
    (hdom : ∀ x y, B x y ≤ γ * S x y) (hρ : LipschitzWith L ρ)
    (hstep : 2 * (M : ℝ) * L * γ ≤ 1) :
    (∀ u₀ w₀ : ι → ℝ, u₀ ≤ w₀ → ∀ k i : ℕ, i ≤ M →
      (1 - 2 * (i : ℝ) * L * γ) • ((S ^ i) *ᵥ (w₀ - u₀)) ≤
          picardStage S B ρ w₀ k i - picardStage S B ρ u₀ k i ∧
        picardStage S B ρ w₀ k i - picardStage S B ρ u₀ k i ≤
          (1 + 2 * (i : ℝ) * L * γ) • ((S ^ i) *ᵥ (w₀ - u₀))) ∧
    ∀ K : ℕ, Monotone (picardMap S B ρ M K) :=
  LongTime.prop_rd_order hS hB hγ hdom hρ hstep

/-- `lem:rd-sign` (scalar displacement), for a globally Lipschitz reaction. Mirrors
`LongTime.lem_rd_sign`. -/
theorem lem_rd_sign {S B : Matrix ι ι ℝ} {τ : ℝ} {ρ : ℝ → ℝ} {L : ℝ≥0} {M K : ℕ}
    (hS1 : S *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hB1 : B *ᵥ (fun _ => (1 : ℝ)) = fun _ => τ)
    (hτ : 0 < τ) (hM : 1 ≤ M) (hK : 1 ≤ K) (hρ : LipschitzWith L ρ)
    (hTL : M * τ * L ≤ 1 / 2) (c : ℝ) :
    picardMap S B ρ M K (fun _ => c) = (fun _ => scalarPicardMap τ ρ M K c) ∧
    |scalarPicardMap τ ρ M K c - c - M * τ * ρ c| ≤
        M * τ * |ρ c| * (M * τ * L * (1 - 1 / (M : ℝ)) / (2 * (1 - M * τ * L))) ∧
    M * τ * |ρ c| * (M * τ * L * (1 - 1 / (M : ℝ)) / (2 * (1 - M * τ * L))) ≤
        1 / 2 * (M * τ * |ρ c|) ∧
    SignType.sign (scalarPicardMap τ ρ M K c - c) = SignType.sign (ρ c) :=
  LongTime.lem_rd_sign hS1 hB1 hτ hM hK hρ hTL c

/-- `lem:stage-box` (invariance at every Picard stage). Mirrors `LongTime.lem_stage_box`. -/
theorem lem_stage_box {S B : Matrix ι ι ℝ} {τ : ℝ} {ρ : ℝ → ℝ} {a b : ℝ} {L : ℝ≥0} {M : ℕ}
    (hS : ∀ x y, 0 ≤ S x y) (hB : ∀ x y, 0 ≤ B x y)
    (hS1 : S *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hB1 : B *ᵥ (fun _ => (1 : ℝ)) = fun _ => τ)
    (hab : a ≤ b) (hρa : 0 ≤ ρ a) (hρb : ρ b ≤ 0) (hρ : LipschitzOnWith L ρ (Icc a b))
    (hdom : ∀ x y, 2 * (M : ℝ) * L * B x y ≤ S x y) {u₀ : ι → ℝ}
    (hu₀ : u₀ ∈ Icc (fun _ : ι => a) (fun _ => b)) (k : ℕ) {i : ℕ} (hi : i ≤ M) :
    picardStage S B ρ u₀ k i ∈ Icc (fun _ : ι => a) (fun _ => b) :=
  LongTime.lem_stage_box hS hB hS1 hB1 hab hρa hρb hρ hdom hu₀ k hi

end GridOrder

/-! ### `LongTime/PicardGrid/Contract.lean` -/

section GridContract

open Function Set
open scoped Matrix NNReal ENNReal

variable {ι : Type*} [Fintype ι]

/-- `prop:rd-contract` (a contraction bound for the learned map), for secant slopes in `[-L_ρ, -μ]`
on the whole line: the inequality `eq:rd-contract` with `δ̂ = 1 - μ T [1 - (M-1) L_ρ γ_τ]`, `T =
Mτ`, in the maximum norm and, when the column sums of `S_τ` and `𝓑_τ` are `1` and `τ`, in every grid
norm `‖·‖_{p,h}`, `1 ≤ p ≤ ∞`, together with `1/2 ≤ δ̂ ≤ 1 - μτ < 1`. Mirrors
`LongTime.prop_rd_contract`. -/
theorem prop_rd_contract [Nonempty ι] {S B : Matrix ι ι ℝ} {τ γ μ : ℝ} {ρ : ℝ → ℝ}
    {L : ℝ≥0} {M K : ℕ} (h : GridPair S B τ γ)
    (hslope : ∀ x y : ℝ, x ≠ y →
      -(L : ℝ) ≤ (ρ x - ρ y) / (x - y) ∧ (ρ x - ρ y) / (x - y) ≤ -μ)
    (hμ : 0 < μ) (hτ : 0 < τ) (hstep : 2 * (M : ℝ) * L * γ ≤ 1) (hM : 1 ≤ M) (hK : 1 ≤ K) :
    (∀ u₀ w₀ : ι → ℝ, ‖picardMap S B ρ M K w₀ - picardMap S B ρ M K u₀‖ ≤
        (1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * γ)) * ‖w₀ - u₀‖) ∧
    (((fun _ => (1 : ℝ)) ᵥ* S = fun _ => 1) → ((fun _ => (1 : ℝ)) ᵥ* B = fun _ => τ) →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ u₀ w₀ : ι → ℝ,
        gridNorm p (picardMap S B ρ M K w₀ - picardMap S B ρ M K u₀) ≤
          (1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * γ)) * gridNorm p (w₀ - u₀)) ∧
    1 / 2 ≤ 1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * γ) ∧
    1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * γ) ≤ 1 - μ * τ ∧ 1 - μ * τ < 1 :=
  LongTime.prop_rd_contract h hslope hμ hτ hstep hM hK

/-- `prop:rd-contract` on a box: if `ρ(a) ≥ 0 ≥ ρ(b)` and the secant slopes of `ρ` on `[a, b]` lie
in `[-L_ρ, -μ]`, the inequality `eq:rd-contract` holds for any two inputs in the box `a 𝟏 ≤ u ≤ b
𝟏`, in the maximum norm and, when the column sums of `S_τ` and `𝓑_τ` are `1` and `τ`, in every grid
norm `‖·‖_{p,h}`, `1 ≤ p ≤ ∞`. Nothing is assumed on `ρ` outside `[a, b]`. Mirrors
`LongTime.prop_rd_contract_box`. -/
theorem prop_rd_contract_box [Nonempty ι] {S B : Matrix ι ι ℝ} {τ γ μ a b : ℝ} {ρ : ℝ → ℝ}
    {L : ℝ≥0} {M K : ℕ} (h : GridPair S B τ γ) (hab : a < b) (hρa : 0 ≤ ρ a) (hρb : ρ b ≤ 0)
    (hslope : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≠ y →
      -(L : ℝ) ≤ (ρ x - ρ y) / (x - y) ∧ (ρ x - ρ y) / (x - y) ≤ -μ)
    (hμ : 0 ≤ μ) (hstep : 2 * (M : ℝ) * L * γ ≤ 1) (hK : 1 ≤ K) :
    (∀ u₀ ∈ Icc (fun _ : ι => a) (fun _ => b), ∀ w₀ ∈ Icc (fun _ : ι => a) (fun _ => b),
      ‖picardMap S B ρ M K w₀ - picardMap S B ρ M K u₀‖ ≤
        (1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * γ)) * ‖w₀ - u₀‖) ∧
    (((fun _ => (1 : ℝ)) ᵥ* S = fun _ => 1) → ((fun _ => (1 : ℝ)) ᵥ* B = fun _ => τ) →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ u₀ ∈ Icc (fun _ : ι => a) (fun _ => b),
        ∀ w₀ ∈ Icc (fun _ : ι => a) (fun _ => b),
          gridNorm p (picardMap S B ρ M K w₀ - picardMap S B ρ M K u₀) ≤
            (1 - μ * (M * τ) * (1 - ((M : ℝ) - 1) * L * γ)) * gridNorm p (w₀ - u₀)) :=
  LongTime.prop_rd_contract_box h hab hρa hρb hslope hμ hstep hK

end GridContract

/-! ### `LongTime/PicardGrid/Stability.lean` -/

section GridStability

open Set
open scoped Matrix NNReal ENNReal

variable {ι : Type*} [Fintype ι]

/-- The reaction part of `lem:picard-stability` (dependence on the model) for the Picard-type grid
model in the maximum norm (blueprint label `claim:lt-picard-stability-reaction`): if `‖S_τ v‖ ≤ ‖v‖`
and `‖𝓑_τ v‖ ≤ τ ‖v‖` for all `v`, `τ ≥ 0`, `ρ` is `L`-Lipschitz on `I = [lo, hi]` and `|ρ(s) -
ρ′(s)| ≤ ε` for `s ∈ I`, then the two models with the same pair `(S_τ, 𝓑_τ)` and the reactions `ρ`,
`ρ′` satisfy `‖Φ_ρ(u₀) - Φ_{ρ′}(u₀)‖ ≤ T e^{LT} ε`, `T = Mτ`, for every input `u₀` whose stage
values `u_i^{(k)}`, `k < K`, `i < M`, lie in `I` for both models. The term of the lemma with the
difference of the linear parts is not formalized. Mirrors
`LongTime.picardMap_sub_le_of_reaction`. -/
theorem picardMap_sub_le_of_reaction {S B : Matrix ι ι ℝ} {τ ε lo hi : ℝ} {L : ℝ≥0}
    {ρ ρ' : ℝ → ℝ} (hS : ∀ v : ι → ℝ, ‖S *ᵥ v‖ ≤ ‖v‖) (hB : ∀ v : ι → ℝ, ‖B *ᵥ v‖ ≤ τ * ‖v‖)
    (hτ : 0 ≤ τ) (hε0 : 0 ≤ ε) (hρ : LipschitzOnWith L ρ (Icc lo hi))
    (hε : ∀ s ∈ Icc lo hi, |ρ s - ρ' s| ≤ ε) (u₀ : ι → ℝ) {K M : ℕ}
    (hst : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ u₀ k i x ∈ Icc lo hi)
    (hst' : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ' u₀ k i x ∈ Icc lo hi) :
    ‖picardMap S B ρ M K u₀ - picardMap S B ρ' M K u₀‖ ≤
      M * τ * Real.exp (L * (M * τ)) * ε :=
  LongTime.picardMap_sub_le_of_reaction hS hB hτ hε0 hρ hε u₀ hst hst'

end GridStability

/-! ### `LongTime/PicardGrid/Cover.lean` -/

section GridCover

open MeasureTheory Set
open scoped Matrix NNReal

variable {ι : Type*} [Fintype ι]

/-- `cor:picard-risk` (finite samples; its conclusion is the display `eq:picard-risk`), for the
Picard-type grid model in the maximum norm and a finite set `𝓐` of linear parts `(S_τ, 𝓑_τ)` with
`‖S_τ v‖ ≤ ‖v‖`, `‖𝓑_τ v‖ ≤ τ ‖v‖`, `τ ≥ 0`. Let `𝓡` be a set of reactions bounded by `M_f` and
`L_f`-Lipschitz on `I = [lo, hi]`, and `V` a measurable set of probability one on which the stage
values of all models of the class lie in `I` and the outputs of the models and of the measurable
target have norm at most `B₀`. For `n ≥ 1` i.i.d. inputs and `ζ > 0` there is a measurable event of
samples of probability at least `1 - ζ` on which every model `Φ` of the class satisfies `L[Φ, Π] ≤
16 c₀ L̂_n[Φ] + (c₀/n) [B² (log(15 N_A/ζ) + (4/3) log 2) + 16 B Q (M_f + 3 L_f |I| log 5)]`, with `B
= 2 B₀`, `N_A = |𝓐|`, `Q = T e^{L_f T}` and `T = Mτ`. The reactions need not be measurable. The
assertion of the corollary for a bounded set of generators is not formalized. Mirrors
`LongTime.cor_picard_risk`. -/
theorem cor_picard_risk {n : ℕ} (hn : 0 < n) (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (Φstar : (ι → ℝ) → (ι → ℝ)) (hΦstar : Measurable Φstar)
    {V : Set (ι → ℝ)} (hV : MeasurableSet V) (hPV : P Vᶜ = 0)
    (𝓐 : Finset (Matrix ι ι ℝ × Matrix ι ι ℝ)) (𝓡 : Set (ℝ → ℝ))
    {M K : ℕ} {τ lo hi Mf B₀ : ℝ} {Lf : ℝ≥0} (hτ : 0 ≤ τ) (hlohi : lo ≤ hi)
    (hS : ∀ p ∈ 𝓐, ∀ v : ι → ℝ, ‖p.1 *ᵥ v‖ ≤ ‖v‖)
    (hB : ∀ p ∈ 𝓐, ∀ v : ι → ℝ, ‖p.2 *ᵥ v‖ ≤ τ * ‖v‖)
    (hbound : ∀ ρ ∈ 𝓡, ∀ s ∈ Icc lo hi, |ρ s| ≤ Mf)
    (hlip : ∀ ρ ∈ 𝓡, LipschitzOnWith Lf ρ (Icc lo hi))
    (hstage : ∀ p ∈ 𝓐, ∀ ρ ∈ 𝓡, ∀ u₀ ∈ V, ∀ k < K, ∀ i < M, ∀ x,
      picardStage p.1 p.2 ρ u₀ k i x ∈ Icc lo hi)
    (hout : ∀ p ∈ 𝓐, ∀ ρ ∈ 𝓡, ∀ u₀ ∈ V, ‖picardMap p.1 p.2 ρ M K u₀‖ ≤ B₀)
    (hstar : ∀ u₀ ∈ V, ‖Φstar u₀‖ ≤ B₀) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ E : Set (Fin n → ι → ℝ), MeasurableSet E ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => P).real E ∧
      ∀ D ∈ E, ∀ p ∈ 𝓐, ∀ ρ ∈ 𝓡,
        risk (picardMap p.1 p.2 ρ M K) Φstar P 1 ≤
          16 * c₀ * empRisk (picardMap p.1 p.2 ρ M K) Φstar D +
            c₀ / n * ((2 * B₀) ^ 2 * (Real.log (15 * 𝓐.card / ζ) + 4 / 3 * Real.log 2) +
              16 * (2 * B₀) * (M * τ * Real.exp (Lf * (M * τ))) *
                (Mf + 3 * Lf * (hi - lo) * Real.log 5)) :=
  LongTime.cor_picard_risk hn P Φstar hΦstar hV hPV 𝓐 𝓡 hτ hlohi hS hB hbound hlip hstage hout
    hstar hζ

end GridCover

/-! ### `LongTime/Grid/Heat.lean` -/

section GridHeat

open Set
open scoped Matrix NNReal ENNReal

/-- The matrix `A_h = -ν Δ_h` of the periodic grid with `d` axes and `m ≥ 1` points per axis
(`gridLaplacian`), for `ν ≥ 0` and every real spacing `h`, is a grid generator (`IsGridGenerator`:
nonpositive off-diagonal entries and zero row sums; blueprint label
`lem:lt-grid-laplacian-generator`). So the hypothesis `IsGridGenerator A` of the statements on the
heat pair and on the exact grid flow holds for the generator of the draft. Mirrors
`LongTime.gridLaplacian_isGridGenerator`. -/
theorem gridLaplacian_isGridGenerator (d m : ℕ) [NeZero m] {ν : ℝ} (hν : 0 ≤ ν) (h : ℝ) :
    IsGridGenerator (gridLaplacian d m ν h) :=
  LongTime.gridLaplacian_isGridGenerator d m hν h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- `eq:rd-domination` (comparing the Duhamel term with diffusion), the upper bound: for a grid
generator `A` (`IsGridGenerator`), a number `λ` with `A_ii ≤ λ` for all `i` (the draft takes `λ_h =
max_i (A_h)_ii`) and `τ ≥ 0`, `𝓑_τ ≤ (∫₀^τ e^{λ s} ds) S_τ` entrywise, with `S_τ = e^{-τA}`
(`heatSemigroup`), `𝓑_τ = ∫₀^τ e^{-sA} ds` (`duhamelMatrix`) and the constant `heatCompConst λ τ`.
The least comparison constant `γ_τ` of the draft is not formed. Mirrors
`LongTime.duhamelMatrix_le`. -/
theorem duhamelMatrix_le (hA : IsGridGenerator A) {lam : ℝ} (hlam : ∀ i, A i i ≤ lam) {τ : ℝ}
    (hτ : 0 ≤ τ) (i j : ι) :
    duhamelMatrix A τ i j ≤ heatCompConst lam τ * heatSemigroup A τ i j :=
  LongTime.duhamelMatrix_le hA hlam hτ i j

/-- The heat pair of a grid generator satisfies the entrywise hypotheses on `(S_τ, 𝓑_τ)` of the
statements on the grid models (blueprint label `lem:lt-grid-pair-heat`): for a grid generator `A`
(`IsGridGenerator`), a number `λ` with `A_ii ≤ λ` for all `i` (the draft takes `λ_h = max_i
(A_h)_ii`) and `τ ≥ 0`, the pair `S_τ = e^{-τA}`, `𝓑_τ = ∫₀^τ e^{-sA} ds` satisfies `GridPair` with
`γ = ∫₀^τ e^{λ s} ds`, that is, `S_τ, 𝓑_τ ≥ 0` entrywise, `S_τ 𝟏 = 𝟏`, `𝓑_τ 𝟏 = τ 𝟏` and `𝓑_τ ≤ γ
S_τ`. Mirrors `LongTime.gridPair_heat`. -/
theorem gridPair_heat (hA : IsGridGenerator A) {lam : ℝ} (hlam : ∀ i, A i i ≤ lam) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    GridPair (heatSemigroup A τ) (duhamelMatrix A τ) τ (heatCompConst lam τ) :=
  LongTime.gridPair_heat hA hlam hτ

/-- The conditions of `thm:ac-zeros` on the model (`ACModelCondition`) for the heat pair of a grid
generator (blueprint label `lem:lt-ac-model-heat`): for a grid generator `A` (`IsGridGenerator`), a
number `λ` with `A_ii ≤ λ` for all `i` (the draft takes `λ_h = max_i (A_h)_ii`) and `τ > 0`, if `M,
K ≥ 1`, `f(c) = σ ρ(σ c)` satisfies `f(a) ≥ 0 ≥ f(b)` and is `L`-Lipschitz on `[a, b]`, and `2 M L
∫₀^τ e^{λ s} ds ≤ 1`, then the model with `S_τ = e^{-τA}` and `𝓑_τ = ∫₀^τ e^{-sA} ds` satisfies
`ACModelCondition`. No separate assumption on `(S_τ, 𝓑_τ)` remains. Mirrors
`LongTime.acModelCondition_heat`. -/
theorem acModelCondition_heat (hA : IsGridGenerator A) {lam : ℝ} (hlam : ∀ i, A i i ≤ lam)
    {τ : ℝ} (hτ : 0 < τ) {ρ : ℝ → ℝ} {M K : ℕ} {σ a b : ℝ} {L : ℝ≥0} (hM : 1 ≤ M)
    (hK : 1 ≤ K) (hleft : 0 ≤ signedReaction σ ρ a) (hright : signedReaction σ ρ b ≤ 0)
    (hlip : LipschitzOnWith L (signedReaction σ ρ) (Icc a b))
    (hstep : 2 * (M : ℝ) * L * heatCompConst lam τ ≤ 1) :
    ACModelCondition (heatSemigroup A τ) (duhamelMatrix A τ) τ ρ M K σ a b L :=
  LongTime.acModelCondition_heat hA hlam hτ hM hK hleft hright hlip hstep

end GridHeat

/-! ### `LongTime/Grid/Flow.lean` -/

section GridFlow

open Set Metric Filter Topology
open scoped NNReal Matrix

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {F : ℝ → ℝ}

/-- `eq:rd-compare` (comparison with the scalar flow) for the grid equation `u′ + A u = F(u)` with a
grid generator `A` and a locally Lipschitz `F`: if `F(lo) ≥ 0 ≥ F(hi)` and `lo ≤ a ≤ b ≤ hi`, then
`Y_T(a) 𝟏 ≤ Φ_T(u₀) ≤ Y_T(b) 𝟏` for `T ≥ 0` and `a 𝟏 ≤ u₀ ≤ b 𝟏`, where `Φ_T = gridFlow A F T` is
the time-`T` map of the grid equation and `Y_T = scalarFlow F T` the one of `y′ = F(y)`. Mirrors
`LongTime.eq_rd_compare`. -/
theorem eq_rd_compare (hA : IsGridGenerator A) (hF : LocallyLipschitz F) {lo hi : ℝ}
    (hlo : 0 ≤ F lo) (hhi : F hi ≤ 0) {a b : ℝ} (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ hi)
    {T : ℝ} (hT : 0 ≤ T) {u₀ : ι → ℝ} (hu₀ : u₀ ∈ Icc (fun _ : ι => a) (fun _ => b)) :
    gridFlow A F T u₀ ∈ Icc (fun _ : ι => scalarFlow F T a) (fun _ => scalarFlow F T b) :=
  LongTime.eq_rd_compare hA hF hlo hhi ha hab hb hT hu₀

/-- `prop:rd-true` (the true flow of the reaction-diffusion equation), on the grid: a finite
nonempty grid with the maximum norm and the equation `u′ + A u = F(u)` with a grid generator `A`, a
locally Lipschitz `F`, `F(-R_in) ≥ 0 ≥ F(R_in)`, `-R_in ≤ a ≤ z_* ≤ b ≤ R_in`, `F(z_*) = 0` and `(c
- z_*) F(c) < 0` for `c ∈ [a, b]`, `c ≠ z_*`. With `U₀` the closed ball of radius `R_in` about `0`,
`𝒞 = {a 𝟏 ≤ u ≤ b 𝟏}`, `Φ_t = gridFlow A F t` and `Y_t = scalarFlow F t`: (1) for `T ≥ 0` and `u₀ ∈
U₀` there is a solution on `[0, T]` from `u₀` (`IsGridSolution`, the differential form of the
equation), every solution agrees with it on `[0, T]`, it stays in `U₀` and its value at `t` is
`Φ_t(u₀)`; (2) for `t ≥ 0`, `Φ_t` preserves order on `U₀`, maps `U₀` and `𝒞` into themselves,
satisfies `eq:rd-compare` with both bounds attained by the constant inputs, and the supremum over
`𝒞` of the distance of `Φ_t(u₀)` to `z_* 𝟏` is the larger of the distances of `Y_t(a)` and `Y_t(b)`
to `z_*`; (3) this number tends to `0` as `t → ∞`; (4) for `R, μ ≥ 0` and `T ≥ 0`, if `F(y) - F(x) ≤
-μ (y - x)` for `x < y` in `[z_* - R, z_* + R]`, the closed ball of radius `R` about `z_* 𝟏` is
invariant under `Φ_T` and `Φ_T` is `e^{-μT}`-Lipschitz on it. The statement of the draft on the
torus is not part of this theorem. Mirrors `LongTime.prop_rd_true`. -/
theorem prop_rd_true [Nonempty ι] (hA : IsGridGenerator A) (hF : LocallyLipschitz F)
    {Rin a b z : ℝ} (hlo : 0 ≤ F (-Rin)) (hhi : F Rin ≤ 0) (ha : -Rin ≤ a) (hz : z ∈ Icc a b)
    (hb : b ≤ Rin) (hFz : F z = 0) (hsign : ∀ c ∈ Icc a b, c ≠ z → (c - z) * F c < 0) :
    (∀ T : ℝ, 0 ≤ T → ∀ u₀ ∈ closedBall (0 : ι → ℝ) Rin, ∃ u, IsGridSolution A F u₀ T u ∧
      (∀ v, IsGridSolution A F u₀ T v → EqOn v u (Icc 0 T)) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u t ∈ closedBall (0 : ι → ℝ) Rin ∧ gridFlow A F t u₀ = u t) ∧
    (∀ t : ℝ, 0 ≤ t →
      MonotoneOn (gridFlow A F t) (closedBall (0 : ι → ℝ) Rin) ∧
      MapsTo (gridFlow A F t) (closedBall (0 : ι → ℝ) Rin) (closedBall (0 : ι → ℝ) Rin) ∧
      MapsTo (gridFlow A F t) (Icc (fun _ => a) (fun _ => b)) (Icc (fun _ => a) (fun _ => b)) ∧
      (∀ u₀ ∈ Icc (fun _ : ι => a) (fun _ => b),
        gridFlow A F t u₀ ∈ Icc (fun _ : ι => scalarFlow F t a) (fun _ => scalarFlow F t b)) ∧
      gridFlow A F t (fun _ : ι => a) = (fun _ => scalarFlow F t a) ∧
      gridFlow A F t (fun _ : ι => b) = (fun _ => scalarFlow F t b) ∧
      ⨆ u₀ ∈ Icc (fun _ : ι => a) (fun _ => b), edist (gridFlow A F t u₀) (fun _ => z) =
        ENNReal.ofReal (max |scalarFlow F t a - z| |scalarFlow F t b - z|)) ∧
    Tendsto (fun t : ℝ => max |scalarFlow F t a - z| |scalarFlow F t b - z|) atTop (𝓝 0) ∧
    ∀ R μ T : ℝ, 0 ≤ R → 0 ≤ μ → 0 ≤ T →
      (∀ x ∈ Icc (z - R) (z + R), ∀ y ∈ Icc (z - R) (z + R), x < y →
        F y - F x ≤ -μ * (y - x)) →
      MapsTo (gridFlow A F T) (closedBall (fun _ : ι => z) R) (closedBall (fun _ => z) R) ∧
      ∀ u₀ ∈ closedBall (fun _ : ι => z) R, ∀ v₀ ∈ closedBall (fun _ : ι => z) R,
        dist (gridFlow A F T u₀) (gridFlow A F T v₀) ≤ Real.exp (-μ * T) * dist u₀ v₀ :=
  LongTime.prop_rd_true hA hF hlo hhi ha hz hb hFz hsign

end GridFlow

/-! ### `LongTime/AllenCahn/Scalar.lean` -/

section AllenCahnScalar

open Real Set Filter Topology Function
open scoped ENNReal NNReal

/-- `eq:ac-true` (and `eq:ac-entry`), scalar form: for `0 < a ≤ 1 ≤ b` and `t ≥ 0` the distances
from `1` of the Allen-Cahn scalar flow at the two endpoints are `1 - Y_t(a)` and `Y_t(b) - 1`, and
their maximum is at most `max{(a^{-2} - 1)/2, b - 1} e^{-2t}` (`acEntryConst`). Mirrors
`LongTime.eq_ac_true`. -/
theorem eq_ac_true {a b t : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (ht : 0 ≤ t) :
    max |acFlow t a - 1| |acFlow t b - 1| = max (1 - acFlow t a) (acFlow t b - 1) ∧
    max (1 - acFlow t a) (acFlow t b - 1) ≤ acEntryConst a b * exp (-2 * t) :=
  LongTime.eq_ac_true ha ha1 hb ht

variable {ι : Type*} [Nonempty ι] [Fintype ι] {Φstar Φhat : (ι → ℝ) → (ι → ℝ)} {Yhat : ℝ → ℝ}

/-- The sentence of `cor:ac-tail` (all later steps) on the interval `[1/2, 2]` (blueprint label
`claim:lt-ac-tail-half-two`): if the true map acts on constants through the Allen-Cahn scalar flow
`Y_T`, the gap `B_J - sup_{k ≥ J} E_k` is nonnegative and at most `3 e^{-2JT}`, for every `J`.
Mirrors `LongTime.cor_ac_tail_gap`. -/
theorem cor_ac_tail_gap {T : ℝ} (hT : 0 ≤ T)
    (hstar : OrderScalarMap Φstar (acFlow T) (1 / 2) 2)
    (hhat : OrderScalarMap Φhat Yhat (1 / 2) 2) (J : ℕ) :
    0 ≤ tailBound (acFlow T) Yhat (1 / 2) 2 1 J -
        (⨆ k ≥ J, supRolloutError Φhat Φstar (Icc (fun _ => 1 / 2) (fun _ => 2)) k).toReal ∧
    tailBound (acFlow T) Yhat (1 / 2) 2 1 J -
        (⨆ k ≥ J, supRolloutError Φhat Φstar (Icc (fun _ => 1 / 2) (fun _ => 2)) k).toReal ≤
      3 * exp (-2 * (J * T)) :=
  LongTime.cor_ac_tail_gap hT hstar hhat J

/-- The numerical instance stated after `cor:ac-tail` (blueprint label `claim:lt-ac-tail-numeric`):
on `[1/2, 2]`, once `JT ≥ 10` (for `T = 0.02`: from `J = 500` on) the gap between `B_J` and the
worst error over all steps from `J` onward is less than `6.19 × 10⁻⁹`. Mirrors
`LongTime.ac_tail_gap_numeric`. -/
theorem ac_tail_gap_numeric {T : ℝ} (hT : 0 ≤ T) {J : ℕ} (hJT : 10 ≤ J * T)
    (hstar : OrderScalarMap Φstar (acFlow T) (1 / 2) 2)
    (hhat : OrderScalarMap Φhat Yhat (1 / 2) 2) :
    tailBound (acFlow T) Yhat (1 / 2) 2 1 J -
        (⨆ k ≥ J, supRolloutError Φhat Φstar (Icc (fun _ => 1 / 2) (fun _ => 2)) k).toReal <
      6.19e-9 :=
  LongTime.ac_tail_gap_numeric hT hJT hstar hhat

end AllenCahnScalar

/-! ### `LongTime/AllenCahn/Main.lean`, section `Zeros` -/

section AllenCahnZeros

open MeasureTheory Filter Topology Metric Function Set
open scoped ENNReal NNReal Matrix

variable {ι : Type*} [Fintype ι] [Nonempty ι] {S B : Matrix ι ι ℝ} {τ T σ a b : ℝ}
  {ρ : ℝ → ℝ} {L : ℝ≥0} {M K : ℕ} {Φstar : (ι → ℝ) → (ι → ℝ)}

/-- `thm:ac-zeros` (entry and limiting error), for a finite nonempty grid with the maximum norm, `σ
∈ {-1, 1}` and `0 < a ≤ 1 ≤ b`, under the conditions `ACModelCondition` on the model, with `T = Mτ`,
and for a true map that acts as the Allen-Cahn flow at time `T` on the box (hypothesis `ACGridFlow`;
the exact time-`T` map of the grid equation satisfies it by `acGridFlow`, and
`thm_ac_zeros_gridFlow` is the statement for that map): `σ Φ_ρ(σ c 𝟏) = Ŷ_T(c) 𝟏` for every real
`c`; `Φ_ρ` maps `𝒞_σ` into itself; the entry criterion `eq:ac-both`, for every `R` and `J`;
`E_J[Φ_ρ, 𝒞_σ]` converges to the maximum of `|c - 1|` over the zeros `c ∈ [a, b]` of `c ↦ ρ(σ c)`
(`eq:ac-zeros`); and if every zero of `f` in `[a, b]` equals `c_ρ`, then `e_J(Φ_ρ; u₀) → |c_ρ - 1|`
uniformly on `𝒞_σ`. Mirrors `LongTime.thm_ac_zeros`. -/
theorem thm_ac_zeros (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hT : T = M * τ) (hmod : ACModelCondition S B τ ρ M K σ a b L)
    (hstar : ACGridFlow Φstar T a b) :
    (∀ c : ℝ, σ • picardMap S B ρ M K (fun _ => σ * c) =
      fun _ => scalarPicardMap τ (signedReaction σ ρ) M K c) ∧
    MapsTo (picardMap S B ρ M K) (signedBox ι σ a b) (signedBox ι σ a b) ∧
    (∀ (R : ℝ) (J : ℕ),
      (∀ u ∈ signedBox ι σ a b, Φstar^[J] u ∈ closedBall (fun _ => σ) R ∧
        (picardMap S B ρ M K)^[J] u ∈ closedBall (fun _ => σ) R) ↔
      max (max |acFlow (J * T) a - 1| |(scalarPicardMap τ (signedReaction σ ρ) M K)^[J] a - 1|)
        (max |acFlow (J * T) b - 1|
          |(scalarPicardMap τ (signedReaction σ ρ) M K)^[J] b - 1|) ≤ R) ∧
    (∃ m : ℝ, IsGreatest ((fun c => |c - 1|) '' {c | c ∈ Icc a b ∧ ρ (σ * c) = 0}) m ∧
      Tendsto (fun J => supRolloutError (picardMap S B ρ M K) Φstar (signedBox ι σ a b) J)
        atTop (𝓝 (ENNReal.ofReal m))) ∧
    ∀ cρ : ℝ, (∀ c ∈ Icc a b, signedReaction σ ρ c = 0 → c = cρ) →
      TendstoUniformlyOn (fun J u => rolloutError (picardMap S B ρ M K) Φstar J u)
        (fun _ => |cρ - 1|) atTop (signedBox ι σ a b) :=
  LongTime.thm_ac_zeros hσ ha ha1 hb hT hmod hstar

end AllenCahnZeros

/-! ### `LongTime/AllenCahn/Main.lean`, section `Data` -/

section AllenCahnData

open MeasureTheory Filter Topology Metric Function Set
open scoped ENNReal NNReal Matrix

variable {ι : Type*} [Fintype ι] [Nonempty ι] {S B : Matrix ι ι ℝ} {τ T σ : ℝ}
  {ρ : ℝ → ℝ} {L : ℝ≥0} {M K : ℕ} {Φstar : (ι → ℝ) → (ι → ℝ)}

/-- The explicit form of `cor:ac-data` (larger test amplitudes; the paragraph of the draft on an
explicit constant for the direct bound; blueprint label `lem:lt-ac-data-explicit`): for `T > 0`, a
true map that acts as the Allen-Cahn flow at time `T` on the box `[1/2, 2]` (`ACGridFlow`) and a
training law that dominates half of the uniform law on the constants with value in `[-3/2, 3/2]`
(`ACTrainingLaw`), for `n ≥ 1` i.i.d. training inputs and `0 < ζ < 1` there is one measurable event
of samples of probability at least `1 - ζ` on which, for both signs `σ`, every Picard-type grid
model with `T = Mτ` that meets the conditions of `thm:ac-zeros` on `[1/2, 2]` (`ACModelCondition`)
and has `f(c) < 0` for `3/2 < c ≤ 2` satisfies `lim_J E_J[Φ_ρ, 𝒞_σ] ≤ max{(96 N
L̂_n[Φ_ρ]/m_T²)^{1/3}, 48 N log(16N/ζ)/n}`, with `m_T = 2 Y_T(1/2) - 1` (`acDisplacementConst`) and
`N = ⌈4 (e^{1/2} + e^T)/m_T⌉` (`acDataCount`); and for every test law carried by `𝒞_σ` the upper
limit of the mean squared errors is at most the square of the limit. For the exact flow of the grid
equation as the true map see `cor_ac_data_explicit_gridFlow`. Mirrors
`LongTime.cor_ac_data_explicit`. -/
theorem cor_ac_data_explicit {n : ℕ} (hn : 0 < n) (Ptrain : Measure (ι → ℝ))
    [IsProbabilityMeasure Ptrain] (hP : ACTrainingLaw Ptrain) (hT : 0 < T)
    (hstar : ACGridFlow Φstar T (1 / 2) 2) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ A : Set (Fin n → ι → ℝ), MeasurableSet A ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => Ptrain).real A ∧
      ∀ D ∈ A, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        ∀ (S B : Matrix ι ι ℝ) (τ : ℝ) (ρ : ℝ → ℝ) (L : ℝ≥0) (M K : ℕ),
        ACModelCondition S B τ ρ M K σ (1 / 2) 2 L → T = M * τ →
        (∀ c ∈ Ioc (3 / 2 : ℝ) 2, signedReaction σ ρ c < 0) →
        ∃ m : ℝ,
          IsGreatest ((fun c => |c - 1|) '' {c | c ∈ Icc (1 / 2 : ℝ) 2 ∧ ρ (σ * c) = 0}) m ∧
          Tendsto (fun J => supRolloutError (picardMap S B ρ M K) Φstar
            (signedBox ι σ (1 / 2) 2) J) atTop (𝓝 (ENNReal.ofReal m)) ∧
          m ≤ max ((96 * acDataCount T * empRisk (picardMap S B ρ M K) Φstar D /
              acDisplacementConst T ^ 2) ^ (1 / 3 : ℝ))
            (48 * acDataCount T * Real.log (16 * acDataCount T / ζ) / n) ∧
          ∀ Ptest : Measure (ι → ℝ), IsProbabilityMeasure Ptest →
            (∀ᵐ u ∂Ptest, u ∈ signedBox ι σ (1 / 2) 2) →
            limsup (fun J => risk (picardMap S B ρ M K) Φstar Ptest J) atTop ≤ m ^ 2 :=
  LongTime.cor_ac_data_explicit hn Ptrain hP hT hstar hζ hζ1

/-- `cor:ac-data` (larger test amplitudes): for `T > 0`, a true map that acts as the Allen-Cahn flow
at time `T` on the box `[1/2, 2]` (`ACGridFlow`) and a training law that dominates half of the
uniform law on the constants with value in `[-3/2, 3/2]` (`ACTrainingLaw`), for `n ≥ 1` i.i.d.
training inputs and `0 < ζ < 1` there is one measurable event of samples of probability at least `1
- ζ` on which, for both signs `σ`, every Picard-type grid model with `T = Mτ` that meets the
conditions of `thm:ac-zeros` on `[1/2, 2]` (`ACModelCondition`) and has `f(c) < 0` for `3/2 < c ≤ 2`
satisfies `lim_J E_J[Φ_ρ, 𝒞_σ] ≤ C_T′ max{L̂_n[Φ_ρ]^{1/3}, log(2/ζ)/n}` (`eq:ac-direct`) with the
explicit constant `C_T′ = acDataConst T`, which depends on `T` only; and for every test law carried
by `𝒞_σ` the upper limit of the mean squared errors is at most the square of this bound. For the
exact flow of the grid equation as the true map see `cor_ac_data_gridFlow`. Mirrors
`LongTime.cor_ac_data`. -/
theorem cor_ac_data {n : ℕ} (hn : 0 < n) (Ptrain : Measure (ι → ℝ))
    [IsProbabilityMeasure Ptrain] (hP : ACTrainingLaw Ptrain) (hT : 0 < T)
    (hstar : ACGridFlow Φstar T (1 / 2) 2) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ A : Set (Fin n → ι → ℝ), MeasurableSet A ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => Ptrain).real A ∧
      ∀ D ∈ A, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        ∀ (S B : Matrix ι ι ℝ) (τ : ℝ) (ρ : ℝ → ℝ) (L : ℝ≥0) (M K : ℕ),
        ACModelCondition S B τ ρ M K σ (1 / 2) 2 L → T = M * τ →
        (∀ c ∈ Ioc (3 / 2 : ℝ) 2, signedReaction σ ρ c < 0) →
        ∃ m : ℝ,
          IsGreatest ((fun c => |c - 1|) '' {c | c ∈ Icc (1 / 2 : ℝ) 2 ∧ ρ (σ * c) = 0}) m ∧
          Tendsto (fun J => supRolloutError (picardMap S B ρ M K) Φstar
            (signedBox ι σ (1 / 2) 2) J) atTop (𝓝 (ENNReal.ofReal m)) ∧
          m ≤ acDataConst T * max (empRisk (picardMap S B ρ M K) Φstar D ^ (1 / 3 : ℝ))
            (Real.log (2 / ζ) / n) ∧
          ∀ Ptest : Measure (ι → ℝ), IsProbabilityMeasure Ptest →
            (∀ᵐ u ∂Ptest, u ∈ signedBox ι σ (1 / 2) 2) →
            limsup (fun J => risk (picardMap S B ρ M K) Φstar Ptest J) atTop ≤
              (acDataConst T * max (empRisk (picardMap S B ρ M K) Φstar D ^ (1 / 3 : ℝ))
                (Real.log (2 / ζ) / n)) ^ 2 :=
  LongTime.cor_ac_data hn Ptrain hP hT hstar hζ hζ1

end AllenCahnData

/-! ### `LongTime/AllenCahn/GridFlow.lean` -/

section AllenCahnGridFlow

open MeasureTheory Filter Topology Metric Function Set
open scoped ENNReal NNReal Matrix

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {T : ℝ}

/-- The exact flow of the grid Allen-Cahn equation (blueprint label `lem:lt-ac-grid-flow-instance`):
for a grid generator `A` (`IsGridGenerator`) and `T ≥ 0`, the time-`T` map `Φ_* = gridFlow A
acReaction T` of `u′ + A u = u - u³` satisfies `ACGridFlow Φ_* T a b` for all real `a`, `b`: on the
box `{a 𝟏 ≤ w ≤ b 𝟏}` it is odd, it preserves order, and it maps `c 𝟏` to `Y_T(c) 𝟏`. This is the
hypothesis on the true map in `thm_ac_zeros`, `cor_ac_data_explicit`, `cor_ac_data` and in the
statements on `prop:ac-time`. Mirrors `LongTime.acGridFlow`. -/
theorem acGridFlow (hA : IsGridGenerator A) (hT : 0 ≤ T) (a b : ℝ) :
    ACGridFlow (gridFlow A acReaction T) T a b :=
  LongTime.acGridFlow hA hT a b

variable [Nonempty ι] {S B : Matrix ι ι ℝ} {τ σ a b : ℝ} {ρ : ℝ → ℝ} {L : ℝ≥0} {M K : ℕ}

/-- `thm:ac-zeros` (entry and limiting error) for the exact flow of the grid Allen-Cahn equation
(blueprint label `cor:lt-ac-zeros-true`): the statement of `thm_ac_zeros` with the true map `Φ_* =
gridFlow A acReaction T`, the time-`T` map of `u′ + A u = u - u³` for a grid generator `A`, and
without a hypothesis on the true map. The hypotheses are `σ ∈ {-1, 1}`, `0 < a ≤ 1 ≤ b`,
`ACModelCondition` on the model and `T = Mτ`. Mirrors `LongTime.thm_ac_zeros_gridFlow`. -/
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
        (fun _ => |cρ - 1|) atTop (signedBox ι σ a b) :=
  LongTime.thm_ac_zeros_gridFlow hA hσ ha ha1 hb hT hmod

/-- The explicit form of `cor:ac-data` for the exact flow of the grid Allen-Cahn equation (blueprint
label `cor:lt-ac-data-explicit-true`): the statement of `cor_ac_data_explicit` with the true map
`Φ_* = gridFlow A acReaction T` for a grid generator `A` and `T > 0`, and without a hypothesis on
the true map. Mirrors `LongTime.cor_ac_data_explicit_gridFlow`. -/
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
              atTop ≤ m ^ 2 :=
  LongTime.cor_ac_data_explicit_gridFlow hA hn Ptrain hP hT hζ hζ1

/-- `cor:ac-data` (larger test amplitudes) for the exact flow of the grid Allen-Cahn equation
(blueprint label `cor:lt-ac-data-true`): the statement of `cor_ac_data` with the true map `Φ_* =
gridFlow A acReaction T` for a grid generator `A` and `T > 0`, and without a hypothesis on the true
map. Mirrors `LongTime.cor_ac_data_gridFlow`. -/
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
                  (Real.log (2 / ζ) / n)) ^ 2 :=
  LongTime.cor_ac_data_gridFlow hA hn Ptrain hP hT hζ hζ1

end AllenCahnGridFlow

/-! ### `LongTime/AllenCahn/Time.lean`, section `Grid` -/

section AllenCahnTime

open MeasureTheory Filter Topology Metric Function Set
open scoped ENNReal NNReal Matrix

variable {ι : Type*} {Φ Φstar Φhat : (ι → ℝ) → (ι → ℝ)} {y Yhat : ℝ → ℝ} {a b T Dn σ : ℝ}

/-- `prop:ac-time` (time outside the sampled interval), for an arbitrary bound `D_n` of the distance
of `Ŷ_T` to `Y_T` on `I = [1/2, 3/2]`. On a finite nonempty grid, let `σ ∈ {-1, 1}`, `T > 0`, let
the true map act as the Allen-Cahn flow at time `T` on the box `[1/2, 2]` (`ACGridFlow`), and let
the prediction map in signed coordinates preserve order on this box with a continuous scalar
self-map `Ŷ_T` of `[1/2, 2]` (`OrderScalarMap (signConj σ Φ̂) Ŷ_T (1/2) 2`) such that `Ŷ_T(c) < c`
for `3/2 < c ≤ 2`. If `Q_∞ = D_n/(1 - δ_I) < 1/2` with `δ_I = e^{-3T/4}`, then the orbit of `2`
under `Ŷ_T` reaches `I` (`J_I < ∞`; `J_I` is `acEntryStep Ŷ_T`), and for all `J ≥ J_I`, `R̂_{𝒞_σ}(J)
≤ Q_J = (1/2) δ_I^{J-J_I} + Q_∞ (1 - δ_I^{J-J_I})` (`acTimeBound`) and `E_J[Φ̂, 𝒞_σ] ≤ R_{𝒞_σ}(JT) +
Q_J`. The radii `R̂_{𝒞_σ}(J)` and `R_{𝒞_σ}(JT)` are computed from the orbits of the endpoints `1/2`
and `2` under `Ŷ_T` and `Y_T` (`endpointRadius`). Mirrors `LongTime.prop_ac_time`. -/
theorem prop_ac_time [Fintype ι] [Nonempty ι] (hσ : σ = 1 ∨ σ = -1) (hT : 0 < T)
    (hstar : ACGridFlow Φstar T (1 / 2) 2)
    (hhat : OrderScalarMap (signConj σ Φhat) Yhat (1 / 2) 2)
    (hdown : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, Yhat c < c)
    (hD : ∀ c ∈ Icc (1 / 2 : ℝ) (3 / 2), |Yhat c - acFlow T c| ≤ Dn)
    (hQ : Dn / (1 - Real.exp (-(3 * T / 4))) < 1 / 2) :
    (∃ j, Yhat^[j] 2 ∈ Icc (1 / 2 : ℝ) (3 / 2)) ∧
    ∀ J, acEntryStep Yhat ≤ J →
      endpointRadius Yhat (1 / 2) 2 1 J ≤
        acTimeBound T (Dn / (1 - Real.exp (-(3 * T / 4)))) (J - acEntryStep Yhat) ∧
      supRolloutError Φhat Φstar (signedBox ι σ (1 / 2) 2) J ≤
        ENNReal.ofReal (endpointRadius (acFlow T) (1 / 2) 2 1 J +
          acTimeBound T (Dn / (1 - Real.exp (-(3 * T / 4)))) (J - acEntryStep Yhat)) :=
  LongTime.prop_ac_time hσ hT hstar hhat hdown hD hQ

end AllenCahnTime

/-! ### `LongTime/AllenCahn/Time.lean`, section `Constants` -/

section AllenCahnTimeConstants

open MeasureTheory Filter Topology Metric Function Set
open scoped ENNReal NNReal Matrix

variable {ι : Type*} {Φstar Φhat : (ι → ℝ) → (ι → ℝ)} {Yhat : ℝ → ℝ} {T Dn σ ε : ℝ}
  {η : ℝ≥0}

/-- `eq:ac-d`: on a finite nonempty grid, for `σ ∈ {-1, 1}`, a true map that acts as the Allen-Cahn
flow at time `T` on the box `[1/2, 2]` (`ACGridFlow`), a prediction map with `σ Φ̂(σ c 𝟏) = Ŷ_T(c)
𝟏` for `c ∈ I = [1/2, 3/2]`, and a finite training measure such that the law of `σ u₀` satisfies the
mass condition `eq:constant-law` on `I` with `p_lower = 1/6` (`ConstantMass`): if the squared
one-step error is integrable, `Ŷ_T - Y_T` is `η_I`-Lipschitz on `I`, `ε_n ≥ 0` and `L[Φ̂, Π_train] ≤
ε_n²`, then for every `c ∈ I` the distance of `Ŷ_T(c)` to `Y_T(c)` is at most `D_n = inf_{0 < r ≤
1/2} (η_I r + √(6/r) ε_n)` (`acScalarBound`). Mirrors `LongTime.eq_ac_d`. -/
theorem eq_ac_d [Fintype ι] [Nonempty ι] {Ptrain : Measure (ι → ℝ)} [IsFiniteMeasure Ptrain]
    (hσ : σ = 1 ∨ σ = -1) (hstar : ACGridFlow Φstar T (1 / 2) 2)
    (hΦhat : ∀ c ∈ Icc (1 / 2 : ℝ) (3 / 2), signConj σ Φhat (fun _ => c) = fun _ => Yhat c)
    (hmass : ConstantMass (Ptrain.map fun u : ι → ℝ => σ • u) (1 / 2) (3 / 2) (1 / 6))
    (hint : Integrable (fun u => rolloutError Φhat Φstar 1 u ^ 2) Ptrain)
    (hlip : LipschitzOnWith η (fun c => Yhat c - acFlow T c) (Icc (1 / 2) (3 / 2)))
    (hε : 0 ≤ ε) (hrisk : risk Φhat Φstar Ptrain 1 ≤ ε ^ 2) :
    ∀ c ∈ Icc (1 / 2 : ℝ) (3 / 2), |Yhat c - acFlow T c| ≤ acScalarBound η ε :=
  LongTime.eq_ac_d hσ hstar hΦhat hmass hint hlip hε hrisk

/-- `eq:ac-radius`: `prop:ac-time` with the bound `D_n` of `eq:ac-d`, on the event `L[Φ̂, Π_train] ≤
ε_n²`. The hypotheses are those of `prop_ac_time` on the true map and on the prediction map and
those of `eq_ac_d` on the training measure, on the Lipschitz bound `η_I` and on `ε_n`. If `Q_∞ =
D_n/(1 - δ_I) < 1/2` with `δ_I = e^{-3T/4}`, then the orbit of `2` under `Ŷ_T` reaches `I` (`J_I <
∞`; `J_I` is `acEntryStep Ŷ_T`), and for all `J ≥ J_I`, `R̂_{𝒞_σ}(J) ≤ Q_J = (1/2) δ_I^{J-J_I} + Q_∞
(1 - δ_I^{J-J_I})` (`acTimeBound`) and `E_J[Φ̂, 𝒞_σ] ≤ R_{𝒞_σ}(JT) + Q_J`. Here `R_{𝒞_σ}(JT)` is the
supremum over `𝒞_σ` of the distance of the `J`-th true state to `σ 𝟏` (`trueRadius`). Mirrors
`LongTime.eq_ac_radius`. -/
theorem eq_ac_radius [Fintype ι] [Nonempty ι] {Ptrain : Measure (ι → ℝ)}
    [IsFiniteMeasure Ptrain] (hσ : σ = 1 ∨ σ = -1) (hT : 0 < T)
    (hstar : ACGridFlow Φstar T (1 / 2) 2)
    (hhat : OrderScalarMap (signConj σ Φhat) Yhat (1 / 2) 2)
    (hdown : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, Yhat c < c)
    (hmass : ConstantMass (Ptrain.map fun u : ι → ℝ => σ • u) (1 / 2) (3 / 2) (1 / 6))
    (hint : Integrable (fun u => rolloutError Φhat Φstar 1 u ^ 2) Ptrain)
    (hlip : LipschitzOnWith η (fun c => Yhat c - acFlow T c) (Icc (1 / 2) (3 / 2)))
    (hε : 0 ≤ ε) (hrisk : risk Φhat Φstar Ptrain 1 ≤ ε ^ 2)
    (hQ : acScalarBound η ε / (1 - Real.exp (-(3 * T / 4))) < 1 / 2) :
    (∃ j, Yhat^[j] 2 ∈ Icc (1 / 2 : ℝ) (3 / 2)) ∧
    ∀ J, acEntryStep Yhat ≤ J →
      endpointRadius Yhat (1 / 2) 2 1 J ≤
        acTimeBound T (acScalarBound η ε / (1 - Real.exp (-(3 * T / 4))))
          (J - acEntryStep Yhat) ∧
      supRolloutError Φhat Φstar (signedBox ι σ (1 / 2) 2) J ≤
        trueRadius Φstar (signedBox ι σ (1 / 2) 2) (fun _ => σ) J +
          ENNReal.ofReal (acTimeBound T (acScalarBound η ε / (1 - Real.exp (-(3 * T / 4))))
            (J - acEntryStep Yhat)) :=
  LongTime.eq_ac_radius hσ hT hstar hhat hdown hmass hint hlip hε hrisk hQ

/-- `eq:ac-transient` (the time to reach the sampled interval), for the Picard-type grid model with
`T = Mτ` that meets the conditions of `thm:ac-zeros` on `[1/2, 2]` (`ACModelCondition`) and has
`f(c) < 0` for `3/2 < c ≤ 2`, a true map that acts as the Allen-Cahn flow at time `T` on the box
`[1/2, 2]` (`ACGridFlow`) and a finite training measure with `ACTrainingLaw`, on a finite nonempty
grid and for `σ ∈ {-1, 1}`: if the squared one-step error is integrable, `ε_n ≥ 0`, `L[Φ_ρ, Π_train]
≤ ε_n²` and `C_T ε_n^{2/3} < 1/2` with `C_T = (e^{1/2} + e^T + √6)/(1 - e^{-3T/4})` (`acTimeConst`),
then the orbit of `2` under the scalar Picard map `Ŷ_T` of `f` (`scalarPicardMap`) reaches `I =
[1/2, 3/2]` (`J_I < ∞`) and `E_J[Φ_ρ, 𝒞_σ] ≤ (3/2) e^{-2JT} + (1/2) e^{-3(J-J_I)T/4} + C_T
ε_n^{2/3}` for `J ≥ J_I`. The condition `ε_n^{2/3} ≤ 1/2` of the draft is not a hypothesis: it
follows from the others. Mirrors `LongTime.eq_ac_transient`. -/
theorem eq_ac_transient [Fintype ι] [Nonempty ι] {S B : Matrix ι ι ℝ} {τ : ℝ} {ρ : ℝ → ℝ}
    {L : ℝ≥0} {M K : ℕ} {Ptrain : Measure (ι → ℝ)} [IsFiniteMeasure Ptrain]
    (hσ : σ = 1 ∨ σ = -1) (hTM : T = M * τ)
    (hmod : ACModelCondition S B τ ρ M K σ (1 / 2) 2 L)
    (hneg : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, signedReaction σ ρ c < 0)
    (hstar : ACGridFlow Φstar T (1 / 2) 2) (hP : ACTrainingLaw Ptrain)
    (hint : Integrable (fun u => rolloutError (picardMap S B ρ M K) Φstar 1 u ^ 2) Ptrain)
    (hε : 0 ≤ ε) (hrisk : risk (picardMap S B ρ M K) Φstar Ptrain 1 ≤ ε ^ 2)
    (hC : acTimeConst (Real.exp (1 / 2) + Real.exp T) T * ε ^ (2 / 3 : ℝ) < 1 / 2) :
    (∃ j, (scalarPicardMap τ (signedReaction σ ρ) M K)^[j] 2 ∈ Icc (1 / 2 : ℝ) (3 / 2)) ∧
    ∀ J : ℕ, acEntryStep (scalarPicardMap τ (signedReaction σ ρ) M K) ≤ J →
      supRolloutError (picardMap S B ρ M K) Φstar (signedBox ι σ (1 / 2) 2) J ≤
        ENNReal.ofReal (3 / 2 * Real.exp (-2 * (J * T)) +
          1 / 2 * Real.exp (-(3 * ((J : ℝ) -
            acEntryStep (scalarPicardMap τ (signedReaction σ ρ) M K)) * T / 4)) +
          acTimeConst (Real.exp (1 / 2) + Real.exp T) T * ε ^ (2 / 3 : ℝ)) :=
  LongTime.eq_ac_transient hσ hTM hmod hneg hstar hP hint hε hrisk hC

/-- `eq:time` (a time of entry), as a statement about numbers: for `T > 0`, `0 ≤ Q_∞ < R < 1/2` and
natural numbers `J`, `J_I` with `J ≥ (1/(2T)) log(6/(R - Q_∞))` and `J ≥ J_I + (4/(3T)) log(1/(R -
Q_∞))`: `J ≥ J_I`, `3 e^{-2JT} ≤ (R - Q_∞)/2`, `(1/2) δ_I^{J-J_I} ≤ (R - Q_∞)/2` and `3 e^{-2JT} +
Q_J ≤ R`, with `δ_I = e^{-3T/4}` and `Q_J = (1/2) δ_I^{J-J_I} + Q_∞ (1 - δ_I^{J-J_I})`
(`acTimeBound`). Mirrors `LongTime.eq_time`. -/
theorem eq_time {T Qinf R : ℝ} {J J₀ : ℕ} (hT : 0 < T) (hQ0 : 0 ≤ Qinf) (hQR : Qinf < R)
    (hR : R < 1 / 2)
    (h1 : 1 / (2 * T) * Real.log (6 / (R - Qinf)) ≤ J)
    (h2 : J₀ + 4 / (3 * T) * Real.log (1 / (R - Qinf)) ≤ J) :
    J₀ ≤ J ∧ 3 * Real.exp (-2 * (J * T)) ≤ (R - Qinf) / 2 ∧
      1 / 2 * Real.exp (-(3 * T / 4)) ^ (J - J₀) ≤ (R - Qinf) / 2 ∧
      3 * Real.exp (-2 * (J * T)) + acTimeBound T Qinf (J - J₀) ≤ R :=
  LongTime.eq_time hT hQ0 hQR hR h1 h2

end AllenCahnTimeConstants

end LongTime.Challenge
