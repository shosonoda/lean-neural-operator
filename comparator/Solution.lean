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

/-- `lem:picard_error1` (Lemma 4.1, Picard truncation error): the pointwise part, in the state
space. Mirrors `NeuralOperator.lem_picard_error1`. -/
theorem lem_picard_error1 (ω : Ω) (ℓ : ℕ) (v : V) :
    dist (P.iterate ω ℓ v) (P.solution ω v) ≤ P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) :=
  NeuralOperator.lem_picard_error1 P ω ℓ v

/-- `lem:picard_error1` (Lemma 4.1, Picard truncation error): the pointwise part, at the query
points. Mirrors `NeuralOperator.lem_picard_error1_eval`. -/
theorem lem_picard_error1_eval (ω : Ω) (ℓ : ℕ) (v : V) (z : Z) :
    |P.b ω ℓ v z - P.solutionEval ω v z| ≤ P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) :=
  NeuralOperator.lem_picard_error1_eval P ω ℓ v z

/-- `lem:picard_error1` (Lemma 4.1, Picard truncation error): the oracle part for the true
parameter. Mirrors `NeuralOperator.lem_picard_error1_risk`. -/
theorem lem_picard_error1_risk [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ] (ωstar : Ω) (ℓ : ℕ)
    (hb : Measurable (Function.uncurry (P.b ωstar ℓ)))
    (hG : Measurable (Function.uncurry (P.solutionEval ωstar))) :
    risk ν μ (P.solutionEval ωstar) (P.b ωstar ℓ) ≤
      P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) / (1 - (P.δ : ℝ)) ^ 2 :=
  NeuralOperator.lem_picard_error1_risk P ν μ ωstar ℓ hb hG

/-- `lem:picard_error1` (Lemma 4.1, Picard truncation error): the oracle part, with the infimum over
the Picard class. Mirrors `NeuralOperator.lem_picard_error1_oracle`. -/
theorem lem_picard_error1_oracle [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ] (ωstar : Ω) (ℓ : ℕ)
    (hb : ∀ ω, Measurable (Function.uncurry (P.b ω ℓ)))
    (hG : Measurable (Function.uncurry (P.solutionEval ωstar))) :
    ⨅ ω, risk ν μ (P.solutionEval ωstar) (P.b ω ℓ) ≤
      P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) / (1 - (P.δ : ℝ)) ^ 2 :=
  NeuralOperator.lem_picard_error1_oracle P ν μ ωstar ℓ hb hG

/-- `lem:picard_error2` (Lemma 4.2, Picard truncation error, finite observations): the pointwise
part, in the state space. Mirrors `NeuralOperator.lem_picard_error2`. -/
theorem lem_picard_error2 (ω : Ω) (E : A → V) (obs : V → A) (u₀ : V) (ℓ : ℕ) :
    dist (P.iterate ω ℓ (E (obs u₀))) (P.solution ω u₀) ≤
      P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) +
        (P.CS : ℝ) / (1 - (P.δ : ℝ)) * dist (E (obs u₀)) u₀ :=
  NeuralOperator.lem_picard_error2 P ω E obs u₀ ℓ

/-- `lem:picard_error2` (Lemma 4.2, Picard truncation error, finite observations): the pointwise
part, at the query points. Mirrors `NeuralOperator.lem_picard_error2_eval`. -/
theorem lem_picard_error2_eval (ω : Ω) (E : A → V) (obs : V → A) (u₀ : V) (ℓ : ℕ) (z : Z) :
    |P.bObs ω E ℓ (obs u₀) z - P.solutionEval ω u₀ z| ≤
      P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) +
        (P.CS : ℝ) / (1 - (P.δ : ℝ)) * dist (E (obs u₀)) u₀ :=
  NeuralOperator.lem_picard_error2_eval P ω E obs u₀ ℓ z

/-- `lem:picard_error2` (Lemma 4.2, Picard truncation error, finite observations): the oracle part
for a fixed reconstruction map and the true parameter. Mirrors
`NeuralOperator.lem_picard_error2_risk`. -/
theorem lem_picard_error2_risk [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ] (ωstar : Ω) (E : A → V)
    (obs : V → A) (ℓ : ℕ)
    (hb : Measurable (Function.uncurry (lift obs (P.bObs ωstar E ℓ))))
    (hG : Measurable (Function.uncurry (P.solutionEval ωstar)))
    (hE : Integrable (fun v => dist (E (obs v)) v ^ 2) ν) :
    riskObs ν μ obs (P.solutionEval ωstar) (P.bObs ωstar E ℓ) ≤
      2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) / (1 - (P.δ : ℝ)) ^ 2 +
        2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSq ν obs E :=
  NeuralOperator.lem_picard_error2_risk P ν μ ωstar E obs ℓ hb hG hE

/-- `lem:picard_error2` (Lemma 4.2, Picard truncation error, finite observations): the oracle part,
with the infimum over the class and `ε_rec²(m)`. Mirrors
`NeuralOperator.lem_picard_error2_oracle`. -/
theorem lem_picard_error2_oracle [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ] (ωstar : Ω)
    (𝓔 : Set (A → V)) (h𝓔 : 𝓔.Nonempty) (obs : V → A) (ℓ : ℕ)
    (hb : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG : Measurable (Function.uncurry (P.solutionEval ωstar)))
    (hE : ∀ E ∈ 𝓔, Integrable (fun v => dist (E (obs v)) v ^ 2) ν) :
    ⨅ i : Ω × 𝓔, riskObs ν μ obs (P.solutionEval ωstar) (P.bObs i.1 i.2.val ℓ) ≤
      2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) / (1 - (P.δ : ℝ)) ^ 2 +
        2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSqInf ν obs 𝓔 :=
  NeuralOperator.lem_picard_error2_oracle P ν μ ωstar 𝓔 h𝓔 obs ℓ hb hG hE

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

/-- `thm:generalization` (Theorem 5.1 (i), generalization error bound, full information). Mirrors
`NeuralOperator.thm_generalization_i`. -/
theorem thm_generalization_i (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (ωstar : Ω) (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (embed : Ω → V → Z → ℝ)
    (hembed : ∀ ω v z, |embed ω v z| ≤ P.M)
    (hembed_meas : ∀ ω, Measurable (Function.uncurry (embed ω)))
    (hb_meas : ∀ ω, Measurable (Function.uncurry (P.b ω ℓ)))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    [TopologicalSpace.SeparableSpace P.Param]
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ (η : ℝ) (ωhat : Ω),
        IsApproxERM (P.solutionEval ωstar) (fun ω => P.b ω ℓ) S η ωhat →
        risk ν μ (P.solutionEval ωstar) (embed ωhat) ≤
          implError ν μ (P.solutionEval ωstar) (fun ω => P.b ω ℓ) embed +
            P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) / (1 - (P.δ : ℝ)) ^ 2 +
            16 * P.M * empRademacher (fun ω => P.b ω ℓ) S +
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η :=
  NeuralOperator.thm_generalization_i P ν μ ωstar ℓ hn hq embed hembed hembed_meas hb_meas hG_meas
    hζ hζ1

variable {A : Type*}

/-- `thm:generalization` (Theorem 5.1 (ii), generalization error bound, finite observations), for a
fixed comparison reconstruction map. Mirrors `NeuralOperator.thm_generalization_ii`. -/
theorem thm_generalization_ii (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω) (ℓ : ℕ) {n q : ℕ}
    (hn : 0 < n) (hq : 0 < q)
    (embed : Ω × 𝓔 → A → Z → ℝ)
    (hembed : ∀ i a z, |embed i a z| ≤ P.M)
    (hembed_meas : ∀ i, Measurable (Function.uncurry (lift obs (embed i))))
    (hb_meas : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    [TopologicalSpace.SeparableSpace P.Param] (h𝓔 : IsUniformlySeparable 𝓔)
    (E₀ : A → V) (hE₀ : E₀ ∈ 𝓔) (hE₀_int : Integrable (fun v => dist (E₀ (obs v)) v ^ 2) ν)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ (η : ℝ) (ihat : Ω × 𝓔),
        IsApproxERM (P.solutionEval ωstar)
          (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val ℓ)) S η ihat →
        riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
          implErrorObs ν μ obs (P.solutionEval ωstar)
              (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
            2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) / (1 - (P.δ : ℝ)) ^ 2 +
            2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSq ν obs E₀ +
            16 * P.M * empRademacher (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ)
              (S.mapInput obs) +
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η :=
  NeuralOperator.thm_generalization_ii P ν μ obs 𝓔 ωstar ℓ hn hq embed hembed hembed_meas hb_meas
    hG_meas h𝓔 E₀ hE₀ hE₀_int hζ hζ1

/-- `thm:generalization` (Theorem 5.1 (ii), generalization error bound, finite observations), in the
form of the paper with `ε_rec²(m)`. Mirrors `NeuralOperator.thm_generalization_ii_rec`. -/
theorem thm_generalization_ii_rec (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω) (ℓ : ℕ) {n q : ℕ}
    (hn : 0 < n) (hq : 0 < q)
    (embed : Ω × 𝓔 → A → Z → ℝ)
    (hembed : ∀ i a z, |embed i a z| ≤ P.M)
    (hembed_meas : ∀ i, Measurable (Function.uncurry (lift obs (embed i))))
    (hb_meas : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    [TopologicalSpace.SeparableSpace P.Param] (h𝓔 : IsUniformlySeparable 𝓔)
    (h𝓔_ne : 𝓔.Nonempty) (h𝓔_int : ∀ E ∈ 𝓔, Integrable (fun v => dist (E (obs v)) v ^ 2) ν)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ (η : ℝ) (ihat : Ω × 𝓔),
        IsApproxERM (P.solutionEval ωstar)
          (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val ℓ)) S η ihat →
        riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
          implErrorObs ν μ obs (P.solutionEval ωstar)
              (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
            2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) / (1 - (P.δ : ℝ)) ^ 2 +
            2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSqInf ν obs 𝓔 +
            16 * P.M * empRademacher (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ)
              (S.mapInput obs) +
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η :=
  NeuralOperator.thm_generalization_ii_rec P ν μ obs 𝓔 ωstar ℓ hn hq embed hembed hembed_meas
    hb_meas hG_meas h𝓔 h𝓔_ne h𝓔_int hζ hζ1

/-- `thm:generalization` (Theorem 5.1 (i)) in the form of the paper: one constant `C = 16` and the
confidence term `√(log(2/ζ)/n)`. Mirrors `NeuralOperator.thm_generalization_i_paper`. -/
theorem thm_generalization_i_paper (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (ωstar : Ω) (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (embed : Ω → V → Z → ℝ)
    (hembed : ∀ ω v z, |embed ω v z| ≤ P.M)
    (hembed_meas : ∀ ω, Measurable (Function.uncurry (embed ω)))
    (hb_meas : ∀ ω, Measurable (Function.uncurry (P.b ω ℓ)))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    [TopologicalSpace.SeparableSpace P.Param]
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ (η : ℝ) (ωhat : Ω),
        IsApproxERM (P.solutionEval ωstar) (fun ω => P.b ω ℓ) S η ωhat →
        risk ν μ (P.solutionEval ωstar) (embed ωhat) ≤
          implError ν μ (P.solutionEval ωstar) (fun ω => P.b ω ℓ) embed +
            P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) / (1 - (P.δ : ℝ)) ^ 2 +
            16 * P.M * empRademacher (fun ω => P.b ω ℓ) S +
            16 * P.M ^ 2 * √(Real.log (2 / ζ) / n) + η :=
  NeuralOperator.thm_generalization_i_paper P ν μ ωstar ℓ hn hq embed hembed hembed_meas hb_meas
    hG_meas hζ hζ1

/-- `thm:generalization` (Theorem 5.1 (ii)) with `C = 16` and `√(log(2/ζ)/n)`, for a fixed
comparison reconstruction map. Mirrors `NeuralOperator.thm_generalization_ii_paper`. -/
theorem thm_generalization_ii_paper (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω) (ℓ : ℕ) {n q : ℕ}
    (hn : 0 < n) (hq : 0 < q)
    (embed : Ω × 𝓔 → A → Z → ℝ)
    (hembed : ∀ i a z, |embed i a z| ≤ P.M)
    (hembed_meas : ∀ i, Measurable (Function.uncurry (lift obs (embed i))))
    (hb_meas : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    [TopologicalSpace.SeparableSpace P.Param] (h𝓔 : IsUniformlySeparable 𝓔)
    (E₀ : A → V) (hE₀ : E₀ ∈ 𝓔) (hE₀_int : Integrable (fun v => dist (E₀ (obs v)) v ^ 2) ν)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ (η : ℝ) (ihat : Ω × 𝓔),
        IsApproxERM (P.solutionEval ωstar)
          (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val ℓ)) S η ihat →
        riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
          implErrorObs ν μ obs (P.solutionEval ωstar)
              (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
            2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) / (1 - (P.δ : ℝ)) ^ 2 +
            2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSq ν obs E₀ +
            16 * P.M * empRademacher (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ)
              (S.mapInput obs) +
            16 * P.M ^ 2 * √(Real.log (2 / ζ) / n) + η :=
  NeuralOperator.thm_generalization_ii_paper P ν μ obs 𝓔 ωstar ℓ hn hq embed hembed hembed_meas
    hb_meas hG_meas h𝓔 E₀ hE₀ hE₀_int hζ hζ1

/-- `thm:generalization` (Theorem 5.1 (ii)) in the form of the paper: `ε_rec²(m)`, `C = 16` and
`√(log(2/ζ)/n)`. Mirrors `NeuralOperator.thm_generalization_ii_rec_paper`. -/
theorem thm_generalization_ii_rec_paper (ν : Measure V) [IsProbabilityMeasure ν]
    (μ : Measure Z) [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω)
    (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (embed : Ω × 𝓔 → A → Z → ℝ)
    (hembed : ∀ i a z, |embed i a z| ≤ P.M)
    (hembed_meas : ∀ i, Measurable (Function.uncurry (lift obs (embed i))))
    (hb_meas : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    [TopologicalSpace.SeparableSpace P.Param] (h𝓔 : IsUniformlySeparable 𝓔)
    (h𝓔_ne : 𝓔.Nonempty) (h𝓔_int : ∀ E ∈ 𝓔, Integrable (fun v => dist (E (obs v)) v ^ 2) ν)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ (η : ℝ) (ihat : Ω × 𝓔),
        IsApproxERM (P.solutionEval ωstar)
          (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val ℓ)) S η ihat →
        riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
          implErrorObs ν μ obs (P.solutionEval ωstar)
              (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
            2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) / (1 - (P.δ : ℝ)) ^ 2 +
            2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSqInf ν obs 𝓔 +
            16 * P.M * empRademacher (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ)
              (S.mapInput obs) +
            16 * P.M ^ 2 * √(Real.log (2 / ζ) / n) + η :=
  NeuralOperator.thm_generalization_ii_rec_paper P ν μ obs 𝓔 ωstar ℓ hn hq embed hembed hembed_meas
    hb_meas hG_meas h𝓔 h𝓔_ne h𝓔_int hζ hζ1

end Generalization

/-! ### `NeuralOperator/Generalization/Scaling.lean`, section `Picard` -/

section Scaling

open MeasureTheory
open scoped NNReal ENNReal

variable {Ω V U Z : Type*} [PseudoMetricSpace V] [MetricSpace U] [CompleteSpace U]
  (P : PicardSystem Ω V U Z) [MeasurableSpace V] [MeasurableSpace Z]

/-- Entropy form of `thm:generalization` (Theorem 5.1 (i) with the entropy integral, the first
display of the paragraph "A more explicit form"; blueprint label `lem:no-generalization-entropy`).
Mirrors `NeuralOperator.thm_generalization_i_entropy`. -/
theorem thm_generalization_i_entropy (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (ωstar : Ω) (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (embed : Ω → V → Z → ℝ)
    (hembed : ∀ ω v z, |embed ω v z| ≤ P.M)
    (hembed_meas : ∀ ω, Measurable (Function.uncurry (embed ω)))
    (hb_meas : ∀ ω, Measurable (Function.uncurry (P.b ω ℓ)))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    {H : ℝ → ℝ} (hfin : ∀ ε : ℝ≥0, 0 < ε → P.paramCoveringNumber ε ≠ ⊤)
    (hH : ∀ ε : ℝ, 0 < ε → P.paramEntropy ε ≤ H ε)
    (hint : IntervalIntegrable (fun ε => √(H ((1 - (P.δ : ℝ)) * ε))) volume 0 (2 * P.M))
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ (η : ℝ) (ωhat : Ω),
        IsApproxERM (P.solutionEval ωstar) (fun ω => P.b ω ℓ) S η ωhat →
        risk ν μ (P.solutionEval ωstar) (embed ωhat) ≤
          implError ν μ (P.solutionEval ωstar) (fun ω => P.b ω ℓ) embed +
            P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) / (1 - (P.δ : ℝ)) ^ 2 +
            192 * P.M / √(n : ℝ) * P.entropyIntegral H 1 +
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η :=
  NeuralOperator.thm_generalization_i_entropy P ν μ ωstar ℓ hn hq embed hembed hembed_meas hb_meas
    hG_meas hfin hH hint hζ hζ1

/-- `cor:practical-scaling` (Corollary 5.3, practical depth and sensor scaling), full information.
Mirrors `NeuralOperator.cor_practical_scaling_i`. -/
theorem cor_practical_scaling_i (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (ωstar : Ω) (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (embed : Ω → V → Z → ℝ)
    (hembed : ∀ ω v z, |embed ω v z| ≤ P.M)
    (hembed_meas : ∀ ω, Measurable (Function.uncurry (embed ω)))
    (hb_meas : ∀ ω, Measurable (Function.uncurry (P.b ω ℓ)))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    {H : ℝ → ℝ} (hfin : ∀ ε : ℝ≥0, 0 < ε → P.paramCoveringNumber ε ≠ ⊤)
    (hH : ∀ ε : ℝ, 0 < ε → P.paramEntropy ε ≤ H ε)
    (hint : IntervalIntegrable (fun ε => √(H ((1 - (P.δ : ℝ)) * ε))) volume 0 (2 * P.M))
    (hδ : 0 < P.δ) (hℓ : Real.log n / (4 * |Real.log (P.δ : ℝ)|) ≤ ℓ)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ (η : ℝ) (ωhat : Ω),
        IsApproxERM (P.solutionEval ωstar) (fun ω => P.b ω ℓ) S η ωhat →
        risk ν μ (P.solutionEval ωstar) (embed ωhat) ≤
          implError ν μ (P.solutionEval ωstar) (fun ω => P.b ω ℓ) embed +
            P.M ^ 2 / ((1 - (P.δ : ℝ)) ^ 2 * √(n : ℝ)) +
            192 * P.M / √(n : ℝ) * P.entropyIntegral H 1 +
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η :=
  NeuralOperator.cor_practical_scaling_i P ν μ ωstar ℓ hn hq embed hembed hembed_meas hb_meas
    hG_meas hfin hH hint hδ hℓ hζ hζ1

variable {A : Type*}

/-- Entropy form of `thm:generalization` (Theorem 5.1 (ii) with the entropy integral, the second
display of the paragraph "A more explicit form"; blueprint label
`lem:no-generalization-entropy-obs`). Mirrors `NeuralOperator.thm_generalization_ii_entropy`. -/
theorem thm_generalization_ii_entropy (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω) (ℓ : ℕ) {n q : ℕ}
    (hn : 0 < n) (hq : 0 < q)
    (embed : Ω × 𝓔 → A → Z → ℝ)
    (hembed : ∀ i a z, |embed i a z| ≤ P.M)
    (hembed_meas : ∀ i, Measurable (Function.uncurry (lift obs (embed i))))
    (hb_meas : ∀ ω, ∀ E ∈ 𝓔, Measurable (Function.uncurry (lift obs (P.bObs ω E ℓ))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    (h𝓔 : IsUniformlySeparable 𝓔)
    (h𝓔_ne : 𝓔.Nonempty) (h𝓔_int : ∀ E ∈ 𝓔, Integrable (fun v => dist (E (obs v)) v ^ 2) ν)
    {H : ℝ → ℝ} (hfin : ∀ ε : ℝ≥0, 0 < ε → P.obsParamCoveringNumber 𝓔 ε ≠ ⊤)
    (hH : ∀ ε : ℝ, 0 < ε → P.obsParamEntropy 𝓔 ε ≤ H ε)
    (hint : IntervalIntegrable (fun ε => √(H ((1 - (P.δ : ℝ)) * ε))) volume 0 (2 * P.M))
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ (η : ℝ) (ihat : Ω × 𝓔),
        IsApproxERM (P.solutionEval ωstar)
          (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val ℓ)) S η ihat →
        riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
          implErrorObs ν μ obs (P.solutionEval ωstar)
              (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
            2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) / (1 - (P.δ : ℝ)) ^ 2 +
            2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSqInf ν obs 𝓔 +
            192 * P.M / √(n : ℝ) * P.obsEntropyIntegral H +
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η :=
  NeuralOperator.thm_generalization_ii_entropy P ν μ obs 𝓔 ωstar ℓ hn hq embed hembed hembed_meas
    hb_meas hG_meas h𝓔 h𝓔_ne h𝓔_int hfin hH hint hζ hζ1

/-- `cor:practical-scaling` (Corollary 5.3, practical depth and sensor scaling), finite
observations. Mirrors `NeuralOperator.cor_practical_scaling_ii`. -/
theorem cor_practical_scaling_ii (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω) (ℓ : ℕ) {n q : ℕ}
    (hn : 0 < n) (hq : 0 < q)
    (embed : Ω × 𝓔 → A → Z → ℝ)
    (hembed : ∀ i a z, |embed i a z| ≤ P.M)
    (hembed_meas : ∀ i, Measurable (Function.uncurry (lift obs (embed i))))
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
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ (η : ℝ) (ihat : Ω × 𝓔),
        IsApproxERM (P.solutionEval ωstar)
          (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val ℓ)) S η ihat →
        riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
          implErrorObs ν μ obs (P.solutionEval ωstar)
              (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
            (2 * P.M ^ 2 / (1 - (P.δ : ℝ)) ^ 2 +
              2 * (P.CS : ℝ) ^ 2 * Crec ^ 2 * c₁ ^ (-2 * β) / (1 - (P.δ : ℝ)) ^ 2 +
              192 * P.M * CI * c₂ ^ α) * (n : ℝ) ^ (-(β / (2 * β + α))) +
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η :=
  NeuralOperator.cor_practical_scaling_ii P ν μ obs 𝓔 ωstar ℓ hn hq embed hembed hembed_meas
    hb_meas hG_meas h𝓔 h𝓔_ne h𝓔_int hfin hH hint hδ hℓ m hα hβ hc₁ hrec hI hm₁ hm₂ hζ hζ1

/-- `cor:practical-scaling` (Corollary 5.3), full information, in the form of the paper: one
constant `C = 192/(1-δ)²` and `√(log(2/ζ)/n)`. Mirrors
`NeuralOperator.cor_practical_scaling_i_paper`. -/
theorem cor_practical_scaling_i_paper (ν : Measure V) [IsProbabilityMeasure ν]
    (μ : Measure Z) [IsProbabilityMeasure μ] (ωstar : Ω) {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (embed : Ω → V → Z → ℝ)
    (hembed : ∀ ω v z, |embed ω v z| ≤ P.M)
    (hembed_meas : ∀ ω, Measurable (Function.uncurry (embed ω)))
    (hb_meas : ∀ ω, Measurable (Function.uncurry (P.b ω (P.practicalDepth n))))
    (hG_meas : Measurable (Function.uncurry (P.solutionEval ωstar)))
    {H : ℝ → ℝ} (hfin : ∀ ε : ℝ≥0, 0 < ε → P.paramCoveringNumber ε ≠ ⊤)
    (hH : ∀ ε : ℝ, 0 < ε → P.paramEntropy ε ≤ H ε)
    (hint : IntervalIntegrable (fun ε => √(H ((1 - (P.δ : ℝ)) * ε))) volume 0 (2 * P.M))
    (hδ : 0 < P.δ) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ (η : ℝ) (ωhat : Ω),
        IsApproxERM (P.solutionEval ωstar) (fun ω => P.b ω (P.practicalDepth n)) S η ωhat →
        risk ν μ (P.solutionEval ωstar) (embed ωhat) ≤
          implError ν μ (P.solutionEval ωstar) (fun ω => P.b ω (P.practicalDepth n)) embed +
            192 / (1 - (P.δ : ℝ)) ^ 2 * (P.M ^ 2 / √(n : ℝ) +
              P.M * P.entropyIntegral H 1 / √(n : ℝ) +
              P.M ^ 2 * √(Real.log (2 / ζ) / n)) + η :=
  NeuralOperator.cor_practical_scaling_i_paper P ν μ ωstar hn hq embed hembed hembed_meas hb_meas
    hG_meas hfin hH hint hδ hζ hζ1

/-- `cor:practical-scaling` (Corollary 5.3), finite observations, in the form of the paper: one
constant and `√(log(2/ζ)/n)`. Mirrors `NeuralOperator.cor_practical_scaling_ii_paper`. -/
theorem cor_practical_scaling_ii_paper (ν : Measure V) [IsProbabilityMeasure ν]
    (μ : Measure Z) [IsProbabilityMeasure μ] (obs : V → A) (𝓔 : Set (A → V)) (ωstar : Ω)
    {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (embed : Ω × 𝓔 → A → Z → ℝ)
    (hembed : ∀ i a z, |embed i a z| ≤ P.M)
    (hembed_meas : ∀ i, Measurable (Function.uncurry (lift obs (embed i))))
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
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q V Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ (η : ℝ) (ihat : Ω × 𝓔),
        IsApproxERM (P.solutionEval ωstar)
          (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val (P.practicalDepth n))) S η ihat →
        riskObs ν μ obs (P.solutionEval ωstar) (embed ihat) ≤
          implErrorObs ν μ obs (P.solutionEval ωstar)
              (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val (P.practicalDepth n)) embed +
            (16 + (2 * P.M ^ 2 / (1 - (P.δ : ℝ)) ^ 2 +
              2 * (P.CS : ℝ) ^ 2 * Crec ^ 2 * c₁ ^ (-2 * β) / (1 - (P.δ : ℝ)) ^ 2 +
              192 * P.M * CI * c₂ ^ α)) *
              ((n : ℝ) ^ (-(β / (2 * β + α))) + P.M ^ 2 * √(Real.log (2 / ζ) / n)) + η :=
  NeuralOperator.cor_practical_scaling_ii_paper P ν μ obs 𝓔 ωstar hn hq embed hembed hembed_meas
    hb_meas hG_meas h𝓔 h𝓔_ne h𝓔_int hfin hH hint hδ m hα hβ hc₁ hrec hI hm₁ hm₂ hζ hζ1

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

/-- Remark B.2 (choice of a common local time; blueprint label `rem:B:common-local-time`): if `C_S R
< M`, every `T ≤ min{(M - C_S R)/(C_S L M), δ/(C_S L)}` satisfies the two conditions `C_S R + T C_S
L M ≤ M` and `T C_S L ≤ δ` of `prop:ass_app`. Mirrors `NeuralOperator.rem_common_local_time`. -/
theorem rem_common_local_time {CS L R M δ : ℝ} (hCS : 0 < CS) (hL : 0 < L) (hM : 0 < M)
    (hR : CS * R < M) (hδ : 0 < δ) :
    0 < min ((M - CS * R) / (CS * L * M)) (δ / (CS * L)) ∧
      ∀ T : ℝ, T ≤ min ((M - CS * R) / (CS * L * M)) (δ / (CS * L)) →
        CS * R + T * CS * L * M ≤ M ∧ T * CS * L ≤ δ :=
  NeuralOperator.rem_common_local_time hCS hL hM hR hδ

end Semilinear

/-! ### `NeuralOperator/Torus/Contraction.lean` -/

section Torus

-- The library theorems of this section are in `namespace NeuralOperator.Torus`; the namespace is
-- opened here so that `KeyPara`, `picardMap`, `picardSystem` resolve to the same constants.

open NeuralOperator.Torus

open Set Metric
open scoped NNReal ENNReal

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-- The nonlinear term (`lem:no-torus-picard-map-apply`): for `F ∈ C([-M, M])` the total definition
`Duhamel.superposition` applied to the clamped extension of `F` is the pointwise composition
`F(f)(x) = F(f(x))`. Mirrors `NeuralOperator.Torus.superposition_extend_apply`. -/
theorem superposition_extend_apply (F : C(Icc (-M) M, ℝ)) (f : C(UnitAddTorus (Fin d), ℝ))
    (x : UnitAddTorus (Fin d)) :
    Duhamel.superposition (extend F) f x = extend F (f x) :=
  NeuralOperator.Torus.superposition_extend_apply d F f x

/-- Equation `picard-torus` (`lem:no-torus-picard-map-apply`): under `key_para` the torus Picard map
has the Duhamel form `e^{tΔ} u₀ + ∫₀ᵗ e^{(t-τ)Δ} F(u(τ)) dτ`, so the total definition
`Torus.picardMap` in `prop:torus-contraction` is the map of the paper. Mirrors
`NeuralOperator.Torus.picardMap_apply`. -/
theorem picardMap_apply (h : KeyPara R M L T δ) {F : C(Icc (-M) M, ℝ)} (hF : F ∈ lipClass M L)
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) (u : SolutionSpace (UnitAddTorus (Fin d)) T M)
    (t : Icc (0 : ℝ) T) :
    (picardMap d F u₀ u).val t =
      UnitAddTorus.heatSemigroup (Fin d) t u₀.val + ∫ τ in (0 : ℝ)..t,
        UnitAddTorus.heatSemigroup (Fin d) (t - τ)
          (Duhamel.superposition (extend F) (IccExtend h.T_nonneg u.val τ)) :=
  NeuralOperator.Torus.picardMap_apply d h hF u₀ u t

/-- `prop:torus-contraction` (Assumption 3.1 on the torus, with `C_S = 1`). Mirrors
`NeuralOperator.Torus.prop_torus_contraction`. -/
theorem prop_torus_contraction (h : KeyPara R M L T δ) :
    IsPicardFamily (fun F : lipClass M L => picardMap d (R := R) (T := T) F.val) δ 1 :=
  NeuralOperator.Torus.prop_torus_contraction d h

/-- `lem:no-torus-picard-system-maps`: under `key_para` the Picard maps of the guarded definition
`Torus.picardSystem` are the torus Picard maps (the guard is passed), so `lem:d-omega-torus` is a
statement about the system of the paper. Mirrors `NeuralOperator.Torus.picardSystem_T`. -/
theorem picardSystem_T (h : KeyPara R M L T δ) (F : lipClass M L) :
    (picardSystem d h).T F = picardMap d F.val :=
  NeuralOperator.Torus.picardSystem_T d h F

/-- `lem:d-omega-torus` (the equation metric on the torus): `d_Ω(F, G) ≤ T ‖F - G‖_{L^∞([-M,M])}`.
Mirrors `NeuralOperator.Torus.lem_d_omega_torus`. -/
theorem lem_d_omega_torus (h : KeyPara R M L T δ) (F G : lipClass M L) :
    (picardSystem d h).paramEDist F G ≤ ENNReal.ofReal (T * dist F G) :=
  NeuralOperator.Torus.lem_d_omega_torus d h F G

end Torus

/-! ### `NeuralOperator/Torus/Implementation.lean` -/

section TorusImplementation

open NeuralOperator.Torus

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-- The nonlinear term of the approximate Picard map: for `ρ` with `ρ(0) = 0` that is `L`-Lipschitz
on `[-M, M]` and `u ∈ U_M`, the total definition `Duhamel.superposition` is the pointwise
composition `ρ(u(τ))(x) = ρ(u(τ, x))`. Mirrors `NeuralOperator.Torus.superposition_nonlin_apply`. -/
theorem superposition_nonlin_apply {ρ : ℝ → ℝ} (hρ : ρ ∈ nonlinClass M L)
    (u : SolutionSpace (UnitAddTorus (Fin d)) T M) (τ : Icc (0 : ℝ) T)
    (x : UnitAddTorus (Fin d)) :
    Duhamel.superposition ρ (u.val τ) x = ρ (u.val τ x) :=
  NeuralOperator.Torus.superposition_nonlin_apply d hρ u τ x

/-- Equation `eq:F:approx-picard-map`: under `key_para` the approximate Picard map has the form
`S_N(t) u₀ + 𝒦_N[ρ(u)](t)`, so the total definition `Torus.approxPicardMap` (and with it
`Torus.fno`, Definition `def:F:picard-type-fno`) is the map of the paper. Mirrors
`NeuralOperator.Torus.approxPicardMap_apply`. -/
theorem approxPicardMap_apply (N : ℕ) (h : KeyPara R M L T δ) {ρ : ℝ → ℝ}
    (hρ : ρ ∈ nonlinClass M L) (u₀ : InitialData (UnitAddTorus (Fin d)) R)
    (u : SolutionSpace (UnitAddTorus (Fin d)) T M) (t : Icc (0 : ℝ) T) :
    (approxPicardMap d N ρ u₀ u).val t =
      truncatedHeatSemigroup d N t u₀.val +
        truncatedDuhamel d N
          (fun τ => Duhamel.superposition ρ (IccExtend h.T_nonneg u.val τ)) t :=
  NeuralOperator.Torus.approxPicardMap_apply d N h hρ u₀ u t

/-- `thm:F:implementation-error-restated` (Theorem F.5, parts (a) and (b) of Theorem 7.2:
implementation error for the Picard-type FNO on an arbitrary compact set of initial data), with `C =
3` and a Fourier truncation error `a_N` that does not depend on `η`. Mirrors
`NeuralOperator.Torus.thm_torus_implementation_error`. -/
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

/-- `lem:rademacher-torus` (Rademacher complexity of the Picard class on the torus), with the
constant `24 √(12 log 3) ≤ 88`. Mirrors `NeuralOperator.Torus.lem_rademacher_torus`. -/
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

/-- `thm:torus-fno-generalization` (generalization error bound for the Picard-type FNO), with
explicit constants. Mirrors `NeuralOperator.Torus.thm_torus_fno_generalization`. -/
theorem thm_torus_fno_generalization (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsCompact U₀) (hν : ν U₀ᶜ = 0)
    (Fstar : lipClass M L) (ℓ : ℕ) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ η : ℝ, 0 < η →
      ∃ (H : ℕ) (ρF : lipClass M L → ShallowReLU H),
        (H : ℝ) ≤ 3 * (1 + M * L / η) ∧
        (∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F)) ∧
        ∀ (N n q : ℕ), 0 < n → 0 < q → ∀ ζ : ℝ, 0 < ζ → ζ < 1 →
          ∃ G : Set (BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
              (QuerySpace (UnitAddTorus (Fin d)) T)),
            MeasurableSet G ∧ 1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
            ∀ S ∈ G, ∀ (ηerm : ℝ) (Fhat : lipClass M L),
              IsApproxERM ((picardSystem d h).solutionEval Fstar)
                (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ηerm Fhat →
              risk ν μ ((picardSystem d h).solutionEval Fstar)
                  (fnoEmbed d N ℓ h.M_nonneg ρF Fhat) ≤
                4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a N) +
                  M ^ 2 * (δ : ℝ) ^ (2 * ℓ) / (1 - (δ : ℝ)) ^ 2 +
                  16 * (24 * √(12 * Real.log 3)) * M ^ 2 *
                    √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) +
                  16 * M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + ηerm :=
  NeuralOperator.Torus.thm_torus_fno_generalization d h ν μ hU₀ hν Fstar ℓ

/-- `thm:torus-fno-generalization` (Theorem 7.4) in the form of the paper: one constant `C = 1408`
and `√(log(2/ζ)/n)`. Mirrors `NeuralOperator.Torus.thm_torus_fno_generalization_paper`. -/
theorem thm_torus_fno_generalization_paper (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsCompact U₀) (hν : ν U₀ᶜ = 0)
    (Fstar : lipClass M L) (ℓ : ℕ) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ η : ℝ, 0 < η →
      ∃ (H : ℕ) (ρF : lipClass M L → ShallowReLU H),
        (H : ℝ) ≤ 3 * (1 + M * L / η) ∧
        (∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F)) ∧
        ∀ (N n q : ℕ), 0 < n → 0 < q → ∀ ζ : ℝ, 0 < ζ → ζ < 1 →
          ∃ G : Set (BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
              (QuerySpace (UnitAddTorus (Fin d)) T)),
            MeasurableSet G ∧ 1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
            ∀ S ∈ G, ∀ (ηerm : ℝ) (Fhat : lipClass M L),
              IsApproxERM ((picardSystem d h).solutionEval Fstar)
                (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ηerm Fhat →
              risk ν μ ((picardSystem d h).solutionEval Fstar)
                  (fnoEmbed d N ℓ h.M_nonneg ρF Fhat) ≤
                4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a N) +
                  M ^ 2 * (δ : ℝ) ^ (2 * ℓ) / (1 - (δ : ℝ)) ^ 2 +
                  1408 * M ^ 2 * √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) +
                  1408 * M ^ 2 * √(Real.log (2 / ζ) / n) + ηerm :=
  NeuralOperator.Torus.thm_torus_fno_generalization_paper d h ν μ hU₀ hν Fstar ℓ

end TorusGeneralization

/-! ### `NeuralOperator/Torus/ParameterScaling.lean` -/

section TorusParameterScaling

open NeuralOperator.Torus

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-- `cor:F:parameter-scaling` (Corollary F.10, parameter choices for a prescribed risk): `η ≍ ε`, `H
= O(ε^{-1})`, `ℓ = O(1 + log ε^{-1})`, `N = O(ε^{-1/γ})`, `|Λ_N| = O(ε^{-d/γ})` and `n = O(ε^{-2}(1
+ log(1/ζ)))` give risk at most `ε` with probability at least `1 - ζ`. Mirrors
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
            Cn * (1 + Real.log (1 / ζ)) / ε ^ 2 ≤ n → 0 < q →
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

/-- `thm:F:long-time-fno` (long-time rollout of the Picard-type FNO): the block risk of the `j`-th
block is at most `(∑_{r ≤ j} (1/(1-δ))^r)² ε_loc²`, for every Borel measurable local model with
values in `U_M`. Mirrors `NeuralOperator.Torus.thm_F_long_time_fno`. -/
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

/-- `rem:F:oracle-long-time-local-error` (oracle local-error specialization): on a compact set `K`
the oracle FNO is within `Mδ^ℓ/(1-δ) + (1-δ^ℓ)/(1-δ)·Tη + a_N` of the solution operator, with `a_N →
0`, and the block risks are bounded accordingly. Mirrors
`NeuralOperator.Torus.rem_F_oracle_long_time_local_error`. -/
theorem rem_F_oracle_long_time_local_error (h : KeyPara R M L T δ) (Fstar : lipClass M L)
    {K : Set (InitialData (UnitAddTorus (Fin d)) R)} (hK : IsCompact K) (ℓ : ℕ) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      ∀ (N H : ℕ) (η : ℝ) (ρ : ShallowReLU H), IsReLUApprox L η Fstar.val ρ →
        (∀ v ∈ K, dist (fno d N ℓ h.M_nonneg ρ v) ((picardSystem d h).solution Fstar v) ≤
          M * (δ : ℝ) ^ ℓ / (1 - (δ : ℝ)) + (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a N) ∧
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
              (M * (δ : ℝ) ^ ℓ / (1 - (δ : ℝ)) +
                (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a N) ^ 2 :=
  NeuralOperator.Torus.rem_F_oracle_long_time_local_error d h Fstar hK ℓ

end TorusRollout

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

end LongTime.Challenge
