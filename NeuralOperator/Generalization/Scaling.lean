import NeuralOperator.Generalization.Main
import NeuralOperator.Generalization.Entropy

/-!
# Practical depth and sensor scaling (Corollary `cor:practical-scaling`)

Theorem module for Corollary 5.3 (`cor:practical-scaling`) of the paper and for the two displays
of the paragraph "A more explicit form" that precede it: Theorem 5.1 with the Rademacher terms
replaced by the entropy integrals, and the rates obtained with the depth
`ℓ_n = ⌈log n / (4 |log δ|)⌉` and `m_n ≍ n^{1/(2(2β+α))}` sensors.

## Statements

* `cor_practical_scaling`: Corollary 5.3 as one statement. With the depth `ℓ_n` and a number
  `m` of sensors with `c₁ n^{1/(2(2β+α))} ≤ m ≤ c₂ n^{1/(2(2β+α))}`, there is **one** measurable
  event of probability at least `1 - ζ` on which, for **all** implementation maps and all
  `η`-approximate empirical risk minimizers,
  `L[embed ω̂] ≤ ε_imp + 192 (M² / √n + M 𝓘_Ω / √n + M² √(log (2 / ζ) / n)) + η` and
  `L_m[embed_m (ω̂, Ê)] ≤ ε_imp^m + C (n^{-β/(2β+α)} + M² √(log (2 / ζ) / n)) + η` with
  `C = 20 + 2M² + 2 C_S² C_rec² c₁^{-2β}/(1-δ)² + 192 M C_I c₂^α`.
* `thm_generalization_i_entropy`, `thm_generalization_ii_entropy`: Theorem 5.1 (i), (ii), each
  with its own event, with `16 M R̂ ≤ (192 M / √n) 𝓘` (`𝓘 = 𝓘_Ω`, resp. `𝓘_{Ω,m}`), for every
  depth `ℓ`.
* `cor_practical_scaling_i`: for every depth `ℓ ≥ log n / (4 |log δ|)`, on an event of
  probability at least `1 - ζ`, for every implementation map, every `η`-approximate empirical
  risk minimizer `ω̂` satisfies
  `L[embed ω̂] ≤ ε_imp + M² / √n + (192 M / √n) 𝓘_Ω + 16 M² √(log (4 / ζ) / (2 n)) + η`.
  `cor_practical_scaling_i_practicalDepth` is the case `ℓ = ℓ_n`.
* `cor_practical_scaling_ii`: for one number `m` of sensors with
  `c₁ n^{1/(2(2β+α))} ≤ m ≤ c₂ n^{1/(2(2β+α))}`, `ε_rec²(m) ≤ C_rec² m^{-2β}` and
  `𝓘_{Ω,m} ≤ C_I m^α`, and every depth `ℓ ≥ log n / (4 |log δ|)`,
  `L_m[embed_m (ω̂, Ê)] ≤ ε_imp^m + C₀ n^{-β/(2β+α)} + 16 M² √(log (4 / ζ) / (2 n)) + η` with
  `C₀ = 2M² + 2 C_S² C_rec² c₁^{-2β}/(1-δ)² + 192 M C_I c₂^α`.
  `cor_practical_scaling_ii_practicalDepth` is the case `ℓ = ℓ_n`.
* `cor_practical_scaling_i_paper`, `cor_practical_scaling_ii_paper`: the two bounds, each with
  its own event, in the literal form of the paper, for the depth `ℓ_n`, with one constant `C`
  in front of the bracket and the confidence term `M² √(log (2 / ζ) / n)`: `C = 192` in the
  full-information bound, `C = 16 + C₀` in the finite-observation bound.

Auxiliary statements: `pow_two_mul_le_inv_sqrt` (`δ^{2ℓ} ≤ n^{-1/2}` for
`ℓ ≥ log n / (4 |log δ|)`), `inv_sqrt_le_rpow_rate`, `rpow_neg_le_rate`,
`rpow_div_sqrt_le_rate` (the three exponent computations of the proof).

## Deviations from the paper

* **Explicit constants.** The paper's `C` ("may depend on `M, C_S, δ, C_rec, C_I, α, β` and the
  comparison constants in `≍`, but not on `n`") is the displayed formula; `c₁, c₂` are the
  comparison constants of `m_n ≍ n^{1/(2(2β+α))}`. In the statements for one part the
  confidence term is that of Theorem 5.1 for one part, `16 M² √(log (4 / ζ) / (2 n))`, and
  stays outside `C₀ n^{-β/(2β+α)}`; the `_paper` statements and `cor_practical_scaling` have the
  paper's bracket `C (… + M² √(log (2 / ζ) / n))`. In the full-information bound the constant
  is the number `192`: the truncation term is `M² δ^{2ℓ} ≤ M² / √n`, without a factor
  depending on `δ`.
* **`n ≥ 1`.** The paper assumes `n ≥ 2`. The statements hold for `n ≥ 1`: for `n = 1` the
  depth is `ℓ_1 = 0` and `δ⁰ = 1 = n^{-1/2}`.
* **`0 < δ`.** The depth condition `ℓ ≥ log n / (4 |log δ|)` is meaningless for `δ = 0`
  (`|log 0| = 0` in Lean, so that every `ℓ` satisfies it, and `δ^{2ℓ} = 1` for `ℓ = 0`).
* **One sensor number.** The finite-observation statement is for one `m` and one `n` (the
  objects `P_m`, `𝓔_m`, `embed_m` are those of this `m`); `m_n ≍ n^{1/(2(2β+α))}` is the pair
  of inequalities `c₁ n^{1/(2(2β+α))} ≤ m ≤ c₂ n^{1/(2(2β+α))}` with `c₁ > 0`.
  `C_I > 0` is not needed (`C_I ≥ 0` follows from `0 ≤ 𝓘_{Ω,m} ≤ C_I m^α`), and `m ≥ 1`
  follows from `m ≥ c₁ n^{1/(2(2β+α))} > 0`.
* **Entropy hypotheses.** Those of `NeuralOperator.Generalization.Entropy`: finite covering
  numbers of the parameter space, an entropy bound `H` and integrability of the integrand of
  the entropy integral ("`𝓘_Ω < ∞`"). `𝓘_{Ω,m}` is the entropy integral defined in
  `NeuralOperator.Setting.Entropy`.
* **Separability is not assumed for `(Ω_eq, d_Ω)`**: it follows from the finiteness of the
  covering numbers (`PicardSystem.separableSpace_param`, `separableSpace_param_of_obs`). The
  separability of the class of reconstruction maps is still a hypothesis of the
  finite-observation statements; it also follows from the finiteness of the covering numbers
  when `C_S > 0` (`PicardSystem.isUniformlySeparable_of_obsParamCoveringNumber_ne_top`).
* The remaining hypotheses and the form of the conclusion (events that do not depend on the
  implementation maps, the hypothesis `d(𝒢_{ω_*}[v], 0) ≤ M` on the target, approximate
  minimizers indexed by parameters) are those of `thm_generalization_i`,
  `thm_generalization_ii_rec` and `thm_generalization`.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace NeuralOperator

/-! ### Elementary inequalities -/

/-- `δ^{2ℓ} ≤ n^{-1/2}` for `0 < δ < 1` and `ℓ ≥ log n / (4 |log δ|)`. -/
@[blueprint "lem:no-depth-truncation"
  (title := /-- Logarithmic depth reaches the statistical scale -/)
  (statement := /-- Let $0<\delta<1$, $n\ge1$ and $\ell\ge\log n/(4|\log\delta|)$ (for example
    $\ell=\ell_n=\lceil\log n/(4|\log\delta|)\rceil$). Then
    $\delta^{2\ell}\le n^{-1/2}$. -/)]
theorem pow_two_mul_le_inv_sqrt {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {n ℓ : ℕ} (hn : 0 < n)
    (hℓ : Real.log n / (4 * |Real.log δ|) ≤ ℓ) : δ ^ (2 * ℓ) ≤ (√(n : ℝ))⁻¹ := by
  /-- Since $0<\delta<1$, $|\log\delta|=-\log\delta>0$, hence
  $\log(\delta^{2\ell})=-2\ell|\log\delta|\le-\frac12\log n=\log(n^{-1/2})$. -/
  have hlog : Real.log δ < 0 := Real.log_neg hδ hδ1
  have habs : |Real.log δ| = -Real.log δ := abs_of_neg hlog
  have hpos : 0 < 4 * |Real.log δ| := by rw [habs]; linarith
  have h1 : Real.log n ≤ ℓ * (4 * |Real.log δ|) := (div_le_iff₀ hpos).1 hℓ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnpos
  rw [← Real.log_le_log_iff (pow_pos hδ _) (inv_pos.2 hsqrt), Real.log_pow, Real.log_inv,
    Real.log_sqrt hnpos.le]
  push_cast
  rw [habs] at h1
  linarith

/-- `n^{-1/2} ≤ n^{-β/(2β+α)}` for `n ≥ 1`, `α ≥ 0`, `β > 0`. -/
theorem inv_sqrt_le_rpow_rate {n : ℕ} (hn : 0 < n) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    (√(n : ℝ))⁻¹ ≤ (n : ℝ) ^ (-(β / (2 * β + α))) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 2 * β + α := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  refine Real.rpow_le_rpow_of_exponent_le h1 ?_
  rw [neg_le_neg_iff, div_le_iff₀ hden]
  linarith

/-- `m^{-2β} ≤ c₁^{-2β} n^{-β/(2β+α)}` for `m ≥ c₁ n^{1/(2(2β+α))}`. -/
theorem rpow_neg_le_rate {n m : ℕ} (hn : 0 < n) {α β c₁ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hc₁ : 0 < c₁) (hm : c₁ * (n : ℝ) ^ (1 / (2 * (2 * β + α))) ≤ m) :
    (m : ℝ) ^ (-2 * β) ≤ c₁ ^ (-2 * β) * (n : ℝ) ^ (-(β / (2 * β + α))) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : 0 < 2 * β + α := by positivity
  have hpow : 0 < (n : ℝ) ^ (1 / (2 * (2 * β + α))) := Real.rpow_pos_of_pos hnpos _
  calc (m : ℝ) ^ (-2 * β) ≤ (c₁ * (n : ℝ) ^ (1 / (2 * (2 * β + α)))) ^ (-2 * β) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hc₁ hpow) hm (by linarith)
    _ = c₁ ^ (-2 * β) * ((n : ℝ) ^ (1 / (2 * (2 * β + α)))) ^ (-2 * β) :=
        Real.mul_rpow hc₁.le hpow.le
    _ = c₁ ^ (-2 * β) * (n : ℝ) ^ (-(β / (2 * β + α))) := by
        rw [← Real.rpow_mul hnpos.le]
        congr 2
        field_simp

/-- `m^α / √n ≤ c₂^α n^{-β/(2β+α)}` for `m ≤ c₂ n^{1/(2(2β+α))}`. -/
theorem rpow_div_sqrt_le_rate {n m : ℕ} (hn : 0 < n) {α β c₂ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hc₂ : 0 ≤ c₂) (hm : (m : ℝ) ≤ c₂ * (n : ℝ) ^ (1 / (2 * (2 * β + α)))) :
    (m : ℝ) ^ α / √(n : ℝ) ≤ c₂ ^ α * (n : ℝ) ^ (-(β / (2 * β + α))) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : 0 < 2 * β + α := by positivity
  have hpow : 0 < (n : ℝ) ^ (1 / (2 * (2 * β + α))) := Real.rpow_pos_of_pos hnpos _
  have hsqrt : (√(n : ℝ))⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hnpos.le]
  calc (m : ℝ) ^ α / √(n : ℝ)
      ≤ (c₂ * (n : ℝ) ^ (1 / (2 * (2 * β + α)))) ^ α / √(n : ℝ) := by
        gcongr
    _ = c₂ ^ α * (((n : ℝ) ^ (1 / (2 * (2 * β + α)))) ^ α * (√(n : ℝ))⁻¹) := by
        rw [Real.mul_rpow hc₂ hpow.le, div_eq_mul_inv, mul_assoc]
    _ = c₂ ^ α * (n : ℝ) ^ (-(β / (2 * β + α))) := by
        rw [← Real.rpow_mul hnpos.le, hsqrt, ← Real.rpow_add hnpos]
        congr 2
        field_simp
        ring

/-- The three exponent computations of Corollary `cor:practical-scaling`. -/
@[blueprint "lem:no-scaling-exponents"
  (title := /-- Exponents of the sensor scaling -/)
  (statement := /-- Let $n\ge1$, $\alpha\ge0$, $\beta>0$, $0<c_1$, and let $m$ satisfy
    $c_1n^{1/(2(2\beta+\alpha))}\le m\le c_2n^{1/(2(2\beta+\alpha))}$. Then
    \[
      n^{-1/2}\le n^{-\beta/(2\beta+\alpha)},\qquad
      m^{-2\beta}\le c_1^{-2\beta}n^{-\beta/(2\beta+\alpha)},\qquad
      \frac{m^\alpha}{\sqrt n}\le c_2^{\alpha}n^{-\beta/(2\beta+\alpha)} .
    \] -/)]
theorem scaling_exponents {n m : ℕ} (hn : 0 < n) {α β c₁ c₂ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hc₁ : 0 < c₁) (hm₁ : c₁ * (n : ℝ) ^ (1 / (2 * (2 * β + α))) ≤ m)
    (hm₂ : (m : ℝ) ≤ c₂ * (n : ℝ) ^ (1 / (2 * (2 * β + α)))) :
    (√(n : ℝ))⁻¹ ≤ (n : ℝ) ^ (-(β / (2 * β + α))) ∧
      (m : ℝ) ^ (-2 * β) ≤ c₁ ^ (-2 * β) * (n : ℝ) ^ (-(β / (2 * β + α))) ∧
      (m : ℝ) ^ α / √(n : ℝ) ≤ c₂ ^ α * (n : ℝ) ^ (-(β / (2 * β + α))) := by
  /-- Since $\alpha\ge0$, $\beta/(2\beta+\alpha)\le1/2$, which gives the first inequality for
  $n\ge1$. The map $x\mapsto x^{-2\beta}$ is decreasing and $x\mapsto x^{\alpha}$ is
  nondecreasing on $(0,\infty)$, and
  $\bigl(n^{1/(2(2\beta+\alpha))}\bigr)^{-2\beta}=n^{-\beta/(2\beta+\alpha)}$,
  $\bigl(n^{1/(2(2\beta+\alpha))}\bigr)^{\alpha}n^{-1/2}=n^{-\beta/(2\beta+\alpha)}$. -/
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : 0 < (n : ℝ) ^ (1 / (2 * (2 * β + α))) := Real.rpow_pos_of_pos hnpos _
  have hc₂ : 0 ≤ c₂ := hc₁.le.trans (le_of_mul_le_mul_right (hm₁.trans hm₂) hpow)
  exact ⟨inv_sqrt_le_rpow_rate hn hα hβ, rpow_neg_le_rate hn hα hβ hc₁ hm₁,
    rpow_div_sqrt_le_rate hn hα hβ hc₂ hm₂⟩

section Picard

variable {Ω V U Z : Type*} [PseudoMetricSpace V] [MetricSpace U] [CompleteSpace U]
  (P : PicardSystem Ω V U Z) [MeasurableSpace V] [MeasurableSpace Z]

/-! ### Full information -/

/-- **Theorem 5.1 (i) with the entropy integral**: the Rademacher term `16 M R̂^{Ω_eq}` is
replaced by `(192 M / √n) 𝓘_Ω`. The event does not depend on the implementation map. -/
@[blueprint "lem:no-generalization-entropy"
  (title := /-- Theorem 5.1 (i) with the entropy integral -/)
  (statement := /-- In the setting of Theorem \ref{thm:generalization-i}, assume that
    $N(\Omega_{\rm eq},d_\Omega,\varepsilon)<\infty$ and
    $\log N(\Omega_{\rm eq},d_\Omega,\varepsilon)\le\mathcal H_\Omega(\varepsilon)$ for
    $\varepsilon>0$ and that the integrand of
    $\mathcal I_\Omega=\int_0^{2M}\sqrt{\mathcal H_\Omega((1-\delta)\varepsilon)}\,d\varepsilon$
    is integrable. Then for every $\ell$ and $0<\zeta<1$ there is a measurable event of
    probability at least $1-\zeta$ on which, for all implementation maps
    $\operatorname{embed}$, every $\eta$-approximate empirical risk minimizer
    $\widehat\omega$ satisfies
    \[
      L[\operatorname{embed}\widehat\omega]\le \varepsilon_{\rm imp}
      +M^2\delta^{2\ell}+\frac{192M}{\sqrt n}\,\mathcal I_\Omega
      +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta .
    \]
    The separability of $(\Omega_{\rm eq},d_\Omega)$ is not assumed: it follows from the
    finiteness of the covering numbers. -/)]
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
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η := by
  /-- Take the event of Theorem \ref{thm:generalization-i}. For every sample,
  $\widehat{\mathfrak R}^{\Omega_{\rm eq}}\le\frac{12}{\sqrt n}\mathcal I_\Omega$
  (Lemma \ref{lem:no-rademacher-param-entropy}), hence
  $16M\widehat{\mathfrak R}^{\Omega_{\rm eq}}\le\frac{192M}{\sqrt n}\mathcal I_\Omega$. -/
  have : TopologicalSpace.SeparableSpace P.Param := P.separableSpace_param hfin
  obtain ⟨G, hGm, hGp, hG⟩ := thm_generalization_i P ν μ ωstar ℓ hn hq hb_meas hG_meas hsol
    hζ hζ1
  refine ⟨G, hGm, hGp, fun S hS embed hembed hembed_meas η ωhat hERM => ?_⟩
  have h1 := hG S hS embed hembed hembed_meas η ωhat hERM
  have h2 := empRademacher_b_le_entropyIntegral P ℓ S hfin hH hint
  have hM := P.M_nonneg
  have h3 : 16 * P.M * empRademacher (fun ω => P.b ω ℓ) S ≤
      192 * P.M / √(n : ℝ) * P.entropyIntegral H 1 := by
    calc 16 * P.M * empRademacher (fun ω => P.b ω ℓ) S
        ≤ 16 * P.M * (12 / √(n : ℝ) * P.entropyIntegral H 1) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 192 * P.M / √(n : ℝ) * P.entropyIntegral H 1 := by ring
  linarith

/-- **Corollary 5.3 (practical depth), full information**, with its own event and explicit
constants: for a depth `ℓ ≥ log n / (4 |log δ|)`, the truncation term of Theorem 5.1 (i) is at
most `M² / √n`, and the bound is
`ε_imp + M² / √n + (192 M / √n) 𝓘_Ω + 16 M² √(log (4 / ζ) / (2 n)) + η`, for every
implementation map. -/
@[blueprint "cor:practical-scaling-i"
  (title := /-- Practical depth, full information, explicit constants -/)
  (statement := /-- The full-information bound of Corollary \ref{cor:practical-scaling}, with
    its own event and the constants given by the proof. In the setting of
    Theorem \ref{thm:generalization-i}, let $0<\delta$, let
    $N(\Omega_{\rm eq},d_\Omega,\varepsilon)<\infty$ and
    $\log N(\Omega_{\rm eq},d_\Omega,\varepsilon)\le\mathcal H_\Omega(\varepsilon)$ for
    $\varepsilon>0$, with the integrand of
    $\mathcal I_\Omega=\int_0^{2M}\sqrt{\mathcal H_\Omega((1-\delta)\varepsilon)}\,d\varepsilon$
    integrable, and let $\ell$ be any depth with $\ell\ge\log n/(4|\log\delta|)$ (for example
    $\ell=\ell_n$). Then there is a measurable event of probability at least $1-\zeta$ on
    which, for all implementation maps $\operatorname{embed}$, every $\eta$-approximate
    empirical risk minimizer $\widehat\omega$ satisfies
    \[
      L[\operatorname{embed}\widehat\omega]\le \varepsilon_{\rm imp}
      +\frac{M^2}{\sqrt n}+\frac{192M}{\sqrt n}\,\mathcal I_\Omega
      +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta .
    \]
    No constant depends on $\delta$. The statement holds for $n\ge1$ (the paper assumes
    $n\ge2$). The form of the paper, with one constant $C$ and $\log(2/\zeta)$, is
    Corollary \ref{cor:practical-scaling-paper-i} ($C=192$). -/)]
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
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η := by
  /-- Step 1. By the entropy bound stated in Section 5
  (Lemma \ref{lem:no-generalization-entropy}), on the event of
  Theorem~\ref{thm:generalization-i}, for every implementation map,
  $L[\widehat\Gamma_\ell]\le\varepsilon_{\rm imp}+M^2\delta^{2\ell}
    +\frac{192M}{\sqrt n}\mathcal I_\Omega+16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta$. -/
  obtain ⟨G, hGm, hGp, hG⟩ := thm_generalization_i_entropy P ν μ ωstar ℓ hn hq hb_meas hG_meas
    hfin hH hint hsol hζ hζ1
  refine ⟨G, hGm, hGp, fun S hS embed hembed hembed_meas η ωhat hERM => ?_⟩
  have h1 := hG S hS embed hembed hembed_meas η ωhat hERM
  /-- Step 2. Since $0<\delta<1$, we have $|\log\delta|=-\log\delta$. Hence
  $\delta^{2\ell}=\exp(-2\ell|\log\delta|)\le\exp\left(-\frac12\log n\right)=n^{-1/2}$
  (Lemma \ref{lem:no-depth-truncation}). Thus $M^2\delta^{2\ell}\le M^2/\sqrt n$. -/
  have hpow := pow_two_mul_le_inv_sqrt (NNReal.coe_pos.2 hδ) (NNReal.coe_lt_one.2 P.δ_lt_one)
    hn hℓ
  have h2 : P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) ≤ P.M ^ 2 / √(n : ℝ) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
  linarith

/-- **Corollary 5.3, full information, with the depth `ℓ_n = ⌈log n / (4 |log δ|)⌉`**. -/
@[blueprint "cor:practical-scaling-i"
  (statement := /-- The special case of the full-information statement with the practical
    depth $\ell=\ell_n=\lceil\log n/(4|\log\delta|)\rceil$. -/)]
theorem cor_practical_scaling_i_practicalDepth (ν : Measure V) [IsProbabilityMeasure ν]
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
            P.M ^ 2 / √(n : ℝ) +
            192 * P.M / √(n : ℝ) * P.entropyIntegral H 1 +
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η := by
  /-- The depth $\ell_n$ satisfies $\ell_n\ge\log n/(4|\log\delta|)$ by the definition of the
  ceiling. -/
  exact cor_practical_scaling_i P ν μ ωstar (P.practicalDepth n) hn hq hb_meas hG_meas hfin hH
    hint hδ (Nat.le_ceil _) hsol hζ hζ1

/-! ### Finite observations -/

variable {A : Type*}

/-- **Theorem 5.1 (ii) with the entropy integral**: the Rademacher term `16 M R̂_m^{Ω_eq}` is
replaced by `(192 M / √n) 𝓘_{Ω,m}`. The event does not depend on the implementation map. -/
@[blueprint "lem:no-generalization-entropy-obs"
  (title := /-- Theorem 5.1 (ii) with the entropy integral -/)
  (statement := /-- Moreover, if $\varepsilon_{\rm rec}^2(m)\le C_{\rm rec}^2m^{-2\beta}$, then
    \[
      L_m[\widehat\Gamma_{m,\ell}]\le \varepsilon_{\rm imp}^{m}
      +2M^2\delta^{2\ell}
      +\frac{2C_S^2C_{\rm rec}^2}{(1-\delta)^2}m^{-2\beta}
      +\frac{CM}{\sqrt n}\mathcal I_{\Omega,m}+CM^2\sqrt{\frac{\log(2/\zeta)}{n}}.
    \]

    \emph{Formalization.} In the setting of Theorem \ref{thm:generalization-ii}, assume that
    $N(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m},\varepsilon)<\infty$ and
    $\log N(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m},\varepsilon)
      \le\mathcal H_{\Omega,m}(\varepsilon)$ for $\varepsilon>0$ and that the integrand of
    $\mathcal I_{\Omega,m}$ is integrable. Then for every $\ell$ there is a measurable event
    of probability at least $1-\zeta$ on which, for all implementation maps
    $\operatorname{embed}_m$, every $\eta$-approximate empirical risk minimizer
    $(\widehat\omega,\widehat E)$ satisfies
    \[
      L_m[\operatorname{embed}_m(\widehat\omega,\widehat E)]\le \varepsilon_{\rm imp}^{m}
      +2M^2\delta^{2\ell}
      +\frac{2C_S^2}{(1-\delta)^2}\varepsilon_{\rm rec}^2(m)
      +\frac{192M}{\sqrt n}\,\mathcal I_{\Omega,m}
      +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta
    \]
    (insert $\varepsilon_{\rm rec}^2(m)\le C_{\rm rec}^2m^{-2\beta}$ for the display of the
    paper). The separability of $(\Omega_{\rm eq},d_\Omega)$ is not assumed: it follows from
    the finiteness of the covering numbers. -/)]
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
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η := by
  /-- Take the event of Theorem \ref{thm:generalization-ii}. For every sample of observed
  inputs, $\widehat{\mathfrak R}_m^{\Omega_{\rm eq}}\le\frac{12}{\sqrt n}\mathcal I_{\Omega,m}$
  (Lemma \ref{lem:no-rademacher-param-entropy-obs}), hence
  $16M\widehat{\mathfrak R}_m^{\Omega_{\rm eq}}\le\frac{192M}{\sqrt n}\mathcal I_{\Omega,m}$. -/
  have : TopologicalSpace.SeparableSpace P.Param := P.separableSpace_param_of_obs h𝓔_ne hfin
  obtain ⟨G, hGm, hGp, hG⟩ := thm_generalization_ii_rec P ν μ obs 𝓔 ωstar ℓ hn hq hb_meas
    hG_meas h𝓔 h𝓔_ne h𝓔_int hsol hζ hζ1
  refine ⟨G, hGm, hGp, fun S hS embed hembed hembed_meas η ihat hERM => ?_⟩
  have h1 := hG S hS embed hembed hembed_meas η ihat hERM
  have h2 := empRademacher_bObs_le_entropyIntegral P 𝓔 ℓ (S.mapInput obs) hfin hH hint
  have hM := P.M_nonneg
  have h3 : 16 * P.M * empRademacher (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) (S.mapInput obs) ≤
      192 * P.M / √(n : ℝ) * P.obsEntropyIntegral H := by
    calc 16 * P.M * empRademacher (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) (S.mapInput obs)
        ≤ 16 * P.M * (12 / √(n : ℝ) * P.obsEntropyIntegral H) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 192 * P.M / √(n : ℝ) * P.obsEntropyIntegral H := by ring
  linarith

/-- **Corollary 5.3 (practical depth and sensor scaling), finite observations**, with its own
event and explicit constants: for one sensor number `m` with
`c₁ n^{1/(2(2β+α))} ≤ m ≤ c₂ n^{1/(2(2β+α))}`, `ε_rec²(m) ≤ C_rec² m^{-2β}` and
`𝓘_{Ω,m} ≤ C_I m^α`, and a depth `ℓ ≥ log n / (4 |log δ|)`, the bound of Theorem 5.1 (ii) is
`ε_imp^m + C₀ n^{-β/(2β+α)} + 16 M² √(log (4 / ζ) / (2 n)) + η` with
`C₀ = 2M² + 2 C_S² C_rec² c₁^{-2β}/(1-δ)² + 192 M C_I c₂^α`, for every implementation map. -/
@[blueprint "cor:practical-scaling-ii"
  (title := /-- Sensor scaling, finite observations, explicit constants -/)
  (statement := /-- The finite-observation bound of Corollary \ref{cor:practical-scaling},
    with its own event and the constants given by the proof. In the setting of
    Theorem \ref{thm:generalization-ii} for one number $m$ of sensors, let $0<\delta$, let
    $N(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m},\varepsilon)<\infty$ and
    $\log N(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m},\varepsilon)
      \le\mathcal H_{\Omega,m}(\varepsilon)$ for $\varepsilon>0$, with the integrand of
    $\mathcal I_{\Omega,m}$ integrable. Let $\alpha\ge0$, $\beta>0$, $c_1>0$ and assume
    \[
      \varepsilon_{\rm rec}^2(m)\le C_{\rm rec}^2m^{-2\beta},\qquad
      \mathcal I_{\Omega,m}\le C_Im^\alpha,\qquad
      c_1n^{1/(2(2\beta+\alpha))}\le m\le c_2n^{1/(2(2\beta+\alpha))},\qquad
      \ell\ge\frac{\log n}{4|\log\delta|}.
    \]
    Then there is a measurable event of probability at least $1-\zeta$ on which, for all
    implementation maps $\operatorname{embed}_m$, every $\eta$-approximate empirical risk
    minimizer $(\widehat\omega,\widehat E)$ satisfies
    \[
      L_m[\operatorname{embed}_m(\widehat\omega,\widehat E)]\le \varepsilon_{\rm imp}^{m}
      +C_0\,n^{-\beta/(2\beta+\alpha)}+16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta,\qquad
      C_0=2M^2+\frac{2C_S^2C_{\rm rec}^2c_1^{-2\beta}}{(1-\delta)^2}
        +192MC_Ic_2^{\alpha}.
    \]
    The constant depends on $M,C_S,\delta,C_{\rm rec},C_I,\alpha,\beta$ and on the comparison
    constants $c_1,c_2$, not on $n$, $m$, $\ell$, $\zeta$. The statement holds for $n\ge1$
    (the paper assumes $n\ge2$). The form of the paper, with one constant in front of
    $n^{-\beta/(2\beta+\alpha)}+M^2\sqrt{\log(2/\zeta)/n}$, is
    Corollary \ref{cor:practical-scaling-paper-ii} (constant $16+C_0$). -/)]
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
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η := by
  /-- Step 1. Using the entropy estimate
  $\widehat{\mathfrak R}^{\Omega_{\rm eq}}_m\le\frac{12}{\sqrt n}\mathcal I_{\Omega,m}$,
  Theorem~\ref{thm:generalization-ii} gives (Lemma \ref{lem:no-generalization-entropy-obs}),
  on its event and for every implementation map,
  $L_m[\widehat\Gamma_{m,\ell}]\le\varepsilon_{\rm imp}^{m}
    +2M^2\delta^{2\ell}
    +\frac{2C_S^2}{(1-\delta)^2}\varepsilon_{\rm rec}^2(m)
    +\frac{192M}{\sqrt n}\mathcal I_{\Omega,m}+16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta$. -/
  obtain ⟨G, hGm, hGp, hG⟩ := thm_generalization_ii_entropy P ν μ obs 𝓔 ωstar ℓ hn hq hb_meas
    hG_meas h𝓔 h𝓔_ne h𝓔_int hfin hH hint hsol hζ hζ1
  refine ⟨G, hGm, hGp, fun S hS embed hembed hembed_meas η ihat hERM => ?_⟩
  have h1 := hG S hS embed hembed hembed_meas η ihat hERM
  have hM := P.M_nonneg
  have hδ1 : 0 < 1 - (P.δ : ℝ) := sub_pos.2 (NNReal.coe_lt_one.2 P.δ_lt_one)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpowpos : 0 < (n : ℝ) ^ (1 / (2 * (2 * β + α))) := Real.rpow_pos_of_pos hnpos _
  have hmpos : (0 : ℝ) < m := (mul_pos hc₁ hpowpos).trans_le hm₁
  obtain ⟨hr₁, hr₂, hr₃⟩ := scaling_exponents hn hα hβ hc₁ hm₁ hm₂
  set r : ℝ := (n : ℝ) ^ (-(β / (2 * β + α))) with hr
  /-- Step 2 (truncation). The choice of $\ell$ gives $\delta^{2\ell}\le n^{-1/2}$
  (Lemma \ref{lem:no-depth-truncation}). Since $\alpha\ge0$, we have
  $\beta/(2\beta+\alpha)\le1/2$, and hence $n^{-1/2}\le n^{-\beta/(2\beta+\alpha)}$ for
  $n\ge1$. Therefore the Picard truncation term is at most
  $2M^2n^{-\beta/(2\beta+\alpha)}$. -/
  have hpow := pow_two_mul_le_inv_sqrt (NNReal.coe_pos.2 hδ) (NNReal.coe_lt_one.2 P.δ_lt_one)
    hn hℓ
  have hA : 2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) ≤ 2 * P.M ^ 2 * r :=
    mul_le_mul_of_nonneg_left (hpow.trans hr₁) (by positivity)
  /-- Step 3 (reconstruction). By the choice of $m$,
  $m^{-2\beta}\le c_1^{-2\beta}n^{-\beta/(2\beta+\alpha)}$, so
  $\frac{2C_S^2}{(1-\delta)^2}\varepsilon_{\rm rec}^2(m)
    \le\frac{2C_S^2C_{\rm rec}^2c_1^{-2\beta}}{(1-\delta)^2}n^{-\beta/(2\beta+\alpha)}$. -/
  have hB : 2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSqInf ν obs 𝓔 ≤
      2 * (P.CS : ℝ) ^ 2 * Crec ^ 2 * c₁ ^ (-2 * β) / (1 - (P.δ : ℝ)) ^ 2 * r := by
    calc 2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSqInf ν obs 𝓔
        ≤ 2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * (Crec ^ 2 * (c₁ ^ (-2 * β) * r)) :=
          mul_le_mul_of_nonneg_left
            (hrec.trans (mul_le_mul_of_nonneg_left hr₂ (sq_nonneg _))) (by positivity)
      _ = 2 * (P.CS : ℝ) ^ 2 * Crec ^ 2 * c₁ ^ (-2 * β) / (1 - (P.δ : ℝ)) ^ 2 * r := by ring
  /-- Step 4 (entropy). Since $0\le\mathcal I_{\Omega,m}\le C_Im^\alpha$, we have $C_I\ge0$,
  and $\frac{m^\alpha}{\sqrt n}\le c_2^\alpha n^{\alpha/(2(2\beta+\alpha))}n^{-1/2}
    =c_2^\alpha n^{-\beta/(2\beta+\alpha)}$, so
  $\frac{192M}{\sqrt n}\mathcal I_{\Omega,m}\le192MC_Ic_2^\alpha n^{-\beta/(2\beta+\alpha)}$. -/
  have hmα : 0 < (m : ℝ) ^ α := Real.rpow_pos_of_pos hmpos _
  have hCI : 0 ≤ CI :=
    nonneg_of_mul_nonneg_left ((P.obsEntropyIntegral_nonneg H).trans hI) hmα
  have hC : 192 * P.M / √(n : ℝ) * P.obsEntropyIntegral H ≤ 192 * P.M * CI * c₂ ^ α * r := by
    calc 192 * P.M / √(n : ℝ) * P.obsEntropyIntegral H
        ≤ 192 * P.M / √(n : ℝ) * (CI * (m : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left hI (by positivity)
      _ = 192 * P.M * CI * ((m : ℝ) ^ α / √(n : ℝ)) := by ring
      _ ≤ 192 * P.M * CI * (c₂ ^ α * r) := mul_le_mul_of_nonneg_left hr₃ (by positivity)
      _ = 192 * P.M * CI * c₂ ^ α * r := by ring
  /-- Step 5. Collect the three terms. -/
  calc riskObs ν μ obs (P.solutionEval ωstar) (embed ihat)
      ≤ implErrorObs ν μ obs (P.solutionEval ωstar)
            (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
          2 * P.M ^ 2 * (P.δ : ℝ) ^ (2 * ℓ) +
          2 * (P.CS : ℝ) ^ 2 / (1 - (P.δ : ℝ)) ^ 2 * recErrorSqInf ν obs 𝓔 +
          192 * P.M / √(n : ℝ) * P.obsEntropyIntegral H +
          16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η := h1
    _ ≤ implErrorObs ν μ obs (P.solutionEval ωstar)
            (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
          (2 * P.M ^ 2 * r +
            2 * (P.CS : ℝ) ^ 2 * Crec ^ 2 * c₁ ^ (-2 * β) / (1 - (P.δ : ℝ)) ^ 2 * r +
            192 * P.M * CI * c₂ ^ α * r) +
          16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η := by linarith
    _ = implErrorObs ν μ obs (P.solutionEval ωstar)
            (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) embed +
          (2 * P.M ^ 2 +
            2 * (P.CS : ℝ) ^ 2 * Crec ^ 2 * c₁ ^ (-2 * β) / (1 - (P.δ : ℝ)) ^ 2 +
            192 * P.M * CI * c₂ ^ α) * r +
          16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η := by ring

/-- **Corollary 5.3, finite observations, with the depth `ℓ_n = ⌈log n / (4 |log δ|)⌉`**. -/
@[blueprint "cor:practical-scaling-ii"
  (statement := /-- The special case of the finite-observation statement with the practical
    depth $\ell=\ell_n=\lceil\log n/(4|\log\delta|)\rceil$. -/)]
theorem cor_practical_scaling_ii_practicalDepth (ν : Measure V) [IsProbabilityMeasure ν]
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
            (2 * P.M ^ 2 +
              2 * (P.CS : ℝ) ^ 2 * Crec ^ 2 * c₁ ^ (-2 * β) / (1 - (P.δ : ℝ)) ^ 2 +
              192 * P.M * CI * c₂ ^ α) * (n : ℝ) ^ (-(β / (2 * β + α))) +
            16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + η := by
  /-- The depth $\ell_n$ satisfies $\ell_n\ge\log n/(4|\log\delta|)$ by the definition of the
  ceiling. -/
  exact cor_practical_scaling_ii P ν μ obs 𝓔 ωstar (P.practicalDepth n) hn hq hb_meas hG_meas
    h𝓔 h𝓔_ne h𝓔_int hfin hH hint hδ (Nat.le_ceil _) m hα hβ hc₁ hrec hI hm₁ hm₂ hsol hζ hζ1

/-! ### One part at a time, in the form of the paper: one constant and `log (2 / ζ)` -/

/-- **Corollary 5.3, full information, in the form of the paper**, with its own event: with
the depth `ℓ_n = ⌈log n / (4 |log δ|)⌉`, for every implementation map,
`L[embed ω̂] ≤ ε_imp + C (M² / √n + M 𝓘_Ω / √n + M² √(log (2 / ζ) / n)) + η` with `C = 192`. -/
@[blueprint "cor:practical-scaling-paper-i"
  (title := /-- Practical depth, the form of the paper -/)
  (statement := /-- Assume the setting of Theorem~\ref{thm:generalization} with $n\ge2$.
    Suppose that the full-information entropy integral is finite,
    $\mathcal I_{\Omega}:=\int_0^{2M}\sqrt{\mathcal H_\Omega((1-\delta)\varepsilon)}\,
      d\varepsilon<\infty$.
    Let $\ell_n:=\left\lceil \log n/(4|\log\delta|)\right\rceil$. Then the full-information
    bound with Picard depth $\ell_n$ takes the form
    \[
      L[\widehat\Gamma_{\ell_n}]\le \varepsilon_{\rm imp}+C\left(\frac{M^2}{\sqrt n}
        +\frac{M\mathcal I_\Omega}{\sqrt n}+M^2\sqrt{\frac{\log(2/\zeta)}{n}}\right),
      \qquad C=192.
    \]

    \emph{Formalization.} The number $192$ plays the role of $C$ in the three terms; it
    depends on no parameter. The hypotheses are those of the formal
    Corollary \ref{cor:practical-scaling-i}: the setting of the formal
    Theorem \ref{thm:generalization-i}, $0<\delta$,
    $N(\Omega_{\rm eq},d_\Omega,\varepsilon)<\infty$ and
    $\log N(\Omega_{\rm eq},d_\Omega,\varepsilon)\le\mathcal H_\Omega(\varepsilon)$ for
    $\varepsilon>0$, the integrand of $\mathcal I_\Omega$ integrable, and $n\ge1$ instead of
    $n\ge2$. The bound holds, with the additional term $\eta$, for every sample of a
    measurable event of probability at least $1-\zeta$, every implementation map and every
    $\eta$-approximate empirical risk minimizer. This is the full-information bound alone;
    for the event common to both bounds see Corollary \ref{cor:practical-scaling}. -/)]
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
              P.M ^ 2 * √(Real.log (2 / ζ) / n)) + η := by
  /-- Step 1. Take the event of Corollary \ref{cor:practical-scaling-i} for the depth
  $\ell_n$: on it, for every implementation map,
  $L[\widehat\Gamma_{\ell_n}]\le\varepsilon_{\rm imp}+\frac{M^2}{\sqrt n}
    +\frac{192M}{\sqrt n}\mathcal I_\Omega+16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta$. -/
  obtain ⟨G, hGm, hGp, hG⟩ := cor_practical_scaling_i_practicalDepth P ν μ ωstar hn hq hb_meas
    hG_meas hfin hH hint hδ hsol hζ hζ1
  refine ⟨G, hGm, hGp, fun S hS embed hembed hembed_meas η ωhat hERM =>
    (hG S hS embed hembed hembed_meas η ωhat hERM).trans ?_⟩
  /-- Step 2. Since $M^2/\sqrt n\ge0$, $M^2\sqrt{\log(2/\zeta)/n}\ge0$ and
  $\sqrt{\log(4/\zeta)/(2n)}\le\sqrt{\log(2/\zeta)/n}$
  (Lemma \ref{lem:no-confidence-term}), each of the three terms is at most $192$ times the
  corresponding term of the paper. -/
  have hM := P.M_nonneg
  have e1 : 0 ≤ P.M ^ 2 / √(n : ℝ) := by positivity
  have e2 : 192 * P.M / √(n : ℝ) * P.entropyIntegral H 1 =
      192 * (P.M * P.entropyIntegral H 1 / √(n : ℝ)) := by ring
  have e3 : 16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) ≤
      16 * (P.M ^ 2 * √(Real.log (2 / ζ) / n)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (sqrt_log_four_div_le hζ hζ1.le n) (by positivity)
  have e4 : 0 ≤ P.M ^ 2 * √(Real.log (2 / ζ) / n) := by positivity
  rw [mul_add, mul_add]
  linarith

/-- **Corollary 5.3, finite observations, in the form of the paper**, with its own event:
with the depth `ℓ_n = ⌈log n / (4 |log δ|)⌉` and `c₁ n^{1/(2(2β+α))} ≤ m ≤ c₂ n^{1/(2(2β+α))}`,
for every implementation map,
`L_m[embed_m (ω̂, Ê)] ≤ ε_imp^m + C (n^{-β/(2β+α)} + M² √(log (2 / ζ) / n)) + η` with
`C = 16 + 2M² + 2 C_S² C_rec² c₁^{-2β}/(1-δ)² + 192 M C_I c₂^α`. -/
@[blueprint "cor:practical-scaling-paper-ii"
  (title := /-- Sensor scaling, the form of the paper -/)
  (statement := /-- Assume the setting of Theorem~\ref{thm:generalization} with $n\ge2$.
    Suppose that the finite-observation entropy integral satisfies
    $\mathcal I_{\Omega,m}\le C_I m^\alpha$ for some $C_I>0$ and $\alpha\ge0$, and that
    $\varepsilon_{\rm rec}^2(m)\le C_{\rm rec}^2m^{-2\beta}$ for some $\beta>0$. Let
    $\ell_n:=\left\lceil \log n/(4|\log\delta|)\right\rceil$. If
    $m_n\asymp n^{1/(2(2\beta+\alpha))}$, then the finite-observation bound with $m=m_n$ and
    $\ell=\ell_n$ takes the form
    \[
      L_{m_n}[\widehat\Gamma_{m_n,\ell_n}]\le \varepsilon_{\rm imp}^{m_n}
        +C\left(n^{-\beta/(2\beta+\alpha)}+M^2\sqrt{\frac{\log(2/\zeta)}{n}}\right),
    \]
    where $C$ may depend on $M,C_S,\delta,C_{\rm rec},C_I,\alpha,\beta$ and the comparison
    constants in $\asymp$, but not on $n$.

    \emph{Formalization.} The role of $C$ is played, in both terms, by
    \[
      C=16+2M^2+\frac{2C_S^2C_{\rm rec}^2c_1^{-2\beta}}{(1-\delta)^2}
        +192MC_Ic_2^{\alpha},
    \]
    where $m_n\asymp n^{1/(2(2\beta+\alpha))}$ is
    $c_1n^{1/(2(2\beta+\alpha))}\le m\le c_2n^{1/(2(2\beta+\alpha))}$ with $c_1>0$. The
    statement is for one $m$ and one $n\ge1$. The hypotheses are those of the formal
    Corollary \ref{cor:practical-scaling-ii}; the bound holds, with the additional term
    $\eta$, for every sample of a measurable event of probability at least $1-\zeta$, every
    implementation map and every $\eta$-approximate empirical risk minimizer. This is the
    finite-observation bound alone; for the event common to both bounds see
    Corollary \ref{cor:practical-scaling}. -/)]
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
              ((n : ℝ) ^ (-(β / (2 * β + α))) + P.M ^ 2 * √(Real.log (2 / ζ) / n)) + η := by
  /-- Step 1. Take the event of Corollary \ref{cor:practical-scaling-ii} for the depth
  $\ell_n$: on it, for every implementation map,
  $L_m[\widehat\Gamma_{m,\ell_n}]\le\varepsilon_{\rm imp}^m+C_0n^{-\beta/(2\beta+\alpha)}
    +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta$ with
  $C_0=2M^2+\frac{2C_S^2C_{\rm rec}^2c_1^{-2\beta}}{(1-\delta)^2}
    +192MC_Ic_2^\alpha$. -/
  obtain ⟨G, hGm, hGp, hG⟩ := cor_practical_scaling_ii_practicalDepth P ν μ obs 𝓔 ωstar hn hq
    hb_meas hG_meas h𝓔 h𝓔_ne h𝓔_int hfin hH hint hδ m hα hβ hc₁ hrec hI hm₁ hm₂ hsol hζ hζ1
  refine ⟨G, hGm, hGp, fun S hS embed hembed hembed_meas η ihat hERM =>
    (hG S hS embed hembed hembed_meas η ihat hERM).trans ?_⟩
  /-- Step 2. $C_0\ge0$: $c_2\ge0$ because $0<c_1n^{1/(2(2\beta+\alpha))}\le m\le
  c_2n^{1/(2(2\beta+\alpha))}$, and $C_I\ge0$ because
  $0\le\mathcal I_{\Omega,m}\le C_Im^\alpha$ with $m>0$. -/
  have hM := P.M_nonneg
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpowpos : 0 < (n : ℝ) ^ (1 / (2 * (2 * β + α))) := Real.rpow_pos_of_pos hnpos _
  have hmpos : (0 : ℝ) < m := (mul_pos hc₁ hpowpos).trans_le hm₁
  have hc₂ : 0 ≤ c₂ := hc₁.le.trans (le_of_mul_le_mul_right (hm₁.trans hm₂) hpowpos)
  have hCI : 0 ≤ CI :=
    nonneg_of_mul_nonneg_left ((P.obsEntropyIntegral_nonneg H).trans hI)
      (Real.rpow_pos_of_pos hmpos _)
  have hc₁' : 0 ≤ c₁ ^ (-2 * β) := Real.rpow_nonneg hc₁.le _
  have hc₂' : 0 ≤ c₂ ^ α := Real.rpow_nonneg hc₂ _
  have hC₀ : 0 ≤ 2 * P.M ^ 2 +
      2 * (P.CS : ℝ) ^ 2 * Crec ^ 2 * c₁ ^ (-2 * β) / (1 - (P.δ : ℝ)) ^ 2 +
      192 * P.M * CI * c₂ ^ α := by positivity
  /-- Step 3. With $C=16+C_0$, $r=n^{-\beta/(2\beta+\alpha)}\ge0$ and
  $\sqrt{\log(4/\zeta)/(2n)}\le\sqrt{\log(2/\zeta)/n}$
  (Lemma \ref{lem:no-confidence-term}):
  $C_0r+16M^2\sqrt{\log(4/\zeta)/(2n)}\le C\bigl(r+M^2\sqrt{\log(2/\zeta)/n}\bigr)$. -/
  have hr : 0 ≤ (n : ℝ) ^ (-(β / (2 * β + α))) := Real.rpow_nonneg hnpos.le _
  have e1 : 16 * P.M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) ≤
      16 * (P.M ^ 2 * √(Real.log (2 / ζ) / n)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (sqrt_log_four_div_le hζ hζ1.le n) (by positivity)
  generalize 2 * P.M ^ 2 +
      2 * (P.CS : ℝ) ^ 2 * Crec ^ 2 * c₁ ^ (-2 * β) / (1 - (P.δ : ℝ)) ^ 2 +
      192 * P.M * CI * c₂ ^ α = C₀ at hC₀ ⊢
  have e2 : 0 ≤ C₀ * (P.M ^ 2 * √(Real.log (2 / ζ) / n)) := by positivity
  have e3 : 0 ≤ 16 * (n : ℝ) ^ (-(β / (2 * β + α))) := by positivity
  rw [add_mul, mul_add, mul_add]
  linarith

/-! ### Corollary 5.3: one event for both bounds and all implementation maps -/

/-- **Corollary 5.3 (practical depth and sensor scaling).** With the depth
`ℓ_n = ⌈log n / (4 |log δ|)⌉` and a number `m` of sensors with
`c₁ n^{1/(2(2β+α))} ≤ m ≤ c₂ n^{1/(2(2β+α))}`, there is one measurable event of probability at
least `1 - ζ` on which, simultaneously for all implementation maps `embed` and `embed_m` and
all `η`-approximate empirical risk minimizers:

* `L[embed ω̂] ≤ ε_imp + C (M² / √n + M 𝓘_Ω / √n + M² √(log (2 / ζ) / n)) + η` with `C = 192`,
* `L_m[embed_m (ω̂, Ê)] ≤ ε_imp^m + C (n^{-β/(2β+α)} + M² √(log (2 / ζ) / n)) + η` with
  `C = 20 + 2M² + 2 C_S² C_rec² c₁^{-2β}/(1-δ)² + 192 M C_I c₂^α`. -/
@[blueprint "cor:practical-scaling"
  (title := /-- Practical depth and sensor scaling -/)
  (statement := /-- Assume the setting of Theorem~\ref{thm:generalization} with $n\ge2$.
    Suppose that the full-information entropy integral is finite,
    $\mathcal I_{\Omega}:=\int_0^{2M}\sqrt{\mathcal H_\Omega((1-\delta)\varepsilon)}\,
      d\varepsilon<\infty$,
    and that the finite-observation entropy integral satisfies
    $\mathcal I_{\Omega,m}\le C_I m^\alpha$ for some $C_I>0$ and $\alpha\ge0$. Suppose also
    that $\varepsilon_{\rm rec}^2(m)\le C_{\rm rec}^2m^{-2\beta}$ for some $\beta>0$. Let
    $\ell_n:=\left\lceil \log n/(4|\log\delta|)\right\rceil$. Then the full-information bound
    with Picard depth $\ell_n$ takes the form
    \[
      L[\widehat\Gamma_{\ell_n}]\le \varepsilon_{\rm imp}+C\left(\frac{M^2}{\sqrt n}
        +\frac{M\mathcal I_\Omega}{\sqrt n}+M^2\sqrt{\frac{\log(2/\zeta)}{n}}\right).
    \]
    Moreover, if $m_n\asymp n^{1/(2(2\beta+\alpha))}$, then the finite-observation bound with
    $m=m_n$ and $\ell=\ell_n$ takes the form
    \[
      L_{m_n}[\widehat\Gamma_{m_n,\ell_n}]\le \varepsilon_{\rm imp}^{m_n}
        +C\left(n^{-\beta/(2\beta+\alpha)}+M^2\sqrt{\frac{\log(2/\zeta)}{n}}\right),
    \]
    where $C$ may depend on $M,C_S,\delta,C_{\rm rec},C_I,\alpha,\beta$ and the comparison
    constants in $\asymp$, but not on $n$. In the quasi-uniform reconstruction example,
    $\beta=(s_0-d/2)/d$.

    \emph{Formalization.} Both bounds are proved on one measurable event of probability at
    least $1-\zeta$, for all implementation maps and all $\eta$-approximate empirical risk
    minimizers (with the additional term $\eta$), as in the formal
    Theorem \ref{thm:generalization}. The constant of the first bound is the number $C=192$;
    the constant of the second bound is
    \[
      C=20+2M^2+\frac{2C_S^2C_{\rm rec}^2c_1^{-2\beta}}{(1-\delta)^2}+192MC_Ic_2^{\alpha},
    \]
    where $m_n\asymp n^{1/(2(2\beta+\alpha))}$ is
    $c_1n^{1/(2(2\beta+\alpha))}\le m\le c_2n^{1/(2(2\beta+\alpha))}$ with $c_1>0$; the larger
    of the two numbers is a constant for both bounds. The statement is for one $m$ and one
    $n$, and it holds for $n\ge1$ (for $n=1$, $\ell_1=0$ and $\delta^{0}=n^{-1/2}$); it needs
    $0<\delta$. The hypotheses are those of the formal Theorem \ref{thm:generalization}
    (without the separability of $(\Omega_{\rm eq},d_\Omega)$, which follows from the
    finiteness of the covering numbers), together with
    $N(\Omega_{\rm eq},d_\Omega,\varepsilon)<\infty$,
    $\log N(\Omega_{\rm eq},d_\Omega,\varepsilon)\le\mathcal H_\Omega(\varepsilon)$,
    $N(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m},\varepsilon)<\infty$ and
    $\log N(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m},\varepsilon)
      \le\mathcal H_{\Omega,m}(\varepsilon)$ for $\varepsilon>0$, and the integrability of the
    integrands of $\mathcal I_\Omega$ and $\mathcal I_{\Omega,m}$. The value of $\beta$ in
    the quasi-uniform reconstruction example is not part of the formal statement. Each bound
    alone, on its own event and with explicit constants in every term, is
    Corollaries \ref{cor:practical-scaling-i} and \ref{cor:practical-scaling-ii}; in the
    form of the paper, Corollaries \ref{cor:practical-scaling-paper-i} ($C=192$) and
    \ref{cor:practical-scaling-paper-ii} (with $16$ in place of $20$). -/)]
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
              η) := by
  /-- Step 1 (the common event). Apply the full-information bound
  (Corollary \ref{cor:practical-scaling-i}) and the finite-observation bound
  (Corollary \ref{cor:practical-scaling-ii}) for the depth $\ell_n$, each with failure
  probability $\zeta/2$, and intersect the two events: the intersection is measurable, has
  probability at least $1-\zeta$ by the union bound, and involves no implementation map. On
  it, for all implementation maps,
  $L[\widehat\Gamma_{\ell_n}]\le\varepsilon_{\rm imp}+\frac{M^2}{\sqrt n}
    +\frac{192M}{\sqrt n}\mathcal I_\Omega+16M^2\sqrt{\frac{\log(8/\zeta)}{2n}}+\eta$ and
  $L_m[\widehat\Gamma_{m,\ell_n}]\le\varepsilon_{\rm imp}^m+C_0n^{-\beta/(2\beta+\alpha)}
    +16M^2\sqrt{\frac{\log(8/\zeta)}{2n}}+\eta$ with
  $C_0=2M^2+\frac{2C_S^2C_{\rm rec}^2c_1^{-2\beta}}{(1-\delta)^2}+192MC_Ic_2^\alpha$. -/
  obtain ⟨G₁, hG₁m, hG₁p, hG₁⟩ := cor_practical_scaling_i_practicalDepth P ν μ ωstar hn hq
    hb_meas hG_meas hfin hH hint hδ hsol (half_pos hζ) (by linarith)
  obtain ⟨G₂, hG₂m, hG₂p, hG₂⟩ := cor_practical_scaling_ii_practicalDepth P ν μ obs 𝓔 ωstar
    hn hq hbObs_meas hG_meas h𝓔 h𝓔_ne h𝓔_int hfin_m hH_m hint_m hδ m hα hβ hc₁ hrec hI hm₁
    hm₂ hsol (half_pos hζ) (by linarith)
  refine ⟨G₁ ∩ G₂, hG₁m.inter hG₂m, measureReal_inter_ge_one_sub _ hG₂m hG₁p hG₂p, ?_⟩
  rintro S ⟨hS₁, hS₂⟩
  /-- Step 2 (the confidence term). By Lemma \ref{lem:no-confidence-term-common},
  $16M^2\sqrt{\log(8/\zeta)/(2n)}\le20M^2\sqrt{\log(2/\zeta)/n}$. -/
  have hM := P.M_nonneg
  have hconf : 16 * P.M ^ 2 * √(Real.log (4 / (ζ / 2)) / (2 * n)) ≤
      20 * (P.M ^ 2 * √(Real.log (2 / ζ) / n)) := by
    have h := mul_le_mul_of_nonneg_left (sqrt_log_four_div_half_le hζ hζ1.le n)
      (sq_nonneg P.M)
    linarith
  have ht : 0 ≤ P.M ^ 2 * √(Real.log (2 / ζ) / n) := by positivity
  refine ⟨fun embed hembed hembed_meas η ωhat hERM =>
      (hG₁ S hS₁ embed hembed hembed_meas η ωhat hERM).trans ?_,
    fun embed hembed hembed_meas η ihat hERM =>
      (hG₂ S hS₂ embed hembed hembed_meas η ihat hERM).trans ?_⟩
  · /-- Step 3 (full information). Since $M^2/\sqrt n\ge0$ and $20\le192$, each of the three
    terms is at most $192$ times the corresponding term of the paper. -/
    have e1 : 0 ≤ P.M ^ 2 / √(n : ℝ) := by positivity
    have e2 : 192 * P.M / √(n : ℝ) * P.entropyIntegral H 1 =
        192 * (P.M * P.entropyIntegral H 1 / √(n : ℝ)) := by ring
    rw [mul_add, mul_add]
    linarith
  · /-- Step 4 (finite observations). $C_0\ge0$ (as in
    Corollary \ref{cor:practical-scaling-paper-ii}) and
    $r=n^{-\beta/(2\beta+\alpha)}\ge0$, hence
    $C_0r+20M^2\sqrt{\log(2/\zeta)/n}\le(20+C_0)\bigl(r+M^2\sqrt{\log(2/\zeta)/n}\bigr)$. -/
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hpowpos : 0 < (n : ℝ) ^ (1 / (2 * (2 * β + α))) := Real.rpow_pos_of_pos hnpos _
    have hmpos : (0 : ℝ) < m := (mul_pos hc₁ hpowpos).trans_le hm₁
    have hc₂ : 0 ≤ c₂ := hc₁.le.trans (le_of_mul_le_mul_right (hm₁.trans hm₂) hpowpos)
    have hCI : 0 ≤ CI :=
      nonneg_of_mul_nonneg_left ((P.obsEntropyIntegral_nonneg Hm).trans hI)
        (Real.rpow_pos_of_pos hmpos _)
    have hc₁' : 0 ≤ c₁ ^ (-2 * β) := Real.rpow_nonneg hc₁.le _
    have hc₂' : 0 ≤ c₂ ^ α := Real.rpow_nonneg hc₂ _
    have hC₀ : 0 ≤ 2 * P.M ^ 2 +
        2 * (P.CS : ℝ) ^ 2 * Crec ^ 2 * c₁ ^ (-2 * β) / (1 - (P.δ : ℝ)) ^ 2 +
        192 * P.M * CI * c₂ ^ α := by positivity
    have hr : 0 ≤ (n : ℝ) ^ (-(β / (2 * β + α))) := Real.rpow_nonneg hnpos.le _
    generalize 2 * P.M ^ 2 +
        2 * (P.CS : ℝ) ^ 2 * Crec ^ 2 * c₁ ^ (-2 * β) / (1 - (P.δ : ℝ)) ^ 2 +
        192 * P.M * CI * c₂ ^ α = C₀ at hC₀ ⊢
    have e2 : 0 ≤ C₀ * (P.M ^ 2 * √(Real.log (2 / ζ) / n)) := mul_nonneg hC₀ ht
    have e3 : 0 ≤ 20 * (n : ℝ) ^ (-(β / (2 * β + α))) := by positivity
    rw [add_mul, mul_add, mul_add]
    linarith

end Picard

end NeuralOperator
