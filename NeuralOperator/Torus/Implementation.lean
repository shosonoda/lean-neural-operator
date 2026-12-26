import NeuralOperator.Torus.FNO
import NeuralOperator.Torus.Contraction
import NeuralOperator.Setting.Risk

/-!
# Implementation error of the Picard-type FNO (Theorem 7.2, Appendix F.2 and F.3)

Theorem module for `thm:F:implementation-error-restated`, the form of Theorem 7.2 that is
restated and proved in Appendix F.3 (with `a_N(ℓ) → 0` for a compact set of initial data), and
for Remark `rem_clip`. The explicit rate `a_N(ℓ) ≤ C_γ N^{-γ}` for the Sobolev ball of initial
data, which is part of Theorem 7.2 in the body of the paper (`thm:torus-implementation-error`,
`prop:F:fourier-rate`), is not in this module: it is the subject of
`NeuralOperator/Torus/FourierRate.lean`.

## Statements

* **`rem_clip`.** `S_N(t) = P_N e^{tΔ}` is bounded by `1` and strongly continuous
  (`norm_truncatedHeatSemigroup_le`, `isBoundedStronglyContinuous_truncatedHeatSemigroup`,
  `eq:K_N`), so under `key_para` the truncated class
  `{(S_N, ρ) : ρ(0) = 0, Lip_{[-M,M]}(ρ) ≤ L}` satisfies the hypotheses of Proposition B.1 with
  `C = 1` (`isSemilinearClass_fno`). Hence the approximate Picard map has the Duhamel form
  (`approxPicardMap_apply`), maps `U_M` into itself (`norm_approxPicardMap_le`,
  `eq:F:approx-picard-self-map`) and is a `δ`-contraction (`dist_approxPicardMap_le`,
  `eq:F:approx-picard-con`), uniformly in `N`, `ρ` and `u₀`: no clipping is needed, and the
  guard of the total definition is never used. The iterates of the FNO are the iterates of the
  Picard system `fnoSystem d N h` (`fnoSystem_iterate`), so the predictor of the FNO is
  continuous, measurable and `[-M, M]`-valued.
* **(a) ReLU approximation** (`eq:F:rho-F-approx`, `eq:F:rho-F-size`):
  `exists_reluApprox`, `thm_torus_implementation_error_a`. For every `η > 0` there are a width
  `H ≤ 3 (1 + M L / η)` and networks `ρ_F : ShallowReLU H`, `F ∈ 𝓕_{M,L}`, with
  `‖F - ρ_F‖_{L^∞([-M,M])} ≤ η`, `ρ_F(0) = 0`, `Lip_{[-M,M]}(ρ_F) ≤ L`. The universal constant
  is `C = 3` for the size "width of one hidden layer"; all `ρ_F` have the same width
  `reluWidth M L η`.
* **(b) Sup error** (`eq:F:implementation-sup-error`): `dist_fno_iterate_le`,
  `tendsto_fourierError`, `thm_torus_implementation_error_b`. For every `ℓ`, `N`, every `η`,
  every network `ρ` that approximates `F` within `η` and every `u₀ ∈ U₀`,
  `‖Γ^FNO_{N,ℓ,ρ}(u₀) - 𝒯^{[ℓ]}_{F,u₀}[0]‖ ≤ (1-δ^ℓ)/(1-δ) T η + a_N(ℓ)`, where
  `a_N(ℓ) = fourierError d h U₀ ℓ N` depends neither on `η` nor on `ρ`, and `a_N(ℓ) → 0` as
  `N → ∞` if `U₀` is compact.
* **(c) Implementation error** (`eq:F:fno-implementation-error`): `implError_fno_le`. If the
  law `ν` of the initial data is concentrated on `U₀` (`ν U₀ᶜ = 0`), then
  `ε_imp^FNO(N, ℓ, η) ≤ 4 M ((1-δ^ℓ)/(1-δ) T η + a_N(ℓ))`.
* **Theorem 7.2, as restated in Appendix F.3**: `thm_torus_implementation_error` combines (a),
  (b), (c) with the quantifiers of the paper: for fixed `ℓ` one sequence `a_N(ℓ) → 0` serves all
  `η` ("`a_N(ℓ)` independent of `η`").

## Encoding and deviations

* `U₀` is a subset of `U_{0,R}`; it has to be compact only for `a_N(ℓ) → 0`. The inequalities
  of (b) and (c) hold for every `U₀` (with the same `a_N(ℓ)`, a supremum over `U₀`). The paper's
  `U₀` is the Sobolev ball `{‖u₀‖_{H^{s₀}} ≤ R₀}`, `s₀ > d/2`, which is such a compact set
  (`Torus.sobolevData`, `Torus.isCompact_sobolevData` in
  `NeuralOperator/Torus/SobolevData.lean`).
* **Representatives.** The paper defines `embed_{N,η}` on the predictors, "using one fixed
  representative `F` for each predictor", and `ε_imp^FNO` as the supremum over the predictors.
  Here the embedding is the family `F ↦ Γ^FNO_{N,ℓ,ρ_F}` indexed by all `F ∈ 𝓕_{M,L}`, and the
  implementation error of (c) is the supremum over all `F` (the middle term of
  `eq:F:fno-implementation-error`), which is at least the paper's `ε_imp^FNO` for every choice
  of representatives.
* `η ∈ (0, 1)` of the paper is replaced by `η > 0` in (a); (b) and (c) hold for every real
  `η` for which an approximating network is given (then `η ≥ 0` automatically).
* In (b) the network is any `ρ` with `IsReLUApprox L η F ρ`, not only the one constructed in
  (a): the estimate does not use the construction.
* In (c) the risk is taken with respect to any target `g` with values in `[-M, M]` that is
  jointly measurable; in the paper `g = 𝒢_{F_*}`.
* The proof of (b) follows the paper: `ρ_F` restricted to `[-M, M]` is an element `G` of
  `𝓕_{M,L}` (`restrictNonlin_mem_lipClass`), the FNO with `ρ_F` is the truncated Picard
  iteration with `G` (`fnoIterate_congr`: only the values on `[-M, M]` matter), and
  `‖u^{(ℓ)}_{G,u₀} - u^{(ℓ)}_{F,u₀}‖ ≤ (1-δ^ℓ)/(1-δ) T ‖G - F‖_∞` (`dist_iterate_le`,
  `eq:F:rho-F-picard-error`).
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace NeuralOperator

/-! ### The risk is Lipschitz for the essential sup norm -/

section Risk

variable {V Z : Type*} [MeasurableSpace V] [MeasurableSpace Z]

/-- The population risk is `4M`-Lipschitz for the sup norm of the predictor over a set that
carries the law of the input. -/
@[blueprint "lem:no-risk-ae-lipschitz"
  (title := /-- The risk is Lipschitz for the sup norm on the support -/)
  (statement := /-- Let $M\ge0$, let $\nu$, $\mu$ be probability measures on $V$ and $Z$, and
    let $g,\Gamma_1,\Gamma_2:V\times Z\to[-M,M]$ be jointly measurable. If
    $\nu(V\setminus U)=0$ and $|\Gamma_1(v,z)-\Gamma_2(v,z)|\le\varepsilon$ for all $v\in U$
    and $z\in Z$, then
    \[
      \bigl|L[\Gamma_1]-L[\Gamma_2]\bigr|\le4M\varepsilon,
      \qquad L[\Gamma]=\mathbb E_{v\sim\nu,z\sim\mu}|\Gamma(v,z)-g(v,z)|^2 .
    \]
    (This is the estimate $|a^2-b^2|\le4M|a-b|$ of the paper, integrated; $U$ need not be
    measurable.) -/)]
theorem abs_risk_sub_le_of_ae (ν : Measure V) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] {M ε : ℝ} (hM : 0 ≤ M) {g Γ₁ Γ₂ : V → Z → ℝ}
    (hg : ∀ v z, |g v z| ≤ M) (hΓ₁ : ∀ v z, |Γ₁ v z| ≤ M) (hΓ₂ : ∀ v z, |Γ₂ v z| ≤ M)
    (hg_meas : Measurable (Function.uncurry g)) (hΓ₁_meas : Measurable (Function.uncurry Γ₁))
    (hΓ₂_meas : Measurable (Function.uncurry Γ₂)) {U : Set V} (hU : ν Uᶜ = 0)
    (hε : ∀ v ∈ U, ∀ z, |Γ₁ v z - Γ₂ v z| ≤ ε) :
    |risk ν μ g Γ₁ - risk ν μ g Γ₂| ≤ 4 * M * ε := by
  /-- Step 1. Both integrands are integrable (bounded and measurable). -/
  have h1 : Integrable (fun p : V × Z => sqLoss (Γ₁ p.1 p.2) (g p.1 p.2)) (ν.prod μ) :=
    integrable_sqLoss ν μ hΓ₁_meas hg_meas hΓ₁ hg
  have h2 : Integrable (fun p : V × Z => sqLoss (Γ₂ p.1 p.2) (g p.1 p.2)) (ν.prod μ) :=
    integrable_sqLoss ν μ hΓ₂_meas hg_meas hΓ₂ hg
  /-- Step 2. $\nu\otimes\mu$-almost every $(v,z)$ has $v\in U$, and there the integrands
  differ by at most $4M\varepsilon$ because the squared loss is $4M$-Lipschitz in the
  prediction on $[-M,M]$. -/
  have hae : ∀ᵐ p ∂(ν.prod μ), p.1 ∈ U :=
    Measure.quasiMeasurePreserving_fst.ae (by rwa [ae_iff])
  have h := norm_integral_le_of_norm_le_const (μ := ν.prod μ) (C := 4 * M * ε)
    (f := fun p : V × Z => sqLoss (Γ₁ p.1 p.2) (g p.1 p.2) - sqLoss (Γ₂ p.1 p.2) (g p.1 p.2))
    (hae.mono fun p hp => by
      rw [Real.norm_eq_abs]
      exact (abs_sqLoss_sub_le (hΓ₁ _ _) (hΓ₂ _ _) (hg _ _)).trans
        (mul_le_mul_of_nonneg_left (hε p.1 hp p.2) (by positivity)))
  /-- Step 3. Integrate over the probability measure $\nu\otimes\mu$. -/
  rw [integral_sub h1 h2, Real.norm_eq_abs] at h
  simpa [risk] using h

end Risk

namespace Torus

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-! ### The Fejér approximation of the heat semigroup (`eq:K_N`) -/

/-- `‖S_N(t)‖ ≤ 1`: both `P_N` and `e^{tΔ}` are `L^∞`-contractive. -/
@[blueprint "eq:K_N"
  (title := /-- $L^\infty$-stability of the Fej\'er approximation of the heat semigroup -/)
  (statement := /-- Since both $e^{t\Delta_{\mathbb T^d}}$ and $P_N$ are
    $L^\infty$-contractive, we have
    \[
      \|S_N(t)f\|_{L^\infty(\mathbb T^d)}\le\|f\|_{L^\infty(\mathbb T^d)},
      \quad
      \|\mathcal K_N[g]\|_{L^\infty(Q_T)}\le T\|g\|_{L^\infty(Q_T)} .
    \]
    This statement: $\|S_N(t)\|\le1$ for every real $t$. -/)]
theorem norm_truncatedHeatSemigroup_le (N : ℕ) (t : ℝ) : ‖truncatedHeatSemigroup d N t‖ ≤ 1 := by
  /-- $\|P_N\circ e^{t\Delta}\|\le\|P_N\|\,\|e^{t\Delta}\|\le1\cdot1$. -/
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc ‖UnitAddTorus.fejerCutoff (Fin d) N‖ * ‖UnitAddTorus.heatSemigroup (Fin d) t‖
      ≤ 1 * 1 := mul_le_mul (UnitAddTorus.norm_fejerCutoff_le N)
        (UnitAddTorus.norm_heatSemigroup_le t) (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

@[blueprint "eq:K_N"
  (statement := /-- (Pointwise form.)
    $\|S_N(t)f\|_{L^\infty(\mathbb T^d)}\le\|f\|_{L^\infty(\mathbb T^d)}$. -/)]
theorem norm_truncatedHeatSemigroup_apply_le (N : ℕ) (t : ℝ) (f : C(UnitAddTorus (Fin d), ℝ)) :
    ‖truncatedHeatSemigroup d N t f‖ ≤ ‖f‖ := by
  simpa using (truncatedHeatSemigroup d N t).le_of_opNorm_le
    (norm_truncatedHeatSemigroup_le d N t) f

/-- `t ↦ S_N(t) f` is continuous on `ℝ`. -/
@[blueprint "lem:no-truncated-heat-family"
  (statement := /-- (Strong continuity.) For every $f\in C(\mathbb T^d)$, $t\mapsto S_N(t)f$
    is continuous. -/)]
theorem continuous_truncatedHeatSemigroup_apply (N : ℕ) (f : C(UnitAddTorus (Fin d), ℝ)) :
    Continuous fun t : ℝ => truncatedHeatSemigroup d N t f :=
  (UnitAddTorus.fejerCutoff (Fin d) N).continuous.comp
    (UnitAddTorus.continuous_heatSemigroup_apply f)

/-- The Fejér approximation `S_N` of the heat semigroup is bounded by `1` and strongly continuous
on `[0, T]`. -/
@[blueprint "lem:no-truncated-heat-family"
  (title := /-- The Fej\'er approximation $S_N$ satisfies the $L^\infty$-estimate -/)
  (statement := /-- For every $N$ and $T$, the family $(S_N(t))_t$ on
    $C(\mathbb T^d,\mathbb R)$ satisfies $\|S_N(t)\|\le1$ for $0\le t\le T$ and
    $t\mapsto S_N(t)f$ is continuous on $[0,T]$ for every $f$: the $L^\infty$-estimate of
    Proposition \ref{prop:ass_app} holds with $C_{\mathcal A}(T)=1$, uniformly in $N$. -/)]
theorem isBoundedStronglyContinuous_truncatedHeatSemigroup (N : ℕ) (T : ℝ) :
    Duhamel.IsBoundedStronglyContinuous (truncatedHeatSemigroup d N) T 1 :=
  Duhamel.IsBoundedStronglyContinuous.of_continuous
    (fun t => (norm_truncatedHeatSemigroup_le d N t).trans_eq NNReal.coe_one.symm)
    (continuous_truncatedHeatSemigroup_apply d N) T

/-- `‖𝒦_N[g](t)‖ ≤ t sup_{[0,t]} ‖g‖` (`eq:K_N`). -/
@[blueprint "lem:no-truncated-duhamel-norm"
  (title := /-- $L^\infty$-bound of the truncated Duhamel operator -/)
  (statement := /-- (The second estimate of \eqref{eq:K_N}.) If $t\ge0$ and
    $\|g(s)\|_{L^\infty(\mathbb T^d)}\le G$ for $s\in[0,t]$, then
    $\|\mathcal K_N[g](t)\|_{L^\infty(\mathbb T^d)}\le tG$; in particular
    $\|\mathcal K_N[g]\|_{L^\infty(Q_T)}\le T\|g\|_{L^\infty(Q_T)}$. -/)]
theorem norm_truncatedDuhamel_le (N : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {g : ℝ → C(UnitAddTorus (Fin d), ℝ)} {G : ℝ} (hG : ∀ s ∈ Icc (0 : ℝ) t, ‖g s‖ ≤ G) :
    ‖truncatedDuhamel d N g t‖ ≤ t * G := by
  have h := Duhamel.norm_duhamelIntegral_le
    (isBoundedStronglyContinuous_truncatedHeatSemigroup d N t) ⟨ht, le_rfl⟩ hG
  rwa [NNReal.coe_one, mul_one] at h

/-- The Fejér approximation `S_N` converges to the heat semigroup uniformly on `[0, T]` and on
compact sets of functions (the term `α_N` of the paper). -/
@[blueprint "lem:no-truncated-heat-uniform"
  (title := /-- Uniform convergence of the Fej\'er approximation of the heat semigroup -/)
  (statement := /-- Let $\mathcal K\subset C(\mathbb T^d)$ be compact and $T\in\mathbb R$.
    Then
    \[
      \sup_{f\in\mathcal K}\sup_{0\le t\le T}
      \|S_N(t)f-e^{t\Delta_{\mathbb T^d}}f\|_{L^\infty(\mathbb T^d)}\to0
      \qquad(N\to\infty).
    \]
    For $\mathcal K=U_0$ this is $\alpha_N\to0$ in the proof of
    Theorem \ref{thm:F:implementation-error-restated}. -/)]
theorem eventually_norm_truncatedHeatSemigroup_sub_le {K : Set C(UnitAddTorus (Fin d), ℝ)}
    (hK : IsCompact K) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ f ∈ K, ∀ t ∈ Icc (0 : ℝ) T,
      ‖truncatedHeatSemigroup d N t f - UnitAddTorus.heatSemigroup (Fin d) t f‖ ≤ ε := by
  /-- The set $\{e^{t\Delta}f:0\le t\le T,\ f\in\mathcal K\}$ is compact, as the image of
  $[0,T]\times\mathcal K$ under the jointly continuous map $(t,f)\mapsto e^{t\Delta}f$; the
  Fej\'er cutoffs converge to the identity uniformly on it
  (\texttt{eq:F:uniform-fejer-on-compact}), and $S_N(t)f=P_N(e^{t\Delta}f)$. -/
  have hK' : IsCompact ((fun p : ℝ × C(UnitAddTorus (Fin d), ℝ) =>
      UnitAddTorus.heatSemigroup (Fin d) p.1 p.2) '' (Icc (0 : ℝ) T ×ˢ K)) :=
    (isCompact_Icc.prod hK).image UnitAddTorus.continuous_heatSemigroup_uncurry
  filter_upwards [UnitAddTorus.eventually_forall_norm_fejerCutoff_sub_le hK' hε] with N hN f hf t ht
  exact hN _ ⟨(t, f), ⟨ht, hf⟩, rfl⟩

/-! ### Remark `rem_clip`: the truncated class satisfies Proposition B.1 -/

/-- Under `key_para`, the truncated class `{(S_N, ρ) : ρ ∈ nonlinClass M L}` satisfies the
hypotheses of Proposition B.1 with `C = 1` and the Lipschitz bound `L`, for every `N`. -/
@[blueprint "lem:no-fno-semilinear-class"
  (title := /-- The truncated class satisfies the hypotheses of Proposition B.1 -/)
  (statement := /-- Assume \eqref{key_para}. For every $N$, the class
    $\{(S_N,\rho):\rho(0)=0,\ {\rm Lip}_{[-M,M]}(\rho)\le L\}$ (linear part $S_N$, nonlinearity
    $\rho$) satisfies the hypotheses of Proposition \ref{prop:ass_app} with
    $C_{\mathcal A}(T)=1$ and $L_{\mathcal F}(M)\le L$. -/)]
theorem isSemilinearClass_fno (N : ℕ) (h : KeyPara R M L T δ) :
    IsSemilinearClass (fun _ : nonlinClass M L => truncatedHeatSemigroup d N)
      (fun ρ : nonlinClass M L => ρ.val) T R M 1 L δ where
  T_nonneg := h.T_nonneg
  M_nonneg := h.M_nonneg
  family _ := isBoundedStronglyContinuous_truncatedHeatSemigroup d N T
  nonlin_zero ρ := ρ.property.1
  nonlin_lipschitz ρ := ρ.property.2
  self_map := by
    have h1 := h.self_map
    rw [NNReal.coe_one, one_mul, mul_one]
    exact h1
  contraction := by
    have h1 := h.contraction
    rw [NNReal.coe_one, mul_one]
    exact h1
  δ_lt_one := h.δ_lt_one

/-- The approximate Picard map is the semilinear Picard map of the Fejér approximation `S_N` of
the heat semigroup. -/
@[blueprint "lem:no-approx-picard-map-semilinear"
  (title := /-- The approximate Picard map as a semilinear Picard map -/)
  (statement := /-- The approximate Picard map $\mathcal T^N_{\rho,u_0}$ is
    the semilinear Picard map of Proposition \ref{prop:ass_app} for the Fej\'er approximation
    $S_N(t)=P_Ne^{t\Delta}$ of the heat semigroup and the nonlinearity $\rho$. -/)]
theorem approxPicardMap_eq_semilinear (N : ℕ) (ρ : ℝ → ℝ)
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) (u : SolutionSpace (UnitAddTorus (Fin d)) T M) :
    approxPicardMap d N ρ u₀ u = semilinearPicardMap (truncatedHeatSemigroup d N) ρ u₀ u := rfl

/-- **Duhamel form of the approximate Picard map** (`eq:F:approx-picard-map`): under `key_para`
and for `ρ(0) = 0`, `Lip_{[-M,M]}(ρ) ≤ L`,
`𝒯^N_{ρ,u₀}[v](t) = S_N(t) u₀ + ∫₀ᵗ S_N(t - τ) ρ(v(τ)) dτ` in `C(𝕋^d)`. -/
@[blueprint "lem:no-fno-duhamel-form"
  (title := /-- Duhamel form of the approximate Picard map -/)
  (statement := /-- Assume \eqref{key_para} and let $\rho(0)=0$,
    ${\rm Lip}_{[-M,M]}(\rho)\le L$. For $u_0\in U_{0,R}$, $v\in U_M$ and $t\in[0,T]$,
    \[
      \mathcal T^N_{\rho,u_0}[v](t)=S_N(t)u_0+\int_0^tS_N(t-\tau)\rho(v(\tau))\,d\tau
      =S_N(t)u_0+\mathcal K_N[\rho(v)](t)
    \]
    in $C(\mathbb T^d)$, where $\rho(v(\tau))(x)=\rho(v(\tau)(x))$: the total definition of
    the approximate Picard map \eqref{eq:F:approx-picard-map} does not return a junk
    value. -/)]
theorem approxPicardMap_apply (N : ℕ) (h : KeyPara R M L T δ) {ρ : ℝ → ℝ}
    (hρ : ρ ∈ nonlinClass M L) (u₀ : InitialData (UnitAddTorus (Fin d)) R)
    (u : SolutionSpace (UnitAddTorus (Fin d)) T M) (t : Icc (0 : ℝ) T) :
    (approxPicardMap d N ρ u₀ u).val t =
      truncatedHeatSemigroup d N t u₀.val +
        truncatedDuhamel d N
          (fun τ => Duhamel.superposition ρ (IccExtend h.T_nonneg u.val τ)) t :=
  semilinearPicardMap_apply (isSemilinearClass_fno d N h) ⟨ρ, hρ⟩ u₀ u t

/-- The nonlinear term of the FNO is the pointwise composition: `ρ(v(τ))(x) = ρ(v(τ)(x))`. -/
@[blueprint "lem:no-fno-duhamel-form"
  (statement := /-- (Nonlinear term.) For $v\in U_M$, $\tau\in[0,T]$ and
    $x\in\mathbb T^d$, $\rho(v(\tau))(x)=\rho(v(\tau)(x))$. -/)]
theorem superposition_nonlin_apply {ρ : ℝ → ℝ} (hρ : ρ ∈ nonlinClass M L)
    (u : SolutionSpace (UnitAddTorus (Fin d)) T M) (τ : Icc (0 : ℝ) T)
    (x : UnitAddTorus (Fin d)) :
    Duhamel.superposition ρ (u.val τ) x = ρ (u.val τ x) :=
  Duhamel.superposition_apply hρ.2.continuousOn (u.norm_apply_le τ) x

/-- **Self-mapping** (`eq:F:approx-picard-self-map`):
`‖𝒯^N_{ρ,u₀}[v]‖_{L^∞(Q_T)} ≤ R + T L M` (`≤ M`). -/
@[blueprint "eq:F:approx-picard-self-map"
  (title := /-- The approximate Picard map maps $U_M$ into itself -/)
  (statement := /-- Assume \eqref{key_para}. For any
    $\rho\in\mathcal N^{\rm ReLU}_{H,M,L}$, $u_0\in U_{0,R}$ and $v\in U_M$,
    \[
      \|\mathcal T^N_{\rho,u_0}[v]\|_{L^\infty(Q_T)}\le R+TLM\le M .
    \]
    (In Lean: for every $\rho:\mathbb R\to\mathbb R$ with $\rho(0)=0$ and
    ${\rm Lip}_{[-M,M]}(\rho)\le L$.) -/)]
theorem norm_approxPicardMap_le (N : ℕ) (h : KeyPara R M L T δ) {ρ : ℝ → ℝ}
    (hρ : ρ ∈ nonlinClass M L) (u₀ : InitialData (UnitAddTorus (Fin d)) R)
    (u : SolutionSpace (UnitAddTorus (Fin d)) T M) :
    ‖(approxPicardMap d N ρ u₀ u).val‖ ≤ R + T * L * M := by
  /-- By the sup-norm bound of the Picard map with $C=1$:
  $\|S_N(t)u_0\|\le\|u_0\|\le R$ and
  $\|\mathcal K_N[\rho(v)](t)\|\le T\,L\,M$ since $\rho(0)=0$ and $|v|\le M$. -/
  have hc := isSemilinearClass_fno d N h
  have h1 : (approxPicardMap d N ρ u₀ u).val = Duhamel.picardMap (truncatedHeatSemigroup d N)
      (Duhamel.superposition ρ) u₀.val u.val :=
    semilinearPicardMap_coe hc ⟨ρ, hρ⟩ u₀ u
  have h2 := Duhamel.norm_picardMap_le (hc.family ⟨ρ, hρ⟩) h.T_nonneg
    (hc.lipschitzOnWith_superposition ⟨ρ, hρ⟩)
    (Duhamel.superposition_zero (hc.nonlin_zero ⟨ρ, hρ⟩)) u₀.val u.norm_le
  rw [NNReal.coe_one, one_mul, mul_one] at h2
  rw [h1]
  have h3 := u₀.norm_le
  linarith

/-- **`δ`-contractivity** (`eq:F:approx-picard-con`):
`‖𝒯^N_{ρ,u₀}[v] - 𝒯^N_{ρ,u₀}[w]‖ ≤ δ ‖v - w‖` on `U_M`, uniformly in `N`, `ρ`, `u₀`. -/
@[blueprint "eq:F:approx-picard-con"
  (title := /-- The approximate Picard map is a contraction -/)
  (statement := /-- Assume \eqref{key_para}. For $v,w\in U_M$,
    \[
      \|\mathcal T^N_{\rho,u_0}[v]-\mathcal T^N_{\rho,u_0}[w]\|_{L^\infty(Q_T)}
      \le T\,{\rm Lip}_{[-M,M]}(\rho)\|v-w\|_{L^\infty(Q_T)}
      \le\delta\|v-w\|_{L^\infty(Q_T)} .
    \]
    Therefore $\mathcal T^N_{\rho,u_0}:U_M\to U_M$ is a $\delta$-contraction, uniformly in
    $N$, $\rho\in\mathcal N^{\rm ReLU}_{H,M,L}$ and $u_0\in U_{0,R}$. -/)]
theorem dist_approxPicardMap_le (N : ℕ) (h : KeyPara R M L T δ) {ρ : ℝ → ℝ}
    (hρ : ρ ∈ nonlinClass M L) (u₀ : InitialData (UnitAddTorus (Fin d)) R)
    (u v : SolutionSpace (UnitAddTorus (Fin d)) T M) :
    dist (approxPicardMap d N ρ u₀ u) (approxPicardMap d N ρ u₀ v) ≤ δ * dist u v :=
  prop_ass_app_contraction (isSemilinearClass_fno d N h) ⟨ρ, hρ⟩ u₀ u v

/-- Lipschitz continuity of the approximate Picard map in the initial datum, with constant
`1`. -/
@[blueprint "lem:no-fno-init-lipschitz"
  (statement := /-- Assume \eqref{key_para}. For $u_0,\widetilde u_0\in U_{0,R}$ and
    $v\in U_M$,
    $\|\mathcal T^N_{\rho,u_0}[v]-\mathcal T^N_{\rho,\widetilde u_0}[v]\|_{L^\infty(Q_T)}
      \le\|u_0-\widetilde u_0\|_{L^\infty(\mathbb T^d)}$. -/)]
theorem dist_approxPicardMap_init_le (N : ℕ) (h : KeyPara R M L T δ) {ρ : ℝ → ℝ}
    (hρ : ρ ∈ nonlinClass M L) (u₀ v₀ : InitialData (UnitAddTorus (Fin d)) R)
    (u : SolutionSpace (UnitAddTorus (Fin d)) T M) :
    dist (approxPicardMap d N ρ u₀ u) (approxPicardMap d N ρ v₀ u) ≤ dist u₀ v₀ := by
  have h1 := prop_ass_app_init (isSemilinearClass_fno d N h) ⟨ρ, hρ⟩ u₀ v₀ u
  rw [NNReal.coe_one, one_mul] at h1
  exact h1

/-- Dependence of the approximate Picard map on the nonlinearity:
`‖𝒯^N_{ρ,u₀}[v] - 𝒯^N_{ρ',u₀}[v]‖ ≤ T ‖ρ - ρ'‖_{L^∞([-M,M])}`. -/
@[blueprint "lem:no-fno-nonlin-lipschitz"
  (title := /-- Dependence of the approximate Picard map on the nonlinearity -/)
  (statement := /-- Assume \eqref{key_para} and let $\rho,\rho'$ be admissible
    nonlinearities with $|\rho(r)-\rho'(r)|\le\eta$ for $r\in[-M,M]$. Then for
    $u_0\in U_{0,R}$ and $v\in U_M$,
    $\|\mathcal T^N_{\rho,u_0}[v]-\mathcal T^N_{\rho',u_0}[v]\|_{L^\infty(Q_T)}\le T\eta$.
    In particular the approximate Picard map depends only on the values of $\rho$ on
    $[-M,M]$. -/)]
theorem dist_approxPicardMap_nonlin_le (N : ℕ) (h : KeyPara R M L T δ) {ρ ρ' : ℝ → ℝ}
    (hρ : ρ ∈ nonlinClass M L) (hρ' : ρ' ∈ nonlinClass M L) {η : ℝ}
    (hη : ∀ r ∈ Icc (-M) M, |ρ r - ρ' r| ≤ η) (u₀ : InitialData (UnitAddTorus (Fin d)) R)
    (u : SolutionSpace (UnitAddTorus (Fin d)) T M) :
    dist (approxPicardMap d N ρ u₀ u) (approxPicardMap d N ρ' u₀ u) ≤ T * η := by
  have h1 := dist_semilinearPicardMap_nonlin_le (isSemilinearClass_fno d N h)
    (ω := ⟨ρ, hρ⟩) (ω' := ⟨ρ', hρ'⟩) rfl hη u₀ u
  rw [NNReal.coe_one, mul_one] at h1
  exact h1

/-- The approximate Picard map depends only on the values of the nonlinearity on `[-M, M]`. -/
@[blueprint "lem:no-fno-nonlin-lipschitz"
  (statement := /-- (Congruence.) If two admissible nonlinearities agree on $[-M,M]$, their
    approximate Picard maps agree on $U_M$. -/)]
theorem approxPicardMap_congr (N : ℕ) (h : KeyPara R M L T δ) {ρ ρ' : ℝ → ℝ}
    (hρ : ρ ∈ nonlinClass M L) (hρ' : ρ' ∈ nonlinClass M L)
    (heq : ∀ r ∈ Icc (-M) M, ρ r = ρ' r) (u₀ : InitialData (UnitAddTorus (Fin d)) R)
    (u : SolutionSpace (UnitAddTorus (Fin d)) T M) :
    approxPicardMap d N ρ u₀ u = approxPicardMap d N ρ' u₀ u := by
  have h1 := dist_approxPicardMap_nonlin_le d N h hρ hρ' (η := 0)
    (fun r hr => by rw [heq r hr, sub_self, abs_zero]) u₀ u
  rw [mul_zero] at h1
  exact dist_le_zero.1 h1

/-- **Remark `rem_clip`**: under `key_para`, the approximate Picard maps form a Picard family
with the constants `δ` and `1`, uniformly in `N`: no clipping is required in the definition of
the Picard-type FNO. -/
@[blueprint "rem_clip"
  (title := /-- No clipping is required -/)
  (statement := /-- Assume that the parameters $R,M,L,T,\delta$ satisfy \eqref{key_para}.
    Then no additional clipping is required in Definition \ref{def:F:picard-type-fno}:
    $\mathcal T^N_{\rho,u_0}:U_M\to U_M$ is a $\delta$-contraction, uniformly in $N$,
    $\rho\in\mathcal N^{\rm ReLU}_{H,M,L}$ and $u_0\in U_{0,R}$. In particular
    $\Gamma^{\rm FNO}_{N,\ell,\rho}(u_0)\in U_M$ for any $u_0\in U_{0,R}$.

    \emph{Formalization.} The maps $\mathcal T^N_{\rho,u_0}$, $\rho$ admissible, form a
    Picard family with constants $\delta$ and $1$ (they are also $1$-Lipschitz in
    $u_0$). -/)]
theorem rem_clip (N : ℕ) (h : KeyPara R M L T δ) :
    IsPicardFamily
      (fun ρ : nonlinClass M L => approxPicardMap d N (R := R) (M := M) (T := T) ρ.val) δ 1 :=
  ⟨fun ρ u₀ u v => dist_approxPicardMap_le d N h ρ.property u₀ u v,
    fun ρ u₀ v₀ u => by
      rw [NNReal.coe_one, one_mul]
      exact dist_approxPicardMap_init_le d N h ρ.property u₀ v₀ u⟩

/-! ### The Picard system of the FNO -/

/-- The Picard system of the Picard-type FNO with Fourier cutoff `N`: the abstract Picard system
whose parameters are the admissible nonlinearities `ρ` and whose Picard maps are the
approximate Picard maps `𝒯^N_{ρ,u₀}`. -/
@[blueprint "def:no-fno-system"
  (title := /-- The Picard system of the FNO -/)
  (statement := /-- Assume \eqref{key_para}. For every $N$, the approximate Picard maps
    $\mathcal T^N_{\rho,u_0}$ ($\rho$ admissible, $u_0\in U_{0,R}$) form an abstract Picard
    system on $(U_{0,R},U_M,Q_T)$ with constants $\delta$, $C_S=1$, $M$
    (Proposition \ref{prop:ass_app} for the family $S_N$). Its $\ell$-th iterate
    is $u^{(\ell)}_{N,\rho}[u_0]=\Gamma^{\rm FNO}_{N,\ell,\rho}(u_0)$. -/)]
noncomputable def fnoSystem (N : ℕ) (h : KeyPara R M L T δ) :
    PicardSystem (nonlinClass M L) (InitialData (UnitAddTorus (Fin d)) R)
      (SolutionSpace (UnitAddTorus (Fin d)) T M) (QuerySpace (UnitAddTorus (Fin d)) T) :=
  semilinearPicardSystem (isSemilinearClass_fno d N h)

@[simp]
theorem fnoSystem_δ (N : ℕ) (h : KeyPara R M L T δ) : (fnoSystem d N h).δ = δ := rfl

@[simp]
theorem fnoSystem_CS (N : ℕ) (h : KeyPara R M L T δ) : (fnoSystem d N h).CS = 1 := rfl

@[simp]
theorem fnoSystem_M (N : ℕ) (h : KeyPara R M L T δ) : (fnoSystem d N h).M = M := rfl

@[simp]
theorem fnoSystem_eval (N : ℕ) (h : KeyPara R M L T δ) :
    (fnoSystem d N h).eval = SolutionSpace.eval := rfl

/-- The iterates of the FNO are the iterates of its Picard system. -/
@[blueprint "def:no-fno-system"
  (statement := /-- (Iterates.) The $j$-th iterate of the Picard system of the FNO at the
    parameter $\rho$ is $u^{(j)}_{N,\rho}[u_0]$. -/)]
theorem fnoSystem_iterate (N : ℕ) (h : KeyPara R M L T δ) (ρ : nonlinClass M L) (j : ℕ)
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) :
    (fnoSystem d N h).iterate ρ j u₀ = fnoIterate d N h.M_nonneg ρ.val j u₀ := rfl

/-- The predictor of the FNO is the Picard model of its Picard system. -/
@[blueprint "def:no-fno-system"
  (statement := /-- (Predictor.) For $\rho\in\mathcal N^{\rm ReLU}_{H,M,L}$, the predictor
    $(u_0,z)\mapsto\Gamma^{\rm FNO}_{N,\ell,\rho}(u_0)(z)$ is the Picard model
    $b_{\rho,\ell}$ of the Picard system of the FNO. -/)]
theorem fnoSystem_b (N : ℕ) (h : KeyPara R M L T δ) {H : ℕ} {ρ : ShallowReLU H}
    (hρ : ρ ∈ reluClass H M L) (ℓ : ℕ) :
    (fnoSystem d N h).b ⟨ρ.eval, hρ⟩ ℓ = fnoPredictor d N ℓ h.M_nonneg ρ := rfl

/-- The iterates of the FNO depend only on the values of the nonlinearity on `[-M, M]`. -/
@[blueprint "lem:no-fno-nonlin-lipschitz"
  (statement := /-- (Iterates.) If two admissible nonlinearities agree on $[-M,M]$, then
    $u^{(j)}_{N,\rho}[u_0]=u^{(j)}_{N,\rho'}[u_0]$ for all $j$ and $u_0\in U_{0,R}$. -/)]
theorem fnoIterate_congr (N : ℕ) (h : KeyPara R M L T δ) {ρ ρ' : ℝ → ℝ}
    (hρ : ρ ∈ nonlinClass M L) (hρ' : ρ' ∈ nonlinClass M L)
    (heq : ∀ r ∈ Icc (-M) M, ρ r = ρ' r) (j : ℕ) (u₀ : InitialData (UnitAddTorus (Fin d)) R) :
    fnoIterate d N (T := T) h.M_nonneg ρ j u₀ = fnoIterate d N h.M_nonneg ρ' j u₀ := by
  induction j with
  | zero => rw [fnoIterate_zero, fnoIterate_zero]
  | succ j ih =>
    rw [fnoIterate_succ, fnoIterate_succ, ih]
    exact approxPicardMap_congr d N h hρ hρ' heq u₀ _

/-- The FNO is Lipschitz in the initial datum, with constant `(1 - δ^ℓ)/(1 - δ)`. -/
@[blueprint "lem:no-fno-continuous"
  (statement := /-- (Lipschitz continuity in $u_0$.) Assume \eqref{key_para}. For
    $\rho\in\mathcal N^{\rm ReLU}_{H,M,L}$ and $u_0,v_0\in U_{0,R}$,
    $\|\Gamma^{\rm FNO}_{N,\ell,\rho}(u_0)-\Gamma^{\rm FNO}_{N,\ell,\rho}(v_0)\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}\|u_0-v_0\|_{L^\infty(\mathbb T^d)}$. -/)]
theorem dist_fno_init_le (N ℓ : ℕ) (h : KeyPara R M L T δ) {H : ℕ} {ρ : ShallowReLU H}
    (hρ : ρ ∈ reluClass H M L) (u₀ v₀ : InitialData (UnitAddTorus (Fin d)) R) :
    dist (fno d N ℓ (T := T) h.M_nonneg ρ u₀) (fno d N ℓ h.M_nonneg ρ v₀) ≤
      (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * dist u₀ v₀ := by
  have h1 := dist_iterate_init_le (fnoSystem d N h) ⟨ρ.eval, hρ⟩ ℓ u₀ v₀
  rw [fnoSystem_CS, NNReal.coe_one, one_mul] at h1
  exact h1

/-- The predictor `(u₀, z) ↦ Γ^FNO_{N,ℓ,ρ}(u₀)(z)` of the FNO is jointly continuous on
`U_{0,R} × Q_T`. -/
@[blueprint "lem:no-fno-continuous"
  (title := /-- Continuity and measurability of the FNO -/)
  (statement := /-- Assume \eqref{key_para} and $\rho\in\mathcal N^{\rm ReLU}_{H,M,L}$. The
    predictor $(u_0,z)\mapsto\Gamma^{\rm FNO}_{N,\ell,\rho}(u_0)(z)$ is continuous on
    $U_{0,R}\times Q_T$, hence measurable for the Borel $\sigma$-algebras: the risk
    $L[\Gamma^{\rm FNO}_{N,\ell,\rho}]$ is a genuine expectation. -/)]
theorem continuous_uncurry_fnoPredictor (N ℓ : ℕ) (h : KeyPara R M L T δ) {H : ℕ}
    {ρ : ShallowReLU H} (hρ : ρ ∈ reluClass H M L) :
    Continuous (Function.uncurry (fnoPredictor d N ℓ (R := R) (T := T) h.M_nonneg ρ)) :=
  _root_.NeuralOperator.continuous_uncurry_b (fnoSystem d N h) rfl ⟨ρ.eval, hρ⟩ ℓ

/-- The predictor of the FNO is jointly measurable: the hypothesis `hembed_meas` of the
theorems of Section 5 for the embedding `embed_{N,η}`. -/
@[blueprint "lem:no-fno-continuous"
  (statement := /-- (Measurability.) The predictor
    $(u_0,z)\mapsto\Gamma^{\rm FNO}_{N,\ell,\rho}(u_0)(z)$ is measurable on
    $U_{0,R}\times Q_T$. -/)]
theorem measurable_uncurry_fnoPredictor (N ℓ : ℕ) (h : KeyPara R M L T δ) {H : ℕ}
    {ρ : ShallowReLU H} (hρ : ρ ∈ reluClass H M L) :
    Measurable (Function.uncurry (fnoPredictor d N ℓ (R := R) (T := T) h.M_nonneg ρ)) :=
  _root_.NeuralOperator.measurable_uncurry_b (fnoSystem d N h) rfl ⟨ρ.eval, hρ⟩ ℓ

/-! ### (a) Approximation of the nonlinearity by a ReLU network -/

/-- **Theorem 7.2 (a), uniform width**: for `η > 0`, every `F ∈ 𝓕_{M,L}` is approximated within
`η` on `[-M, M]` by a ReLU network of width `reluWidth M L η` in `𝒩^ReLU_{H,M,L}`. -/
@[blueprint "lem:no-relu-approx-exists"
  (title := /-- Existence of the ReLU approximation \eqref{eq:F:rho-F-approx} -/)
  (statement := /-- Let $M\ge0$ and $\eta>0$. For every $F\in\mathcal F_{M,L}$
    there exists a one-dimensional ReLU network $\rho_F$ with one hidden layer of width
    $H=2\max\{1,\lceil ML/(2\eta)\rceil\}+1$ such that
    \[
      \|F-\rho_F\|_{L^\infty([-M,M])}\le\eta,\quad\rho_F(0)=0,\quad
      {\rm Lip}_{[-M,M]}(\rho_F)\le L .
    \]
    ($\rho_F$ is the piecewise linear interpolation of $F$ on a uniform grid of $[-M,M]$,
    constant outside $[-M,M]$; it is $L$-Lipschitz on $\mathbb R$ and bounded by $ML$.) -/)]
theorem exists_reluApprox (hM : 0 ≤ M) {η : ℝ} (hη : 0 < η) {F : C(Icc (-M) M, ℝ)}
    (hF : F ∈ lipClass M L) : ∃ ρ : ShallowReLU (reluWidth M L η), IsReLUApprox L η F ρ := by
  /-- Apply the interpolation lemma (\texttt{lem:tm-relu-interp-approx}) to the clamped
  extension $\overline F$, which is $L$-Lipschitz with $\overline F(0)=0$ and equals $F$ on
  $[-M,M]$. -/
  obtain ⟨ρ, h0, herr, hlip, -, -, -⟩ := ShallowReLU.exists_approx hM hη (extend_zero hF)
    (lipschitzWith_extend hF.2).lipschitzOnWith
  refine ⟨ρ, ⟨h0, hlip.lipschitzOnWith⟩, fun x => ?_⟩
  have h1 := herr x x.property
  rwa [extend_coe] at h1

/-- **Theorem 7.2 (a)** (`eq:F:rho-F-approx`, `eq:F:rho-F-size`): for every `η > 0` there are a
width `H ≤ 3 (1 + M L / η)` and a family of networks `ρ_F : ShallowReLU H`, `F ∈ 𝓕_{M,L}`, with
`‖F - ρ_F‖_{L^∞([-M,M])} ≤ η`, `ρ_F(0) = 0` and `Lip_{[-M,M]}(ρ_F) ≤ L`. -/
@[blueprint "eq:F:rho-F-size"
  (title := /-- ReLU approximation with size bound -/)
  (statement := /-- For any $\eta\in(0,1)$ and every $F\in\mathcal F_{M,L}$, there exists a
    one-dimensional ReLU network $\rho_F$ such that
    \[
      \|F-\rho_F\|_{L^\infty([-M,M])}\le\eta,\quad\rho_F(0)=0,\quad
      {\rm Lip}_{[-M,M]}(\rho_F)\le L,
    \]
    and
    \[
      H(\rho_F)\le C(1+ML\eta^{-1}),
    \]
    where $C>0$ is a universal constant.

    \emph{Formalization.} $M\ge0$ and $\eta>0$ ($\eta<1$ is not needed). The size
    $H(\rho)$ is the width of the hidden layer, $C=3$, and all $\rho_F$ have the same width
    $H=2\max\{1,\lceil ML/(2\eta)\rceil\}+1\le3(1+ML\eta^{-1})$, so that
    $\rho_F\in\mathcal N^{\rm ReLU}_{H,M,L}$ for one $H$. -/)]
theorem thm_torus_implementation_error_a (hM : 0 ≤ M) (L : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ (H : ℕ) (ρF : lipClass M L → ShallowReLU H),
      (H : ℝ) ≤ 3 * (1 + M * L / η) ∧ ∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F) := by
  /-- Take $H=2\max\{1,\lceil ML/(2\eta)\rceil\}+1$ and choose $\rho_F$ for every $F$ by the
  existence statement; the width bound is \texttt{lem:tm-relu-interp-width}. -/
  have hw := ShallowReLU.approx_width_le hM L.coe_nonneg hη
  choose ρF hρF using fun F : lipClass M L => exists_reluApprox (L := L) hM hη F.property
  exact ⟨reluWidth M L η, ρF, hw.1.trans hw.2, hρF⟩

/-! ### (b) The sup error -/

/-- The supremum defining the Fourier truncation error is over a bounded family (by `2M`). -/
@[blueprint "lem:no-fourier-error-basic"
  (title := /-- Basic properties of the Fourier truncation error \eqref{eq:F:a-N-ell-definition} -/)
  (statement := /-- (Boundedness.) For all $G\in\mathcal F_{M,L}$ and $u_0\in U_{0,R}$,
    $\|u^{(\ell)}_{N,G,u_0}-u^{(\ell)}_{G,u_0}\|_{L^\infty(Q_T)}\le2M$: the supremum defining
    $a_N(\ell)$ is finite, and $0\le a_N(\ell)\le2M$. -/)]
theorem bddAbove_fourierError (h : KeyPara R M L T δ)
    (U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)) (ℓ N : ℕ) :
    BddAbove (range fun p : lipClass M L × U₀ =>
      dist (fnoIterate d N h.M_nonneg (extend p.1.val) ℓ p.2.val)
        ((picardSystem d h).iterate p.1 ℓ p.2.val)) := by
  refine ⟨M + M, ?_⟩
  rintro _ ⟨p, rfl⟩
  beta_reduce
  rw [Subtype.dist_eq]
  have h1 := (fnoIterate d N (T := T) h.M_nonneg (extend p.1.val) ℓ p.2.val).norm_le
  have h2 := ((picardSystem d h).iterate p.1 ℓ p.2.val).norm_le
  have h3 := dist_le_norm_add_norm
    (fnoIterate d N (T := T) h.M_nonneg (extend p.1.val) ℓ p.2.val).val
    ((picardSystem d h).iterate p.1 ℓ p.2.val).val
  linarith

@[blueprint "lem:no-fourier-error-basic"
  (statement := /-- (Nonnegativity.) $a_N(\ell)\ge0$. -/)]
theorem fourierError_nonneg (h : KeyPara R M L T δ)
    (U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)) (ℓ N : ℕ) :
    0 ≤ fourierError d h U₀ ℓ N :=
  Real.iSup_nonneg fun _ => dist_nonneg

/-- The truncated and the exact Picard iterates with the same nonlinearity `G ∈ 𝓕_{M,L}` are
within `a_N(ℓ)`, for `u₀ ∈ U₀`. -/
@[blueprint "lem:no-fourier-error-basic"
  (statement := /-- (The bound.) For $G\in\mathcal F_{M,L}$ and $u_0\in U_0$,
    $\|u^{(\ell)}_{N,G,u_0}-u^{(\ell)}_{G,u_0}\|_{L^\infty(Q_T)}\le a_N(\ell)$. -/)]
theorem dist_fnoIterate_iterate_le (h : KeyPara R M L T δ)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (ℓ N : ℕ) (G : lipClass M L)
    {u₀ : InitialData (UnitAddTorus (Fin d)) R} (hu₀ : u₀ ∈ U₀) :
    dist (fnoIterate d N h.M_nonneg (extend G.val) ℓ u₀) ((picardSystem d h).iterate G ℓ u₀) ≤
      fourierError d h U₀ ℓ N :=
  le_ciSup (bddAbove_fourierError d h U₀ ℓ N) (G, ⟨u₀, hu₀⟩)

@[blueprint "lem:no-fourier-error-basic"
  (statement := /-- (Depth $0$.) $a_N(0)=0$. -/)]
theorem fourierError_zero (h : KeyPara R M L T δ)
    (U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)) (N : ℕ) :
    fourierError d h U₀ 0 N = 0 := by
  unfold fourierError
  simp only [fnoIterate_zero, PicardSystem.iterate_zero, picardSystem_base, dist_self]
  exact Real.iSup_const_zero

/-- **Dependence of the exact Picard iterates on the nonlinearity**
(`eq:F:rho-F-picard-error`):
`‖u^{(ℓ)}_{F,u₀} - u^{(ℓ)}_{G,u₀}‖ ≤ (1 - δ^ℓ)/(1 - δ) T ‖F - G‖_{L^∞([-M,M])}`. -/
@[blueprint "eq:F:rho-F-picard-error"
  (title := /-- Dependence of the Picard iterates on the nonlinearity -/)
  (statement := /-- Assume \eqref{key_para}. For $F,G\in\mathcal F_{M,L}$ and
    $u_0\in U_{0,R}$,
    \[
      \left\|u^{(\ell)}_{F,u_0}-u^{(\ell)}_{G,u_0}\right\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}\,T\,\|F-G\|_{L^\infty([-M,M])} .
    \]
    With $G=\rho_F|_{[-M,M]}$ this is
    $\|u^{(\ell)}_{\rho_F,u_0}-u^{(\ell)}_{F,u_0}\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}T\eta$. -/)]
theorem dist_iterate_le (h : KeyPara R M L T δ) (F G : lipClass M L) (ℓ : ℕ)
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) :
    dist ((picardSystem d h).iterate F ℓ u₀) ((picardSystem d h).iterate G ℓ u₀) ≤
      (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * (T * dist F G) := by
  /-- By the Lipschitz dependence of the Picard iterates on the parameter
  (Lemma \ref{lem:no-picard-param-lipschitz}) and
  $d_{\Omega_{\rm eq}}(F,G)\le T\|F-G\|_{L^\infty([-M,M])}$
  (Lemma \ref{lem:d-omega-torus}). -/
  have hc : 0 ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) := (picardSystem d h).geomFactor_nonneg ℓ
  have h1 := lem_picard_param_lipschitz (picardSystem d h) F G ℓ u₀
  have h2 := lem_d_omega_torus d h F G
  have h3 : edist ((picardSystem d h).iterate F ℓ u₀) ((picardSystem d h).iterate G ℓ u₀) ≤
      ENNReal.ofReal ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * (T * dist F G)) := by
    rw [ENNReal.ofReal_mul hc]
    refine h1.trans ?_
    rw [picardSystem_δ]
    gcongr
  exact (edist_le_ofReal (mul_nonneg hc (mul_nonneg h.T_nonneg dist_nonneg))).1 h3

/-- **Theorem 7.2 (b), the inequality** (`eq:F:implementation-sup-error`): if the network `ρ`
approximates `F ∈ 𝓕_{M,L}` within `η`, then for every `u₀ ∈ U₀`
`‖Γ^FNO_{N,ℓ,ρ}(u₀) - 𝒯^{[ℓ]}_{F,u₀}[0]‖_{L^∞(Q_T)} ≤ (1 - δ^ℓ)/(1 - δ) T η + a_N(ℓ)`. -/
@[blueprint "eq:F:implementation-sup-error"
  (title := /-- Sup error of the Picard-type FNO -/)
  (statement := /-- Assume \eqref{key_para}. Let $F\in\mathcal F_{M,L}$ and let the ReLU
    network $\rho_F$ satisfy \eqref{eq:F:rho-F-approx} with $\eta$. Then for all $\ell$, $N$
    and $u_0\in U_0$,
    \[
      \left\|\Gamma^{\rm FNO}_{N,\ell,\rho_F}(u_0)-\mathcal T_{F,u_0}^{[\ell]}[0]
      \right\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell),
    \]
    with the Fourier truncation error $a_N(\ell)$ of \eqref{eq:F:a-N-ell-definition}, which
    does not depend on $\eta$ or on $\rho_F$.

    \emph{Formalization.} $U_0\subset U_{0,R}$ is arbitrary (compactness is used only for
    $a_N(\ell)\to0$), and $\rho_F$ is any network with \eqref{eq:F:rho-F-approx}. -/)]
theorem dist_fno_iterate_le (h : KeyPara R M L T δ)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (ℓ N : ℕ) {H : ℕ} {η : ℝ}
    {F : lipClass M L} {ρ : ShallowReLU H} (hρ : IsReLUApprox L η F.val ρ)
    {u₀ : InitialData (UnitAddTorus (Fin d)) R} (hu₀ : u₀ ∈ U₀) :
    dist (fno d N ℓ h.M_nonneg ρ u₀) ((picardSystem d h).iterate F ℓ u₀) ≤
      (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + fourierError d h U₀ ℓ N := by
  /-- Step 1 (\texttt{eq:F:decomposition}). Let $G:=\rho_F|_{[-M,M]}\in\mathcal F_{M,L}$.
  Since the approximate Picard iteration only uses the values of the nonlinearity on
  $[-M,M]$, $\Gamma^{\rm FNO}_{N,\ell,\rho_F}(u_0)=u^{(\ell)}_{N,G,u_0}$, and
  \[
    \|u^{(\ell)}_{N,\rho_F,u_0}-u^{(\ell)}_{F,u_0}\|
    \le\|u^{(\ell)}_{N,G,u_0}-u^{(\ell)}_{G,u_0}\|+\|u^{(\ell)}_{G,u_0}-u^{(\ell)}_{F,u_0}\| .
  \] -/
  have hM := h.M_nonneg
  have hρc : ρ.eval ∈ nonlinClass M L := hρ.mem
  have hcont := continuousOn_of_mem_nonlinClass hρc
  set G : lipClass M L := ⟨restrictNonlin M ρ.eval, restrictNonlin_mem_lipClass hρc⟩ with hG
  have e1 : fno d N ℓ (T := T) h.M_nonneg ρ u₀ = fnoIterate d N h.M_nonneg (extend G.val) ℓ u₀ :=
    fnoIterate_congr d N h hρc (extend_mem_nonlinClass G.property)
      (fun r hr => (extend_restrictNonlin hcont hr).symm) ℓ u₀
  /-- Step 2. The first term is at most $a_N(\ell)$ by definition. -/
  have h1 := dist_fnoIterate_iterate_le d h ℓ N G hu₀
  /-- Step 3 (\texttt{eq:F:rho-F-picard-error}). $\|G-F\|_{L^\infty([-M,M])}\le\eta$, so the
  second term is at most $\frac{1-\delta^\ell}{1-\delta}T\eta$. -/
  have h0 : (0 : ℝ) ∈ Icc (-M) M := ⟨by linarith, hM⟩
  have hη : 0 ≤ η := (abs_nonneg _).trans (hρ.approx ⟨0, h0⟩)
  have hGF : dist G F ≤ η := by
    rw [Subtype.dist_eq, ContinuousMap.dist_le hη]
    intro x
    rw [hG, restrictNonlin_apply hcont, Real.dist_eq, abs_sub_comm]
    exact hρ.approx x
  have hc : 0 ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) := (picardSystem d h).geomFactor_nonneg ℓ
  have h2 := dist_iterate_le d h G F ℓ u₀
  have h3 : (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * (T * dist G F) ≤
      (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGF h.T_nonneg) hc
  rw [e1]
  have h4 := dist_triangle (fnoIterate d N h.M_nonneg (extend G.val) ℓ u₀)
    ((picardSystem d h).iterate G ℓ u₀) ((picardSystem d h).iterate F ℓ u₀)
  linarith

/-- **Continuity of the composition** (`eq:F:composition-continuity`):
`‖G(f) - G'(f')‖_∞ ≤ ‖G - G'‖_{L^∞([-M,M])} + L ‖f - f'‖_∞` for `G, G' ∈ 𝓕_{M,L}`. -/
@[blueprint "eq:F:composition-continuity"
  (title := /-- Continuity of the composition -/)
  (statement := /-- For $G,G'\in\mathcal F_{M,L}$ and $f,f'\in C(\mathbb T^d)$ with values in
    $[-M,M]$,
    \[
      \|G(f)-G'(f')\|_{L^\infty(\mathbb T^d)}
      \le\|G-G'\|_{L^\infty([-M,M])}+L\|f-f'\|_{L^\infty(\mathbb T^d)} .
    \]
    (In Lean $G$ acts through its clamped extension, and $f,f'$ are arbitrary.) -/)]
theorem norm_superposition_extend_sub_le (G G' : lipClass M L)
    (f f' : C(UnitAddTorus (Fin d), ℝ)) :
    ‖Duhamel.superposition (extend G.val) f - Duhamel.superposition (extend G'.val) f'‖ ≤
      dist G G' + L * ‖f - f'‖ := by
  /-- Pointwise,
  $|\overline G(f(x))-\overline G'(f'(x))|
    \le|\overline G(f(x))-\overline G'(f(x))|+|\overline G'(f(x))-\overline G'(f'(x))|
    \le\|G-G'\|_\infty+L|f(x)-f'(x)|$. -/
  rw [ContinuousMap.norm_le _ (add_nonneg dist_nonneg (mul_nonneg L.coe_nonneg (norm_nonneg _)))]
  intro x
  rw [sub_apply, superposition_extend_apply, superposition_extend_apply,
    Real.norm_eq_abs]
  have h1 := abs_extend_sub_le G.val G'.val (f x)
  have h2 := (lipschitzWith_extend G'.property.2).dist_le_mul (f x) (f' x)
  rw [Real.dist_eq, Real.dist_eq] at h2
  have h3 : |f x - f' x| ≤ ‖f - f'‖ := by
    have := (f - f').norm_coe_le_norm x
    rwa [sub_apply, Real.norm_eq_abs] at this
  have h4 : (L : ℝ) * |f x - f' x| ≤ L * ‖f - f'‖ := mul_le_mul_of_nonneg_left h3 L.coe_nonneg
  have h5 := abs_sub_le (extend G.val (f x)) (extend G'.val (f x)) (extend G'.val (f' x))
  rw [Subtype.dist_eq]
  linarith

/-- The superposition operator of `G ∈ 𝓕_{M,L}` (clamped extension) is `L`-Lipschitz on
`C(𝕋^d)`. -/
@[blueprint "eq:F:composition-continuity"
  (statement := /-- (Lipschitz continuity in $f$.) For $G\in\mathcal F_{M,L}$,
    $\|G(f)-G(f')\|_{L^\infty(\mathbb T^d)}\le L\|f-f'\|_{L^\infty(\mathbb T^d)}$. -/)]
theorem lipschitzWith_superposition_extend (G : lipClass M L) :
    LipschitzWith L fun f : C(UnitAddTorus (Fin d), ℝ) =>
      Duhamel.superposition (extend G.val) f := by
  refine LipschitzWith.of_dist_le_mul fun f f' => ?_
  have h := norm_superposition_extend_sub_le d G G f f'
  rw [dist_self, zero_add] at h
  rw [dist_eq_norm, dist_eq_norm]
  exact h

/-- The nonlinear terms `G(w(τ))`, `G ∈ 𝓕_{M,L}`, `w` in a compact set of `U_M`, `τ ∈ [0, T]`,
form a compact subset of `C(𝕋^d)`. -/
@[blueprint "lem:no-fno-nonlinear-compact"
  (title := /-- Compactness of the nonlinear terms -/)
  (statement := /-- Let $\mathcal C\subset U_M$ be compact. Then
    \[
      \{G(w(\tau)):G\in\mathcal F_{M,L},\ w\in\mathcal C,\ \tau\in[0,T]\}
    \]
    is a compact subset of $C(\mathbb T^d)$: it is the image of the compact set
    $\mathcal F_{M,L}\times\mathcal C\times[0,T]$ under the map
    $(G,w,\tau)\mapsto G(w(\tau))$, which is continuous by
    \eqref{eq:F:composition-continuity} and the joint continuity of the evaluation
    $(w,\tau)\mapsto w(\tau)$. -/)]
theorem isCompact_superposition_image {𝒞 : Set (SolutionSpace (UnitAddTorus (Fin d)) T M)}
    (h𝒞 : IsCompact 𝒞) :
    IsCompact ((fun p : lipClass M L × SolutionSpace (UnitAddTorus (Fin d)) T M × Icc (0 : ℝ) T =>
      Duhamel.superposition (extend p.1.val) (p.2.1.val p.2.2)) '' (univ ×ˢ 𝒞 ×ˢ univ)) := by
  /-- Step 1. By \eqref{eq:F:composition-continuity} the map $(G,f)\mapsto G(f)$ is
  $1$-Lipschitz in $G$ and $L$-Lipschitz in $f$, uniformly, hence continuous on
  $\mathcal F_{M,L}\times C(\mathbb T^d)$ (`LipschitzWith.uncurry`). -/
  have h1 : ∀ f : C(UnitAddTorus (Fin d), ℝ), LipschitzWith 1 fun G : lipClass M L =>
      Duhamel.superposition (extend G.val) f := by
    intro f
    refine LipschitzWith.of_dist_le_mul fun G G' => ?_
    have h := norm_superposition_extend_sub_le d G G' f f
    rw [sub_self, norm_zero, mul_zero, add_zero] at h
    rw [dist_eq_norm, NNReal.coe_one, one_mul]
    exact h
  have h2 : ∀ G : lipClass M L, LipschitzWith L fun f : C(UnitAddTorus (Fin d), ℝ) =>
      Duhamel.superposition (extend G.val) f := lipschitzWith_superposition_extend d
  have h3 : Continuous fun p : lipClass M L × C(UnitAddTorus (Fin d), ℝ) =>
      Duhamel.superposition (extend p.1.val) p.2 := (LipschitzWith.uncurry h1 h2).continuous
  /-- Step 2. The evaluation $(w,\tau)\mapsto w(\tau)$ is continuous from $U_M\times[0,T]$
  to $C(\mathbb T^d)$ (`ContinuousEval.continuous\_eval`), so
  $(G,w,\tau)\mapsto G(w(\tau))$ is continuous. -/
  have h4 : Continuous fun p : lipClass M L × SolutionSpace (UnitAddTorus (Fin d)) T M ×
      Icc (0 : ℝ) T => (p.1, p.2.1.val p.2.2) :=
    continuous_fst.prodMk (ContinuousEval.continuous_eval.comp
      ((continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))
  /-- Step 3. $\mathcal F_{M,L}$ and $[0,T]$ are compact spaces, so
  $\mathcal F_{M,L}\times\mathcal C\times[0,T]$ is compact, and so is its continuous
  image. -/
  exact (isCompact_univ.prod (h𝒞.prod isCompact_univ)).image (h3.comp h4)

/-- **Consistency of the Fourier truncation on compact families**: on compact sets of initial
data and of states, the approximate Picard map with nonlinearity `G` converges to the exact
Picard map, uniformly in `G ∈ 𝓕_{M,L}` (the terms `α_N + β_{N,j}` of the paper). -/
@[blueprint "lem:no-fno-consistency"
  (title := /-- Consistency of the Fourier truncation -/)
  (statement := /-- Assume \eqref{key_para}. Let $U_0\subset U_{0,R}$ and
    $\mathcal C\subset U_M$ be compact. Then
    \[
      \sup_{G\in\mathcal F_{M,L}}\sup_{u_0\in U_0}\sup_{w\in\mathcal C}
      \left\|\mathcal T^N_{G,u_0}[w]-\mathcal T_{G,u_0}[w]\right\|_{L^\infty(Q_T)}\to0
      \qquad(N\to\infty).
    \]
    In the paper this is $\alpha_N+\beta_{N,j}\to0$ with
    $\alpha_N:=\sup_{u_0\in U_0}\sup_{0\le t\le T}\|(P_N-I)e^{t\Delta}u_0\|_\infty$ and
    $\beta_{N,j}:=T\sup\|(P_N-I)e^{s\Delta}G(u^{(j)}_{G,u_0}(\tau))\|_\infty$, for
    $\mathcal C=\{u^{(j)}_{G,u_0}\}$. -/)]
theorem eventually_dist_approxPicardMap_picardMap_le (h : KeyPara R M L T δ)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsCompact U₀)
    {𝒞 : Set (SolutionSpace (UnitAddTorus (Fin d)) T M)} (h𝒞 : IsCompact 𝒞) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ G : lipClass M L, ∀ u₀ ∈ U₀, ∀ w ∈ 𝒞,
      dist (approxPicardMap d N (extend G.val) u₀ w) (picardMap d G.val u₀ w) ≤ ε := by
  /-- Step 1 (compact families). Let $\mathcal K_1:=U_0\subset C(\mathbb T^d)$ (compact) and
  let $\mathcal K_2$ be the compact set of the nonlinear terms $G(w(\tau))$
  (Lemma \ref{lem:no-fno-nonlinear-compact}). By Lemma \ref{lem:no-truncated-heat-uniform}
  with $\varepsilon':=\varepsilon/(2(T+1))$, for $N$ large
  $\|(P_N-I)e^{s\Delta}f\|_\infty\le\varepsilon'$ for all $f\in\mathcal K_1\cup\mathcal K_2$ and
  $s\in[0,T]$. -/
  have hT := h.T_nonneg
  have hK₁ : IsCompact (Subtype.val '' U₀ : Set C(UnitAddTorus (Fin d), ℝ)) :=
    hU₀.image continuous_subtypeVal
  have hK₂ := isCompact_superposition_image (L := L) d h𝒞
  have hε' : 0 < ε / (2 * (T + 1)) := by positivity
  filter_upwards [eventually_norm_truncatedHeatSemigroup_sub_le d (hK₁.union hK₂) T hε']
    with N hN G u₀ hu₀ w hw
  rw [Subtype.dist_eq, ContinuousMap.dist_le hε.le]
  intro t
  have ht : (t : ℝ) ∈ Icc (0 : ℝ) T := t.property
  set g : ℝ → C(UnitAddTorus (Fin d), ℝ) :=
    fun τ => Duhamel.superposition (extend G.val) (IccExtend hT w.val τ) with hg
  have hgK : ∀ τ, g τ ∈ Subtype.val '' U₀ ∪
      (fun p : lipClass M L × SolutionSpace (UnitAddTorus (Fin d)) T M × Icc (0 : ℝ) T =>
        Duhamel.superposition (extend p.1.val) (p.2.1.val p.2.2)) '' (univ ×ˢ 𝒞 ×ˢ univ) :=
    fun τ => Or.inr ⟨(G, w, projIcc 0 T hT τ), ⟨mem_univ _, hw, mem_univ _⟩, rfl⟩
  have hgc : Continuous g :=
    (lipschitzWith_superposition_extend d G).continuous.comp w.val.continuous.Icc_extend'
  /-- Step 2 (Duhamel forms). By Lemma \ref{lem:no-fno-duhamel-form} and
  Lemma \ref{lem:no-torus-picard-map-apply}, for $t\in[0,T]$,
  \[
    \mathcal T^N_{G,u_0}[w](t)-\mathcal T_{G,u_0}[w](t)
    =(P_N-I)e^{t\Delta}u_0+\int_0^t(P_N-I)e^{(t-\tau)\Delta}G(w(\tau))\,d\tau ;
  \]
  both integrands are continuous in $\tau$, hence interval integrable. -/
  have eA := approxPicardMap_apply d N h (extend_mem_nonlinClass G.property) u₀ w t
  have eB := picardMap_apply d h G.property u₀ w t
  rw [dist_eq_norm, eA, eB]
  change ‖(truncatedHeatSemigroup d N t u₀.val +
      ∫ τ in (0 : ℝ)..t, truncatedHeatSemigroup d N (t - τ) (g τ)) -
    (UnitAddTorus.heatSemigroup (Fin d) t u₀.val +
      ∫ τ in (0 : ℝ)..t, UnitAddTorus.heatSemigroup (Fin d) (t - τ) (g τ))‖ ≤ ε
  have hi1 : IntervalIntegrable (fun τ => truncatedHeatSemigroup d N (t - τ) (g τ)) volume 0 t :=
    ((Duhamel.continuousOn_duhamel_integrand
      (isBoundedStronglyContinuous_truncatedHeatSemigroup d N T) hgc.continuousOn ht).mono
      (uIcc_of_le ht.1).subset).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun τ => UnitAddTorus.heatSemigroup (Fin d) (t - τ) (g τ)) volume 0 t :=
    ((Duhamel.continuousOn_duhamel_integrand
      (isBoundedStronglyContinuous_heatSemigroup d T) hgc.continuousOn ht).mono
      (uIcc_of_le ht.1).subset).intervalIntegrable
  have e1 : (truncatedHeatSemigroup d N t u₀.val +
        ∫ τ in (0 : ℝ)..t, truncatedHeatSemigroup d N (t - τ) (g τ)) -
      (UnitAddTorus.heatSemigroup (Fin d) t u₀.val +
        ∫ τ in (0 : ℝ)..t, UnitAddTorus.heatSemigroup (Fin d) (t - τ) (g τ)) =
      (truncatedHeatSemigroup d N t u₀.val - UnitAddTorus.heatSemigroup (Fin d) t u₀.val) +
        ∫ τ in (0 : ℝ)..t, (truncatedHeatSemigroup d N (t - τ) (g τ) -
          UnitAddTorus.heatSemigroup (Fin d) (t - τ) (g τ)) := by
    rw [intervalIntegral.integral_sub hi1 hi2]
    abel
  rw [e1]
  /-- Step 3 (estimate). The first term is at most $\varepsilon'$ and the integral is at most
  $t\varepsilon'\le T\varepsilon'$
  (`intervalIntegral.norm\_integral\_le\_of\_norm\_le\_const`), so the sum is at most
  $(T+1)\varepsilon'=\varepsilon/2$; take the supremum over $t\in[0,T]$. -/
  have b1 : ‖truncatedHeatSemigroup d N t u₀.val - UnitAddTorus.heatSemigroup (Fin d) t u₀.val‖ ≤
      ε / (2 * (T + 1)) := hN _ (Or.inl ⟨u₀, hu₀, rfl⟩) t ht
  have b2 : ‖∫ τ in (0 : ℝ)..t, (truncatedHeatSemigroup d N (t - τ) (g τ) -
      UnitAddTorus.heatSemigroup (Fin d) (t - τ) (g τ))‖ ≤ ε / (2 * (T + 1)) * |(t : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => by
      rw [uIoc_of_le ht.1] at hτ
      exact hN _ (hgK τ) (t - τ) ⟨sub_nonneg.2 hτ.2, by linarith [hτ.1, ht.2]⟩
  rw [sub_zero, abs_of_nonneg ht.1] at b2
  have b3 : ε / (2 * (T + 1)) * (t : ℝ) ≤ ε / (2 * (T + 1)) * T :=
    mul_le_mul_of_nonneg_left ht.2 hε'.le
  have b4 : ε / (2 * (T + 1)) + ε / (2 * (T + 1)) * T = ε / 2 := by
    field_simp
    ring
  have b5 := norm_add_le
    (truncatedHeatSemigroup d N t u₀.val - UnitAddTorus.heatSemigroup (Fin d) t u₀.val)
    (∫ τ in (0 : ℝ)..t, (truncatedHeatSemigroup d N (t - τ) (g τ) -
      UnitAddTorus.heatSemigroup (Fin d) (t - τ) (g τ)))
  linarith

/-- **Theorem 7.2 (b), convergence** (`eq:F:fourier-error-recursion`,
`eq:F:a-N-ell-definition`): for a compact set `U₀` of initial data and fixed `ℓ`, the Fourier
truncation error `a_N(ℓ)` tends to `0` as `N → ∞`. -/
@[blueprint "eq:F:fourier-error-recursion"
  (title := /-- The Fourier truncation error tends to zero -/)
  (statement := /-- Assume \eqref{key_para} and let $U_0\subset U_{0,R}$ be compact in
    $C(\mathbb T^d)$. With
    $d_{N,j}:=\sup_{G\in\mathcal F_{M,L}}\sup_{u_0\in U_0}
      \|u^{(j)}_{N,G,u_0}-u^{(j)}_{G,u_0}\|_{L^\infty(Q_T)}$,
    \[
      d_{N,0}=0,\qquad d_{N,j+1}\le\delta\,d_{N,j}+\alpha_N+\beta_{N,j},
    \]
    hence $d_{N,\ell}\le\sum_{j=0}^{\ell-1}\delta^{\ell-1-j}(\alpha_N+\beta_{N,j})\to0$ as
    $N\to\infty$ for each fixed $\ell$: $a_N(\ell)\to0$. -/)]
theorem tendsto_fourierError (h : KeyPara R M L T δ)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsCompact U₀) (ℓ : ℕ) :
    Tendsto (fun N : ℕ => fourierError d h U₀ ℓ N) atTop (𝓝 0) := by
  /-- Step 1. Induction on $\ell$; $a_N(0)=0$. -/
  induction ℓ with
  | zero =>
    simp only [fourierError_zero]
    exact tendsto_const_nhds
  | succ ℓ ih =>
    rw [Metric.tendsto_atTop]
    intro ε hε
    /-- Step 2. Let $\mathcal C_\ell:=\{u^{(\ell)}_{G,u_0}:G\in\mathcal F_{M,L},
    u_0\in U_0\}$, a compact subset of $U_M$ (Lemma \ref{lem:no-torus-iterate-compact}). By
    the consistency lemma (Lemma \ref{lem:no-fno-consistency}) and the induction hypothesis,
    for $N$ large
    $\sup_{G,u_0}\sup_{w\in\mathcal C_\ell}\|\mathcal T^N_{G,u_0}[w]-\mathcal T_{G,u_0}[w]\|
      \le\varepsilon/4$ and $a_N(\ell)<\varepsilon/4$. -/
    have h𝒞 := isCompact_image_iterate d h ℓ hU₀
    have h1 := eventually_dist_approxPicardMap_picardMap_le d h hU₀ h𝒞 (ε := ε / 4)
      (by positivity)
    have h2 : ∀ᶠ N in atTop, fourierError d h U₀ ℓ N < ε / 4 :=
      ih.eventually_lt_const (by positivity)
    obtain ⟨N₀, hN₀⟩ := (h1.and h2).exists_forall_of_atTop
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨hcons, herr⟩ := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (fourierError_nonneg d h U₀ (ℓ + 1) N)]
    have hδ : (δ : ℝ) ≤ 1 := by exact_mod_cast h.δ_lt_one.le
    have hδ0 : (0 : ℝ) ≤ δ := δ.coe_nonneg
    have ha0 := fourierError_nonneg d h U₀ ℓ N
    /-- Step 3. For $G\in\mathcal F_{M,L}$ and $u_0\in U_0$, by the triangle inequality and
    the $\delta$-contractivity of $\mathcal T^N_{G,u_0}$ (\eqref{eq:F:approx-picard-con}),
    \[
      \|u^{(\ell+1)}_{N,G,u_0}-u^{(\ell+1)}_{G,u_0}\|
      \le\|\mathcal T^N_{G,u_0}[u^{(\ell)}_{N,G,u_0}]
          -\mathcal T^N_{G,u_0}[u^{(\ell)}_{G,u_0}]\|
        +\|\mathcal T^N_{G,u_0}[u^{(\ell)}_{G,u_0}]-\mathcal T_{G,u_0}[u^{(\ell)}_{G,u_0}]\|
      \le\delta\,a_N(\ell)+\varepsilon/4 ,
    \]
    which is the recursion $d_{N,\ell+1}\le\delta d_{N,\ell}+\alpha_N+\beta_{N,\ell}$ of the
    paper. Hence $a_N(\ell+1)\le\varepsilon/4+\varepsilon/4<\varepsilon$. -/
    have hle : fourierError d h U₀ (ℓ + 1) N ≤ ε / 4 + ε / 4 := by
      refine Real.iSup_le (fun p => ?_) (by positivity)
      obtain ⟨G, u₀, hu₀⟩ := p
      have hG := extend_mem_nonlinClass G.property
      have e1 := dist_approxPicardMap_le d N h hG u₀
        (fnoIterate d N h.M_nonneg (extend G.val) ℓ u₀) ((picardSystem d h).iterate G ℓ u₀)
      have e2 := hcons G u₀ hu₀ ((picardSystem d h).iterate G ℓ u₀)
        ⟨(G, u₀), ⟨mem_univ _, hu₀⟩, rfl⟩
      have e3 := dist_fnoIterate_iterate_le d h ℓ N G hu₀
      have e4 := dist_triangle
        (approxPicardMap d N (extend G.val) u₀ (fnoIterate d N h.M_nonneg (extend G.val) ℓ u₀))
        (approxPicardMap d N (extend G.val) u₀ ((picardSystem d h).iterate G ℓ u₀))
        (picardMap d G.val u₀ ((picardSystem d h).iterate G ℓ u₀))
      have e5 : (δ : ℝ) * dist (fnoIterate d N h.M_nonneg (extend G.val) ℓ u₀)
          ((picardSystem d h).iterate G ℓ u₀) ≤ 1 * (ε / 4) :=
        mul_le_mul hδ (e3.trans herr.le) dist_nonneg zero_le_one
      change dist (fnoIterate d N h.M_nonneg (extend G.val) (ℓ + 1) u₀)
        ((picardSystem d h).iterate G (ℓ + 1) u₀) ≤ ε / 4 + ε / 4
      rw [fnoIterate_succ, iterate_succ]
      linarith
    linarith

/-- **Theorem 7.2 (b)** (`eq:F:implementation-sup-error`): for a compact `U₀` and fixed `ℓ`
there is a sequence `a_N(ℓ) → 0`, independent of `η` and of the networks, such that
`‖Γ^FNO_{N,ℓ,ρ}(u₀) - 𝒯^{[ℓ]}_{F,u₀}[0]‖ ≤ (1 - δ^ℓ)/(1 - δ) T η + a_N(ℓ)` for all `N`, all
`η`, all `F ∈ 𝓕_{M,L}`, all networks `ρ` approximating `F` within `η`, and all `u₀ ∈ U₀`. -/
@[blueprint "eq:F:implementation-sup-error"
  (statement := /-- (Part (b) of Theorem \ref{thm:F:implementation-error-restated}.) Assume
    \eqref{key_para} and let $U_0\subset U_{0,R}$ be compact. For each fixed
    $\ell\in\mathbb N$, there exists a sequence $a_N(\ell)\to0$ as $N\to\infty$ such that
    \[
      \sup_{F\in\mathcal F_{M,L}}\sup_{u_0\in U_0}
      \left\|\Gamma^{\rm FNO}_{N,\ell,\rho_F}(u_0)-\mathcal T_{F,u_0}^{[\ell]}[0]
      \right\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell)
    \]
    for every $\eta$ and every choice of networks $\rho_F$ with \eqref{eq:F:rho-F-approx}.
    Here, the Fourier truncation error $a_N(\ell)$ can be chosen independently of $\eta$. -/)]
theorem thm_torus_implementation_error_b (h : KeyPara R M L T δ)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsCompact U₀) (ℓ : ℕ) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      ∀ (N H : ℕ) (η : ℝ) (F : lipClass M L) (ρ : ShallowReLU H),
        IsReLUApprox L η F.val ρ → ∀ u₀ ∈ U₀,
          dist (fno d N ℓ h.M_nonneg ρ u₀) ((picardSystem d h).iterate F ℓ u₀) ≤
            (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a N :=
  ⟨fun N => fourierError d h U₀ ℓ N, tendsto_fourierError d h hU₀ ℓ,
    fun N _ _ _ _ hρ _ hu₀ => dist_fno_iterate_le d h ℓ N hρ hu₀⟩

/-! ### (c) The implementation error -/

/-- Pointwise form of (b): the embedded predictor and the Picard model differ by at most
`(1 - δ^ℓ)/(1 - δ) T η + a_N(ℓ)` on `U₀ × Q_T`. -/
@[blueprint "eq:F:implementation-sup-error"
  (statement := /-- (Pointwise form.) For $F\in\mathcal F_{M,L}$, $u_0\in U_0$ and
    $z\in Q_T$,
    $|\Gamma^{\rm FNO}_{N,\ell,\rho_F}(u_0)(z)-b_{F,\ell}(u_0,z)|
      \le\frac{1-\delta^\ell}{1-\delta}T\eta+a_N(\ell)$. -/)]
theorem abs_fnoEmbed_sub_b_le (h : KeyPara R M L T δ)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (ℓ N : ℕ) {H : ℕ} {η : ℝ}
    {ρF : lipClass M L → ShallowReLU H} (hρF : ∀ F, IsReLUApprox L η F.val (ρF F))
    (F : lipClass M L) {u₀ : InitialData (UnitAddTorus (Fin d)) R} (hu₀ : u₀ ∈ U₀)
    (z : QuerySpace (UnitAddTorus (Fin d)) T) :
    |fnoEmbed d N ℓ h.M_nonneg ρF F u₀ z - (picardSystem d h).b F ℓ u₀ z| ≤
      (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + fourierError d h U₀ ℓ N := by
  have h1 := SolutionSpace.dist_eval_le (fno d N ℓ h.M_nonneg (ρF F) u₀)
    ((picardSystem d h).iterate F ℓ u₀) z
  rw [Real.dist_eq] at h1
  exact h1.trans (dist_fno_iterate_le d h ℓ N (hρF F) hu₀)

/-- **Theorem 7.2 (c)** (`eq:F:fno-implementation-error`): if the law `ν` of the initial data
is concentrated on `U₀`, the implementation error of `embed_{N,η}` is at most
`4 M ((1 - δ^ℓ)/(1 - δ) T η + a_N(ℓ))`. -/
@[blueprint "eq:F:fno-implementation-error"
  (title := /-- Implementation error of the Picard-type FNO -/)
  (statement := /-- Consequently, if we fix one representative $F$ for each predictor and
    define
    \[
      \operatorname{embed}_{N,\eta}\bigl(b_{F,\ell}\bigr):=\Gamma^{\rm FNO}_{N,\ell,\rho_F},
      \quad
      b_{F,\ell}(u_0,z):=\left(\mathcal T_{F,u_0}^{[\ell]}[0]\right)(z),
    \]
    then the implementation error
    \[
      \varepsilon_{\rm imp}^{\rm FNO}(N,\ell,\eta)
      :=\sup_{b\in\mathcal B_\ell^{\Omega_{\rm eq}}}
      \left|L[\operatorname{embed}_{N,\eta}(b)]-L[b]\right|
    \]
    satisfies
    \[
      \varepsilon_{\rm imp}^{\rm FNO}(N,\ell,\eta)
      \le\sup_{F\in\mathcal F_{M,L}}
      \left|L\!\left[\Gamma^{\rm FNO}_{N,\ell,\rho_F}\right]-L[b_{F,\ell}]\right|
      \le4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell)\right\}.
    \]

    \emph{Formalization.} The statement is the second inequality: the embedding is the family
    $F\mapsto\Gamma^{\rm FNO}_{N,\ell,\rho_F}$ indexed by all $F\in\mathcal F_{M,L}$ and the
    implementation error is the supremum over all $F$, which is at least the supremum over
    the predictors for every choice of representatives (the first inequality).
    $\Pi=\nu$ is a probability measure on $U_{0,R}$ with
    $\nu(U_{0,R}\setminus U_0)=0$, $\mu$ is a probability measure on $Q_T$, and the risk is
    taken with respect to any jointly measurable target $g$ with values in $[-M,M]$ (in the
    paper $g=\mathcal G_{F_\ast}$). -/)]
theorem implError_fno_le (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hν : ν U₀ᶜ = 0)
    {g : InitialData (UnitAddTorus (Fin d)) R → QuerySpace (UnitAddTorus (Fin d)) T → ℝ}
    (hg : ∀ u₀ z, |g u₀ z| ≤ M) (hg_meas : Measurable (Function.uncurry g)) (ℓ N : ℕ) {H : ℕ}
    {η : ℝ} {ρF : lipClass M L → ShallowReLU H} (hρF : ∀ F, IsReLUApprox L η F.val (ρF F)) :
    implError ν μ g (fun F : lipClass M L => (picardSystem d h).b F ℓ)
        (fnoEmbed d N ℓ h.M_nonneg ρF) ≤
      4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + fourierError d h U₀ ℓ N) := by
  /-- For every $F$, the two predictors are $[-M,M]$-valued, jointly measurable, and differ
  by at most $\frac{1-\delta^\ell}{1-\delta}T\eta+a_N(\ell)$ on $U_0\times Q_T$, which
  carries $\nu\otimes\mu$; since $|a^2-b^2|\le4M|a-b|$ for the squared losses, the risks
  differ by at most $4M$ times this bound (Lemma \ref{lem:no-risk-ae-lipschitz}). Take the
  supremum over $F$. -/
  refine ciSup_le fun F => ?_
  exact abs_risk_sub_le_of_ae ν μ h.M_nonneg hg
    (fun u₀ z => abs_fnoPredictor_le d N ℓ h.M_nonneg (ρF F) u₀ z)
    (fun u₀ z => (picardSystem d h).abs_eval_le _ z) hg_meas
    (measurable_uncurry_fnoPredictor d N ℓ h (hρF F).mem) (measurable_uncurry_b d h F ℓ) hν
    (fun u₀ hu₀ z => abs_fnoEmbed_sub_b_le d h ℓ N hρF F hu₀ z)

/-! ### Theorem 7.2 as restated in Appendix F.3 -/

/-- **Theorem 7.2 (implementation error for the Picard-type FNO), in the form restated in
Appendix F.3** (`thm:F:implementation-error-restated`; the rate of
`thm:torus-implementation-error` is not part of this statement). Let `U₀ ⊂ U_{0,R}`
be compact and assume `key_para`. For each fixed `ℓ` there is a sequence `a_N(ℓ) → 0` such
that for every `η > 0` there are a width `H ≤ 3 (1 + M L / η)` and ReLU networks
`ρ_F : ShallowReLU H`, `F ∈ 𝓕_{M,L}`, with (a) `‖F - ρ_F‖_{L^∞([-M,M])} ≤ η`, `ρ_F(0) = 0`,
`Lip_{[-M,M]}(ρ_F) ≤ L`; (b) the sup error bound; (c) the bound of the implementation error for
every law `ν` concentrated on `U₀` and every target `𝒢_{F_*}`. -/
@[blueprint "thm:F:implementation-error-restated"
  (title := /-- Implementation error for the Picard-type FNO (restated) -/)
  (statement := /-- Let $s_0>d/2$ and let
    $U_0=\{u_0\in H^{s_0}(\mathbb T^d):\|u_0\|_{H^{s_0}}\le R_0\}\subset U_{0,R}$. Assume
    \eqref{key_para}. Then, for any $\eta\in(0,1)$ and every $F\in\mathcal F_{M,L}$, there
    exists a one-dimensional ReLU network $\rho_F$ such that
    \[
      \|F-\rho_F\|_{L^\infty([-M,M])}\le\eta,\quad\rho_F(0)=0,\quad
      {\rm Lip}_{[-M,M]}(\rho_F)\le L,
    \]
    and
    \[
      H(\rho_F)\le C(1+ML\eta^{-1}),
    \]
    where $C>0$ is a universal constant. Moreover, for each fixed $\ell\in\mathbb N$, there
    exists a sequence $a_N(\ell)\to0$ as $N\to\infty$ such that
    \[
      \sup_{F\in\mathcal F_{M,L}}\sup_{u_0\in U_0}
      \left\|\Gamma^{\rm FNO}_{N,\ell,\rho_F}(u_0)-\mathcal T_{F,u_0}^{[\ell]}[0]
      \right\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell).
    \]
    Here, the Fourier truncation error $a_N(\ell)$ can be chosen independently of $\eta$.
    Consequently, if we fix one representative $F$ for each predictor as in
    Theorem \ref{thm:torus-implementation-error} and define
    $\operatorname{embed}_{N,\eta}\bigl(b_{F,\ell}\bigr):=\Gamma^{\rm FNO}_{N,\ell,\rho_F}$,
    $b_{F,\ell}(u_0,z):=\bigl(\mathcal T_{F,u_0}^{[\ell]}[0]\bigr)(z)$, then the
    implementation error
    $\varepsilon_{\rm imp}^{\rm FNO}(N,\ell,\eta)
      :=\sup_{b\in\mathcal B_\ell^{\Omega_{\rm eq}}}
      \bigl|L[\operatorname{embed}_{N,\eta}(b)]-L[b]\bigr|$
    satisfies
    \[
      \varepsilon_{\rm imp}^{\rm FNO}(N,\ell,\eta)
      \le\sup_{F\in\mathcal F_{M,L}}
      \left|L\!\left[\Gamma^{\rm FNO}_{N,\ell,\rho_F}\right]-L[b_{F,\ell}]\right|
      \le4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell)\right\}.
    \]

    \emph{Formalization.} This is the statement of Theorem 7.2 of the paper without the
    rate $a_N(\ell)\le C_\gamma N^{-\gamma}$, which is the subject of
    Theorem \ref{thm:torus-implementation-error}. $U_0$ is any compact subset of $U_{0,R}$
    (the Sobolev ball of the paper is one: \texttt{Torus.sobolevData},
    \texttt{Torus.isCompact\_sobolevData});
    $\eta>0$; the size is the width of one hidden layer and $C=3$, with one width $H$ for all
    $F$; $a_N(\ell)$ is the supremum \eqref{eq:F:a-N-ell-definition}, chosen before $\eta$;
    the embedding is indexed by all $F\in\mathcal F_{M,L}$ and the bounded quantity is the
    supremum over all $F$ (the middle term of the last display), so no representative is
    chosen; the law $\nu$ of the initial data is any probability measure on $U_{0,R}$ with
    $\nu(U_{0,R}\setminus U_0)=0$, and the target of the risk is
    $\mathcal G_{F_\ast}$, $F_\ast\in\mathcal F_{M,L}$. -/)]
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
              4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a N) := by
  /-- Step 1. Take $a_N(\ell)$ as in \eqref{eq:F:a-N-ell-definition}; it tends to $0$ since
  $U_0$ is compact. -/
  refine ⟨fun N => fourierError d h U₀ ℓ N, tendsto_fourierError d h hU₀ ℓ, fun η hη => ?_⟩
  /-- Step 2. Part (a) gives the width $H$ and the networks $\rho_F$. -/
  obtain ⟨H, ρF, hH, hρF⟩ := thm_torus_implementation_error_a h.M_nonneg L hη
  refine ⟨H, ρF, hH, hρF, fun N F u₀ hu₀ => dist_fno_iterate_le d h ℓ N (hρF F) hu₀, ?_⟩
  /-- Step 3. Part (c) for the target $\mathcal G_{F_\ast}$, which is $[-M,M]$-valued and
  jointly measurable. -/
  intro N ν _ μ _ hν Fstar
  exact implError_fno_le d h ν μ hν (fun u₀ z => (picardSystem d h).abs_eval_le _ z)
    (measurable_uncurry_solutionEval d h Fstar) ℓ N hρF

end Torus

end NeuralOperator
