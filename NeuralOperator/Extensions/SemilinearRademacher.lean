import NeuralOperator.Torus.Rademacher

/-!
# Extension of Lemma 7.3: the Rademacher bound for a general semilinear class

The paper proves the bound of the empirical Rademacher complexity of the truncated Picard
class, Lemma 7.3 (`lem:rademacher-torus`, Appendix F.3), for one example: the heat equation
`∂ₜ u - Δ u = F(u)` on the torus `𝕋^d` with `F` in the one-dimensional Lipschitz class
`𝓕_{M,L}` (`Torus.lem_rademacher_torus`). This module proves the same bound, with the same
constant, without the torus and without the heat semigroup: for every abstract Picard system
indexed by `𝓕_{M,L}` whose equation metric is controlled by the sup distance of the
nonlinearities, and in particular for every semilinear equation on `C(X)`, `X` compact, whose
linear part is a bounded strongly continuous family of operators.

## Statements

* **Abstract form** (`empRademacher_lipClass_le`, `thm:ext-rademacher-abstract`). For *any*
  abstract Picard system `P` (Assumption 3.1, on arbitrary spaces `V`, `U`, `Z`) whose
  equations are indexed by `𝓕_{M,L}`, whose values lie in `[-M, M]` and whose equation metric
  satisfies `d_Ω(F, G) ≤ A ‖F - G‖_{L^∞([-M,M])}`,
  `R̂ ≤ 24 √(12 log 3) · M √(L A (1 - δ^ℓ) / ((1 - δ) n))`.
* **Semilinear form** (`thm_semilinear_rademacher`, `thm:ext-rademacher`). For the semilinear
  equation
  `u(t) = S₀(t) u₀ + ∫₀ᵗ S₀(t - τ) F(u(τ)) dτ` on `C(X)`, `X` compact, with a *fixed* family
  `S₀` of bounded operators that is bounded by `C` and strongly continuous on `[0, T]`
  (`Duhamel.IsBoundedStronglyContinuous S₀ T C`; no semigroup law, no smoothing) and
  `F ∈ 𝓕_{M,L}`, under the small-time conditions with the constant `C`
  (`SmallTime C R M L T δ`: `C R + C T L M ≤ M`, `C T L ≤ δ < 1`), one has `A = T C`, hence
  `R̂ ≤ 24 √(12 log 3) · M √(C L T (1 - δ^ℓ) / ((1 - δ) n))`:
  the constant `C` enters as `√C`. Lemma 7.3 is the case `X = 𝕋^d`, `S₀ = e^{tΔ}`, `C = 1`.
* **Consequences** (`thm_semilinear_rademacher_uniform`, `thm_semilinear_rademacher_delta`).
  The bound is
  uniform in the truncation level `ℓ`, and since `C L T ≤ δ` it is at most
  `24 √(12 log 3) · M √(δ (1 - δ^ℓ) / ((1 - δ) n))`: it depends on the equation class only
  through `M` and `δ`.
* **The parameter space** `(Ω_eq, d_Ω)` is compact and separable in this generality
  (`compactSpace_param`, `separableSpace_param`).
* **Lemma 7.3 as a special case** (`lem_rademacher_torus_of_general`). The statement of
  `Torus.lem_rademacher_torus` is derived from `thm_semilinear_rademacher` with `S₀ =` the heat
  semigroup and `C = 1`; `smallTime_one_iff` says that `SmallTime 1` is `Torus.KeyPara`
  (`key_para`).

The nonlinearity `F ∈ 𝓕_{M,L} ⊂ C([-M, M])` acts through its clamped extension `Torus.extend`
(a general definition, despite its namespace), as in the torus modules.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace NeuralOperator

namespace Extensions

/-! ### The small-time conditions with a constant `C` -/

/-- The small-time conditions with the constant `C` of the linear part:
`C R + C T L M ≤ M` and `C T L ≤ δ < 1`, for `R, T ≥ 0`. For `C = 1` this is `Torus.KeyPara`
(`key_para`). -/
@[blueprint "def:ext-small-time"
  (title := /-- Small-time conditions with the constant of the linear part -/)
  (statement := /-- Let $C,L,\delta\ge0$ and $R,M,T\in\mathbb R$. The parameters satisfy the
    small-time conditions with the constant $C$ if $R\ge0$, $T\ge0$ and
    \[
      CR+C\,T\,L\,M\le M,\qquad C\,T\,L\le\delta<1 .
    \]
    Here $C$ is a bound of the linear part, $\|S_0(t)\|\le C$ for $0\le t\le T$. For $C=1$
    this is the parameter condition \eqref{key_para} of the torus. -/)]
structure SmallTime (C : ℝ≥0) (R M : ℝ) (L : ℝ≥0) (T : ℝ) (δ : ℝ≥0) : Prop where
  /-- `0 ≤ R`. -/
  R_nonneg : 0 ≤ R
  /-- `0 ≤ T`. -/
  T_nonneg : 0 ≤ T
  /-- `C R + C T L M ≤ M`. -/
  self_map : C * R + C * T * L * M ≤ M
  /-- `C T L ≤ δ`. -/
  contraction : C * T * L ≤ δ
  /-- `δ < 1`. -/
  δ_lt_one : δ < 1

namespace SmallTime

variable {C C' : ℝ≥0} {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-- The small-time conditions imply `0 ≤ M`. -/
@[blueprint "lem:ext-small-time-radius"
  (statement := /-- The small-time conditions with the constant $C$ imply $M\ge0$. -/)]
theorem M_nonneg (h : SmallTime C R M L T δ) : 0 ≤ M := by
  /-- If $M<0$, then $(1-CTL)M<0$ because $CTL\le\delta<1$, while
  $(1-CTL)M\ge CR\ge0$ by the first condition. -/
  have h1 := h.R_nonneg
  have h2 := h.self_map
  have h3 := h.contraction
  have h4 : (δ : ℝ) < 1 := by exact_mod_cast h.δ_lt_one
  have h5 : (0 : ℝ) ≤ C * R := mul_nonneg C.coe_nonneg h1
  by_contra hM
  rw [not_le] at hM
  have h6 : (1 - (C : ℝ) * T * L) * M < 0 := mul_neg_of_pos_of_neg (by linarith) hM
  nlinarith

/-- The small-time conditions are monotone in the constant: a smaller bound of the linear part
satisfies them as well. -/
@[blueprint "lem:ext-small-time-mono"
  (statement := /-- If the small-time conditions hold with the constant $C$ and
    $C'\le C$, they hold with the constant $C'$. -/)]
theorem mono (h : SmallTime C R M L T δ) (hC : C' ≤ C) : SmallTime C' R M L T δ where
  R_nonneg := h.R_nonneg
  T_nonneg := h.T_nonneg
  self_map := by
    have hC' : (C' : ℝ) ≤ C := by exact_mod_cast hC
    have h1 : (C' : ℝ) * R ≤ C * R := mul_le_mul_of_nonneg_right hC' h.R_nonneg
    have h2 : (0 : ℝ) ≤ T * L * M :=
      mul_nonneg (mul_nonneg h.T_nonneg L.coe_nonneg) h.M_nonneg
    have h3 : (C' : ℝ) * (T * L * M) ≤ C * (T * L * M) := mul_le_mul_of_nonneg_right hC' h2
    have h4 := h.self_map
    linarith
  contraction := by
    have hC' : (C' : ℝ) ≤ C := by exact_mod_cast hC
    have h2 : (0 : ℝ) ≤ T * L := mul_nonneg h.T_nonneg L.coe_nonneg
    have h3 : (C' : ℝ) * (T * L) ≤ C * (T * L) := mul_le_mul_of_nonneg_right hC' h2
    have h4 := h.contraction
    linarith
  δ_lt_one := h.δ_lt_one

/-- `key_para` of the torus is the small-time condition with `C = 1`. -/
@[blueprint "lem:ext-small-time-torus"
  (statement := /-- The small-time conditions with the constant $C=1$ are the parameter
    condition \eqref{key_para} of the torus: $R+TLM\le M$, $TL\le\delta<1$. -/)]
theorem _root_.NeuralOperator.Extensions.smallTime_one_iff :
    SmallTime 1 R M L T δ ↔ Torus.KeyPara R M L T δ := by
  constructor
  · intro h
    refine ⟨h.R_nonneg, h.T_nonneg, ?_, ?_, h.δ_lt_one⟩
    · have h1 := h.self_map
      rw [NNReal.coe_one] at h1
      linarith
    · have h1 := h.contraction
      rw [NNReal.coe_one] at h1
      linarith
  · intro h
    refine ⟨h.R_nonneg, h.T_nonneg, ?_, ?_, h.δ_lt_one⟩
    · have h1 := h.self_map
      rw [NNReal.coe_one]
      linarith
    · have h1 := h.contraction
      rw [NNReal.coe_one]
      linarith

/-- `key_para` of the torus gives the small-time condition with `C = 1`. -/
theorem of_keyPara (h : Torus.KeyPara R M L T δ) : SmallTime 1 R M L T δ :=
  smallTime_one_iff.2 h

/-- Non-vacuity: `C = 2`, `R = 1`, `M = 4`, `L = 1`, `T = 1/4`, `δ = 1/2`. -/
example : SmallTime 2 1 4 1 (1 / 4) (1 / 2) where
  R_nonneg := by norm_num
  T_nonneg := by norm_num
  self_map := by norm_num
  contraction := by norm_num
  δ_lt_one := by
    rw [← NNReal.coe_lt_coe]
    norm_num

end SmallTime

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {S₀ : ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)} {C : ℝ≥0} {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-! ### The semilinear class with a fixed linear part -/

/-- Under the small-time conditions with the constant `C`, every class of equations whose
linear parts are bounded by `C` and strongly continuous and whose nonlinearities vanish at `0`
and are `L`-Lipschitz on `[-M, M]` satisfies the hypotheses of Proposition B.1. -/
@[blueprint "lem:ext-semilinear-class"
  (title := /-- The small-time conditions give the hypotheses of Proposition B.1 -/)
  (statement := /-- Let $X$ be compact and assume the small-time conditions with the
    constant $C$. Let $(S_\omega,F_\omega)_{\omega\in\Omega}$ be equations such that every
    $(S_\omega(t))_t$ is a family of bounded operators on $C(X)$ that is bounded by $C$ and
    strongly continuous on $[0,T]$, $F_\omega(0)=0$ and
    ${\rm Lip}_{[-M,M]}(F_\omega)\le L$. Then the class satisfies the hypotheses of
    Proposition \ref{prop:ass_app} with $C_{\mathcal A}(T)=C$ and $L_{\mathcal F}(M)\le L$;
    in particular Assumption \ref{ass:contraction} holds with $C_S=C$. -/)]
theorem SmallTime.isSemilinearClass_of {Ω : Type*} {S : Ω → ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)}
    {F : Ω → ℝ → ℝ} (h : SmallTime C R M L T δ)
    (hS : ∀ ω, Duhamel.IsBoundedStronglyContinuous (S ω) T C) (hF0 : ∀ ω, F ω 0 = 0)
    (hFL : ∀ ω, LipschitzOnWith L (F ω) (Icc (-M) M)) :
    IsSemilinearClass S F T R M C L δ where
  T_nonneg := h.T_nonneg
  M_nonneg := h.M_nonneg
  family := hS
  nonlin_zero := hF0
  nonlin_lipschitz := hFL
  self_map := by
    have h1 := h.self_map
    linarith
  contraction := by
    have h1 := h.contraction
    linarith
  δ_lt_one := h.δ_lt_one

/-- The class `{(S₀, F) : F ∈ 𝓕_{M,L}}` with a fixed linear part `S₀` satisfies the hypotheses
of Proposition B.1 with the constant `C`. -/
theorem SmallTime.isSemilinearClass (h : SmallTime C R M L T δ)
    (hS : Duhamel.IsBoundedStronglyContinuous S₀ T C) :
    IsSemilinearClass (fun _ : lipClass M L => S₀) (fun F : lipClass M L => Torus.extend F.val)
      T R M C L δ :=
  h.isSemilinearClass_of (fun _ => hS) (fun F => Torus.extend_zero F.property)
    (fun F => (Torus.lipschitzWith_extend F.property.2).lipschitzOnWith)

/-- The Picard system of the semilinear equation with the fixed linear part `S₀` and the
nonlinearity class `𝓕_{M,L}`, on `(U_{0,R}, U_M, Q_T)` over a compact space `X`, with the
constants `δ`, `C_S = C` and `M`. -/
@[blueprint "def:ext-semilinear-system"
  (title := /-- The Picard system of a semilinear class with a fixed linear part -/)
  (statement := /-- Let $X$ be a compact space, let $(S_0(t))_t$ be a family of bounded
    operators on $C(X)$ that is bounded by $C$ and strongly continuous on $[0,T]$ (no
    semigroup law is assumed), and assume the small-time conditions with the constant $C$.
    The semilinear Picard system is the abstract Picard system
    (Assumption \ref{ass:contraction}) with equation class
    $\Omega_{\rm eq}=\mathcal F_{M,L}$, spaces $U_{0,R}\subset C(X)$,
    $U_M\subset C([0,T];C(X))$, $Q_T=X\times[0,T]$, Picard maps
    \[
      \mathcal T_{F,u_0}[v](t)=S_0(t)u_0+\int_0^tS_0(t-\tau)F(v(\tau))\,d\tau ,
    \]
    and constants $\delta$, $C_S=C$, $M$ (Proposition \ref{prop:ass_app}). For
    $X=\mathbb T^d$, $S_0(t)=e^{t\Delta_{\mathbb T^d}}$ and $C=1$ it is the Picard system of
    the torus. -/)]
noncomputable def picardSystem (hS : Duhamel.IsBoundedStronglyContinuous S₀ T C)
    (h : SmallTime C R M L T δ) :
    PicardSystem (lipClass M L) (InitialData X R) (SolutionSpace X T M) (QuerySpace X T) :=
  semilinearPicardSystem (h.isSemilinearClass hS)

section PicardSystem

variable (hS : Duhamel.IsBoundedStronglyContinuous S₀ T C) (h : SmallTime C R M L T δ)

@[simp]
theorem picardSystem_δ : (picardSystem hS h).δ = δ := rfl

@[simp]
theorem picardSystem_CS : (picardSystem hS h).CS = C := rfl

@[simp]
theorem picardSystem_M : (picardSystem hS h).M = M := rfl

@[simp]
theorem picardSystem_eval : (picardSystem hS h).eval = SolutionSpace.eval := rfl

@[simp]
theorem picardSystem_T (F : lipClass M L) :
    (picardSystem hS h).T F = semilinearPicardMap S₀ (Torus.extend F.val) := rfl

/-- The Picard maps of the semilinear Picard system have the Duhamel form (no junk value of
the total definitions is taken). -/
@[blueprint "lem:ext-semilinear-duhamel"
  (statement := /-- Under the small-time conditions with the constant $C$, for
    $F\in\mathcal F_{M,L}$, $u_0\in U_{0,R}$, $v\in U_M$ and $t\in[0,T]$ the Picard map of
    the semilinear Picard system is
    $S_0(t)u_0+\int_0^tS_0(t-\tau)F(v(\tau))\,d\tau$ in $C(X)$ (Bochner integral). -/)]
theorem picardSystem_T_apply (F : lipClass M L) (u₀ : InitialData X R)
    (u : SolutionSpace X T M) (t : Icc (0 : ℝ) T) :
    ((picardSystem hS h).T F u₀ u).val t =
      S₀ t u₀.val + ∫ τ in (0 : ℝ)..t,
        S₀ (t - τ) (Duhamel.superposition (Torus.extend F.val) (IccExtend h.T_nonneg u.val τ)) :=
  semilinearPicardMap_apply (h.isSemilinearClass hS) F u₀ u t

/-- The torus Picard system is the semilinear Picard system of the heat semigroup with
`C = 1`. -/
@[blueprint "lem:ext-torus-system"
  (statement := /-- For $X=\mathbb T^d$, $S_0(t)=e^{t\Delta_{\mathbb T^d}}$ and $C=1$ the
    semilinear Picard system is the Picard system of the torus. -/)]
theorem picardSystem_torus_eq (d : ℕ)
    (h : Torus.KeyPara R M L T δ) :
    Torus.picardSystem d h =
      picardSystem (Torus.isBoundedStronglyContinuous_heatSemigroup d T)
        (SmallTime.of_keyPara h) :=
  Torus.picardSystem_eq_semilinear d h

end PicardSystem

/-! ### The abstract form: Picard systems indexed by `𝓕_{M,L}` -/

section Abstract

variable {V U Z : Type*} [PseudoMetricSpace V] [MetricSpace U]
  (P : PicardSystem (lipClass M L) V U Z) {A : ℝ}

/-- If `d_Ω(F, G) ≤ A ‖F - G‖_∞`, the identity `(𝓕_{M,L}, ‖·‖_∞) → (Ω_eq, d_Ω)` is
`A`-Lipschitz. -/
@[blueprint "lem:ext-param-lipschitz"
  (statement := /-- Let $\mathcal T$ be an abstract Picard system whose equations are indexed
    by $\mathcal F_{M,L}$, and let $A\ge0$ be such that
    $d_\Omega(F,G)\le A\|F-G\|_{L^\infty([-M,M])}$ for all $F,G\in\mathcal F_{M,L}$. Then the
    identity map from $\mathcal F_{M,L}$ with the sup metric to
    $(\Omega_{\rm eq},d_\Omega)$ is $A$-Lipschitz. -/)]
theorem lipschitzWith_toParam_of (hA : 0 ≤ A)
    (hdist : ∀ F G : lipClass M L, P.paramEDist F G ≤ ENNReal.ofReal (A * dist F G)) :
    LipschitzWith A.toNNReal P.toParam := by
  intro F G
  rw [PicardSystem.edist_toParam]
  refine (hdist F G).trans ?_
  rw [ENNReal.ofReal_mul hA, ← edist_dist]
  exact le_of_eq rfl

/-- Covering numbers of the equation class: `N(Ω_eq, d_Ω, ε) ≤ N(𝓕_{M,L}, ‖·‖_∞, ε')` whenever
`A ε' ≤ ε`. -/
@[blueprint "lem:ext-param-covering"
  (statement := /-- Under the hypothesis
    $d_\Omega(F,G)\le A\|F-G\|_{L^\infty([-M,M])}$, if $A\varepsilon'\le\varepsilon$ then
    $N(\Omega_{\rm eq},d_\Omega,\varepsilon)
      \le N(\mathcal F_{M,L},\|\cdot\|_{L^\infty([-M,M])},\varepsilon')$ (internal covering
    numbers). -/)]
theorem paramCoveringNumber_le_of (hA : 0 ≤ A)
    (hdist : ∀ F G : lipClass M L, P.paramEDist F G ≤ ENNReal.ofReal (A * dist F G))
    {ε ε' : ℝ≥0} (hε : A.toNNReal * ε' ≤ ε) :
    P.paramCoveringNumber ε ≤ Metric.coveringNumber ε' (lipClass M L) := by
  /-- The image of an $\varepsilon'$-net of $\mathcal F_{M,L}$ under the $A$-Lipschitz
  identity is an $A\varepsilon'$-net of $(\Omega_{\rm eq},d_\Omega)$. -/
  have h1 := coveringNumber_image_le_of_lipschitzWith (lipschitzWith_toParam_of P hA hdist) hε
    univ
  rw [image_univ, P.toParam.surjective.range_eq] at h1
  have h2 : Metric.coveringNumber ε' (univ : Set (lipClass M L)) =
      Metric.coveringNumber ε' (lipClass M L) := by
    have h3 := (isometry_subtypeVal (s := lipClass M L)).coveringNumber_image' (ε := ε')
      (A := univ) Subtype.val_injective.injOn
    rw [← h3, image_univ, Subtype.range_coe]
  rw [← h2]
  exact h1

/-- The equation class `(Ω_eq, d_Ω)` is separable. -/
@[blueprint "lem:ext-param-separable-abstract"
  (statement := /-- Under the hypothesis
    $d_\Omega(F,G)\le A\|F-G\|_{L^\infty([-M,M])}$, the pseudo-metric space
    $(\Omega_{\rm eq},d_\Omega)$ is separable. -/)]
theorem separableSpace_param_of (hA : 0 ≤ A)
    (hdist : ∀ F G : lipClass M L, P.paramEDist F G ≤ ENNReal.ofReal (A * dist F G)) :
    TopologicalSpace.SeparableSpace P.Param :=
  P.toParam.surjective.denseRange.separableSpace (lipschitzWith_toParam_of P hA hdist).continuous

/-- The equation class `(Ω_eq, d_Ω)` is compact. -/
@[blueprint "lem:ext-param-compact-abstract"
  (statement := /-- Under the hypothesis
    $d_\Omega(F,G)\le A\|F-G\|_{L^\infty([-M,M])}$, the pseudo-metric space
    $(\Omega_{\rm eq},d_\Omega)$ is compact: it is a continuous image of the compact class
    $\mathcal F_{M,L}$ (Ascoli--Arzel\`a). -/)]
theorem compactSpace_param_of (hA : 0 ≤ A)
    (hdist : ∀ F G : lipClass M L, P.paramEDist F G ≤ ENNReal.ofReal (A * dist F G)) :
    CompactSpace P.Param := by
  refine ⟨?_⟩
  rw [← P.toParam.surjective.range_eq]
  exact isCompact_range (lipschitzWith_toParam_of P hA hdist).continuous

/-- Covering-number reduction: `N(𝓑_ℓ, d_{S,2}, ε) ≤ N(𝓕_{M,L}, ‖·‖_∞, ε')` whenever
`(1 - δ^ℓ)/(1 - δ) A ε' ≤ ε`. -/
@[blueprint "lem:ext-covering-reduction"
  (statement := /-- Under the hypothesis
    $d_\Omega(F,G)\le A\|F-G\|_{L^\infty([-M,M])}$, for every sample and all
    $\varepsilon,\varepsilon'\ge0$ with
    $\frac{1-\delta^\ell}{1-\delta}A\varepsilon'\le\varepsilon$,
    $N(\mathcal B_\ell^{\Omega_{\rm eq}},d_{\mathcal S,2},\varepsilon)
      \le N(\mathcal F_{M,L},\|\cdot\|_{L^\infty([-M,M])},\varepsilon')$. -/)]
theorem empCoveringNumber_b_le_lipClass_of (hA : 0 ≤ A)
    (hdist : ∀ F G : lipClass M L, P.paramEDist F G ≤ ENNReal.ofReal (A * dist F G))
    (ℓ : ℕ) {n q : ℕ} (S : BlockSample n q V Z) {ε ε' : ℝ≥0}
    (hε : (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * A * ε' ≤ ε) :
    empCoveringNumber (fun F : lipClass M L => P.b F ℓ) S ε ≤
      Metric.coveringNumber ε' (lipClass M L) := by
  /-- Combine the reduction to the parameter space (Lemma \ref{lem:no-covering-reduction})
  with the bound of the covering numbers of $(\Omega_{\rm eq},d_\Omega)$ by those of
  $\mathcal F_{M,L}$. -/
  have h1 : (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * ((A.toNNReal * ε' : ℝ≥0) : ℝ) ≤ ε := by
    rw [NNReal.coe_mul, Real.coe_toNNReal A hA, ← mul_assoc]
    exact hε
  exact (empCoveringNumber_b_le P ℓ S h1).trans (paramCoveringNumber_le_of P hA hdist le_rfl)

/-- Dudley's bound for a Picard class indexed by `𝓕_{M,L}`: for every scale `κ > 0` with
`(1 - δ^ℓ)/(1 - δ) A κ ≤ 1`,
`R̂ ≤ (12 / √n) ∫_0^{2M} √(log N(𝓕_{M,L}, ‖·‖_∞, κ ε)) dε`. -/
@[blueprint "lem:ext-dudley"
  (statement := /-- Let the values of the Picard system lie in $[-M,M]$ and
    $d_\Omega(F,G)\le A\|F-G\|_{L^\infty([-M,M])}$. For every sample and every $\kappa>0$
    with $\frac{1-\delta^\ell}{1-\delta}A\kappa\le1$,
    \[
      \widehat{\mathfrak R}^{\Omega_{\rm eq}}\le\frac{12}{\sqrt n}\int_0^{2M}
      \sqrt{\log N\bigl(\mathcal F_{M,L},\|\cdot\|_{L^\infty([-M,M])},
        \kappa\varepsilon\bigr)}\,d\varepsilon .
    \] -/)]
theorem empRademacher_le_entropyIntegral_lipClass_of (hPM : P.M ≤ M) (hA : 0 ≤ A)
    (hdist : ∀ F G : lipClass M L, P.paramEDist F G ≤ ENNReal.ofReal (A * dist F G))
    (ℓ : ℕ) {n q : ℕ} (S : BlockSample n q V Z) {κ : ℝ} (hκ : 0 < κ)
    (hκ' : (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * A * κ ≤ 1) :
    empRademacher (fun F : lipClass M L => P.b F ℓ) S ≤
      12 / √(n : ℝ) * entropyIntegral (fun ε => lipClassEntropy M L (κ * ε)) (2 * M) := by
  have hM : 0 ≤ M := P.M_nonneg.trans hPM
  have hc : 0 ≤ (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * A :=
    mul_nonneg (P.geomFactor_nonneg ℓ) hA
  /-- Apply the transfer of Dudley's bound along a covering-number reduction
  (Lemma \ref{lem:no-dudley-param}) with the covering numbers and the entropy of
  $\mathcal F_{M,L}$: the class is bounded by $M$, the reduction holds at the scale $\kappa$,
  the covering numbers of $\mathcal F_{M,L}$ are finite and
  $\varepsilon\mapsto\sqrt{\mathcal H(\kappa\varepsilon)}$ is integrable on $[0,2M]$. -/
  refine empRademacher_le_of_coveringNumber_le _ S hM
    (fun F i j => (P.abs_eval_le _ _).trans hPM)
    (Ncov := fun ε' => Metric.coveringNumber ε' (lipClass M L)) hκ ?_
    (fun ε hε => coveringNumber_lipClass_ne_top M L hε.ne')
    (H := lipClassEntropy M L) (fun ε _ => le_rfl) ?_
  · intro ε ε' hεε'
    refine empCoveringNumber_b_le_lipClass_of P hA hdist ℓ S ?_
    calc (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * A * ε'
        ≤ (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * A * (κ * ε) :=
          mul_le_mul_of_nonneg_left hεε' hc
      _ = (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * A * κ * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hκ' ε.coe_nonneg
      _ = ε := one_mul _
  · have h1 := intervalIntegrable_sqrt_lipClassEntropy hM L (b := κ * (2 * M))
      (mul_nonneg hκ.le (by linarith))
    have h2 := h1.comp_mul_left (c := κ)
    rw [zero_div, mul_div_cancel_left₀ _ hκ.ne'] at h2
    exact h2

/-- **Abstract form of Lemma 7.3.** For every abstract Picard system indexed by `𝓕_{M,L}`
with values in `[-M, M]` and `d_Ω(F, G) ≤ A ‖F - G‖_{L^∞([-M,M])}`, every sample and every `ℓ`,
`R̂ ≤ 24 √(12 log 3) · M √(L A (1 - δ^ℓ) / ((1 - δ) n))`. -/
@[blueprint "thm:ext-rademacher-abstract"
  (title := /-- Rademacher complexity of a Picard class indexed by a Lipschitz class -/)
  (statement := /-- Let $\mathcal T$ be an abstract Picard system
    (Assumption \ref{ass:contraction}, on arbitrary spaces $U_{0,R}$, $U_M$, $Q_T$) with
    contraction constant $\delta$, whose equations are indexed by the one-dimensional
    Lipschitz class $\mathcal F_{M,L}$, whose values satisfy $|u(z)|\le M$, and such that for
    some $A\ge0$
    \[
      d_\Omega(F,G)\le A\,\|F-G\|_{L^\infty([-M,M])},\qquad F,G\in\mathcal F_{M,L}.
    \]
    Then for every trajectory-level sample and every $\ell\in\mathbb N$,
    \[
      \widehat{\mathfrak R}_{\mathcal S_{n,q}}\bigl(\mathcal B^{\Omega_{\rm eq}}_\ell\bigr)
      \le24\sqrt{12\log3}\;M\sqrt{\frac{L\,A\,(1-\delta^\ell)}{(1-\delta)n}} .
    \]
    Lemma \ref{lem:rademacher-torus} is the case $A=T$ of the torus: neither the torus nor
    the heat semigroup is used. -/)]
theorem empRademacher_lipClass_le (hPM : P.M ≤ M) (hA : 0 ≤ A)
    (hdist : ∀ F G : lipClass M L, P.paramEDist F G ≤ ENNReal.ofReal (A * dist F G))
    (ℓ : ℕ) {n q : ℕ} (S : BlockSample n q V Z) :
    empRademacher (fun F : lipClass M L => P.b F ℓ) S ≤
      24 * √(12 * Real.log 3) * M *
        √(L * A * (1 - (P.δ : ℝ) ^ ℓ) / ((1 - (P.δ : ℝ)) * n)) := by
  have hM : 0 ≤ M := P.M_nonneg.trans hPM
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hg : 0 ≤ (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) := P.geomFactor_nonneg ℓ
  set c : ℝ := (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * A with hc
  have hc0 : 0 ≤ c := mul_nonneg hg hA
  /-- Step 1. For every $\kappa>0$ with $c\kappa\le1$,
  $c:=\frac{1-\delta^\ell}{1-\delta}A$, Dudley's bound, the covering-number reduction and
  the entropy integral of $\mathcal F_{M,L}$
  ($\log N(\mathcal F_{M,L},r)\le6\log3\cdot ML/r$) give
  $\widehat{\mathfrak R}^{\Omega_{\rm eq}}
    \le\frac{12}{\sqrt n}\cdot2M\sqrt{12\log3}\,\sqrt{L/\kappa}$. -/
  have key : ∀ κ : ℝ, 0 < κ → c * κ ≤ 1 →
      empRademacher (fun F : lipClass M L => P.b F ℓ) S ≤
        12 / √(n : ℝ) * (2 * M * √(12 * Real.log 3)) * √(L / κ) := by
    intro κ hκ hcκ
    have h1 := empRademacher_le_entropyIntegral_lipClass_of P hPM hA hdist ℓ S hκ hcκ
    have h2 := Torus.entropyIntegral_lipClass_le hM L hκ
    calc empRademacher (fun F : lipClass M L => P.b F ℓ) S
        ≤ 12 / √(n : ℝ) * entropyIntegral (fun ε => lipClassEntropy M L (κ * ε)) (2 * M) := h1
      _ ≤ 12 / √(n : ℝ) * (2 * M * √(12 * Real.log 3) * √(L / κ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 12 / √(n : ℝ) * (2 * M * √(12 * Real.log 3)) * √(L / κ) := by ring
  have hrhs : L * A * (1 - (P.δ : ℝ) ^ ℓ) / ((1 - (P.δ : ℝ)) * n) = L * c / n := by
    rw [hc, ← div_div]
    congr 1
    ring
  rw [hrhs]
  rcases hc0.eq_or_lt with hc' | hc'
  · /-- Step 2 (the degenerate case $c=0$, i.e. $\ell=0$ or $A=0$). Every $\kappa>0$ is
    admissible; letting $\kappa\to\infty$, $\sqrt{L/\kappa}\to0$, so
    $\widehat{\mathfrak R}^{\Omega_{\rm eq}}\le0$, which is the right-hand side. -/
    have hlim : Tendsto (fun κ : ℝ => 12 / √(n : ℝ) * (2 * M * √(12 * Real.log 3)) * √(L / κ))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun κ : ℝ => (L : ℝ) / κ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h2 : Tendsto (fun κ : ℝ => √((L : ℝ) / κ)) atTop (𝓝 0) := by
        have := (Real.continuous_sqrt.tendsto 0).comp h1
        simpa [Function.comp_def] using this
      simpa using h2.const_mul (12 / √(n : ℝ) * (2 * M * √(12 * Real.log 3)))
    have hle : empRademacher (fun F : lipClass M L => P.b F ℓ) S ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
      exact key κ hκ (by rw [← hc', zero_mul]; exact zero_le_one)
    rw [← hc', mul_zero, zero_div, Real.sqrt_zero, mul_zero]
    exact hle
  · /-- Step 3 (the main case $c>0$). Take $\kappa=1/c$: $\sqrt{L/\kappa}=\sqrt{Lc}$, and
    $\frac{12}{\sqrt n}\cdot2M\sqrt{12\log3}\sqrt{Lc}
      =24\sqrt{12\log3}\,M\sqrt{\frac{LA(1-\delta^\ell)}{(1-\delta)n}}$. -/
    have h1 := key c⁻¹ (inv_pos.2 hc') (mul_inv_cancel₀ hc'.ne').le
    have e1 : (L : ℝ) / c⁻¹ = L * c := by
      rw [div_inv_eq_mul]
    have e2 : √(L * c / n) = √(L * c) / √(n : ℝ) := Real.sqrt_div (mul_nonneg hL hc0) _
    rw [e1] at h1
    rw [e2]
    calc empRademacher (fun F : lipClass M L => P.b F ℓ) S
        ≤ 12 / √(n : ℝ) * (2 * M * √(12 * Real.log 3)) * √(L * c) := h1
      _ = 24 * √(12 * Real.log 3) * M * (√(L * c) / √(n : ℝ)) := by ring

end Abstract

/-! ### The semilinear class: equation metric, compactness, Rademacher bound -/

section Semilinear

variable (hS : Duhamel.IsBoundedStronglyContinuous S₀ T C) (h : SmallTime C R M L T δ)

/-- **The equation metric is controlled by the sup metric of the class**, with the constant
`T C`: `d_Ω(F, G) ≤ T C ‖F - G‖_{L^∞([-M,M])}`. -/
@[blueprint "lem:ext-d-omega"
  (title := /-- The equation metric of a semilinear class with a fixed linear part -/)
  (statement := /-- For the semilinear Picard system with the fixed linear part $S_0$,
    $\|S_0(t)\|\le C$ on $[0,T]$, the initial-data terms cancel and
    \[
      d_{\Omega_{\rm eq}}(F,G)\le T\,C\,\|F-G\|_{L^\infty([-M,M])},
      \qquad F,G\in\mathcal F_{M,L}.
    \]
    (Lemma \ref{lem:d-omega-torus} is the case $C=1$.) -/)]
theorem paramEDist_le (F G : lipClass M L) :
    (picardSystem hS h).paramEDist F G ≤ ENNReal.ofReal (T * C * dist F G) := by
  /-- The difference of the Picard maps is
  $\int_0^tS_0(t-\tau)\bigl(F(v(\tau))-G(v(\tau))\bigr)d\tau$, $\|S_0(t-\tau)\|\le C$ and
  $|F(r)-G(r)|\le\|F-G\|_{L^\infty([-M,M])}$: Lemma \ref{lem:no-semilinear-param} with
  $\eta=\|F-G\|_{L^\infty([-M,M])}$. -/
  exact paramEDist_semilinear_le (h.isSemilinearClass hS) (ω := F) (ω' := G) rfl
    (η := dist F G) (fun r _ => Torus.abs_extend_sub_le F.val G.val r)

/-- The equation class `(Ω_eq, d_Ω)` of the semilinear Picard system is separable: the
hypothesis `[SeparableSpace P.Param]` of the theorems of Sections 4 and 5. -/
@[blueprint "lem:ext-param-separable"
  (title := /-- The equation class of a semilinear class is compact and separable -/)
  (statement := /-- For the semilinear Picard system with a fixed linear part and the
    nonlinearity class $\mathcal F_{M,L}$, the pseudo-metric space
    $(\Omega_{\rm eq},d_{\Omega_{\rm eq}})$ is separable. -/)]
theorem separableSpace_param : TopologicalSpace.SeparableSpace (picardSystem hS h).Param :=
  separableSpace_param_of _ (mul_nonneg h.T_nonneg C.coe_nonneg) (paramEDist_le hS h)

/-- The equation class `(Ω_eq, d_Ω)` of the semilinear Picard system is compact. -/
@[blueprint "lem:ext-param-compact"
  (statement := /-- For the semilinear Picard system with a fixed linear part and the
    nonlinearity class $\mathcal F_{M,L}$, the pseudo-metric space
    $(\Omega_{\rm eq},d_{\Omega_{\rm eq}})$ is compact. -/)]
theorem compactSpace_param : CompactSpace (picardSystem hS h).Param :=
  compactSpace_param_of _ (mul_nonneg h.T_nonneg C.coe_nonneg) (paramEDist_le hS h)

/-- **Lemma 7.3 for a general semilinear class.** For the semilinear equation on `C(X)` with a
fixed linear part bounded by `C` and the nonlinearity class `𝓕_{M,L}`, under the small-time
conditions with the constant `C`, for every sample and every `ℓ`,
`R̂ ≤ 24 √(12 log 3) · M √(C L T (1 - δ^ℓ) / ((1 - δ) n))`. -/
@[blueprint "thm:ext-rademacher"
  (title := /-- Rademacher complexity of the Picard class of a semilinear equation -/)
  (statement := /-- Let $X$ be a compact space, let $(S_0(t))_t$ be a family of bounded
    operators on $C(X)$ with $\|S_0(t)\|\le C$ for $0\le t\le T$ that is strongly continuous
    on $[0,T]$, and assume $R,T\ge0$, $CR+CTLM\le M$ and $CTL\le\delta<1$. Then for the
    Picard class $\mathcal B^{\Omega_{\rm eq}}_\ell=\{b_{F,\ell}:F\in\mathcal F_{M,L}\}$ of
    the equation $u(t)=S_0(t)u_0+\int_0^tS_0(t-\tau)F(u(\tau))\,d\tau$, every
    trajectory-level sample and every $\ell\in\mathbb N$,
    \[
      \widehat{\mathfrak R}_{\mathcal S_{n,q}^{U_0}}
      \bigl(\mathcal B^{\Omega_{\rm eq}}_{\ell}\bigr)
      \le24\sqrt{12\log3}\;M\sqrt{\frac{C\,L\,T\,(1-\delta^\ell)}{(1-\delta)n}} .
    \]
    Lemma \ref{lem:rademacher-torus} is the case $X=\mathbb T^d$,
    $S_0(t)=e^{t\Delta_{\mathbb T^d}}$, $C=1$. -/)]
theorem thm_semilinear_rademacher (ℓ : ℕ) {n q : ℕ}
    (S : BlockSample n q (InitialData X R) (QuerySpace X T)) :
    empRademacher (fun F : lipClass M L => (picardSystem hS h).b F ℓ) S ≤
      24 * √(12 * Real.log 3) * M *
        √(C * L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) := by
  /-- The abstract form (Theorem \ref{thm:ext-rademacher-abstract}) with $A=TC$
  (Lemma \ref{lem:ext-d-omega}); the values of the system lie in $[-M,M]$ and its contraction
  constant is $\delta$. -/
  have h1 := empRademacher_lipClass_le (picardSystem hS h) (le_of_eq rfl) (A := T * C)
    (mul_nonneg h.T_nonneg C.coe_nonneg) (paramEDist_le hS h) ℓ S
  have e : (L : ℝ) * (T * C) = C * L * T := by ring
  rw [picardSystem_δ, e] at h1
  exact h1

/-- The Rademacher bound of the semilinear class, uniform in the depth:
`R̂ ≤ 24 √(12 log 3) · M √(C L T / ((1 - δ) n))`. -/
@[blueprint "thm:ext-rademacher-uniform"
  (statement := /-- Under the hypotheses of Theorem \ref{thm:ext-rademacher}, for every
    $\ell$,
    $\widehat{\mathfrak R}^{\Omega_{\rm eq}}
      \le24\sqrt{12\log3}\;M\sqrt{\frac{C\,L\,T}{(1-\delta)n}}$. -/)]
theorem thm_semilinear_rademacher_uniform (ℓ : ℕ) {n q : ℕ}
    (S : BlockSample n q (InitialData X R) (QuerySpace X T)) :
    empRademacher (fun F : lipClass M L => (picardSystem hS h).b F ℓ) S ≤
      24 * √(12 * Real.log 3) * M * √(C * L * T / ((1 - (δ : ℝ)) * n)) := by
  /-- $1-\delta^\ell\le1$ and the square root is monotone. -/
  refine (thm_semilinear_rademacher hS h ℓ S).trans ?_
  have hδ : (δ : ℝ) < 1 := by exact_mod_cast h.δ_lt_one
  have hδ0 : (0 : ℝ) ≤ δ := δ.coe_nonneg
  have h1 : C * L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n) ≤
      C * L * T / ((1 - (δ : ℝ)) * n) := by
    have h2 : (0 : ℝ) ≤ C * L * T :=
      mul_nonneg (mul_nonneg C.coe_nonneg L.coe_nonneg) h.T_nonneg
    have h3 : 0 ≤ (1 - (δ : ℝ)) * n := mul_nonneg (by linarith) (Nat.cast_nonneg n)
    have h4 : (0 : ℝ) ≤ (δ : ℝ) ^ ℓ := pow_nonneg hδ0 ℓ
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg h2 h4]) h3
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1)
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) h.M_nonneg)

/-- The Rademacher bound of the semilinear class in terms of the contraction constant only:
since `C L T ≤ δ`, `R̂ ≤ 24 √(12 log 3) · M √(δ (1 - δ^ℓ) / ((1 - δ) n))`. -/
@[blueprint "thm:ext-rademacher-delta"
  (title := /-- The Rademacher bound depends on the equation only through $M$ and $\delta$ -/)
  (statement := /-- Under the hypotheses of Theorem \ref{thm:ext-rademacher}, since
    $CLT\le\delta$,
    \[
      \widehat{\mathfrak R}^{\Omega_{\rm eq}}
      \le24\sqrt{12\log3}\;M\sqrt{\frac{\delta(1-\delta^\ell)}{(1-\delta)n}}
      \le24\sqrt{12\log3}\;M\sqrt{\frac{\delta}{(1-\delta)n}} :
    \]
    the bound does not depend on $C$, $L$, $T$, $R$, the space $X$ or the linear part, but
    only on the radius $M$ and the contraction constant $\delta$. (For the torus:
    $LT\le\delta$.) -/)]
theorem thm_semilinear_rademacher_delta (ℓ : ℕ) {n q : ℕ}
    (S : BlockSample n q (InitialData X R) (QuerySpace X T)) :
    empRademacher (fun F : lipClass M L => (picardSystem hS h).b F ℓ) S ≤
      24 * √(12 * Real.log 3) * M * √(δ * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) := by
  /-- $CLT\le\delta$, $1-\delta^\ell\ge0$, $(1-\delta)n\ge0$, and the square root is
  monotone. -/
  refine (thm_semilinear_rademacher hS h ℓ S).trans ?_
  have hδ : (δ : ℝ) < 1 := by exact_mod_cast h.δ_lt_one
  have hδ0 : (0 : ℝ) ≤ δ := δ.coe_nonneg
  have hCLT : (C : ℝ) * L * T ≤ δ := by
    have h1 := h.contraction
    linarith
  have h1 : C * L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n) ≤
      δ * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n) := by
    have h3 : 0 ≤ (1 - (δ : ℝ)) * n := mul_nonneg (by linarith) (Nat.cast_nonneg n)
    have h4 : (0 : ℝ) ≤ 1 - (δ : ℝ) ^ ℓ := sub_nonneg.2 (pow_le_one₀ hδ0 hδ.le)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCLT h4) h3
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1)
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) h.M_nonneg)

end Semilinear

/-! ### Lemma 7.3 of the paper as a special case -/

/-- **Lemma 7.3 of the paper is a special case of the general theorem**: the statement of
`Torus.lem_rademacher_torus` (`lem:rademacher-torus`), derived from `thm_semilinear_rademacher` with
`S₀ =` the heat semigroup of the torus and `C = 1`. -/
@[blueprint "thm:ext-rademacher-torus"
  (title := /-- Lemma 7.3 is a special case -/)
  (statement := /-- Lemma \ref{lem:rademacher-torus} (with its constant
    $24\sqrt{12\log3}$) follows from Theorem \ref{thm:ext-rademacher} for $X=\mathbb T^d$,
    $S_0(t)=e^{t\Delta_{\mathbb T^d}}$ and $C=1$: the heat semigroup enters only through
    $\|e^{t\Delta_{\mathbb T^d}}\|\le1$ and its strong continuity. -/)]
theorem lem_rademacher_torus_of_general (d : ℕ) (h : Torus.KeyPara R M L T δ) (ℓ : ℕ)
    {n q : ℕ}
    (S : BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
      (QuerySpace (UnitAddTorus (Fin d)) T)) :
    empRademacher (fun F : lipClass M L => (Torus.picardSystem d h).b F ℓ) S ≤
      24 * √(12 * Real.log 3) * M * √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) := by
  rw [picardSystem_torus_eq d h]
  have h1 := thm_semilinear_rademacher (Torus.isBoundedStronglyContinuous_heatSemigroup d T)
    (SmallTime.of_keyPara h) ℓ S
  rw [NNReal.coe_one, one_mul] at h1
  exact h1

end Extensions

end NeuralOperator
