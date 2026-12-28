import NeuralOperator.Torus.Defs
import NeuralOperator.Picard.Semilinear
import NeuralOperator.Picard.Truncation

/-!
# Nonlinear heat equations on the torus: Assumption 3.1 and its consequences (Appendix F.1)

Theorem module for the torus example. Under the parameter condition `key_para`
(`Torus.KeyPara R M L T δ`: `R + T L M ≤ M`, `T L ≤ δ < 1`):

* `Torus.KeyPara.exists_local_time`: for `0 ≤ R < M` and `0 < δ < 1` the condition `key_para`
  holds for all sufficiently small `T` (the common local time of Appendix B with `C_S = 1`).
* `Torus.prop_torus_contraction`: the Picard maps `𝒯_{F,u₀}`, `F ∈ 𝓕_{M,L}`, satisfy
  Assumption 3.1 with `C_S = 1` (they map `U_M` into itself, are `δ`-contractions and are
  `1`-Lipschitz in `u₀`: `Torus.norm_picardMap_le`, `Torus.dist_picardMap_le`,
  `Torus.dist_picardMap_init_le`). It is Proposition B.1 (`prop:ass_app`,
  `NeuralOperator/Picard/Semilinear.lean`) for the heat semigroup, whose two properties
  (`‖e^{tΔ}‖ ≤ 1`, strong continuity) come from
  `NeuralOperator/ToMathlib/TorusHeatKernel.lean`.
* `Torus.picardSystem_T`, `Torus.picardSystem_T_apply`: the Picard maps of the torus Picard
  system (which are guarded in the definition module) are the maps `𝒯_{F,u₀}` in Duhamel form;
  `Torus.picardSystem_eq_semilinear` identifies the system with the semilinear one.
* `Torus.iterate_succ` (`notation_picardsol`), `Torus.solution_mild`, `Torus.solution_unique`.
* The Picard truncation error. `semilinear_truncation_error` (for every semilinear class of
  Proposition B.1) and `Torus.picard_truncation_error` (`eq:F:picard-truncation-error`):
  `‖u^{(ℓ)}_{F,u₀} - 𝒢_F(u₀)‖_{L^∞(Q_T)} ≤ M δ^ℓ`, with no hypothesis beyond `key_para`,
  because `U_M` is the closed ball of radius `M` around the base point `0`
  (`Torus.dist_base_le`), which is the hypothesis on the solution of Lemma 4.1.
  `Torus.abs_b_sub_solutionEval_le` is the bound at the query points, and
  `Torus.risk_b_le`, `Torus.iInf_risk_b_le` are the oracle bounds
  `L[b_{F_*,ℓ}] ≤ M² δ^{2ℓ}` and `inf_{b ∈ 𝓑_ℓ} L[b] ≤ M² δ^{2ℓ}` of Appendix F.1.
* `Torus.lem_d_omega_torus`: `d_Ω(F, G) ≤ T ‖F - G‖_{L^∞([-M,M])}`; hence `F ↦ F` is
  `T`-Lipschitz from the class with the sup metric to `(Ω_eq, d_Ω)`
  (`Torus.lipschitzWith_toParam`) and the covering numbers of `(Ω_eq, d_Ω)` are bounded by
  those of the class (`Torus.paramCoveringNumber_le`, `Torus.paramCoveringNumber_ne_top`).
* Compactness and separability: `𝓕_{M,L}` is compact (an instance, from
  `isCompact_lipClass`), and `(Ω_eq, d_Ω)` is compact and separable
  (`Torus.compactSpace_param`, `Torus.separableSpace_param`: theorems, to be used with
  `haveI`); for a compact set `U₀` of initial data the `ℓ`-th Picard iterates
  `{u^{(ℓ)}_{F,u₀} : F ∈ 𝓕_{M,L}, u₀ ∈ U₀}` form a compact subset of `U_M`
  (`Torus.isCompact_image_iterate`).
* Measurability: `(u₀, z) ↦ b_{F,ℓ}(u₀)(z)` and `(u₀, z) ↦ 𝒢_F(u₀)(z)` are continuous, hence
  Borel measurable (`Torus.measurable_uncurry_b`, `Torus.measurable_uncurry_solutionEval`):
  the hypotheses `hb_meas`, `hG_meas` of the theorems of Sections 4 and 5.

The abstract theorems (`prop_LWP_i`, `lem_picard_error1`, `thm_generalization_i`, ...) apply
with `P := Torus.picardSystem d h`, for which `P.δ = δ`, `P.CS = 1`, `P.M = M` and
`P.eval = SolutionSpace.eval` hold by `rfl`; their hypothesis `d(𝒢_F(v), 0) ≤ M` on the
solutions is `Torus.dist_base_le`.

All proofs of this module are complete relative to the statements of the two `ToMathlib`
modules (heat semigroup, Duhamel operator) on which they depend.
-/

open Set Metric
open scoped NNReal ENNReal

namespace NeuralOperator

/-! ### The Picard truncation error of a semilinear class -/

section Semilinear

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {Ω : Type*} {T R M : ℝ}
  {S : Ω → ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)} {F : Ω → ℝ → ℝ} {C L δ : ℝ≥0}

/-- **Picard truncation error for semilinear classes** (Proposition B.1 and Lemma 4.1):
`‖𝒯_{ω,u₀}^{[ℓ]}[0] - 𝒢_ω(u₀)‖_{L^∞(Q_T)} ≤ M δ^ℓ` for every `ω`, `ℓ` and `u₀ ∈ U_{0,R}`, with
no hypothesis beyond those of Proposition B.1. -/
@[blueprint "lem:no-semilinear-truncation"
  (title := /-- Picard truncation error for semilinear classes -/)
  (statement := /-- Under the hypotheses of Proposition \ref{prop:ass_app}, for every
    $\omega$, $\ell\in\mathbb N$ and $u_0\in U_{0,R}$,
    \[
      \left\|\mathcal T_{\omega,u_0}^{[\ell]}[0]-\mathcal G_\omega(u_0)
      \right\|_{L^\infty(Q_T)}\le M\delta^\ell .
    \] -/)]
theorem semilinear_truncation_error (h : IsSemilinearClass S F T R M C L δ) (ω : Ω) (ℓ : ℕ)
    (u₀ : InitialData X R) :
    dist ((semilinearPicardSystem h).iterate ω ℓ u₀) ((semilinearPicardSystem h).solution ω u₀) ≤
      M * (δ : ℝ) ^ ℓ := by
  /-- Lemma \ref{lem:picard_error1} for the semilinear Picard system, whose constants are
  $\delta$ and $M$; its hypothesis $d(\mathcal G_\omega(u_0),0)\le M$ holds because $U_M$ is
  the closed ball of radius $M$ around the base point $0$
  (Lemma \ref{lem:no-semilinear-ball}). -/
  exact lem_picard_error1 (semilinearPicardSystem h) ω ℓ u₀ (dist_semilinear_base_le h _)

end Semilinear

namespace Torus

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-! ### Proposition B.1 for the heat semigroup -/

/-- The heat semigroup of the torus is bounded by `1` and strongly continuous on `[0, T]`. -/
@[blueprint "lem:no-torus-heat-family"
  (title := /-- The heat semigroup satisfies the $L^\infty$-estimate -/)
  (statement := /-- For every $T$, the heat semigroup $(e^{t\Delta_{\mathbb T^d}})_t$ on
    $C(\mathbb T^d,\mathbb R)$ satisfies $\|e^{t\Delta_{\mathbb T^d}}\|\le1$ for
    $0\le t\le T$ and $t\mapsto e^{t\Delta_{\mathbb T^d}}f$ is continuous on $[0,T]$ for every
    $f$: the $L^\infty$-estimate of Proposition \ref{prop:ass_app} holds with
    $C_{\mathcal A}(T)=1$. -/)]
theorem isBoundedStronglyContinuous_heatSemigroup (T : ℝ) :
    Duhamel.IsBoundedStronglyContinuous (UnitAddTorus.heatSemigroup (Fin d)) T 1 := by
  /-- The heat kernel is nonnegative with integral $1$, so $\|e^{t\Delta}f\|_\infty
  \le\|f\|_\infty$, and $t\mapsto e^{t\Delta}f$ is continuous (both from the heat-kernel
  module). -/
  exact Duhamel.IsBoundedStronglyContinuous.of_continuous
    (fun t => (UnitAddTorus.norm_heatSemigroup_le t).trans_eq NNReal.coe_one.symm)
    UnitAddTorus.continuous_heatSemigroup_apply T

/-- The torus Picard map is the semilinear Picard map of the heat semigroup and the clamped
extension of the nonlinearity. -/
@[blueprint "lem:no-torus-semilinear-class"
  (statement := /-- (Picard map.) The torus Picard map is the semilinear Picard map of Proposition
    \ref{prop:ass_app} for the heat semigroup and the clamped extension of $F$. -/)]
theorem picardMap_eq_semilinear (F : C(Icc (-M) M, ℝ))
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) (u : SolutionSpace (UnitAddTorus (Fin d)) T M) :
    picardMap d F u₀ u =
      semilinearPicardMap (UnitAddTorus.heatSemigroup (Fin d)) (extend F) u₀ u := rfl

/-- Under `key_para`, the torus class satisfies the hypotheses of Proposition B.1 with
`C = 1` and the Lipschitz bound `L`. -/
@[blueprint "lem:no-torus-semilinear-class"
  (title := /-- The torus class satisfies the hypotheses of Proposition B.1 -/)
  (statement := /-- Assume \eqref{key_para}. The class
    $\Omega_{\rm eq}=\{(-\Delta_{\mathbb T^d},F):F\in\mathcal F_{M,L}\}$ satisfies the
    hypotheses of Proposition \ref{prop:ass_app} with $C_{\mathcal A}(T)=1$ and
    $L_{\mathcal F}(M)\le L$: the conditions
    $C_{\mathcal A}(T)R+TC_{\mathcal A}(T)L_{\mathcal F}(M)M\le M$ and
    $TC_{\mathcal A}(T)L_{\mathcal F}(M)\le\delta$ are $R+TLM\le M$ and $TL\le\delta$. -/)]
theorem isSemilinearClass (h : KeyPara R M L T δ) :
    IsSemilinearClass (fun _ : lipClass M L => UnitAddTorus.heatSemigroup (Fin d))
      (fun F : lipClass M L => extend F.val) T R M 1 L δ where
  T_nonneg := h.T_nonneg
  M_nonneg := h.M_nonneg
  family _ := isBoundedStronglyContinuous_heatSemigroup d T
  nonlin_zero F := extend_zero F.property
  nonlin_lipschitz F := (lipschitzWith_extend F.property.2).lipschitzOnWith
  self_map := by
    have h1 := h.self_map
    rw [NNReal.coe_one, one_mul, mul_one]
    exact h1
  contraction := by
    have h1 := h.contraction
    rw [NNReal.coe_one, mul_one]
    exact h1
  δ_lt_one := h.δ_lt_one

/-- The nonlinear term is the pointwise composition with the clamped extension:
`F(f)(x) = F(f(x))`. -/
@[blueprint "lem:no-torus-picard-map-apply"
  (statement := /-- (Nonlinear term.) For $F\in C([-M,M])$, $f\in C(\mathbb T^d)$ and $x\in\mathbb
    T^d$, the
    nonlinear term is $F(f)(x)=\overline F(f(x))$, with the clamped extension $\overline F$. -/)]
theorem superposition_extend_apply (F : C(Icc (-M) M, ℝ)) (f : C(UnitAddTorus (Fin d), ℝ))
    (x : UnitAddTorus (Fin d)) :
    Duhamel.superposition (extend F) f x = extend F (f x) :=
  Duhamel.superposition_apply_of_continuous (continuous_extend F) f x

/-- **Duhamel form of the torus Picard map** (`picard-torus`): under `key_para`, for
`F ∈ 𝓕_{M,L}`, `u₀ ∈ U_{0,R}`, `u ∈ U_M` and `t ∈ [0, T]`,
`𝒯_{F,u₀}[u](t) = e^{tΔ} u₀ + ∫₀ᵗ e^{(t-τ)Δ} F(u(τ)) dτ` in `C(𝕋^d)`. -/
@[blueprint "lem:no-torus-picard-map-apply"
  (title := /-- Duhamel form of the torus Picard map -/)
  (statement := /-- Assume \eqref{key_para}. For $F\in\mathcal F_{M,L}$, $u_0\in U_{0,R}$,
    $v\in U_M$ and $t\in[0,T]$,
    \[
      \mathcal T_{F,u_0}[v](t)=e^{t\Delta_{\mathbb T^d}}u_0
        +\int_0^te^{(t-\tau)\Delta_{\mathbb T^d}}F(v(\tau))\,d\tau
    \]
    in $C(\mathbb T^d)$ (Bochner integral), where $F(v(\tau))(x)=F(v(\tau)(x))$: the total
    definition of the Picard map \eqref{picard-torus} does not return a junk value. -/)]
theorem picardMap_apply (h : KeyPara R M L T δ) {F : C(Icc (-M) M, ℝ)} (hF : F ∈ lipClass M L)
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) (u : SolutionSpace (UnitAddTorus (Fin d)) T M)
    (t : Icc (0 : ℝ) T) :
    (picardMap d F u₀ u).val t =
      UnitAddTorus.heatSemigroup (Fin d) t u₀.val + ∫ τ in (0 : ℝ)..t,
        UnitAddTorus.heatSemigroup (Fin d) (t - τ)
          (Duhamel.superposition (extend F) (IccExtend h.T_nonneg u.val τ)) := by
  /-- Proposition \ref{prop:ass_app} (Duhamel form) for the torus class. -/
  exact semilinearPicardMap_apply (isSemilinearClass d h) ⟨F, hF⟩ u₀ u t

/-- **Self-mapping** under `key_para`: `‖𝒯_{F,u₀}[v]‖_{L^∞(Q_T)} ≤ R + T L M` (`≤ M`). -/
@[blueprint "prop:torus-contraction"
  (statement := /-- (Self-mapping.) Assume \eqref{key_para}. For $F\in\mathcal F_{M,L}$,
    $u_0\in U_{0,R}$ and $v\in U_M$,
    $\|\mathcal T_{F,u_0}[v]\|_{L^\infty(Q_T)}\le R+TLM\le M$. -/)]
theorem norm_picardMap_le (h : KeyPara R M L T δ) {F : C(Icc (-M) M, ℝ)}
    (hF : F ∈ lipClass M L) (u₀ : InitialData (UnitAddTorus (Fin d)) R)
    (u : SolutionSpace (UnitAddTorus (Fin d)) T M) :
    ‖(picardMap d F u₀ u).val‖ ≤ R + T * L * M := by
  /-- By the sup-norm bound of the Picard map with $C=1$:
  $\|e^{t\Delta}u_0\|\le\|u_0\|\le R$ and
  $\|\int_0^te^{(t-\tau)\Delta}F(v(\tau))d\tau\|\le T\,L\,M$ since $F(0)=0$ and
  $|v|\le M$. -/
  have hc := isSemilinearClass d h
  have h1 : (picardMap d F u₀ u).val = Duhamel.picardMap (UnitAddTorus.heatSemigroup (Fin d))
      (Duhamel.superposition (extend F)) u₀.val u.val :=
    semilinearPicardMap_coe hc ⟨F, hF⟩ u₀ u
  have h2 := Duhamel.norm_picardMap_le (hc.family ⟨F, hF⟩) h.T_nonneg
    (hc.lipschitzOnWith_superposition ⟨F, hF⟩)
    (Duhamel.superposition_zero (hc.nonlin_zero ⟨F, hF⟩)) u₀.val u.norm_le
  rw [NNReal.coe_one, one_mul, mul_one] at h2
  rw [h1]
  have h3 := u₀.norm_le
  linarith

/-- **`δ`-contractivity** under `key_para`:
`‖𝒯_{F,u₀}[v] - 𝒯_{F,u₀}[w]‖ ≤ δ ‖v - w‖` on `U_M`. -/
@[blueprint "prop:torus-contraction"
  (statement := /-- (Contraction.) Assume \eqref{key_para}. For $F\in\mathcal F_{M,L}$,
    $u_0\in U_{0,R}$ and $v,w\in U_M$,
    $\|\mathcal T_{F,u_0}[v]-\mathcal T_{F,u_0}[w]\|_{L^\infty(Q_T)}
      \le\delta\|v-w\|_{L^\infty(Q_T)}$. -/)]
theorem dist_picardMap_le (h : KeyPara R M L T δ) {F : C(Icc (-M) M, ℝ)}
    (hF : F ∈ lipClass M L) (u₀ : InitialData (UnitAddTorus (Fin d)) R)
    (u v : SolutionSpace (UnitAddTorus (Fin d)) T M) :
    dist (picardMap d F u₀ u) (picardMap d F u₀ v) ≤ δ * dist u v := by
  /-- Proposition \ref{prop:ass_app} for the torus class: the difference is
  $\int_0^te^{(t-\tau)\Delta}(F(v(\tau))-F(w(\tau)))d\tau$, of norm at most
  $TL\|v-w\|\le\delta\|v-w\|$. -/
  exact prop_ass_app_contraction (isSemilinearClass d h) ⟨F, hF⟩ u₀ u v

/-- **Lipschitz continuity in the initial datum** (`eq:F:initial-data-lipschitz`):
`‖𝒯_{F,u₀}[v] - 𝒯_{F,ũ₀}[v]‖ ≤ ‖u₀ - ũ₀‖`. -/
@[blueprint "eq:F:initial-data-lipschitz"
  (title := /-- Lipschitz continuity in the initial datum on the torus -/)
  (statement := /-- Assume \eqref{key_para}. For $F\in\mathcal F_{M,L}$,
    $u_0,\widetilde u_0\in U_{0,R}$ and $v\in U_M$,
    \[
      \|\mathcal T_{F,u_0}[v]-\mathcal T_{F,\widetilde u_0}[v]\|_{L^\infty(Q_T)}
      \le\|u_0-\widetilde u_0\|_{L^\infty(\mathbb T^d)} .
    \] -/)]
theorem dist_picardMap_init_le (h : KeyPara R M L T δ) {F : C(Icc (-M) M, ℝ)}
    (hF : F ∈ lipClass M L) (u₀ v₀ : InitialData (UnitAddTorus (Fin d)) R)
    (u : SolutionSpace (UnitAddTorus (Fin d)) T M) :
    dist (picardMap d F u₀ u) (picardMap d F v₀ u) ≤ dist u₀ v₀ := by
  /-- The difference is $e^{t\Delta}(u_0-\widetilde u_0)$ and $\|e^{t\Delta}\|\le1$
  (Proposition \ref{prop:ass_app} with $C=1$). -/
  have h1 := prop_ass_app_init (isSemilinearClass d h) ⟨F, hF⟩ u₀ v₀ u
  rw [NNReal.coe_one, one_mul] at h1
  exact h1

/-- **Assumption 3.1 on the torus with `C_S = 1`**: under `key_para`, the Picard maps
`𝒯_{F,u₀} : U_M → U_M`, `F ∈ 𝓕_{M,L}`, `u₀ ∈ U_{0,R}`, are `δ`-contractions and `1`-Lipschitz
in `u₀`. -/
@[blueprint "prop:torus-contraction"
  (title := /-- Assumption 3.1 on the torus -/)
  (statement := /-- Let $R,M,L,T>0$ and $\delta\in(0,1)$ satisfy \eqref{key_para}:
    $R+TLM\le M$ and $TL\le\delta$. Then, by Proposition \ref{prop:ass_app} with $C_S=1$,
    \[
      \|\mathcal T_{F,u_0}[v]\|_{L^\infty(Q_T)}\le R+TLM\le M,
      \quad
      \|\mathcal T_{F,u_0}[v]-\mathcal T_{F,u_0}[w]\|_{L^\infty(Q_T)}
      \le \delta\|v-w\|_{L^\infty(Q_T)}
    \]
    for any $F\in\mathcal F_{M,L}$, $u_0\in U_{0,R}$ and $v,w\in U_M$, and
    \[
      \|\mathcal T_{F,u_0}[v]-\mathcal T_{F,\widetilde u_0}[v]\|_{L^\infty(Q_T)}
      \le\|u_0-\widetilde u_0\|_{L^\infty(\mathbb T^d)}
    \]
    for any $u_0,\widetilde u_0\in U_{0,R}$. Thus Assumption \ref{ass:contraction} holds with
    $C_S=1$ in this setting.

    \emph{Formalization.} $R,T,L,\delta\ge0$; the statement is that the maps
    $\mathcal T_{F,u_0}:U_M\to U_M$ form a Picard family with constants $\delta$ and $1$. -/)]
theorem prop_torus_contraction (h : KeyPara R M L T δ) :
    IsPicardFamily (fun F : lipClass M L => picardMap d (R := R) (T := T) F.val) δ 1 := by
  /-- Step 1. The heat semigroup is bounded by $1$ and strongly continuous, and every
  $F\in\mathcal F_{M,L}$ (extended to $\mathbb R$ by clamping) satisfies $F(0)=0$ and
  ${\rm Lip}(F)\le L$: the torus class satisfies the hypotheses of
  Proposition \ref{prop:ass_app} with $C=1$. -/
  /-- Step 2. Proposition \ref{prop:ass_app} gives the two inequalities. -/
  exact ⟨fun F u₀ u v => prop_ass_app_contraction (isSemilinearClass d h) F u₀ u v,
    fun F u₀ v₀ u => prop_ass_app_init (isSemilinearClass d h) F u₀ v₀ u⟩

/-- **Existence of a local time on the torus**: for `0 ≤ R < M` and `0 < δ < 1` the parameter
condition `key_para` holds for every `0 ≤ T ≤ T₀`, where `T₀ = min{(M - R)/(L M), δ/L} > 0`
for `L > 0` (the common local time of Remark `rem:B:common-local-time` with `C_S = 1`) and
`T₀` is arbitrary for `L = 0`. -/
@[blueprint "lem:no-torus-local-time"
  (title := /-- Existence of a local time on the torus -/)
  (statement := /-- For any $R\ge0$ and $M$ with $R<M$, any $L\ge0$ and any
    $\delta\in(0,1)$, we can take $T$ sufficiently small so that \eqref{key_para} holds:
    there is $T_0>0$ such that
    \[
      R+TLM\le M,\quad TL\le\delta\qquad\text{for all }0\le T\le T_0 .
    \]
    For $L>0$ one can take the common local time
    $T_0=\min\{(M-R)/(LM),\delta/L\}$ of Remark \ref{rem:B:common-local-time} with $C_S=1$;
    for $L=0$ every $T_0$ is admissible. -/)]
theorem KeyPara.exists_local_time {R M : ℝ} (L : ℝ≥0) {δ : ℝ≥0} (hR : 0 ≤ R) (hRM : R < M)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, 0 ≤ T → T ≤ T₀ → KeyPara R M L T δ := by
  rcases eq_or_ne L 0 with rfl | hL
  · /-- Case $L=0$: both conditions hold for every $T\ge0$. -/
    refine ⟨1, one_pos, fun T hT _ => KeyPara.of_small_time hR hT hδ1 ?_ ?_⟩
    · simpa using hRM.le
    · simp
  · /-- Case $L>0$: Remark \ref{rem:B:common-local-time} with $C_S=1$. -/
    have hL' : 0 < (L : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hL)
    obtain ⟨h0, h1⟩ := rem_common_local_time (CS := 1) (L := (L : ℝ)) (R := R) (M := M)
      (δ := (δ : ℝ)) one_pos hL' (hR.trans_lt hRM) (by simpa using hRM) (NNReal.coe_pos.2 hδ)
    refine ⟨_, h0, fun T hT hT₀ => ?_⟩
    obtain ⟨h2, h3⟩ := h1 T hT₀
    exact KeyPara.of_small_time hR hT hδ1 (by linarith) (by linarith)

/-! ### The torus Picard system -/

/-- Under `key_para`, the Picard maps of the torus Picard system are the torus Picard maps:
the guard of the definition is passed. -/
@[blueprint "lem:no-torus-picard-system-maps"
  (title := /-- The Picard maps of the torus Picard system -/)
  (statement := /-- Assume \eqref{key_para}. The Picard maps of the torus Picard system are
    the maps $\mathcal T_{F,u_0}$ of \eqref{picard-torus} (the alternative of the definition
    with constant maps does not occur), and the system coincides with the Picard system of
    Proposition \ref{prop:ass_app} for the heat semigroup and the class
    $\mathcal F_{M,L}$. -/)]
theorem picardSystem_T (h : KeyPara R M L T δ) (F : lipClass M L) :
    (picardSystem d h).T F = picardMap d F.val :=
  congrFun (picardSystem_T_of_isPicardFamily d h (prop_torus_contraction d h)) F

/-- Under `key_para`, the Picard maps of the torus Picard system have the Duhamel form. -/
@[blueprint "lem:no-torus-picard-system-maps"
  (statement := /-- (Duhamel form.) The Picard maps of the torus Picard system have the Duhamel form
    $e^{t\Delta_{\mathbb T^d}}u_0+\int_0^te^{(t-\tau)\Delta_{\mathbb T^d}}F(v(\tau))\,d\tau$. -/)]
theorem picardSystem_T_apply (h : KeyPara R M L T δ) (F : lipClass M L)
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) (u : SolutionSpace (UnitAddTorus (Fin d)) T M)
    (t : Icc (0 : ℝ) T) :
    ((picardSystem d h).T F u₀ u).val t =
      UnitAddTorus.heatSemigroup (Fin d) t u₀.val + ∫ τ in (0 : ℝ)..t,
        UnitAddTorus.heatSemigroup (Fin d) (t - τ)
          (Duhamel.superposition (extend F.val) (IccExtend h.T_nonneg u.val τ)) := by
  rw [picardSystem_T]
  exact picardMap_apply d h F.property u₀ u t

/-- The torus Picard system is the semilinear Picard system of Proposition B.1 for the heat
semigroup and the class `𝓕_{M,L}`. -/
@[blueprint "lem:no-torus-picard-system-maps"
  (statement := /-- (Identification.) The torus Picard system is the Picard system of Proposition
    \ref{prop:ass_app} for the heat semigroup and the class $\mathcal F_{M,L}$. -/)]
theorem picardSystem_eq_semilinear (h : KeyPara R M L T δ) :
    picardSystem d h = semilinearPicardSystem (isSemilinearClass d h) := by
  have e := guardPicardFamily_of_isPicardFamily (prop_torus_contraction d (R := R) h)
    (SolutionSpace.zero T h.M_nonneg)
  unfold picardSystem semilinearPicardSystem
  congr 1

/-- The Picard iterates on the torus (`notation_picardsol`): `u^{(0)}_{F,u₀} = 0`. -/
@[blueprint "notation_picardsol"
  (statement := /-- (Initial iterate.) $u^{(0)}_{F,u_0}=0$. -/)]
theorem iterate_zero (h : KeyPara R M L T δ) (F : lipClass M L)
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) :
    (picardSystem d h).iterate F 0 u₀ = SolutionSpace.zero T h.M_nonneg := rfl

/-- The Picard iterates on the torus (`notation_picardsol`):
`u^{(ℓ+1)}_{F,u₀} = 𝒯_{F,u₀}[u^{(ℓ)}_{F,u₀}]`. -/
@[blueprint "notation_picardsol"
  (title := /-- Picard iterates on the torus -/)
  (statement := /-- Define
    \[
      u_{F,u_0}^{(0)}:=0,\quad
      u_{F,u_0}^{(\ell+1)}:=\mathcal T_{F,u_0}\bigl[u_{F,u_0}^{(\ell)}\bigr],
      \quad \ell=0,1,2,\cdots .
    \]

    \emph{Formalization.} $u^{(\ell)}_{F,u_0}$ is the $\ell$-th iterate of the torus Picard
    system; under \eqref{key_para} it satisfies this recursion with the Picard map
    \eqref{picard-torus}, and $b_{F,\ell}(u_0,z)=u^{(\ell)}_{F,u_0}(z)$. -/)]
theorem iterate_succ (h : KeyPara R M L T δ) (F : lipClass M L) (ℓ : ℕ)
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) :
    (picardSystem d h).iterate F (ℓ + 1) u₀ =
      picardMap d F.val u₀ ((picardSystem d h).iterate F ℓ u₀) := by
  rw [PicardSystem.iterate_succ, picardSystem_T]

/-- On the torus, `U_M` is the closed ball of radius `M` around the base point `0` of the Picard
system: `‖u - 0‖_{L^∞(Q_T)} ≤ M` for every `u ∈ U_M`. In particular
`d(𝒢_F(u₀), 0) ≤ M` for all `F` and `u₀`, which is the hypothesis on the solution of
Lemmas 4.1 and 4.2 and of Theorem 5.1. -/
@[blueprint "lem:no-torus-ball"
  (title := /-- The solutions of the torus lie in the ball around the base point -/)
  (statement := /-- Assume \eqref{key_para}. The base point of the torus Picard system is the
    zero function, and every state $u\in U_M$ satisfies $\|u-0\|_{L^\infty(Q_T)}\le M$. In
    particular $\|\mathcal G_F(u_0)\|_{L^\infty(Q_T)}\le M$ for all
    $F\in\mathcal F_{M,L}$ and $u_0\in U_{0,R}$: the hypothesis
    $d(\mathcal G_\omega[v],0)\le M$ of the formal Lemmas \ref{lem:picard_error1} and
    \ref{lem:picard_error2} and of Theorem \ref{thm:generalization} holds on the torus. -/)]
theorem dist_base_le (h : KeyPara R M L T δ) (u : SolutionSpace (UnitAddTorus (Fin d)) T M) :
    dist u (picardSystem d h).base ≤ (picardSystem d h).M := by
  /-- $U_M$ is the closed ball of radius $M$ around $0$ in $C([0,T];C(\mathbb T^d))$
  (Lemma \ref{lem:no-carrier-ball}). -/
  exact SolutionSpace.dist_zero_le h.M_nonneg u

/-- **Picard truncation error on the torus** (`eq:F:picard-truncation-error`):
`‖u^{(ℓ)}_{F,u₀} - 𝒢_F(u₀)‖_{L^∞(Q_T)} ≤ M δ^ℓ` for all `F ∈ 𝓕_{M,L}` and `u₀ ∈ U_{0,R}`. -/
@[blueprint "eq:F:picard-truncation-error"
  (title := /-- Picard truncation error on the torus -/)
  (statement := /-- Assume \eqref{key_para}. By Lemma \ref{lem:picard_error1}, we have the
    Picard truncation error bound:
    \[
      \sup_{F\in\mathcal F_{M,L}}\sup_{u_0\in U_{0,R}}
      \left\|u_{F,u_0}^{(\ell)}-\mathcal G_F(u_0)\right\|_{L^\infty(Q_T)}
      \le M\delta^\ell.
    \]

    \emph{Formalization.} The bound is stated for every $F$, $u_0$ and $\ell\ge0$ (no
    supremum). -/)]
theorem picard_truncation_error (h : KeyPara R M L T δ) (F : lipClass M L) (ℓ : ℕ)
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) :
    dist ((picardSystem d h).iterate F ℓ u₀) ((picardSystem d h).solution F u₀) ≤
      M * (δ : ℝ) ^ ℓ := by
  /-- Lemma \ref{lem:picard_error1} for the torus Picard system, whose constants are
  $\delta$ and $M$; its hypothesis $d(\mathcal G_F(u_0),0)\le M$ holds because $U_M$ is the
  ball of radius $M$ around the base point (Lemma \ref{lem:no-torus-ball}). -/
  exact lem_picard_error1 (picardSystem d h) F ℓ u₀ (dist_base_le d h _)

/-- Pointwise form of the Picard truncation error on the torus:
`|b_{F,ℓ}(u₀, z) - 𝒢_F(u₀)(z)| ≤ M δ^ℓ`. -/
@[blueprint "lem:no-torus-truncation-eval"
  (title := /-- Picard truncation error on the torus at the query points -/)
  (statement := /-- Assume \eqref{key_para}. Then
    $|b_{F,\ell}(u_0,z)-\mathcal G_F(u_0)(z)|\le M\delta^\ell$ for all
    $F\in\mathcal F_{M,L}$, $u_0\in U_{0,R}$, $z\in Q_T$ and $\ell\ge0$. -/)]
theorem abs_b_sub_solutionEval_le (h : KeyPara R M L T δ) (F : lipClass M L) (ℓ : ℕ)
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) (z : QuerySpace (UnitAddTorus (Fin d)) T) :
    |(picardSystem d h).b F ℓ u₀ z - (picardSystem d h).solutionEval F u₀ z| ≤
      M * (δ : ℝ) ^ ℓ := by
  /-- The pointwise part of Lemma \ref{lem:picard_error1} at the query points, with
  Lemma \ref{lem:no-torus-ball}. -/
  exact lem_picard_error1_eval (picardSystem d h) F ℓ u₀ z (dist_base_le d h _)

/-- The solution operator `𝒢_F` of the torus Picard system solves the mild formulation of
`∂ₜ u - Δ u = F(u)`, `u(0) = u₀`. -/
@[blueprint "lem:no-torus-mild"
  (title := /-- Mild solutions on the torus -/)
  (statement := /-- Assume \eqref{key_para}. For $F\in\mathcal F_{M,L}$ and
    $u_0\in U_{0,R}$, $u:=\mathcal G_F(u_0)\in U_M$ satisfies
    \[
      u(t)=e^{t\Delta_{\mathbb T^d}}u_0
        +\int_0^te^{(t-\tau)\Delta_{\mathbb T^d}}F(u(\tau))\,d\tau,\qquad t\in[0,T],
    \]
    and it is the only element of $U_M$ with this property: for each
    $F\in\mathcal F_{M,L}$ there exists a unique solution operator
    $\mathcal G_F:U_{0,R}\to U_M$. -/)]
theorem solution_mild (h : KeyPara R M L T δ) (F : lipClass M L)
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) (t : Icc (0 : ℝ) T) :
    ((picardSystem d h).solution F u₀).val t =
      UnitAddTorus.heatSemigroup (Fin d) t u₀.val + ∫ τ in (0 : ℝ)..t,
        UnitAddTorus.heatSemigroup (Fin d) (t - τ) (Duhamel.superposition (extend F.val)
          (IccExtend h.T_nonneg ((picardSystem d h).solution F u₀).val τ)) := by
  /-- $\mathcal G_F(u_0)$ is the fixed point of $\mathcal T_{F,u_0}$
  (Proposition \ref{prop:LWP} (i)); apply the Duhamel form of the Picard map to it. -/
  have hfix := (prop_LWP_i (picardSystem d h) F).1 u₀
  have happ := picardSystem_T_apply d h F u₀ ((picardSystem d h).solution F u₀) t
  rw [hfix] at happ
  exact happ

/-- Uniqueness of mild solutions in `U_M` on the torus. -/
@[blueprint "lem:no-torus-mild"
  (statement := /-- (Uniqueness.) If $u\in U_M$ satisfies the mild formulation with
    $F\in\mathcal F_{M,L}$ and $u_0\in U_{0,R}$, then $u=\mathcal G_F(u_0)$. -/)]
theorem solution_unique (h : KeyPara R M L T δ) (F : lipClass M L)
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) (u : SolutionSpace (UnitAddTorus (Fin d)) T M)
    (hu : ∀ t : Icc (0 : ℝ) T, u.val t =
      UnitAddTorus.heatSemigroup (Fin d) t u₀.val + ∫ τ in (0 : ℝ)..t,
        UnitAddTorus.heatSemigroup (Fin d) (t - τ)
          (Duhamel.superposition (extend F.val) (IccExtend h.T_nonneg u.val τ))) :
    u = (picardSystem d h).solution F u₀ := by
  /-- The hypothesis says that $u$ is a fixed point of $\mathcal T_{F,u_0}$; fixed points
  are unique (Proposition \ref{prop:LWP} (i)). -/
  refine (prop_LWP_i (picardSystem d h) F).2.1 u₀ u ?_
  refine Subtype.ext (ContinuousMap.ext fun t => ?_)
  rw [picardSystem_T_apply d h F u₀ u t, ← hu t]

/-! ### The equation metric and the sup metric of the class -/

/-- **The equation metric is controlled by the sup metric of the class**:
`d_Ω(F, G) ≤ T ‖F - G‖_{L^∞([-M,M])}`. -/
@[blueprint "lem:d-omega-torus"
  (title := /-- The equation metric on the torus -/)
  (statement := /-- Assume \eqref{key_para}, and let
    \[
      d_{\Omega_{\rm eq}}(F,G):=\sup_{u_0\in U_{0,R}}\sup_{v\in U_M}
      \left\|\mathcal T_{F,u_0}[v]-\mathcal T_{G,u_0}[v]\right\|_{L^\infty(Q_T)} .
    \]
    Since the linear part is fixed, the initial-data terms cancel and
    \[
      d_{\Omega_{\rm eq}}(F,G)\le T\|F-G\|_{L^\infty([-M,M])},
      \qquad F,G\in\mathcal F_{M,L}.
    \]
    Thus the entropy of $\Omega_{\rm eq}$ is controlled by the entropy of the
    one-dimensional Lipschitz class $\mathcal F_{M,L}$. -/)]
theorem lem_d_omega_torus (h : KeyPara R M L T δ) (F G : lipClass M L) :
    (picardSystem d h).paramEDist F G ≤ ENNReal.ofReal (T * dist F G) := by
  /-- For $u_0\in U_{0,R}$, $v\in U_M$ and $t\in[0,T]$,
  $\mathcal T_{F,u_0}[v](t)-\mathcal T_{G,u_0}[v](t)
    =\int_0^te^{(t-\tau)\Delta}\bigl(F(v(\tau))-G(v(\tau))\bigr)d\tau$,
  $\|e^{(t-\tau)\Delta}\|\le1$ and $|F(r)-G(r)|\le\|F-G\|_{L^\infty([-M,M])}$ for
  $|r|\le M$; this is the dependence of the semilinear Picard map on the nonlinearity
  (Lemma \ref{lem:no-semilinear-param}) with $C=1$ and $\eta=\|F-G\|_{L^\infty([-M,M])}$. -/
  rw [picardSystem_eq_semilinear]
  have h1 := paramEDist_semilinear_le (isSemilinearClass d h) (ω := F) (ω' := G) rfl
    (η := dist F G) (fun r _ => abs_extend_sub_le F.val G.val r)
  rw [NNReal.coe_one, mul_one] at h1
  exact h1

/-- The identity `(𝓕_{M,L}, ‖·‖_{L^∞([-M,M])}) → (Ω_eq, d_Ω)` is `T`-Lipschitz. -/
@[blueprint "lem:d-omega-torus"
  (statement := /-- (Lipschitz form.) The identity map from $\mathcal F_{M,L}$ with the sup
    metric to $(\Omega_{\rm eq},d_{\Omega_{\rm eq}})$ is $T$-Lipschitz. -/)]
theorem lipschitzWith_toParam (h : KeyPara R M L T δ) :
    LipschitzWith T.toNNReal (picardSystem d h).toParam := by
  intro F G
  rw [PicardSystem.edist_toParam]
  refine (lem_d_omega_torus d h F G).trans ?_
  rw [ENNReal.ofReal_mul h.T_nonneg, ← edist_dist]
  exact le_of_eq rfl

/-- **Covering numbers of the equation class**: `N(Ω_eq, d_Ω, ε) ≤ N(𝓕_{M,L}, ‖·‖_∞, ε')`
whenever `T ε' ≤ ε` (internal covering numbers). -/
@[blueprint "lem:d-omega-torus"
  (statement := /-- (Covering numbers.) If $T\varepsilon'\le\varepsilon$, then
    $N(\Omega_{\rm eq},d_{\Omega_{\rm eq}},\varepsilon)
      \le N(\mathcal F_{M,L},\|\cdot\|_{L^\infty([-M,M])},\varepsilon')$; in particular
    $N(\Omega_{\rm eq},d_{\Omega_{\rm eq}},\varepsilon)<\infty$ for $\varepsilon>0$. -/)]
theorem paramCoveringNumber_le (h : KeyPara R M L T δ) {ε ε' : ℝ≥0}
    (hε : T.toNNReal * ε' ≤ ε) :
    (picardSystem d h).paramCoveringNumber ε ≤ Metric.coveringNumber ε' (lipClass M L) := by
  /-- The image of an $\varepsilon'$-net of $\mathcal F_{M,L}$ in the sup metric is a
  $T\varepsilon'$-net for $d_{\Omega_{\rm eq}}$; the covering numbers of
  $\mathcal F_{M,L}$ as a metric space of its own and as a subset of $C([-M,M])$ agree
  (internal covers; `Isometry.coveringNumber\_image'`). -/
  have h1 := coveringNumber_image_le_of_lipschitzWith (lipschitzWith_toParam d h) hε univ
  rw [image_univ, (picardSystem d h).toParam.surjective.range_eq] at h1
  have h2 : Metric.coveringNumber ε' (univ : Set (lipClass M L)) =
      Metric.coveringNumber ε' (lipClass M L) := by
    have h3 := (isometry_subtypeVal (s := lipClass M L)).coveringNumber_image' (ε := ε')
      (A := univ) Subtype.val_injective.injOn
    rw [← h3, image_univ, Subtype.range_coe]
  rw [← h2]
  exact h1

/-- The covering numbers of the equation class are finite. -/
@[blueprint "lem:d-omega-torus"
  (statement := /-- (Finiteness.) $N(\Omega_{\rm eq},d_{\Omega_{\rm eq}},\varepsilon)<\infty$ for
    every
    $\varepsilon>0$. -/)]
theorem paramCoveringNumber_ne_top (h : KeyPara R M L T δ) {ε : ℝ≥0} (hε : ε ≠ 0) :
    (picardSystem d h).paramCoveringNumber ε ≠ ⊤ := by
  have hpos : (0 : ℝ≥0) < T.toNNReal + 1 := add_pos_of_nonneg_of_pos zero_le one_pos
  have h1 : T.toNNReal * (ε / (T.toNNReal + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hpos]
    calc T.toNNReal * ε ≤ (T.toNNReal + 1) * ε := by gcongr; exact le_self_add
      _ = ε * (T.toNNReal + 1) := mul_comm _ _
  have h2 : ε / (T.toNNReal + 1) ≠ 0 := (div_pos (pos_iff_ne_zero.2 hε) hpos).ne'
  exact ((paramCoveringNumber_le d h h1).trans_lt
    (coveringNumber_lipClass_ne_top M L h2).lt_top).ne

/-! ### Compactness and separability -/

/-- The class `𝓕_{M,L}` is a compact space (Arzelà–Ascoli; `isCompact_lipClass`). -/
@[blueprint "lem:no-torus-param-separable"
  (statement := /-- (The class.) $\mathcal F_{M,L}$ with the sup metric is a compact metric space.
    -/)]
instance instCompactSpaceLipClass : CompactSpace (lipClass M L) :=
  isCompact_iff_compactSpace.1 (isCompact_lipClass M L)

/-- The equation class `(Ω_eq, d_Ω)` of the torus is separable: the hypothesis
`[SeparableSpace P.Param]` of the theorems of Sections 4 and 5 (use it with `haveI`). -/
@[blueprint "lem:no-torus-param-separable"
  (title := /-- The equation class of the torus is compact and separable -/)
  (statement := /-- Assume \eqref{key_para}. By the Ascoli--Arzel\`a theorem,
    $\mathcal F_{M,L}\Subset C([-M,M])$ (in fact $\mathcal F_{M,L}$ is compact). Since
    $d_{\Omega_{\rm eq}}\le T\|\cdot\|_{L^\infty([-M,M])}$, the pseudo-metric space
    $(\Omega_{\rm eq},d_{\Omega_{\rm eq}})$ is compact and separable. -/)]
theorem separableSpace_param (h : KeyPara R M L T δ) :
    TopologicalSpace.SeparableSpace (picardSystem d h).Param := by
  /-- $\mathcal F_{M,L}$ is a subset of the separable metric space $C([-M,M])$, hence
  separable, and its image under the continuous surjection onto
  $(\Omega_{\rm eq},d_{\Omega_{\rm eq}})$ is dense (`DenseRange.separableSpace`). -/
  exact (picardSystem d h).toParam.surjective.denseRange.separableSpace
    (lipschitzWith_toParam d h).continuous

/-- The equation class `(Ω_eq, d_Ω)` of the torus is compact. -/
@[blueprint "lem:no-torus-param-separable"
  (statement := /-- (Compactness.) $(\Omega_{\rm eq},d_{\Omega_{\rm eq}})$ is compact. -/)]
theorem compactSpace_param (h : KeyPara R M L T δ) :
    CompactSpace (picardSystem d h).Param := by
  /-- It is the image of the compact space $\mathcal F_{M,L}$ under a continuous
  surjection (`isCompact\_range`). -/
  refine ⟨?_⟩
  rw [← (picardSystem d h).toParam.surjective.range_eq]
  exact isCompact_range (lipschitzWith_toParam d h).continuous

/-- The Picard iterate `(F, u₀) ↦ u^{(ℓ)}_{F,u₀}` is jointly continuous (Lipschitz) from
`𝓕_{M,L} × U_{0,R}` to `U_M`. -/
@[blueprint "lem:no-torus-iterate-compact"
  (title := /-- Compact families generated by finitely many Picard steps -/)
  (statement := /-- Assume \eqref{key_para}. For every $\ell$ the map
    $(F,u_0)\mapsto u^{(\ell)}_{F,u_0}$ is Lipschitz from
    $\mathcal F_{M,L}\times U_{0,R}$ (sup metrics) to $U_M$:
    \[
      \|u^{(\ell)}_{F,u_0}-u^{(\ell)}_{G,v_0}\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}
        \bigl(T\|F-G\|_{L^\infty([-M,M])}+\|u_0-v_0\|_{L^\infty(\mathbb T^d)}\bigr).
    \]
    Consequently, if $U_0\subset U_{0,R}$ is compact in $C(\mathbb T^d)$, then
    $\{u^{(\ell)}_{F,u_0}:F\in\mathcal F_{M,L},\ u_0\in U_0\}$ is a compact subset of
    $U_M$. -/)]
theorem continuous_uncurry_iterate (h : KeyPara R M L T δ) (ℓ : ℕ) :
    Continuous fun p : lipClass M L × InitialData (UnitAddTorus (Fin d)) R =>
      (picardSystem d h).iterate p.1 ℓ p.2 := by
  /-- The iterate is Lipschitz in $F$ with constant $\frac{1-\delta^\ell}{1-\delta}T$
  (Lemma \ref{lem:no-picard-param-lipschitz} and Lemma \ref{lem:d-omega-torus}) and in
  $u_0$ with constant $\frac{1-\delta^\ell}{1-\delta}$
  (Lemma \ref{lem:no-picard-init-lipschitz}), uniformly; a separately uniformly Lipschitz
  function is Lipschitz on the product (`LipschitzWith.uncurry`). -/
  set P := picardSystem d h with hP
  set K : ℝ := (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) with hK
  have h1 : ∀ u₀, LipschitzWith (K.toNNReal * T.toNNReal) fun F : lipClass M L =>
      P.iterate F ℓ u₀ := by
    intro u₀ F G
    refine (lem_picard_param_lipschitz P F G ℓ u₀).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right (lipschitzWith_toParam d h F G) _
  have h2 : ∀ F : lipClass M L, LipschitzWith (K * (P.CS : ℝ)).toNNReal (P.iterate F ℓ) := by
    intro F
    refine LipschitzWith.of_dist_le_mul fun v v' => ?_
    refine (dist_iterate_init_le P F ℓ v v').trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg
  exact (LipschitzWith.uncurry h1 h2).continuous

/-- For a compact set `U₀` of initial data, the `ℓ`-th Picard iterates
`{u^{(ℓ)}_{F,u₀} : F ∈ 𝓕_{M,L}, u₀ ∈ U₀}` form a compact subset of `U_M`. -/
@[blueprint "lem:no-torus-iterate-compact"
  (statement := /-- (Compactness.) If $U_0\subset U_{0,R}$ is compact, then
    $\{u^{(\ell)}_{F,u_0}:F\in\mathcal F_{M,L},\ u_0\in U_0\}$ is compact in $U_M$. -/)]
theorem isCompact_image_iterate (h : KeyPara R M L T δ) (ℓ : ℕ)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsCompact U₀) :
    IsCompact ((fun p : lipClass M L × InitialData (UnitAddTorus (Fin d)) R =>
      (picardSystem d h).iterate p.1 ℓ p.2) '' (univ ×ˢ U₀)) := by
  /-- The image of the compact set $\mathcal F_{M,L}\times U_0$ under a continuous map. -/
  exact (isCompact_univ.prod hU₀).image (continuous_uncurry_iterate d h ℓ)

/-! ### Measurability of the Picard models -/

/-- The Picard models `(u₀, z) ↦ b_{F,ℓ}(u₀)(z)` of the torus are jointly continuous on
`U_{0,R} × Q_T`. -/
@[blueprint "lem:no-torus-measurable"
  (statement := /-- (Continuity of the Picard models.) $(u_0,z)\mapsto b_{F,\ell}(u_0,z)$ is
    continuous on
    $U_{0,R}\times Q_T$. -/)]
theorem continuous_uncurry_b (h : KeyPara R M L T δ) (F : lipClass M L) (ℓ : ℕ) :
    Continuous (Function.uncurry ((picardSystem d h).b F ℓ)) :=
  _root_.NeuralOperator.continuous_uncurry_b (picardSystem d h) rfl F ℓ

/-- The values `(u₀, z) ↦ 𝒢_F(u₀)(z)` of the solution operator of the torus are jointly
continuous on `U_{0,R} × Q_T`. -/
@[blueprint "lem:no-torus-measurable"
  (statement := /-- (Continuity of the solution operator.) $(u_0,z)\mapsto\mathcal G_F(u_0)(z)$ is
    continuous on
    $U_{0,R}\times Q_T$. -/)]
theorem continuous_uncurry_solutionEval (h : KeyPara R M L T δ) (F : lipClass M L) :
    Continuous (Function.uncurry ((picardSystem d h).solutionEval F)) :=
  _root_.NeuralOperator.continuous_uncurry_solutionEval (picardSystem d h) rfl F

/-- **Joint measurability of the Picard models of the torus**: `(u₀, z) ↦ b_{F,ℓ}(u₀)(z)` is
measurable on `U_{0,R} × Q_T` (Borel σ-algebras). This is the hypothesis `hb_meas` of the
theorems of Sections 4 and 5 for the torus Picard system. -/
@[blueprint "lem:no-torus-measurable"
  (title := /-- Measurability of the Picard models of the torus -/)
  (statement := /-- Assume \eqref{key_para}. With the Borel $\sigma$-algebras of
    $U_{0,R}\subset C(\mathbb T^d)$ (sup norm) and of $Q_T$ (formally
    $\mathbb T^d\times[0,T]$), the
    functions $(u_0,z)\mapsto b_{F,\ell}(u_0,z)$ and
    $(u_0,z)\mapsto\mathcal G_F(u_0)(z)$ are continuous, hence measurable, on
    $U_{0,R}\times Q_T$, for every $F\in\mathcal F_{M,L}$ and $\ell$. -/)]
theorem measurable_uncurry_b (h : KeyPara R M L T δ) (F : lipClass M L) (ℓ : ℕ) :
    Measurable (Function.uncurry ((picardSystem d h).b F ℓ)) :=
  _root_.NeuralOperator.measurable_uncurry_b (picardSystem d h) rfl F ℓ

/-- **Joint measurability of the solution operator of the torus**: `(u₀, z) ↦ 𝒢_F(u₀)(z)` is
measurable on `U_{0,R} × Q_T`. This is the hypothesis `hG_meas` of the theorems of Sections 4
and 5 for the torus Picard system. -/
@[blueprint "lem:no-torus-measurable"
  (statement := /-- (Solution operator.) $(u_0,z)\mapsto\mathcal G_F(u_0)(z)$ is measurable
    on $U_{0,R}\times Q_T$. -/)]
theorem measurable_uncurry_solutionEval (h : KeyPara R M L T δ) (F : lipClass M L) :
    Measurable (Function.uncurry ((picardSystem d h).solutionEval F)) :=
  _root_.NeuralOperator.measurable_uncurry_solutionEval (picardSystem d h) rfl F

/-! ### The oracle bound of the Picard class -/

/-- **The risk of the truncated true model on the torus**: `L[b_{F_*,ℓ}] ≤ M² δ^{2ℓ}` for the
target `𝒢_{F_*}`, `F_* ∈ 𝓕_{M,L}`, and all probability measures `ν` on `U_{0,R}` and `μ` on
`Q_T`. -/
@[blueprint "lem:no-torus-truncation-risk"
  (title := /-- Risk of the truncated true model on the torus -/)
  (statement := /-- Assume \eqref{key_para}. Let $\Pi$ and $\mu$ be probability measures on
    $U_{0,R}$ and $Q_T$, $F_\ast\in\mathcal F_{M,L}$ and $\mathcal G_\ast=\mathcal G_{F_\ast}$.
    Then $L[b_{F_\ast,\ell}]\le M^2\delta^{2\ell}$ for every $\ell\ge0$. -/)]
theorem risk_b_le (h : KeyPara R M L T δ)
    (ν : MeasureTheory.Measure (InitialData (UnitAddTorus (Fin d)) R))
    [MeasureTheory.IsProbabilityMeasure ν]
    (μ : MeasureTheory.Measure (QuerySpace (UnitAddTorus (Fin d)) T))
    [MeasureTheory.IsProbabilityMeasure μ] (Fstar : lipClass M L) (ℓ : ℕ) :
    risk ν μ ((picardSystem d h).solutionEval Fstar) ((picardSystem d h).b Fstar ℓ) ≤
      M ^ 2 * (δ : ℝ) ^ (2 * ℓ) := by
  /-- The oracle part of Lemma \ref{lem:picard_error1} for the true parameter: the Picard
  models and the target are jointly measurable (Lemma \ref{lem:no-torus-measurable}), and
  the solutions lie in the ball of radius $M$ around the base point
  (Lemma \ref{lem:no-torus-ball}). -/
  exact lem_picard_error1_risk (picardSystem d h) ν μ Fstar ℓ (measurable_uncurry_b d h Fstar ℓ)
    (measurable_uncurry_solutionEval d h Fstar) (fun _ => dist_base_le d h _)

/-- **The oracle bound of the Picard class on the torus** (Appendix F.1):
`inf_{b ∈ 𝓑_ℓ^{Ω_eq}} L[b] ≤ M² δ^{2ℓ}` for the target `𝒢_{F_*}`, `F_* ∈ 𝓕_{M,L}`. -/
@[blueprint "lem:no-torus-truncation-oracle"
  (title := /-- Oracle bound of the Picard class on the torus -/)
  (statement := /-- Assume \eqref{key_para}. Let $\Pi$ and $\mu$ be probability measures on
    $U_{0,R}$ and $Q_T$, and let the target be $\mathcal G_\ast=\mathcal G_{F_\ast}$ with
    $F_\ast\in\mathcal F_{M,L}$. By \eqref{eq:F:picard-truncation-error} and
    Lemma \ref{lem:picard_error1}, we have
    \[
      \inf_{b\in\mathcal B_\ell^{\Omega_{\rm eq}}}L[b]\le M^2\delta^{2\ell}.
    \]

    \emph{Formalization.} The infimum is over $F\in\mathcal F_{M,L}$, for
    $b=b_{F,\ell}$, and $\ell\ge0$. -/)]
theorem iInf_risk_b_le (h : KeyPara R M L T δ)
    (ν : MeasureTheory.Measure (InitialData (UnitAddTorus (Fin d)) R))
    [MeasureTheory.IsProbabilityMeasure ν]
    (μ : MeasureTheory.Measure (QuerySpace (UnitAddTorus (Fin d)) T))
    [MeasureTheory.IsProbabilityMeasure μ] (Fstar : lipClass M L) (ℓ : ℕ) :
    ⨅ F : lipClass M L,
        risk ν μ ((picardSystem d h).solutionEval Fstar) ((picardSystem d h).b F ℓ) ≤
      M ^ 2 * (δ : ℝ) ^ (2 * ℓ) := by
  /-- The oracle part of Lemma \ref{lem:picard_error1} for the torus Picard system
  (constants $\delta$ and $M$), with Lemmas \ref{lem:no-torus-measurable} and
  \ref{lem:no-torus-ball}. -/
  exact lem_picard_error1_oracle (picardSystem d h) ν μ Fstar ℓ
    (fun F => measurable_uncurry_b d h F ℓ) (measurable_uncurry_solutionEval d h Fstar)
    (fun _ => dist_base_le d h _)

end Torus

end NeuralOperator
