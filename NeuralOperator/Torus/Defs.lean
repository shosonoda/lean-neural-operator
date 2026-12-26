import NeuralOperator.Setting.Picard
import NeuralOperator.ToMathlib.DuhamelOperator
import NeuralOperator.ToMathlib.LipschitzEntropy
import NeuralOperator.ToMathlib.TorusHeatKernel

/-!
# Nonlinear heat equations on the torus: definitions (Section 7, Appendix F.1)

Definition module for the torus example `∂ₜ u - Δ u = F(u)` on `𝕋^d`: the class of
nonlinearities `𝓕_{M,L}`, the parameter condition `key_para`, the Picard maps `𝒯_{F,u₀}` and
the torus Picard system. It imports the abstract setting and the three `ToMathlib` modules whose
definitions it uses (the heat semigroup, the Duhamel/Picard operator and the Lipschitz class
`lipClass`), and no theorem module of the library.

## Encoding

* **The torus** is Mathlib's unit torus `UnitAddTorus (Fin d) = (ℝ / ℤ)^d` (period `1`). The
  paper uses period `2π`; in the coordinates `y = x / (2π)` the paper's heat semigroup is the
  Fourier multiplier `e^{-t|ξ|²}` on the characters `e^{2πi ξ·y}`, which is
  `UnitAddTorus.heatSemigroup (Fin d)` (see `NeuralOperator/ToMathlib/TorusHeatKernel.lean`).
* **The class `𝓕_{M,L}`** is `lipClass M L` of `NeuralOperator/ToMathlib/LipschitzEntropy.lean`,
  a subset of the Banach space `C(Set.Icc (-M) M, ℝ)`: the paper's `F : [-M, M] → ℝ` with
  `F(0) = 0` and `Lip_{[-M,M]}(F) ≤ L`. It is not redefined here, so that the compactness and
  the entropy bounds of that module apply to the equation class as they are. With this
  representation the sup metric `‖F - G‖_{L^∞([-M,M])}` is the distance of the ambient space,
  and `F ↦ b_{F,ℓ}` is defined on the class itself (no quotient by "equal on `[-M, M]`"). The
  equation class is the subtype `↥(lipClass M L)` (the paper's
  `Ω_eq = {(-Δ, F) : F ∈ 𝓕_{M,L}}`; the linear part is fixed).
* **The nonlinearity as a function on `ℝ`.** `Torus.extend F : ℝ → ℝ` extends
  `F : C(Set.Icc (-M) M, ℝ)` by clamping the argument to `[-M, M]`; it is continuous, and
  `L`-Lipschitz on `ℝ` if `F` is `L`-Lipschitz. On `U_M` all values lie in `[-M, M]`, so the
  extension is never visible in the Picard map. For `0 ≤ M` it is `Set.IccExtend`
  (`Torus.extend_eq_IccExtend`), the extension used in `LipschitzEntropy.lean`.
* **`key_para`** is the structure `Torus.KeyPara R M L T δ` (`R + T L M ≤ M`, `T L ≤ δ < 1`),
  with `0 ≤ R`, `0 ≤ T`; `0 ≤ M` follows.
* **The Picard map** `Torus.picardMap d F u₀ : U_M → U_M` is
  `Duhamel.picardBall (heatSemigroup) (superposition (extend F)) M u₀`, i.e.
  `𝒯_{F,u₀}[v](t) = e^{tΔ} u₀ + ∫₀ᵗ e^{(t-τ)Δ} F(v(τ)) dτ` (`picard-torus`). The definition is
  total; `Torus.picardSystem_T_apply` (in `NeuralOperator/Torus/Contraction.lean`) proves the
  Duhamel form under `key_para`.
* **The Picard system** `Torus.picardSystem d h` is a `PicardSystem` on
  `(U_{0,R}, U_M, Q_T) = (InitialData 𝕋^d R, SolutionSpace 𝕋^d T M, QuerySpace 𝕋^d T)` with the
  constants `δ`, `C_S = 1`, `M` (these hold by `rfl`). Since a `PicardSystem` contains the two
  inequalities of Assumption 3.1 as fields and their proof (`prop:torus-contraction`) lives in
  a theorem module, the Picard maps of the system are *guarded*: they are the maps
  `Torus.picardMap d F` if these satisfy the two inequalities (`IsPicardFamily`), and constant
  maps otherwise. `Torus.picardSystem_T` proves that the guard is passed under `key_para`, so
  the system is the paper's. The exact Picard iterate `u^{(ℓ)}_{F,u₀}` is
  `(Torus.picardSystem d h).iterate F ℓ u₀`, the solution operator `𝒢_F` is
  `(Torus.picardSystem d h).solution F`, and `b_{F,ℓ}` is `(Torus.picardSystem d h).b F ℓ`.
* **`U₀`.** The paper's Sobolev ball `U₀ ⊂ U_{0,R}` enters the theorems as a hypothesis
  "a compact subset of `InitialData 𝕋^d R`" (`IsCompact U₀`); no Sobolev space is defined.
-/

open Set Metric
open scoped NNReal ENNReal

namespace NeuralOperator

/-! ### Families of maps satisfying the two inequalities of Assumption 3.1 -/

section Guard

variable {Ω V U : Type*} [PseudoMetricSpace V] [PseudoMetricSpace U]

/-- A family of maps `𝒯 ω v : U → U` satisfies the two inequalities of Assumption 3.1 with the
constants `δ` and `C_S`: `δ`-contraction in the state and `C_S`-Lipschitz dependence on the
initial datum, uniformly. -/
@[blueprint "def:no-picard-family"
  (title := /-- Picard family -/)
  (statement := /-- A family of maps $\mathcal T_{\omega,u_0}:U\to U$
    ($\omega\in\Omega$, $u_0\in V$) is a Picard family with constants $\delta$ and $C_S$ if
    $d(\mathcal T_{\omega,u_0}[u],\mathcal T_{\omega,u_0}[v])\le\delta\,d(u,v)$ and
    $d(\mathcal T_{\omega,u_0}[u],\mathcal T_{\omega,v_0}[u])\le C_S\,d(u_0,v_0)$ for all
    $\omega$, $u_0,v_0\in V$ and $u,v\in U$: the two inequalities of
    Assumption \ref{ass:contraction}. -/)]
def IsPicardFamily (𝒯 : Ω → V → U → U) (δ CS : ℝ≥0) : Prop :=
  (∀ ω v u u', dist (𝒯 ω v u) (𝒯 ω v u') ≤ δ * dist u u') ∧
    ∀ ω v v' u, dist (𝒯 ω v u) (𝒯 ω v' u) ≤ CS * dist v v'

/-- The guarded family: `𝒯` itself if it is a Picard family with the constants `δ`, `C_S`, and
the constant maps with value `base` otherwise. It is always a Picard family
(`isPicardFamily_guardPicardFamily`), which makes it possible to define a `PicardSystem` in a
definition module and to prove in a theorem module that the guard is passed. -/
@[blueprint "def:no-picard-family-guard"
  (statement := /-- For a family of maps $\mathcal T$, constants $\delta$, $C_S$ and a point
    $u_\ast\in U$, the guarded family is $\mathcal T$ if $\mathcal T$ is a Picard family with
    constants $\delta$, $C_S$, and the constant maps with value $u_\ast$ otherwise. It is a
    Picard family in both cases. (A device of the formalization: it allows the definition of
    a Picard system before the two inequalities are proved.) -/)]
noncomputable def guardPicardFamily (𝒯 : Ω → V → U → U) (δ CS : ℝ≥0) (base : U) :
    Ω → V → U → U :=
  open Classical in if IsPicardFamily 𝒯 δ CS then 𝒯 else fun _ _ _ => base

@[blueprint "def:no-picard-family-guard"
  (statement := /-- (Guard passed.) If $\mathcal T$ is a Picard family with constants $\delta$,
    $C_S$, then the
    guarded family is $\mathcal T$. -/)]
theorem guardPicardFamily_of_isPicardFamily {𝒯 : Ω → V → U → U} {δ CS : ℝ≥0}
    (h : IsPicardFamily 𝒯 δ CS) (base : U) : guardPicardFamily 𝒯 δ CS base = 𝒯 := by
  rw [guardPicardFamily, ite_eq_left h]

@[blueprint "def:no-picard-family-guard"
  (statement := /-- (Always a Picard family.) The guarded family is a Picard family with constants
    $\delta$,
    $C_S$. -/)]
theorem isPicardFamily_guardPicardFamily (𝒯 : Ω → V → U → U) (δ CS : ℝ≥0) (base : U) :
    IsPicardFamily (guardPicardFamily 𝒯 δ CS base) δ CS := by
  by_cases h : IsPicardFamily 𝒯 δ CS
  · rw [guardPicardFamily_of_isPicardFamily h]
    exact h
  · have h' : guardPicardFamily 𝒯 δ CS base = fun _ _ _ => base := by
      rw [guardPicardFamily, ite_eq_right h]
    rw [h']
    exact ⟨fun _ _ _ _ => by rw [dist_self]; exact mul_nonneg δ.coe_nonneg dist_nonneg,
      fun _ _ _ _ => by rw [dist_self]; exact mul_nonneg CS.coe_nonneg dist_nonneg⟩

end Guard

namespace Torus

/-! ### Nonlinearities of the class `𝓕_{M,L}` as functions on `ℝ` -/

/-- The equation class `Ω_eq = 𝓕_{M,L}` is inhabited (by the zero nonlinearity). -/
instance (M : ℝ) (L : ℝ≥0) : Inhabited (lipClass M L) :=
  ⟨⟨0, zero_mem_lipClass M L⟩⟩

/-- The extension of `F : [-M, M] → ℝ` to `ℝ` by clamping the argument:
`r ↦ F(max (-M) (min M r))` (and `0` in the degenerate case `M < 0`, where `[-M, M]` is
empty). -/
@[blueprint "def:no-torus-nonlin-extend"
  (title := /-- Extension of a nonlinearity -/)
  (statement := /-- For $M\ge0$ and $F\in C([-M,M],\mathbb R)$, the clamped extension is
    $\overline F(r):=F(\max(-M,\min(M,r)))$, $r\in\mathbb R$. It is continuous,
    $\overline F=F$ on $[-M,M]$, and ${\rm Lip}(\overline F)={\rm Lip}_{[-M,M]}(F)$. It is used
    to apply $F$ pointwise to functions; on $U_M$ only the values on $[-M,M]$ matter. -/)]
noncomputable def extend {M : ℝ} (F : C(Icc (-M) M, ℝ)) (r : ℝ) : ℝ :=
  if h : -M ≤ M then F (projIcc (-M) M h r) else 0

section Extend

variable {M : ℝ} {L : ℝ≥0}

@[blueprint "def:no-torus-nonlin-extend"
  (statement := /-- (Projection form.) For $M\ge0$, $\overline F=F\circ\pi$, where $\pi$ is the
    projection of
    $\mathbb R$ onto $[-M,M]$. -/)]
theorem extend_eq_IccExtend (h : -M ≤ M) (F : C(Icc (-M) M, ℝ)) :
    extend F = IccExtend h F := by
  funext r
  rw [extend, dite_eq_left h]
  rfl

/-- `extend F = F` on `[-M, M]`. -/
@[blueprint "def:no-torus-nonlin-extend"
  (statement := /-- (Restriction.) $\overline F(r)=F(r)$ for $r\in[-M,M]$. -/)]
theorem extend_of_mem (F : C(Icc (-M) M, ℝ)) {r : ℝ} (hr : r ∈ Icc (-M) M) :
    extend F r = F ⟨r, hr⟩ := by
  have h : -M ≤ M := hr.1.trans hr.2
  rw [extend_eq_IccExtend h, IccExtend_of_mem]

@[simp]
theorem extend_coe (F : C(Icc (-M) M, ℝ)) (r : Icc (-M) M) : extend F r = F r :=
  extend_of_mem F r.property

/-- The clamped extension is continuous. -/
@[blueprint "def:no-torus-nonlin-extend"
  (statement := /-- (Continuity.) $\overline F$ is continuous on $\mathbb R$. -/)]
theorem continuous_extend (F : C(Icc (-M) M, ℝ)) : Continuous (extend F) := by
  by_cases h : -M ≤ M
  · rw [extend_eq_IccExtend h]
    exact F.continuous.Icc_extend'
  · have h' : extend F = fun _ => 0 := by
      funext r
      rw [extend, dite_eq_right h]
    rw [h']
    exact continuous_const

/-- The clamped extension of an `L`-Lipschitz function is `L`-Lipschitz on `ℝ`. -/
@[blueprint "def:no-torus-nonlin-extend"
  (statement := /-- (Lipschitz constant.) If $F$ is $L$-Lipschitz on $[-M,M]$, then $\overline F$ is
    $L$-Lipschitz on $\mathbb R$. -/)]
theorem lipschitzWith_extend {F : C(Icc (-M) M, ℝ)} (hF : LipschitzWith L F) :
    LipschitzWith L (extend F) := by
  by_cases h : -M ≤ M
  · rw [extend_eq_IccExtend h]
    have h1 := hF.comp (LipschitzWith.projIcc h)
    rw [mul_one] at h1
    exact h1
  · have h' : extend F = fun _ => 0 := by
      funext r
      rw [extend, dite_eq_right h]
    rw [h']
    exact (LipschitzWith.const (0 : ℝ)).weaken zero_le

/-- `F(0) = 0` for the clamped extension of `F ∈ 𝓕_{M,L}`. -/
@[blueprint "def:no-torus-nonlin-extend"
  (statement := /-- (Value at $0$.) For $F\in\mathcal F_{M,L}$, $\overline F(0)=0$. -/)]
theorem extend_zero {F : C(Icc (-M) M, ℝ)} (hF : F ∈ lipClass M L) : extend F 0 = 0 := by
  by_cases h : -M ≤ M
  · have h0 : (0 : ℝ) ∈ Icc (-M) M := by
      constructor <;> linarith
    rw [extend_of_mem F h0]
    exact hF.1 ⟨0, h0⟩ rfl
  · rw [extend, dite_eq_right h]

/-- The clamped extensions of two functions differ by at most `‖F - G‖_{L^∞([-M,M])}`. -/
@[blueprint "def:no-torus-nonlin-extend"
  (statement := /-- (Sup distance.) $|\overline F(r)-\overline G(r)|\le\|F-G\|_{L^\infty([-M,M])}$
    for all
    $r\in\mathbb R$. -/)]
theorem abs_extend_sub_le (F G : C(Icc (-M) M, ℝ)) (r : ℝ) :
    |extend F r - extend G r| ≤ dist F G := by
  by_cases h : -M ≤ M
  · rw [extend_eq_IccExtend h, extend_eq_IccExtend h, ← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist _
  · rw [extend, extend, dite_eq_right h, dite_eq_right h, sub_zero, abs_zero]
    exact dist_nonneg

end Extend

/-! ### The parameter condition `key_para` -/

/-- The parameter condition `key_para` (`eq:F:small-time-conditions`):
`R + T L M ≤ M` and `T L ≤ δ < 1`, for `R, T ≥ 0`. -/
@[blueprint "key_para"
  (title := /-- Parameter condition -/)
  (statement := /-- We assume that $R,M,L,T>0$ and $\delta\in(0,1)$ satisfy
    \[
      R+TLM\le M,\quad TL\le\delta.
    \]

    \emph{Formalization.} $R\ge0$, $T\ge0$, $L\ge0$ and $0\le\delta<1$ (the paper:
    $R,M,L,T>0$ and $\delta\in(0,1)$); $M\ge0$ follows from the two inequalities and
    $R\ge0$. -/)]
structure KeyPara (R M : ℝ) (L : ℝ≥0) (T : ℝ) (δ : ℝ≥0) : Prop where
  /-- `0 ≤ R`. -/
  R_nonneg : 0 ≤ R
  /-- `0 ≤ T`. -/
  T_nonneg : 0 ≤ T
  /-- `R + T L M ≤ M`. -/
  self_map : R + T * L * M ≤ M
  /-- `T L ≤ δ`. -/
  contraction : T * L ≤ δ
  /-- `δ < 1`. -/
  δ_lt_one : δ < 1

/-- `key_para` implies `0 ≤ M`. -/
@[blueprint "key_para"
  (statement := /-- (Consequence.) The parameter condition implies $M\ge0$. -/)]
theorem KeyPara.M_nonneg {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0} (h : KeyPara R M L T δ) :
    0 ≤ M := by
  have h1 := h.R_nonneg
  have h2 := h.self_map
  have h3 := h.contraction
  have h4 : (δ : ℝ) < 1 := by exact_mod_cast h.δ_lt_one
  by_contra hM
  rw [not_le] at hM
  nlinarith

/-- `key_para` implies `R ≤ M`. -/
@[blueprint "key_para"
  (statement := /-- (Consequence.) The parameter condition implies $R\le M$. -/)]
theorem KeyPara.R_le_M {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0} (h : KeyPara R M L T δ) :
    R ≤ M := by
  have h1 := h.M_nonneg
  have h2 := h.self_map
  have h3 : 0 ≤ T * L * M := mul_nonneg (mul_nonneg h.T_nonneg L.coe_nonneg) h1
  linarith

/-- Non-vacuity: `R = 1`, `M = 2`, `L = 1`, `T = 1/2`, `δ = 1/2` satisfy `key_para`. -/
example : KeyPara 1 2 1 (1 / 2) (1 / 2) where
  R_nonneg := by norm_num
  T_nonneg := by norm_num
  self_map := by norm_num
  contraction := by norm_num
  δ_lt_one := by
    rw [← NNReal.coe_lt_coe]
    norm_num

/-- `key_para` in the form "`T` sufficiently small": `T L M ≤ M - R` and `T L ≤ δ` (for `R < M`
and `0 < δ < 1` both hold for all small `T ≥ 0`). -/
@[blueprint "key_para"
  (statement := /-- (Small time.) If $R\ge0$, $T\ge0$, $\delta<1$, $TLM\le M-R$ and $TL\le\delta$,
    then the
    parameter condition holds. For $R<M$ and $\delta>0$ this is the case for all sufficiently
    small $T\ge0$. -/)]
theorem KeyPara.of_small_time {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0} (hR : 0 ≤ R)
    (hT : 0 ≤ T) (hδ : δ < 1) (h1 : T * L * M ≤ M - R) (h2 : T * L ≤ δ) : KeyPara R M L T δ :=
  ⟨hR, hT, by linarith, h2, hδ⟩

/-! ### The Picard maps and the Picard system -/

/-- The torus Picard map
`𝒯_{F,u₀}[v](t) = e^{tΔ} u₀ + ∫₀ᵗ e^{(t-τ)Δ} F(v(τ)) dτ` on `U_M` (`picard-torus`), for any
`F ∈ C([-M, M])`. Total definition: under `key_para` and `F ∈ 𝓕_{M,L}` it has the Duhamel form
(`Torus.picardMap_apply` in `NeuralOperator/Torus/Contraction.lean`). -/
@[blueprint "picard-torus"
  (title := /-- Picard map on the torus -/)
  (statement := /-- Recall the definition of the Picard map $\mathcal T_{F,u_0}$ for
    $F\in\mathcal F_{M,L}$ and $u_0\in U_{0,R}$:
    \[
      \mathcal T_{F,u_0}[v](t):=e^{t\Delta_{\mathbb T^d}}u_0
        +\int_0^te^{(t-\tau)\Delta_{\mathbb T^d}}F(v(\tau))\,d\tau .
    \]

    \emph{Formalization.} $\mathbb T^d$ is the unit torus $(\mathbb R/\mathbb Z)^d$ and
    $e^{t\Delta_{\mathbb T^d}}$ is the Fourier multiplier $e^{-t|\xi|^2}$ (the paper's heat
    semigroup in the coordinates of the unit torus); $F$ acts through its clamped extension.
    The map is defined for every $F\in C([-M,M])$ as a map $U_M\to U_M$ by a total
    definition. -/)]
noncomputable def picardMap (d : ℕ) {R M T : ℝ} (F : C(Icc (-M) M, ℝ))
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) (u : SolutionSpace (UnitAddTorus (Fin d)) T M) :
    SolutionSpace (UnitAddTorus (Fin d)) T M :=
  Duhamel.picardBall (UnitAddTorus.heatSemigroup (Fin d)) (Duhamel.superposition (extend F)) M
    u₀.val u

/-- The torus Picard system: the equation class `𝓕_{M,L}` with the Picard maps `𝒯_{F,u₀}` on
`(U_{0,R}, U_M, Q_T)`, with the constants `δ`, `C_S = 1` and `M`. The Picard maps are guarded
(`guardPicardFamily`); under `key_para` they are the maps `Torus.picardMap d F`
(`Torus.picardSystem_T`). -/
@[blueprint "def:no-torus-picard-system"
  (title := /-- The Picard system of the torus -/)
  (statement := /-- Under the parameter condition \eqref{key_para}, the torus Picard system
    is the abstract Picard system (Assumption \ref{ass:contraction}) with equation class
    $\Omega_{\rm eq}=\mathcal F_{M,L}$, spaces
    $U_{0,R}=\{u_0\in C(\mathbb T^d):\|u_0\|_{L^\infty(\mathbb T^d)}\le R\}$,
    $U_M=\{u\in C([0,T];C(\mathbb T^d)):\|u\|_{L^\infty(Q_T)}\le M\}$,
    $Q_T=(0,T)\times\mathbb T^d$, Picard maps $\mathcal T_{F,u_0}$, and constants $\delta$,
    $C_S=1$, $M$. Its iterates are
    $u^{(0)}_{F,u_0}:=0$, $u^{(\ell+1)}_{F,u_0}:=\mathcal T_{F,u_0}[u^{(\ell)}_{F,u_0}]$, its
    solution operator is $\mathcal G_F$, and its Picard class is
    $b_{F,\ell}(u_0,z)=(\mathcal T_{F,u_0}^{[\ell]}[0])(z)$.

    \emph{Formalization.} The definition does not use the two inequalities of
    Assumption \ref{ass:contraction} (they are proved afterwards): the Picard maps of the
    system are the maps $\mathcal T_{F,u_0}$ if these form a Picard family with constants
    $\delta$ and $1$, and constant maps otherwise. The set of query points is
    $\mathbb T^d\times[0,T]$, with the closed interval and the points $(x,t)$. -/)]
noncomputable def picardSystem (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}
    (h : KeyPara R M L T δ) :
    PicardSystem (lipClass M L) (InitialData (UnitAddTorus (Fin d)) R)
      (SolutionSpace (UnitAddTorus (Fin d)) T M) (QuerySpace (UnitAddTorus (Fin d)) T) :=
  PicardSystem.ofConcrete h.M_nonneg
    (guardPicardFamily (fun F : lipClass M L => picardMap d (R := R) (T := T) F.val) δ 1
      (SolutionSpace.zero T h.M_nonneg))
    δ 1 h.δ_lt_one
    (isPicardFamily_guardPicardFamily _ δ 1 _).1 (isPicardFamily_guardPicardFamily _ δ 1 _).2

section PicardSystem

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0} (h : KeyPara R M L T δ)

@[simp]
theorem picardSystem_δ : (picardSystem d h).δ = δ := rfl

@[simp]
theorem picardSystem_CS : (picardSystem d h).CS = 1 := rfl

@[simp]
theorem picardSystem_M : (picardSystem d h).M = M := rfl

@[simp]
theorem picardSystem_eval : (picardSystem d h).eval = SolutionSpace.eval := rfl

@[simp]
theorem picardSystem_base : (picardSystem d h).base = SolutionSpace.zero T h.M_nonneg := rfl

theorem picardSystem_T_eq_guard :
    (picardSystem d h).T =
      guardPicardFamily (fun F : lipClass M L => picardMap d (R := R) (T := T) F.val) δ 1
        (SolutionSpace.zero T h.M_nonneg) := rfl

/-- If the torus Picard maps form a Picard family with the constants `δ` and `1` (this is
`prop:torus-contraction`), the Picard maps of the torus Picard system are the torus Picard
maps. -/
@[blueprint "def:no-torus-picard-system"
  (statement := /-- (Guard.) If the maps $\mathcal T_{F,u_0}$ form a Picard family with constants
    $\delta$ and
    $1$, then they are the Picard maps of the torus Picard system. -/)]
theorem picardSystem_T_of_isPicardFamily
    (hfam : IsPicardFamily (fun F : lipClass M L => picardMap d (R := R) (T := T) F.val) δ 1) :
    (picardSystem d h).T = fun F : lipClass M L => picardMap d F.val := by
  rw [picardSystem_T_eq_guard, guardPicardFamily_of_isPicardFamily hfam]

end PicardSystem

end Torus

end NeuralOperator
