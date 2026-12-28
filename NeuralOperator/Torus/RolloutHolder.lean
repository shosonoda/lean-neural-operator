import NeuralOperator.Torus.HolderData
import NeuralOperator.Torus.FourierRate
import NeuralOperator.Torus.Rollout
import NeuralOperator.ToMathlib.TorusHolderCompact

/-!
# A common compact set for the long-time rollout: the Hölder ball (Remark F.13)

Theorem module for Remark `rem:F:oracle-long-time-local-error` (Remark F.13). The lemma
`Torus.rem_F_oracle_long_time_local_error` of `NeuralOperator/Torus/Rollout.lean` *assumes*
that the rollout-relevant states lie in a fixed compact set `K`; here the set is constructed
and the hypothesis is proved:

  `K = holderData d R γ B = {v ∈ U_{0,R} : [v]_{C^{0,γ}} ≤ B}`,

with a constant `B` that depends on `d, γ, s₀, R₀, R, M, L, T` only.

## The argument (the one of the manuscript)

1. **`U₀` is bounded in `C^{0,γ}`** (`sobolevData_subset_holderData`): the Sobolev embedding
   `H^{s₀} ⊂ C^{0,γ}`, `0 < γ ≤ 1`, `γ < s₀ - d/2`.
2. **Terminal values** (`isHolder_solution_terminal`, `isHolder_fnoIterate_terminal`,
   `isHolder_fno_terminal`): for `T > 0` and *every* input `v ∈ U_{0,R}`, the terminal values
   `w = 𝒢_F(v)(T)` and `w = Γ^FNO_{N,ℓ,ρ}(v)(T)` satisfy
   `[w]_{C^{0,γ}} ≤ C^{heat}_{γ,d} (T^{-γ/2} R + L M T^{1-γ/2}/(1-γ/2))`
   (`terminalHolderConst`), for all `N`, `ℓ`, `F ∈ 𝓕_{M,L}` and every admissible scalar network.
   Both terminal values have the Duhamel form `S(T) v + 𝒦[g](T)` with `‖g(τ)‖ ≤ L M`
   (`solution_terminal_eq`), up to a Fejér mean for the FNO (`fnoIterate_succ_terminal_eq`);
   the heat semigroup gives the bound, and the Fejér mean does not increase it.
3. **States** (`trueState_mem_holderData`, `learnedState_mem_holderData`,
   `rolloutStates_subset_holderData`, `rolloutStates_sobolevData_subset_holderData`,
   `states_mem_holderData_of_mem_sobolevData`; for every input and `T > 0`:
   `trueState_succ_mem_holderData`, `learnedState_succ_mem_holderData`): the
   states `v_{j+1}`, `v̂_{j+1}` are clipped terminal values, and the clipping does not
   increase the Hölder constant. So `K` contains all exact and all approximate states, for
   every `N`, `ℓ`, `κ`, every admissible network and every `F_* ∈ 𝓕_{M,L}`, as soon as
   `B ≥ terminalHolderConst` and `U₀ ⊆ K`; `B = rolloutHolderConst` works for the Sobolev ball.
   `K` is compact (`isCompact_holderData`, Arzelà–Ascoli).
4. **Fourier rate on `K`** (`fourierError_holderData_le`, `…_of_pos`,
   `…_le_const_mul_rpow`): the proof of Proposition F.6 with the initial term bounded by
   `C_γ d B (N + 1)^{-γ}`:
   `a_{N,K}(ℓ) ≤ C (1 - δ^ℓ)/(1 - δ) (B + L M T^{1-γ/2}) (N + 1)^{-γ}`, `C = holderRateConst`.
5. **Local error and block-wise risk** (last section, `localError_fno_oracle_le_holder`,
   `blockRisk_fno_oracle_le_holder`, `blockRisk_fno_oracle_le_holder_rate`, and the summary
   `rem_F_oracle_long_time_local_error_holder`).

## Deviations from the manuscript

* **`T > 0`** is a hypothesis of the terminal bound (item 2). `key_para` has `T ≥ 0` only; for
  `T = 0` the terminal value is the input itself (an arbitrary element of `U_{0,R}`), and in
  Lean `0 ^ (-γ/2) = 0`, so the bound would be false. Items 3 and 5 hold for `T ≥ 0`: for
  `T = 0` the Hölder constant of the input is propagated
  (`isHolder_solution_terminal_of_isHolder`, `isHolder_fnoIterate_terminal_of_isHolder`).
* **`γ ≤ 1`** suffices for items 1 to 3 and for the bounds in terms of `a_{N,K}(ℓ)`; `γ < 1`
  is used for the Fejér rate only (item 4), as in Proposition F.6.
* **`B`** has to dominate the Hölder constant of `U₀` as well (the states with `j = 0`):
  `B = max (C^{Sob} R₀, terminalHolderConst)`. The manuscript says "sufficiently large `B`".
* **Rates**: `(N + 1)^{-γ}` for all `N`, and `N^{-γ}` for `N ≥ 1`, as for Proposition F.6.
* **Normalization**: the torus is the unit torus `(ℝ/ℤ)^d` with the sup-norm distance
  (`UnitAddTorus.IsHolder`), the manuscript uses `ℝ^d/(2πℤ)^d`; this changes the values of the
  constants only. Here `C_{γ,d} = C^{heat}_{γ,d} = 2 d π^{γ/2}`.
* **The exact states** of the formalization are defined for every initial datum through the
  clipping `𝒫_R` (`PicardSystem.trueState`); the inclusion in `K` is proved for all of them,
  not only for admissible initial data, and for every `j`, not only `j ≤ κ`.
* **The network** in items 2 and 3 is any `ρ` with `ρ(0) = 0` and `Lip_{[-M,M]}(ρ) ≤ L`
  (`nonlinClass`, `reluClass`); the approximation `‖F_* - ρ‖ ≤ η` enters in item 5 only.

The last section combines the inclusion with the bounds of `NeuralOperator/Torus/Rollout.lean`
on a compact set (`dist_fno_solution_le`, `localError_fno_oracle_le`,
`blockRisk_fno_oracle_le`).
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace NeuralOperator

namespace Torus

/-! ### The Hölder ball of initial data

The set `holderData d R γ B` is defined in `NeuralOperator/Torus/HolderData.lean`. -/

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

section HolderData

variable {d}

@[blueprint "lem:torus-holder-data-mem"
  (title := /-- Membership in the H\"older ball of initial data -/)
  (statement := /-- An element $v\in U_{0,R}$ belongs to $K$ if and only if the function $v$
    is $\gamma$-H\"older with constant $B$. -/)]
theorem mem_holderData_iff {R γ B : ℝ} {v : InitialData (UnitAddTorus (Fin d)) R} :
    v ∈ holderData d R γ B ↔ UnitAddTorus.IsHolder B γ v.val := Iff.rfl

end HolderData

@[blueprint "lem:torus-holder-data-mono"
  (title := /-- Monotonicity of the H\"older ball of initial data -/)
  (statement := /-- If $B\le B'$, then
    $\{v\in U_{0,R}:[v]_{C^{0,\gamma}}\le B\}\subset
      \{v\in U_{0,R}:[v]_{C^{0,\gamma}}\le B'\}$. -/)]
theorem holderData_mono (R γ : ℝ) {B B' : ℝ} (hB : B ≤ B') :
    holderData d R γ B ⊆ holderData d R γ B' := fun _ hv =>
  UnitAddTorus.IsHolder.mono hv hB

/-- Non-vacuity: the zero function belongs to `K` for `R, B ≥ 0`. -/
@[blueprint "lem:torus-holder-data-zero"
  (title := /-- The H\"older ball of initial data is nonempty -/)
  (statement := /-- For $R\ge0$ and $B\ge0$, the zero function belongs to $K$. -/)]
theorem zero_mem_holderData {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (γ : ℝ) :
    (⟨0, mem_closedBall_self hR⟩ : InitialData (UnitAddTorus (Fin d)) R) ∈ holderData d R γ B :=
  UnitAddTorus.isHolder_zero hB γ

/-- As a set of functions, `K` is the Hölder ball `{‖f‖ ≤ R, [f]_{C^{0,γ}} ≤ B}` of
`C(𝕋^d)`. -/
@[blueprint "lem:torus-holder-data-image"
  (title := /-- The H\"older ball of initial data as a set of functions -/)
  (statement := /-- $K$ is the set of the $v\in U_{0,R}$ whose function belongs to the
    H\"older ball $\{f\in C(\mathbb T^d):\|f\|_{L^\infty}\le R,\ [f]_{C^{0,\gamma}}\le B\}$
    (Definition \ref{def:torus-holder-ball}). -/)]
theorem holderData_eq_setOf_mem_holderBall (R γ B : ℝ) :
    holderData d R γ B =
      {v : InitialData (UnitAddTorus (Fin d)) R | v.val ∈ UnitAddTorus.holderBall R B γ} := by
  ext v
  exact ⟨fun hv => ⟨v.norm_le, hv⟩, fun hv => hv.2⟩

/-- `K` is closed in `U_{0,R}`. -/
@[blueprint "lem:torus-holder-data-closed"
  (title := /-- The H\"older ball of initial data is closed -/)
  (statement := /-- For all real $\gamma$ and $B$, the set $K$ is closed in $U_{0,R}$ (sup
    norm); in particular it is a Borel set. -/)]
theorem isClosed_holderData (R γ B : ℝ) : IsClosed (holderData d R γ B) :=
  (UnitAddTorus.isClosed_setOf_isHolder B γ).preimage continuous_subtypeVal

/-- **Compactness of `K`** (Arzelà–Ascoli): for `γ > 0` the Hölder ball of initial data is a
compact subset of `U_{0,R}`. -/
@[blueprint "lem:torus-holder-data-compact"
  (title := /-- Compactness of the H\"older ball of initial data -/)
  (statement := /-- Let $\gamma>0$. Then $K=\{v\in U_{0,R}:[v]_{C^{0,\gamma}}\le B\}$ is
    closed and compact in $C(\mathbb T^d)$ by Arzel\`a--Ascoli: it is a compact subset of
    $U_{0,R}$ for the sup norm, for all real $R$ and $B$. -/)]
theorem isCompact_holderData {γ : ℝ} (hγ : 0 < γ) (R B : ℝ) :
    IsCompact (holderData d R γ B) := by
  /-- The H\"older ball of $C(\mathbb T^d)$ is compact
  (Lemma \ref{lem:torus-holder-ball-compact}), and $U_{0,R}$ is a closed subset of
  $C(\mathbb T^d)$. -/
  rw [holderData_eq_setOf_mem_holderBall]
  exact isCompact_initialData_of_isCompact R (UnitAddTorus.isCompact_holderBall hγ R B)

/-- **`U₀` is bounded in `C^{0,γ}`**: the Sobolev ball of initial data is contained in the
Hölder ball of initial data with `B = C^{Sob}_{γ,d,s₀} R₀`. -/
@[blueprint "lem:torus-holder-data-sobolev"
  (title := /-- The Sobolev ball of initial data is bounded in $C^{0,\gamma}$ -/)
  (statement := /-- Let $0<\gamma\le1$ and $\gamma<s_0-d/2$. Then $U_0$ is bounded in
    $C^{0,\gamma}$ by the Sobolev embedding: every $u_0$ in the Sobolev ball of initial data
    (Definition \ref{def:torus-sobolev-data}) satisfies
    $[u_0]_{C^{0,\gamma}}\le C^{\rm Sob}_{\gamma,d,s_0}R_0$, with the constant of
    Definition \ref{def:torus-sobolev-holder-const}. -/)]
theorem sobolevData_subset_holderData {s₀ γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hγs : γ < s₀ - (d : ℝ) / 2) (R R₀ : ℝ) :
    sobolevData d R s₀ R₀ ⊆
      holderData d R γ (UnitAddTorus.sobolevHolderConst (Fin d) s₀ γ * R₀) := by
  intro u₀ hu₀
  have hγs' : γ < s₀ - (Fintype.card (Fin d) : ℝ) / 2 := by rwa [Fintype.card_fin]
  exact UnitAddTorus.isHolder_of_mem_sobolevBall hγ0 hγ1 hγs' hu₀

/-! ### The constants -/

/-- The bound `C^{heat}_{γ,d} (T^{-γ/2} R + L M T^{1-γ/2}/(1-γ/2))` of the Hölder seminorm of
the terminal values. -/
@[blueprint "def:torus-holder-terminal-const"
  (title := /-- H\"older constant of the terminal values -/)
  (statement := /-- For $0<\gamma\le1$ put
    \[
      B_{\rm term}:=C^{\rm heat}_{\gamma,d}
      \Bigl(T^{-\gamma/2}R+LM\,\frac{T^{1-\gamma/2}}{1-\gamma/2}\Bigr)
      =C^{\rm heat}_{\gamma,d}
      \Bigl(T^{-\gamma/2}R+LM\int_0^T(T-\tau)^{-\gamma/2}\,d\tau\Bigr),
    \]
    where $C^{\rm heat}_{\gamma,d}=2d\,\pi^{\gamma/2}$ is the constant of the H\"older
    smoothing estimate of the heat semigroup
    (Definition \ref{def:torus-heat-holder-const}). This is the right-hand side
    $C_{\gamma,d}\bigl(T^{-\gamma/2}R+LM\int_0^T(T-\tau)^{-\gamma/2}d\tau\bigr)$ of
    Remark \ref{rem:F:oracle-long-time-local-error}, in the normalization of the unit torus;
    it depends on $d,\gamma,R,M,L,T$ only. -/)]
noncomputable def terminalHolderConst (d : ℕ) (γ R M : ℝ) (L : ℝ≥0) (T : ℝ) : ℝ :=
  UnitAddTorus.heatHolderConst (Fin d) γ *
    (T ^ (-γ / 2) * R + L * M * (T ^ (1 - γ / 2) / (1 - γ / 2)))

@[blueprint "lem:torus-holder-terminal-const-nonneg"
  (title := /-- The H\"older constant of the terminal values is nonnegative -/)
  (statement := /-- Under \eqref{key_para} and for $\gamma\le2$, $B_{\rm term}\ge0$. -/)]
theorem terminalHolderConst_nonneg (h : KeyPara R M L T δ) {γ : ℝ} (hγ : γ ≤ 2) :
    0 ≤ terminalHolderConst d γ R M L T := by
  have h1 : 0 ≤ T ^ (-γ / 2) * R := mul_nonneg (Real.rpow_nonneg h.T_nonneg _) h.R_nonneg
  have h2 : 0 ≤ (L : ℝ) * M * (T ^ (1 - γ / 2) / (1 - γ / 2)) :=
    mul_nonneg (mul_nonneg L.coe_nonneg h.M_nonneg)
      (div_nonneg (Real.rpow_nonneg h.T_nonneg _) (by linarith))
  exact mul_nonneg (UnitAddTorus.heatHolderConst_nonneg (Fin d) γ) (add_nonneg h1 h2)

/-- The constant of the terminal values in the form of the manuscript, with the integral of the
singular weight. -/
@[blueprint "lem:torus-holder-terminal-const-integral"
  (title := /-- The H\"older constant of the terminal values, integral form -/)
  (statement := /-- For $\gamma<2$,
    \[
      B_{\rm term}=C^{\rm heat}_{\gamma,d}
      \Bigl(T^{-\gamma/2}R+LM\int_0^T(T-\tau)^{-\gamma/2}\,d\tau\Bigr),
    \]
    by $\int_0^T(T-\tau)^{-\gamma/2}\,d\tau=T^{1-\gamma/2}/(1-\gamma/2)$
    (Lemma \ref{lem:torus-fourier-rate-weight-integral}). -/)]
theorem terminalHolderConst_eq_integral {γ : ℝ} (hγ : γ < 2) (R M : ℝ) (L : ℝ≥0) (T : ℝ) :
    terminalHolderConst d γ R M L T =
      UnitAddTorus.heatHolderConst (Fin d) γ *
        (T ^ (-γ / 2) * R + L * M * ∫ τ in (0 : ℝ)..T, (T - τ) ^ (-γ / 2)) := by
  have ha : (-1 : ℝ) < -γ / 2 := by linarith
  have e2 : -γ / 2 + 1 = 1 - γ / 2 := by ring
  rw [integral_sub_rpow ha T, e2, terminalHolderConst]

/-- The radius `B = max (C^{Sob}_{γ,d,s₀} R₀, B_term)` of the common compact set of the
rollout. -/
@[blueprint "def:torus-holder-rollout-const"
  (title := /-- Radius of the common compact set of the rollout -/)
  (statement := /-- For $0<\gamma\le1$, $\gamma<s_0-d/2$, put
    \[
      B:=\max\bigl\{C^{\rm Sob}_{\gamma,d,s_0}R_0,\ B_{\rm term}\bigr\},
    \]
    with the constant $C^{\rm Sob}_{\gamma,d,s_0}$ of the Sobolev embedding
    $H^{s_0}\subset C^{0,\gamma}$ (Definition \ref{def:torus-sobolev-holder-const}) and the
    constant $B_{\rm term}$ of Definition \ref{def:torus-holder-terminal-const}. It depends on
    $d,\gamma,s_0,R_0,R,M,L,T$ only: not on $N$, $\ell$, $\eta$, $\kappa$, $\delta$, the
    network or $F_\ast$. This is the ``sufficiently large $B$'' of
    Remark \ref{rem:F:oracle-long-time-local-error}. -/)]
noncomputable def rolloutHolderConst (d : ℕ) (s₀ γ R₀ R M : ℝ) (L : ℝ≥0) (T : ℝ) : ℝ :=
  max (UnitAddTorus.sobolevHolderConst (Fin d) s₀ γ * R₀) (terminalHolderConst d γ R M L T)

@[blueprint "lem:torus-holder-rollout-const-nonneg"
  (title := /-- The radius of the common compact set is nonnegative -/)
  (statement := /-- Under \eqref{key_para} and for $\gamma\le2$, $B\ge B_{\rm term}\ge0$,
    for all real $s_0$ and $R_0$. -/)]
theorem rolloutHolderConst_nonneg (h : KeyPara R M L T δ) (s₀ : ℝ) {γ : ℝ} (hγ : γ ≤ 2)
    (R₀ : ℝ) : 0 ≤ rolloutHolderConst d s₀ γ R₀ R M L T :=
  (terminalHolderConst_nonneg d h hγ).trans (le_max_right _ _)

/-- The Sobolev ball of initial data is contained in the common compact set. -/
@[blueprint "lem:torus-holder-data-sobolev"
  (statement := /-- (The common compact set.) Let $0<\gamma\le1$ and $\gamma<s_0-d/2$. Then
    $U_0\subset K=\{v\in U_{0,R}:[v]_{C^{0,\gamma}}\le B\}$ for the radius $B$ of
    Definition \ref{def:torus-holder-rollout-const}. -/)]
theorem sobolevData_subset_holderData_rolloutHolderConst {s₀ γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hγs : γ < s₀ - (d : ℝ) / 2) (R₀ R M : ℝ) (L : ℝ≥0) (T : ℝ) :
    sobolevData d R s₀ R₀ ⊆ holderData d R γ (rolloutHolderConst d s₀ γ R₀ R M L T) :=
  (sobolevData_subset_holderData d hγ0 hγ1 hγs R R₀).trans
    (holderData_mono d R γ (le_max_left _ _))

/-! ### The terminal values -/

/-- **Duhamel form of the terminal value of the exact solution**:
`𝒢_F(v)(T) = S(T) v + 𝒦[g](T)` with a continuous `g`, `‖g(τ)‖ ≤ L M`. -/
@[blueprint "lem:torus-holder-terminal-form"
  (title := /-- Duhamel form of the terminal values -/)
  (statement := /-- Assume \eqref{key_para}. For $F\in\mathcal F_{M,L}$ and $v\in U_{0,R}$
    there is a continuous $g:\mathbb R\to C(\mathbb T^d)$ with
    $\|g(\tau)\|_{L^\infty}\le LM$ for all $\tau$ such that
    \[
      \mathcal G_F(v)(T)=e^{T\Delta_{\mathbb T^d}}v
        +\int_0^Te^{(T-\tau)\Delta_{\mathbb T^d}}g(\tau)\,d\tau ,
    \]
    namely $g(\tau)=F(u(\tau))$, $u=\mathcal G_F(v)$ (extended by constants outside $[0,T]$):
    the nonlinearity is bounded by $LM$ on $[-M,M]$. -/)]
theorem solution_terminal_eq (h : KeyPara R M L T δ) (F : lipClass M L)
    (v : InitialData (UnitAddTorus (Fin d)) R) :
    ∃ g : ℝ → C(UnitAddTorus (Fin d), ℝ), Continuous g ∧ (∀ τ, ‖g τ‖ ≤ L * M) ∧
      ((picardSystem d h).solution F v).val ⟨T, h.T_nonneg, le_rfl⟩ =
        UnitAddTorus.heatSemigroup (Fin d) T v.val +
          Duhamel.duhamelIntegral (UnitAddTorus.heatSemigroup (Fin d)) g T := by
  /-- The mild formulation (Lemma \ref{lem:no-torus-mild}) at $t=T$, the continuity of
  $\tau\mapsto F(u(\tau))$ and the bound of the nonlinear terms
  (Lemma \ref{lem:torus-fourier-rate-nonlinear-bound}). -/
  refine ⟨fun τ => Duhamel.superposition (extend F.val)
      (IccExtend h.T_nonneg ((picardSystem d h).solution F v).val τ),
    (lipschitzWith_superposition_extend d F).continuous.comp
      ((picardSystem d h).solution F v).val.continuous.Icc_extend',
    fun τ => norm_superposition_extend_le d F
      (((picardSystem d h).solution F v).norm_apply_le (projIcc 0 T h.T_nonneg τ)), ?_⟩
  exact solution_mild d h F v ⟨T, h.T_nonneg, le_rfl⟩

/-- **Duhamel form of the terminal value of the Picard-type FNO**: for `ℓ ≥ 1`,
`u^{(ℓ)}_{N,ρ}[v](T) = P_N (S(T) v + 𝒦[g](T))` with a continuous `g`, `‖g(τ)‖ ≤ L M`. -/
@[blueprint "lem:torus-holder-terminal-form"
  (statement := /-- (The Picard-type FNO.) Assume \eqref{key_para} and let $\rho$ be an
    admissible nonlinearity ($\rho(0)=0$, ${\rm Lip}_{[-M,M]}(\rho)\le L$;
    Definition \ref{def:no-nonlin-class}). For $N,\ell\in\mathbb N$ and $v\in U_{0,R}$ there
    is a continuous $g:\mathbb R\to C(\mathbb T^d)$ with $\|g(\tau)\|_{L^\infty}\le LM$ for
    all $\tau$ such that
    \[
      u^{(\ell+1)}_{N,\rho}[v](T)=S_N(T)v+\mathcal K_N[g](T)
      =P_N\Bigl(e^{T\Delta_{\mathbb T^d}}v
        +\int_0^Te^{(T-\tau)\Delta_{\mathbb T^d}}g(\tau)\,d\tau\Bigr),
    \]
    namely $g(\tau)=\rho(u^{(\ell)}_{N,\rho}[v](\tau))$: the terminal value of the FNO is
    the Fej\'er mean of a function of the same form as for the exact solution. -/)]
theorem fnoIterate_succ_terminal_eq (h : KeyPara R M L T δ) (N : ℕ) {ρ : ℝ → ℝ}
    (hρ : ρ ∈ nonlinClass M L) (ℓ : ℕ) (v : InitialData (UnitAddTorus (Fin d)) R) :
    ∃ g : ℝ → C(UnitAddTorus (Fin d), ℝ), Continuous g ∧ (∀ τ, ‖g τ‖ ≤ L * M) ∧
      (fnoIterate d N h.M_nonneg ρ (ℓ + 1) v).val ⟨T, h.T_nonneg, le_rfl⟩ =
        UnitAddTorus.fejerCutoff (Fin d) N (UnitAddTorus.heatSemigroup (Fin d) T v.val +
          Duhamel.duhamelIntegral (UnitAddTorus.heatSemigroup (Fin d)) g T) := by
  /-- Step 1. The iterates of the FNO use the values of $\rho$ on $[-M,M]$ only, so $\rho$
  can be replaced by the clamped extension of $G:=\rho|_{[-M,M]}\in\mathcal F_{M,L}$
  (Lemma \ref{lem:no-fno-nonlin-lipschitz}). -/
  have hcont := continuousOn_of_mem_nonlinClass hρ
  set G : lipClass M L := ⟨restrictNonlin M ρ, restrictNonlin_mem_lipClass hρ⟩ with hG
  have e1 : fnoIterate d N (T := T) h.M_nonneg ρ (ℓ + 1) v =
      fnoIterate d N h.M_nonneg (extend G.val) (ℓ + 1) v :=
    fnoIterate_congr d N h hρ (extend_mem_nonlinClass G.property)
      (fun r hr => (extend_restrictNonlin hcont hr).symm) (ℓ + 1) v
  /-- Step 2. Let $g(\tau):=G(u^{(\ell)}_{N,G}[v](\tau))$: it is continuous and bounded by
  $LM$ (Lemma \ref{lem:torus-fourier-rate-nonlinear-bound}), and by the Duhamel form of the
  approximate Picard map (Lemma \ref{lem:no-fno-duhamel-form}),
  $u^{(\ell+1)}_{N,G}[v](T)=S_N(T)v+\mathcal K_N[g](T)$. -/
  set g : ℝ → C(UnitAddTorus (Fin d), ℝ) := fun τ => Duhamel.superposition (extend G.val)
    (IccExtend h.T_nonneg (fnoIterate d N (R := R) (T := T) h.M_nonneg (extend G.val) ℓ v).val τ)
    with hg
  have hgc : Continuous g :=
    (lipschitzWith_superposition_extend d G).continuous.comp
      (fnoIterate d N (R := R) (T := T) h.M_nonneg (extend G.val) ℓ v).val.continuous.Icc_extend'
  have hgG : ∀ τ, ‖g τ‖ ≤ L * M := fun τ => norm_superposition_extend_le d G
    ((fnoIterate d N (R := R) (T := T) h.M_nonneg (extend G.val) ℓ v).norm_apply_le
      (projIcc 0 T h.T_nonneg τ))
  have e2 := approxPicardMap_apply d N h (extend_mem_nonlinClass G.property) v
    (fnoIterate d N h.M_nonneg (extend G.val) ℓ v) ⟨T, h.T_nonneg, le_rfl⟩
  /-- Step 3. The bounded operator $P_N$ commutes with the Duhamel integral
  (Lemma \ref{lem:torus-holder-fejer-duhamel}): $\mathcal K_N[g](T)=P_N\mathcal K[g](T)$. -/
  have e3 := UnitAddTorus.fejerCutoff_duhamelIntegral_heatSemigroup (ι := Fin d) N
    (T := T) (t := T) ⟨h.T_nonneg, le_rfl⟩ hgc.continuousOn
  refine ⟨g, hgc, hgG, ?_⟩
  calc (fnoIterate d N h.M_nonneg ρ (ℓ + 1) v).val ⟨T, h.T_nonneg, le_rfl⟩
      = UnitAddTorus.fejerCutoff (Fin d) N (UnitAddTorus.heatSemigroup (Fin d) T v.val) +
          Duhamel.duhamelIntegral (fun s => (UnitAddTorus.fejerCutoff (Fin d) N).comp
            (UnitAddTorus.heatSemigroup (Fin d) s)) g T := by
        rw [e1, fnoIterate_succ, e2]
        rfl
    _ = UnitAddTorus.fejerCutoff (Fin d) N (UnitAddTorus.heatSemigroup (Fin d) T v.val +
          Duhamel.duhamelIntegral (UnitAddTorus.heatSemigroup (Fin d)) g T) := by
        rw [e3, map_add]

/-- The Hölder constant of the Duhamel formula with an initial datum in `U_{0,R}` and a
nonlinear term bounded by `L M` is at most `B_term`. -/
@[blueprint "lem:torus-holder-terminal-const-le"
  (statement := /-- Under \eqref{key_para}, for $v\in U_{0,R}$,
    $C^{\rm heat}_{\gamma,d}\bigl(T^{-\gamma/2}\|v\|_{L^\infty}
      +LM\,T^{1-\gamma/2}/(1-\gamma/2)\bigr)\le B_{\rm term}$, because
    $\|v\|_{L^\infty}\le R$. -/)]
theorem heatHolderConst_mul_le_terminalHolderConst (h : KeyPara R M L T δ) (γ : ℝ)
    (v : InitialData (UnitAddTorus (Fin d)) R) :
    UnitAddTorus.heatHolderConst (Fin d) γ *
        (T ^ (-γ / 2) * ‖v.val‖ + L * M * (T ^ (1 - γ / 2) / (1 - γ / 2))) ≤
      terminalHolderConst d γ R M L T := by
  have h2 : T ^ (-γ / 2) * ‖v.val‖ ≤ T ^ (-γ / 2) * R :=
    mul_le_mul_of_nonneg_left v.norm_le (Real.rpow_nonneg h.T_nonneg _)
  exact mul_le_mul_of_nonneg_left (by linarith) (UnitAddTorus.heatHolderConst_nonneg (Fin d) γ)

/-- **The terminal value of the exact solution** is `γ`-Hölder with constant `B_term`, for
every input in `U_{0,R}` (`T > 0`). -/
@[blueprint "lem:torus-holder-terminal-solution"
  (title := /-- H\"older bound of the terminal value of the exact solution -/)
  (statement := /-- Assume \eqref{key_para}, $T>0$ and $0<\gamma\le1$. For any
    $F\in\mathcal F_{M,L}$ and any input $v\in U_{0,R}$, the terminal value
    $w=\mathcal G_F(v)(T)$ of the exact solution satisfies
    \[
      [w]_{C^{0,\gamma}}\le C_{\gamma,d}
      \left(T^{-\gamma/2}R+LM\int_0^T(T-\tau)^{-\gamma/2}\,d\tau\right)=B_{\rm term} .
    \]

    \emph{Formalization.} Unit torus, $C_{\gamma,d}=C^{\rm heat}_{\gamma,d}=2d\pi^{\gamma/2}$
    (Definition \ref{def:torus-holder-terminal-const}). The hypothesis $T>0$ is needed
    (\eqref{key_para} allows $T=0$, for which $w=v$ is an arbitrary element of $U_{0,R}$);
    $\gamma=1$ is allowed. -/)]
theorem isHolder_solution_terminal (h : KeyPara R M L T δ) (hT : 0 < T) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (F : lipClass M L)
    (v : InitialData (UnitAddTorus (Fin d)) R) :
    UnitAddTorus.IsHolder (terminalHolderConst d γ R M L T) γ
      (((picardSystem d h).solution F v).val ⟨T, h.T_nonneg, le_rfl⟩) := by
  /-- By the Duhamel form (Lemma \ref{lem:torus-holder-terminal-form}) and the heat
  semigroup estimate applied to the initial term and to the Duhamel term
  (Lemma \ref{lem:torus-holder-mild}), with $\|v\|_{L^\infty}\le R$ and
  $\|g(\tau)\|_{L^\infty}\le LM$. -/
  obtain ⟨g, hgc, hgG, e⟩ := solution_terminal_eq d h F v
  rw [e]
  exact (UnitAddTorus.isHolder_heatSemigroup_add_duhamelIntegral hγ0 hγ1 hT le_rfl v.val
    hgc.continuousOn fun τ _ => hgG τ).mono (heatHolderConst_mul_le_terminalHolderConst d h γ v)

/-- **The terminal value of the Picard-type FNO** is `γ`-Hölder with constant `B_term`, for
every input in `U_{0,R}`, every `N`, every depth `ℓ` and every admissible nonlinearity
(`T > 0`). -/
@[blueprint "lem:torus-holder-terminal-fno"
  (title := /-- H\"older bound of the terminal value of the Picard-type FNO -/)
  (statement := /-- Assume \eqref{key_para}, $T>0$ and $0<\gamma\le1$. For all
    $N,\ell\in\mathbb N$, every admissible nonlinearity $\rho$ ($\rho(0)=0$,
    ${\rm Lip}_{[-M,M]}(\rho)\le L$) and any input $v\in U_{0,R}$, the terminal value
    $w=u^{(\ell)}_{N,\rho}[v](T)$ of the Picard-type FNO satisfies
    \[
      [w]_{C^{0,\gamma}}\le C_{\gamma,d}
      \left(T^{-\gamma/2}R+LM\int_0^T(T-\tau)^{-\gamma/2}\,d\tau\right)=B_{\rm term} ,
    \]
    with the same constant as for the exact solution
    (Lemma \ref{lem:torus-holder-terminal-solution}): it does not depend on $N$, $\ell$ or
    $\rho$. -/)]
theorem isHolder_fnoIterate_terminal (h : KeyPara R M L T δ) (hT : 0 < T) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (N : ℕ) {ρ : ℝ → ℝ} (hρ : ρ ∈ nonlinClass M L) (ℓ : ℕ)
    (v : InitialData (UnitAddTorus (Fin d)) R) :
    UnitAddTorus.IsHolder (terminalHolderConst d γ R M L T) γ
      ((fnoIterate d N h.M_nonneg ρ ℓ v).val ⟨T, h.T_nonneg, le_rfl⟩) := by
  cases ℓ with
  | zero =>
    /-- Step 1. For $\ell=0$ the FNO is $0$, and $B_{\rm term}\ge0$. -/
    exact UnitAddTorus.isHolder_zero (terminalHolderConst_nonneg d h (by linarith)) γ
  | succ ℓ =>
    /-- Step 2. For $\ell\ge1$ the terminal value is the Fej\'er mean of a function of the
    Duhamel form (Lemma \ref{lem:torus-holder-terminal-form}), which is $\gamma$-H\"older
    with constant $B_{\rm term}$ (Lemma \ref{lem:torus-holder-mild}); Fej\'er averaging does
    not increase the H\"older seminorm (Lemma \ref{lem:torus-holder-fejer}). -/
    obtain ⟨g, hgc, hgG, e⟩ := fnoIterate_succ_terminal_eq d h N hρ ℓ v
    rw [e]
    exact ((UnitAddTorus.isHolder_heatSemigroup_add_duhamelIntegral hγ0 hγ1 hT le_rfl v.val
      hgc.continuousOn fun τ _ => hgG τ).mono
        (heatHolderConst_mul_le_terminalHolderConst d h γ v)).fejerCutoff N

/-- The terminal value of the Picard-type FNO `Γ^FNO_{N,ℓ,ρ}` of a ReLU network
`ρ ∈ 𝒩^ReLU_{H,M,L}` is `γ`-Hölder with constant `B_term` (`T > 0`). -/
@[blueprint "lem:torus-holder-terminal-fno"
  (statement := /-- (ReLU networks.) Assume \eqref{key_para}, $T>0$ and $0<\gamma\le1$. For
    all $N,\ell,H\in\mathbb N$, every $\rho\in\mathcal N^{\rm ReLU}_{H,M,L}$ and every
    $v\in U_{0,R}$,
    $[\Gamma^{\rm FNO}_{N,\ell,\rho}(v)(T)]_{C^{0,\gamma}}\le B_{\rm term}$. -/)]
theorem isHolder_fno_terminal (h : KeyPara R M L T δ) (hT : 0 < T) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (N ℓ : ℕ) {H : ℕ} {ρ : ShallowReLU H} (hρ : ρ ∈ reluClass H M L)
    (v : InitialData (UnitAddTorus (Fin d)) R) :
    UnitAddTorus.IsHolder (terminalHolderConst d γ R M L T) γ
      ((fno d N ℓ h.M_nonneg ρ v).val ⟨T, h.T_nonneg, le_rfl⟩) :=
  isHolder_fnoIterate_terminal d h hT hγ0 hγ1 N hρ ℓ v

/-- **Propagation of the Hölder constant by the exact solution** (`T ≥ 0`): if the input is
`γ`-Hölder with constant `A`, the terminal value is `γ`-Hölder with constant
`A + C^{heat}_{γ,d} L M T^{1-γ/2}/(1-γ/2)`. -/
@[blueprint "lem:torus-holder-terminal-propagate"
  (title := /-- Propagation of the H\"older constant to the terminal values -/)
  (statement := /-- Assume \eqref{key_para} and $0<\gamma\le1$. If $v\in U_{0,R}$ satisfies
    $[v]_{C^{0,\gamma}}\le A$, then for every $F\in\mathcal F_{M,L}$,
    \[
      [\mathcal G_F(v)(T)]_{C^{0,\gamma}}
      \le A+C^{\rm heat}_{\gamma,d}\,LM\,\frac{T^{1-\gamma/2}}{1-\gamma/2} :
    \]
    the heat semigroup does not increase the H\"older seminorm of the initial term. This
    bound holds for $T=0$ as well, where its right-hand side is $A$; unlike
    Lemma \ref{lem:torus-holder-terminal-solution} it is not uniform in the H\"older
    constant of the input. -/)]
theorem isHolder_solution_terminal_of_isHolder (h : KeyPara R M L T δ) {γ A : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (F : lipClass M L)
    {v : InitialData (UnitAddTorus (Fin d)) R} (hv : UnitAddTorus.IsHolder A γ v.val) :
    UnitAddTorus.IsHolder
      (A + UnitAddTorus.heatHolderConst (Fin d) γ * (L * M) * (T ^ (1 - γ / 2) / (1 - γ / 2)))
      γ (((picardSystem d h).solution F v).val ⟨T, h.T_nonneg, le_rfl⟩) := by
  /-- By the Duhamel form (Lemma \ref{lem:torus-holder-terminal-form}), the preservation of
  the H\"older seminorm by the heat semigroup
  (Lemma \ref{lem:torus-heat-holder-preserved}) and the bound of the Duhamel term
  (Lemma \ref{lem:torus-holder-duhamel}). -/
  obtain ⟨g, hgc, hgG, e⟩ := solution_terminal_eq d h F v
  rw [e]
  exact (hv.heatSemigroup T).add (UnitAddTorus.isHolder_duhamelIntegral_heatSemigroup hγ0 hγ1
    ⟨h.T_nonneg, le_rfl⟩ hgc.continuousOn fun τ _ => hgG τ)

/-- **Propagation of the Hölder constant by the Picard-type FNO** (`T ≥ 0`): if the input is
`γ`-Hölder with constant `A`, the terminal value is `γ`-Hölder with constant
`A + C^{heat}_{γ,d} L M T^{1-γ/2}/(1-γ/2)`. -/
@[blueprint "lem:torus-holder-terminal-propagate"
  (statement := /-- (The Picard-type FNO.) Assume \eqref{key_para} and $0<\gamma\le1$. If
    $v\in U_{0,R}$ satisfies $[v]_{C^{0,\gamma}}\le A$, then for all $N,\ell\in\mathbb N$ and
    every admissible nonlinearity $\rho$,
    $[u^{(\ell)}_{N,\rho}[v](T)]_{C^{0,\gamma}}
      \le A+C^{\rm heat}_{\gamma,d}\,LM\,T^{1-\gamma/2}/(1-\gamma/2)$. -/)]
theorem isHolder_fnoIterate_terminal_of_isHolder (h : KeyPara R M L T δ) {γ A : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (N : ℕ) {ρ : ℝ → ℝ} (hρ : ρ ∈ nonlinClass M L) (ℓ : ℕ)
    {v : InitialData (UnitAddTorus (Fin d)) R} (hv : UnitAddTorus.IsHolder A γ v.val) :
    UnitAddTorus.IsHolder
      (A + UnitAddTorus.heatHolderConst (Fin d) γ * (L * M) * (T ^ (1 - γ / 2) / (1 - γ / 2)))
      γ ((fnoIterate d N h.M_nonneg ρ ℓ v).val ⟨T, h.T_nonneg, le_rfl⟩) := by
  cases ℓ with
  | zero =>
    /-- Step 1. For $\ell=0$ the FNO is $0$, which is $\gamma$-H\"older with every constant
    for which some function is (Lemma \ref{lem:torus-holder-dominated}); the second term of
    the constant is nonnegative. -/
    have hc : 0 ≤ UnitAddTorus.heatHolderConst (Fin d) γ * (L * M) *
        (T ^ (1 - γ / 2) / (1 - γ / 2)) :=
      mul_nonneg (mul_nonneg (UnitAddTorus.heatHolderConst_nonneg (Fin d) γ)
        (mul_nonneg L.coe_nonneg h.M_nonneg))
        (div_nonneg (Real.rpow_nonneg h.T_nonneg _) (by linarith))
    have h0 : (fnoIterate d N (R := R) (T := T) h.M_nonneg ρ 0 v).val ⟨T, h.T_nonneg, le_rfl⟩ =
        0 := rfl
    rw [h0]
    refine (hv.of_abs_sub_le fun x y => ?_).mono (le_add_of_nonneg_right hc)
    simp
  | succ ℓ =>
    /-- Step 2. For $\ell\ge1$: the Duhamel form
    (Lemma \ref{lem:torus-holder-terminal-form}), as for the exact solution, and the
    Fej\'er mean (Lemma \ref{lem:torus-holder-fejer}). -/
    obtain ⟨g, hgc, hgG, e⟩ := fnoIterate_succ_terminal_eq d h N hρ ℓ v
    rw [e]
    exact ((hv.heatSemigroup T).add (UnitAddTorus.isHolder_duhamelIntegral_heatSemigroup hγ0
      hγ1 ⟨h.T_nonneg, le_rfl⟩ hgc.continuousOn fun τ _ => hgG τ)).fejerCutoff N

/-- **Invariance of the Hölder ball under the exact transition** (`T ≥ 0`): if
`B_term ≤ B` and the input is `γ`-Hölder with constant `B`, so is the terminal value of the
exact solution. -/
@[blueprint "lem:torus-holder-terminal-invariant"
  (title := /-- The terminal values of H\"older inputs -/)
  (statement := /-- Assume \eqref{key_para}, $0<\gamma\le1$ and $B_{\rm term}\le B$. If
    $v\in U_{0,R}$ satisfies $[v]_{C^{0,\gamma}}\le B$, then
    $[\mathcal G_F(v)(T)]_{C^{0,\gamma}}\le B$ for every $F\in\mathcal F_{M,L}$.
    ($T=0$ is allowed.) -/)]
theorem isHolder_solution_terminal_of_le (h : KeyPara R M L T δ) {γ B : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hB : terminalHolderConst d γ R M L T ≤ B) (F : lipClass M L)
    {v : InitialData (UnitAddTorus (Fin d)) R} (hv : UnitAddTorus.IsHolder B γ v.val) :
    UnitAddTorus.IsHolder B γ
      (((picardSystem d h).solution F v).val ⟨T, h.T_nonneg, le_rfl⟩) := by
  rcases h.T_nonneg.eq_or_lt with hT | hT
  · /-- Step 1. For $T=0$, by the propagation of the H\"older constant
    (Lemma \ref{lem:torus-holder-terminal-propagate}), whose second term vanishes. -/
    have h1 := isHolder_solution_terminal_of_isHolder d h hγ0 hγ1 F hv
    have h0 : T ^ (1 - γ / 2) = 0 := by
      rw [← hT]
      exact Real.zero_rpow (by linarith)
    rwa [h0, zero_div, mul_zero, add_zero] at h1
  · /-- Step 2. For $T>0$, by Lemma \ref{lem:torus-holder-terminal-solution}, for every
    input. -/
    exact (isHolder_solution_terminal d h hT hγ0 hγ1 F v).mono hB

/-- **Invariance of the Hölder ball under the transition of the Picard-type FNO** (`T ≥ 0`):
if `B_term ≤ B` and the input is `γ`-Hölder with constant `B`, so is the terminal value of the
FNO, for every `N`, `ℓ` and every admissible nonlinearity. -/
@[blueprint "lem:torus-holder-terminal-invariant"
  (statement := /-- (The Picard-type FNO.) Assume \eqref{key_para}, $0<\gamma\le1$ and
    $B_{\rm term}\le B$. If $v\in U_{0,R}$ satisfies $[v]_{C^{0,\gamma}}\le B$, then
    $[u^{(\ell)}_{N,\rho}[v](T)]_{C^{0,\gamma}}\le B$ for all $N,\ell\in\mathbb N$ and every
    admissible nonlinearity $\rho$. ($T=0$ is allowed.) -/)]
theorem isHolder_fnoIterate_terminal_of_le (h : KeyPara R M L T δ) {γ B : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hB : terminalHolderConst d γ R M L T ≤ B) (N : ℕ) {ρ : ℝ → ℝ}
    (hρ : ρ ∈ nonlinClass M L) (ℓ : ℕ) {v : InitialData (UnitAddTorus (Fin d)) R}
    (hv : UnitAddTorus.IsHolder B γ v.val) :
    UnitAddTorus.IsHolder B γ
      ((fnoIterate d N h.M_nonneg ρ ℓ v).val ⟨T, h.T_nonneg, le_rfl⟩) := by
  rcases h.T_nonneg.eq_or_lt with hT | hT
  · have h1 := isHolder_fnoIterate_terminal_of_isHolder d h hγ0 hγ1 N hρ ℓ hv
    have h0 : T ^ (1 - γ / 2) = 0 := by
      rw [← hT]
      exact Real.zero_rpow (by linarith)
    rwa [h0, zero_div, mul_zero, add_zero] at h1
  · exact (isHolder_fnoIterate_terminal d h hT hγ0 hγ1 N hρ ℓ v).mono hB

/-! ### The rollout states -/

/-- **The exact states `v_{j+1}`** are `γ`-Hölder with constant `B_term`, for every initial
datum in `U_{0,R}` (`T > 0`). -/
@[blueprint "lem:torus-holder-states-succ"
  (title := /-- The states after one block -/)
  (statement := /-- Assume \eqref{key_para}, $T>0$ and $0<\gamma\le1$. For every
    $F_\ast\in\mathcal F_{M,L}$, every $u_0\in U_{0,R}$ and every $j\in\mathbb N$, the exact
    state $v_{j+1}=\mathcal P_R(\Phi_\ast(v_j))$ satisfies
    $[v_{j+1}]_{C^{0,\gamma}}\le B_{\rm term}$: it is the clipping of a terminal value
    (Lemma \ref{lem:torus-holder-terminal-solution}), and the pointwise clipping does not
    increase the H\"older seminorm (Lemma \ref{lem:torus-holder-clip}). -/)]
theorem trueState_succ_mem_holderData (h : KeyPara R M L T δ) (hT : 0 < T) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (F : lipClass M L) (u₀ : InitialData (UnitAddTorus (Fin d)) R)
    (j : ℕ) :
    (picardSystem d h).trueState (torusTrace d h) F (j + 1) u₀ ∈
      holderData d R γ (terminalHolderConst d γ R M L T) := by
  rw [PicardSystem.trueState_succ]
  exact mem_holderData_iff.2 (UnitAddTorus.IsHolder.clip (a := -R) (b := R)
    (isHolder_solution_terminal d h hT hγ0 hγ1 F _) fun _ => rfl)

/-- **The approximate states `v̂_{j+1}`** of the Picard-type FNO are `γ`-Hölder with constant
`B_term`, for every initial datum in `U_{0,R}` (`T > 0`). -/
@[blueprint "lem:torus-holder-states-succ"
  (statement := /-- (Approximate states.) Assume \eqref{key_para}, $T>0$ and
    $0<\gamma\le1$. For all $N,\ell,H\in\mathbb N$, every
    $\rho\in\mathcal N^{\rm ReLU}_{H,M,L}$, every $u_0\in U_{0,R}$ and every
    $j\in\mathbb N$, the approximate state
    $\widehat v_{j+1}=\mathcal P_R(\Gamma^{\rm FNO}_{N,\ell,\rho}(\widehat v_j)(T))$
    satisfies $[\widehat v_{j+1}]_{C^{0,\gamma}}\le B_{\rm term}$
    (Lemma \ref{lem:torus-holder-terminal-fno} and Lemma \ref{lem:torus-holder-clip}). -/)]
theorem learnedState_succ_mem_holderData (h : KeyPara R M L T δ) (hT : 0 < T) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (N ℓ : ℕ) {H : ℕ} {ρ : ShallowReLU H}
    (hρ : ρ ∈ reluClass H M L) (u₀ : InitialData (UnitAddTorus (Fin d)) R) (j : ℕ) :
    PicardSystem.learnedState (torusTrace d h) (fno d N ℓ h.M_nonneg ρ) (j + 1) u₀ ∈
      holderData d R γ (terminalHolderConst d γ R M L T) := by
  rw [PicardSystem.learnedState_succ]
  exact mem_holderData_iff.2 (UnitAddTorus.IsHolder.clip (a := -R) (b := R)
    (isHolder_fno_terminal d h hT hγ0 hγ1 N ℓ hρ _) fun _ => rfl)

/-- **All exact states lie in the Hölder ball** `K` (`T ≥ 0`): if `B_term ≤ B` and
`u₀ ∈ K`, then `v_j(u₀) ∈ K` for every `j`. -/
@[blueprint "lem:torus-holder-states"
  (title := /-- The rollout states lie in the H\"older ball -/)
  (statement := /-- Assume \eqref{key_para}, $0<\gamma\le1$ and $B_{\rm term}\le B$, and let
    $K=\{v\in U_{0,R}:[v]_{C^{0,\gamma}}\le B\}$. For every $F_\ast\in\mathcal F_{M,L}$ and
    every $u_0\in K$, all exact states $v_j(u_0)$, $j\in\mathbb N$, belong to $K$ (the states
    are those of Definition \ref{def:no-rollout-true-state}, with the terminal trace and the
    clipping of Definition \ref{def:no-torus-rollout-trace}). -/)]
theorem trueState_mem_holderData (h : KeyPara R M L T δ) {γ B : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hB : terminalHolderConst d γ R M L T ≤ B) (F : lipClass M L)
    {u₀ : InitialData (UnitAddTorus (Fin d)) R} (hu₀ : u₀ ∈ holderData d R γ B) (j : ℕ) :
    (picardSystem d h).trueState (torusTrace d h) F j u₀ ∈ holderData d R γ B := by
  /-- Induction on $j$: $v_0=u_0\in K$, and $v_{j+1}=\mathcal P_R(\mathcal G_\ast(v_j)(T))$
  with $[\mathcal G_\ast(v_j)(T)]_{C^{0,\gamma}}\le B$
  (Lemma \ref{lem:torus-holder-terminal-invariant}); the clipping does not increase the
  H\"older seminorm (Lemma \ref{lem:torus-holder-clip}). -/
  induction j with
  | zero => exact hu₀
  | succ j ih =>
    rw [PicardSystem.trueState_succ]
    exact mem_holderData_iff.2 (UnitAddTorus.IsHolder.clip (a := -R) (b := R)
      (isHolder_solution_terminal_of_le d h hγ0 hγ1 hB F ih) fun _ => rfl)

/-- **All approximate states of the Picard-type FNO lie in the Hölder ball** `K` (`T ≥ 0`):
if `B_term ≤ B` and `u₀ ∈ K`, then `v̂_j(u₀) ∈ K` for every `j`, every `N`, `ℓ` and every
`ρ ∈ 𝒩^ReLU_{H,M,L}`. -/
@[blueprint "lem:torus-holder-states"
  (statement := /-- (Approximate states.) Assume \eqref{key_para}, $0<\gamma\le1$ and
    $B_{\rm term}\le B$. For all $N,\ell,H\in\mathbb N$, every
    $\rho\in\mathcal N^{\rm ReLU}_{H,M,L}$ and every $u_0\in K$, all approximate states
    $\widehat v_j(u_0)$, $j\in\mathbb N$, of the local model
    $\Gamma^{\rm FNO}_{N,\ell,\rho}$ (Definition \ref{def:no-rollout-learned-state}) belong
    to $K$. -/)]
theorem learnedState_mem_holderData (h : KeyPara R M L T δ) {γ B : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hB : terminalHolderConst d γ R M L T ≤ B) (N ℓ : ℕ) {H : ℕ}
    {ρ : ShallowReLU H} (hρ : ρ ∈ reluClass H M L)
    {u₀ : InitialData (UnitAddTorus (Fin d)) R} (hu₀ : u₀ ∈ holderData d R γ B) (j : ℕ) :
    PicardSystem.learnedState (torusTrace d h) (fno d N ℓ h.M_nonneg ρ) j u₀ ∈
      holderData d R γ B := by
  /-- Induction on $j$, as for the exact states, with the terminal value of the FNO
  (Lemma \ref{lem:torus-holder-terminal-invariant}). -/
  induction j with
  | zero => exact hu₀
  | succ j ih =>
    rw [PicardSystem.learnedState_succ]
    exact mem_holderData_iff.2 (UnitAddTorus.IsHolder.clip (a := -R) (b := R)
      (isHolder_fnoIterate_terminal_of_le d h hγ0 hγ1 hB N hρ ℓ ih) fun _ => rfl)

/-- **The rollout-relevant states lie in the Hölder ball** `K`: if `B_term ≤ B` and
`U₀ ⊆ K`, then `𝒱_κ(Γ^FNO_{N,ℓ,ρ}) ⊆ K` for all `κ`, `N`, `ℓ`, every
`ρ ∈ 𝒩^ReLU_{H,M,L}` and every `F_* ∈ 𝓕_{M,L}`. -/
@[blueprint "lem:torus-holder-states"
  (statement := /-- (The set $\mathcal V_\kappa$.) Assume \eqref{key_para}, $0<\gamma\le1$,
    $B_{\rm term}\le B$ and $U_0\subset K$. Then for all $\kappa,N,\ell,H\in\mathbb N$,
    every $\rho\in\mathcal N^{\rm ReLU}_{H,M,L}$ and every $F_\ast\in\mathcal F_{M,L}$,
    \[
      \mathcal V_\kappa\bigl(\Gamma^{\rm FNO}_{N,\ell,\rho}\bigr)\subset K
    \]
    (the set of Definition \ref{def:no-rollout-states}): all rollout states, including the
    exact states, lie in the common compact set $K$. -/)]
theorem rolloutStates_subset_holderData (h : KeyPara R M L T δ) {γ B : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hB : terminalHolderConst d γ R M L T ≤ B) (Fstar : lipClass M L)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : U₀ ⊆ holderData d R γ B)
    (κ N ℓ : ℕ) {H : ℕ} {ρ : ShallowReLU H} (hρ : ρ ∈ reluClass H M L) :
    (picardSystem d h).rolloutStates (torusTrace d h) Fstar U₀ κ (fno d N ℓ h.M_nonneg ρ) ⊆
      holderData d R γ B := by
  rintro v ⟨u₀, hu₀, j, -, rfl | rfl⟩
  · exact trueState_mem_holderData d h hγ0 hγ1 hB Fstar (hU₀ hu₀.1) j
  · exact learnedState_mem_holderData d h hγ0 hγ1 hB N ℓ hρ (hU₀ hu₀.1) j

/-- **The common compact set for the Sobolev ball of initial data**: with
`B = rolloutHolderConst`, which depends on `d, γ, s₀, R₀, R, M, L, T` only, all rollout states
of every Picard-type FNO and all exact states lie in `K = holderData d R γ B`. -/
@[blueprint "lem:torus-holder-states-sobolev"
  (title := /-- The common compact set of the rollout -/)
  (statement := /-- Assume \eqref{key_para}, let $0<\gamma\le1$, $\gamma<s_0-d/2$, let $U_0$
    be the Sobolev ball of initial data (Definition \ref{def:torus-sobolev-data}) and
    $B=\max\{C^{\rm Sob}_{\gamma,d,s_0}R_0,B_{\rm term}\}$
    (Definition \ref{def:torus-holder-rollout-const}). Then, for
    $K=\{v\in U_{0,R}:[v]_{C^{0,\gamma}}\le B\}$,
    \[
      \mathcal V_\kappa\bigl(\Gamma^{\rm FNO}_{N,\ell,\rho}\bigr)\subset K
      \qquad\text{for all }\kappa,N,\ell,H\in\mathbb N,\
      \rho\in\mathcal N^{\rm ReLU}_{H,M,L},\ F_\ast\in\mathcal F_{M,L} :
    \]
    all rollout states, including the exact states, lie in the common compact set $K$, and
    $B$ is independent of $N,\ell,\eta$ and $\kappa$. -/)]
theorem rolloutStates_sobolevData_subset_holderData (h : KeyPara R M L T δ) {s₀ γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hγs : γ < s₀ - (d : ℝ) / 2) (R₀ : ℝ) (Fstar : lipClass M L)
    (κ N ℓ : ℕ) {H : ℕ} {ρ : ShallowReLU H} (hρ : ρ ∈ reluClass H M L) :
    (picardSystem d h).rolloutStates (torusTrace d h) Fstar (sobolevData d R s₀ R₀) κ
        (fno d N ℓ h.M_nonneg ρ) ⊆
      holderData d R γ (rolloutHolderConst d s₀ γ R₀ R M L T) :=
  /- `U₀ ⊆ K` by the Sobolev embedding, and `B_term ≤ B`. -/
  rolloutStates_subset_holderData d h hγ0 hγ1 (le_max_right _ _) Fstar
    (sobolevData_subset_holderData_rolloutHolderConst d hγ0 hγ1 hγs R₀ R M L T) κ N ℓ hρ

/-- For an initial datum in the Sobolev ball, the exact state `v_j` and the approximate state
`v̂_j` of every Picard-type FNO lie in the common compact set, for every block index `j`
(no admissibility condition, no bound on `j`). -/
@[blueprint "lem:torus-holder-states-sobolev"
  (statement := /-- (All block indices.) Assume \eqref{key_para}, let $0<\gamma\le1$,
    $\gamma<s_0-d/2$ and let $K$ be the common compact set above. For every $u_0$ in the
    Sobolev ball of initial data, every $F_\ast\in\mathcal F_{M,L}$, all
    $N,\ell,H\in\mathbb N$, every $\rho\in\mathcal N^{\rm ReLU}_{H,M,L}$ and every
    $j\in\mathbb N$,
    \[
      v_j(u_0)\in K\qquad\text{and}\qquad\widehat v_j(u_0)\in K ,
    \]
    where $v_{j+1}=\mathcal P_R(\Phi_\ast(v_j))$ and
    $\widehat v_{j+1}=\mathcal P_R(\Gamma^{\rm FNO}_{N,\ell,\rho}(\widehat v_j)(T))$. Neither
    the admissibility of $u_0$ nor $j\le\kappa$ is needed. -/)]
theorem states_mem_holderData_of_mem_sobolevData (h : KeyPara R M L T δ) {s₀ γ R₀ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hγs : γ < s₀ - (d : ℝ) / 2) (Fstar : lipClass M L)
    (N ℓ : ℕ) {H : ℕ} {ρ : ShallowReLU H} (hρ : ρ ∈ reluClass H M L)
    {u₀ : InitialData (UnitAddTorus (Fin d)) R} (hu₀ : u₀ ∈ sobolevData d R s₀ R₀) (j : ℕ) :
    (picardSystem d h).trueState (torusTrace d h) Fstar j u₀ ∈
        holderData d R γ (rolloutHolderConst d s₀ γ R₀ R M L T) ∧
      PicardSystem.learnedState (torusTrace d h) (fno d N ℓ h.M_nonneg ρ) j u₀ ∈
        holderData d R γ (rolloutHolderConst d s₀ γ R₀ R M L T) := by
  have hu₀' := sobolevData_subset_holderData_rolloutHolderConst d hγ0 hγ1 hγs R₀ R M L T hu₀
  exact ⟨trueState_mem_holderData d h hγ0 hγ1 (le_max_right _ _) Fstar hu₀' j,
    learnedState_mem_holderData d h hγ0 hγ1 (le_max_right _ _) N ℓ hρ hu₀' j⟩

/-- Non-vacuity of the hypotheses on the parameters used in this module: `key_para` with
`T > 0`, and `0 < γ < min (s₀ - d/2, 1)` (here `d = 1`, `R = 1`, `M = 2`, `L = 1`,
`T = δ = 1/2`, `s₀ = 2`, `γ = 1/2`). -/
example : ∃ (R M : ℝ) (L : ℝ≥0) (T : ℝ) (δ : ℝ≥0) (s₀ γ : ℝ),
    KeyPara R M L T δ ∧ 0 < T ∧ 0 < γ ∧ γ < 1 ∧ γ < s₀ - ((1 : ℕ) : ℝ) / 2 :=
  ⟨1, 2, 1, 1 / 2, 1 / 2, 2, 1 / 2,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by
      rw [← NNReal.coe_lt_coe]
      norm_num⟩,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### The Fourier truncation rate on the Hölder ball -/

/-- The constant `C_γ · d · max (1, C^{heat}_{γ,d} / (1 - γ/2))` of the Fourier truncation
rate on the Hölder ball of initial data. -/
@[blueprint "def:torus-holder-rate-const"
  (title := /-- Constant of the Fourier truncation rate on the H\"older ball -/)
  (statement := /-- For $0<\gamma<1$ put
    \[
      C^{\rm H}_{\gamma,d}:=C_\gamma\,d\,
      \max\Bigl\{1,\ \frac{C^{\rm heat}_{\gamma,d}}{1-\gamma/2}\Bigr\},
    \]
    where $C_\gamma=1+\frac1{2(1-\gamma)}$ is the constant of the Fej\'er rate for H\"older
    functions (Definition \ref{def:fejer-holder-moment-const}) and
    $C^{\rm heat}_{\gamma,d}=2d\,\pi^{\gamma/2}$ (Definition
    \ref{def:torus-heat-holder-const}). It is the constant $C_{\gamma,d,s_0}$ of
    Proposition \ref{prop:F:fourier-rate} with the constant of the Sobolev embedding replaced
    by $1$; it depends on $\gamma$ and $d$ only. -/)]
noncomputable def holderRateConst (d : ℕ) (γ : ℝ) : ℝ :=
  UnitAddTorus.fejerMomentConst γ * d *
    max 1 (UnitAddTorus.heatHolderConst (Fin d) γ / (1 - γ / 2))

@[blueprint "lem:torus-holder-rate-const-nonneg"
  (title := /-- The constant of the rate on the H\"older ball is nonnegative -/)
  (statement := /-- For $\gamma<1$, $C^{\rm H}_{\gamma,d}\ge0$. -/)]
theorem holderRateConst_nonneg {γ : ℝ} (hγ1 : γ < 1) : 0 ≤ holderRateConst d γ :=
  mul_nonneg (mul_nonneg (UnitAddTorus.fejerMomentConst_pos hγ1).le (Nat.cast_nonneg d))
    (le_max_of_le_left zero_le_one)

/-- The first of the two constants in `holderRateConst` (initial data). -/
@[blueprint "lem:torus-holder-rate-const-ge"
  (statement := /-- For $\gamma<1$, $C_\gamma\,d\le C^{\rm H}_{\gamma,d}$. -/)]
theorem fejerMomentConst_mul_le_holderRateConst {γ : ℝ} (hγ1 : γ < 1) :
    UnitAddTorus.fejerMomentConst γ * d ≤ holderRateConst d γ := by
  have h0 : 0 ≤ UnitAddTorus.fejerMomentConst γ * (d : ℝ) :=
    mul_nonneg (UnitAddTorus.fejerMomentConst_pos hγ1).le (Nat.cast_nonneg d)
  calc UnitAddTorus.fejerMomentConst γ * d = UnitAddTorus.fejerMomentConst γ * d * 1 :=
        (mul_one _).symm
    _ ≤ holderRateConst d γ := mul_le_mul_of_nonneg_left (le_max_left _ _) h0

/-- The second of the two constants in `holderRateConst` (Duhamel term). -/
@[blueprint "lem:torus-holder-rate-const-ge"
  (statement := /-- For $\gamma<1$,
    $C_\gamma\,d\,C^{\rm heat}_{\gamma,d}/(1-\gamma/2)\le C^{\rm H}_{\gamma,d}$. -/)]
theorem fejerMomentConst_mul_heatHolderConst_le_holderRateConst {γ : ℝ} (hγ1 : γ < 1) :
    UnitAddTorus.fejerMomentConst γ * d *
        (UnitAddTorus.heatHolderConst (Fin d) γ / (1 - γ / 2)) ≤
      holderRateConst d γ :=
  mul_le_mul_of_nonneg_left (le_max_right _ _)
    (mul_nonneg (UnitAddTorus.fejerMomentConst_pos hγ1).le (Nat.cast_nonneg d))

/-- **The initial term for Hölder data**: if `f` is `γ`-Hölder with constant `A`, then
`‖S_N(t) f - e^{tΔ} f‖ ≤ C_γ d A (N + 1)^{-γ}` for every `t`. -/
@[blueprint "lem:torus-holder-rate-initial"
  (title := /-- Fourier truncation of the initial term, H\"older data -/)
  (statement := /-- Let $0<\gamma<1$ and let $f\in C(\mathbb T^d)$ be $\gamma$-H\"older with
    constant $A$. Then for all $N\in\mathbb N$ and $t\in\mathbb R$,
    \[
      \|S_N(t)f-e^{t\Delta_{\mathbb T^d}}f\|_{L^\infty(\mathbb T^d)}
      =\|(P_N-I)e^{t\Delta_{\mathbb T^d}}f\|_{L^\infty(\mathbb T^d)}
      \le C_\gamma\,d\,A\,(N+1)^{-\gamma} .
    \]
    In Remark \ref{rem:F:oracle-long-time-local-error}: ``the initial term is now bounded by
    $C_{\gamma,d}BN^{-\gamma}$''. -/)]
theorem norm_truncatedHeatSemigroup_sub_le_of_isHolder (N : ℕ) {γ A : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) {f : C(UnitAddTorus (Fin d), ℝ)} (hf : UnitAddTorus.IsHolder A γ f) (t : ℝ) :
    ‖truncatedHeatSemigroup d N t f - UnitAddTorus.heatSemigroup (Fin d) t f‖ ≤
      UnitAddTorus.fejerMomentConst γ * d * A * ((N : ℝ) + 1) ^ (-γ) := by
  /-- The heat semigroup does not increase the H\"older seminorm
  (Lemma \ref{lem:torus-heat-holder-preserved}); apply the Fej\'er rate for H\"older
  functions (\ref{eq:F:fejer-holder-rate}) to $e^{t\Delta}f$. -/
  have h2 := UnitAddTorus.norm_fejerCutoff_sub_le_of_isHolder N hγ0 hγ1 (hf.heatSemigroup t)
  rw [Fintype.card_fin] at h2
  rw [truncatedHeatSemigroup_apply]
  exact h2

/-- **Consistency of the Fourier truncation with a rate, Hölder data**: for a `γ`-Hölder
initial datum with constant `B ≥ 0`, the truncated and the exact Picard maps with the same
nonlinearity `G ∈ 𝓕_{M,L}` differ by at most
`C^H_{γ,d} (B + L M T^{1-γ/2}) (N + 1)^{-γ}` on `U_M`. -/
@[blueprint "lem:torus-holder-rate-consistency"
  (title := /-- Consistency of the Fourier truncation with a rate, H\"older data -/)
  (statement := /-- Assume \eqref{key_para}, let $0<\gamma<1$, $B\ge0$, and let
    $u_0\in U_{0,R}$ satisfy $[u_0]_{C^{0,\gamma}}\le B$. Then for all $N\in\mathbb N$,
    $G\in\mathcal F_{M,L}$ and $w\in U_M$,
    \[
      \left\|\mathcal T^N_{G,u_0}[w]-\mathcal T_{G,u_0}[w]\right\|_{L^\infty(Q_T)}
      \le C^{\rm H}_{\gamma,d}\left(B+LMT^{1-\frac\gamma2}\right)(N+1)^{-\gamma} .
    \]
    This is Lemma \ref{lem:torus-fourier-rate-consistency} with the initial term bounded by
    Lemma \ref{lem:torus-holder-rate-initial}; the Duhamel estimate is unchanged
    (Lemma \ref{lem:torus-fourier-rate-duhamel}). -/)]
theorem dist_approxPicardMap_picardMap_le_of_isHolder (h : KeyPara R M L T δ) (N : ℕ)
    {γ B : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 ≤ B) (G : lipClass M L)
    {u₀ : InitialData (UnitAddTorus (Fin d)) R} (hu₀ : UnitAddTorus.IsHolder B γ u₀.val)
    (w : SolutionSpace (UnitAddTorus (Fin d)) T M) :
    dist (approxPicardMap d N (extend G.val) u₀ w) (picardMap d G.val u₀ w) ≤
      holderRateConst d γ * (B + L * M * T ^ (1 - γ / 2)) * ((N : ℝ) + 1) ^ (-γ) := by
  have hT := h.T_nonneg
  have hM := h.M_nonneg
  have hC := holderRateConst_nonneg d hγ1
  have hrate : 0 ≤ ((N : ℝ) + 1) ^ (-γ) := Real.rpow_nonneg (by positivity) _
  have hTp : 0 ≤ T ^ (1 - γ / 2) := Real.rpow_nonneg hT _
  have hLM : 0 ≤ (L : ℝ) * M := mul_nonneg L.coe_nonneg hM
  have hE : 0 ≤ holderRateConst d γ * (B + L * M * T ^ (1 - γ / 2)) *
      ((N : ℝ) + 1) ^ (-γ) :=
    mul_nonneg (mul_nonneg hC (add_nonneg hB (mul_nonneg hLM hTp))) hrate
  rw [Subtype.dist_eq, ContinuousMap.dist_le hE]
  intro t
  have ht : (t : ℝ) ∈ Icc (0 : ℝ) T := t.property
  /-- Step 1 (Duhamel forms). With $g(\tau):=G(w(\tau))$, continuous and bounded by $LM$,
  \[
    \mathcal T^N_{G,u_0}[w](t)-\mathcal T_{G,u_0}[w](t)
    =(S_N(t)u_0-e^{t\Delta}u_0)+(\mathcal K_N-\mathcal K)[g](t) ,\qquad t\in[0,T].
  \] -/
  set g : ℝ → C(UnitAddTorus (Fin d), ℝ) :=
    fun τ => Duhamel.superposition (extend G.val) (IccExtend hT w.val τ) with hg
  have hgc : Continuous g :=
    (lipschitzWith_superposition_extend d G).continuous.comp w.val.continuous.Icc_extend'
  have hgG : ∀ τ ∈ Icc (0 : ℝ) (t : ℝ), ‖g τ‖ ≤ L * M := fun τ _ =>
    norm_superposition_extend_le d G (w.norm_apply_le (projIcc 0 T hT τ))
  have eA := approxPicardMap_apply d N h (extend_mem_nonlinClass G.property) u₀ w t
  have eB := picardMap_apply d h G.property u₀ w t
  have e1 : (approxPicardMap d N (extend G.val) u₀ w).val t - (picardMap d G.val u₀ w).val t =
      (truncatedHeatSemigroup d N t u₀.val - UnitAddTorus.heatSemigroup (Fin d) t u₀.val) +
        (truncatedDuhamel d N g t -
          Duhamel.duhamelIntegral (UnitAddTorus.heatSemigroup (Fin d)) g t) := by
    rw [eA, eB]
    exact add_sub_add_comm _ _ _ _
  rw [dist_eq_norm, e1]
  /-- Step 2. The first term is at most $C_\gamma dB(N+1)^{-\gamma}$
  (Lemma \ref{lem:torus-holder-rate-initial}) and the second one at most
  $C_\gamma dC^{\rm heat}_{\gamma,d}(N+1)^{-\gamma}LM\,t^{1-\gamma/2}/(1-\gamma/2)$
  (Lemma \ref{lem:torus-fourier-rate-duhamel}), with $t^{1-\gamma/2}\le T^{1-\gamma/2}$. -/
  have b1 := norm_truncatedHeatSemigroup_sub_le_of_isHolder d N hγ0 hγ1 hu₀ (t : ℝ)
  have b2 := norm_truncatedDuhamel_sub_duhamelIntegral_le d N hγ0 hγ1 ht hgc.continuousOn hgG
  have hpow : (t : ℝ) ^ (1 - γ / 2) ≤ T ^ (1 - γ / 2) :=
    Real.rpow_le_rpow ht.1 ht.2 (by linarith)
  have htp : 0 ≤ (t : ℝ) ^ (1 - γ / 2) := Real.rpow_nonneg ht.1 _
  /-- Step 3. Both constants are at most $C^{\rm H}_{\gamma,d}$
  (Definition \ref{def:torus-holder-rate-const}); add the two bounds. -/
  have c1 := fejerMomentConst_mul_le_holderRateConst d hγ1
  have c2 := fejerMomentConst_mul_heatHolderConst_le_holderRateConst d hγ1
  have d1 : UnitAddTorus.fejerMomentConst γ * d * B * ((N : ℝ) + 1) ^ (-γ) ≤
      holderRateConst d γ * (B * ((N : ℝ) + 1) ^ (-γ)) := by
    have := mul_le_mul_of_nonneg_right c1 (mul_nonneg hB hrate)
    calc UnitAddTorus.fejerMomentConst γ * d * B * ((N : ℝ) + 1) ^ (-γ)
        = UnitAddTorus.fejerMomentConst γ * d * (B * ((N : ℝ) + 1) ^ (-γ)) := by ring
      _ ≤ holderRateConst d γ * (B * ((N : ℝ) + 1) ^ (-γ)) := this
  have d2 : UnitAddTorus.fejerMomentConst γ * d * UnitAddTorus.heatHolderConst (Fin d) γ *
      ((N : ℝ) + 1) ^ (-γ) * (L * M) * ((t : ℝ) ^ (1 - γ / 2) / (1 - γ / 2)) ≤
      holderRateConst d γ * (L * M * T ^ (1 - γ / 2) * ((N : ℝ) + 1) ^ (-γ)) := by
    have h1 : (L : ℝ) * M * (t : ℝ) ^ (1 - γ / 2) * ((N : ℝ) + 1) ^ (-γ) ≤
        L * M * T ^ (1 - γ / 2) * ((N : ℝ) + 1) ^ (-γ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hLM) hrate
    have h2 := mul_le_mul c2 h1 (mul_nonneg (mul_nonneg hLM htp) hrate) hC
    calc UnitAddTorus.fejerMomentConst γ * d * UnitAddTorus.heatHolderConst (Fin d) γ *
          ((N : ℝ) + 1) ^ (-γ) * (L * M) * ((t : ℝ) ^ (1 - γ / 2) / (1 - γ / 2))
        = UnitAddTorus.fejerMomentConst γ * d *
            (UnitAddTorus.heatHolderConst (Fin d) γ / (1 - γ / 2)) *
          (L * M * (t : ℝ) ^ (1 - γ / 2) * ((N : ℝ) + 1) ^ (-γ)) := by ring
      _ ≤ holderRateConst d γ * (L * M * T ^ (1 - γ / 2) * ((N : ℝ) + 1) ^ (-γ)) := h2
  calc ‖(truncatedHeatSemigroup d N t u₀.val - UnitAddTorus.heatSemigroup (Fin d) t u₀.val) +
        (truncatedDuhamel d N g t -
          Duhamel.duhamelIntegral (UnitAddTorus.heatSemigroup (Fin d)) g t)‖
      ≤ ‖truncatedHeatSemigroup d N t u₀.val - UnitAddTorus.heatSemigroup (Fin d) t u₀.val‖ +
        ‖truncatedDuhamel d N g t -
          Duhamel.duhamelIntegral (UnitAddTorus.heatSemigroup (Fin d)) g t‖ := norm_add_le _ _
    _ ≤ holderRateConst d γ * (B * ((N : ℝ) + 1) ^ (-γ)) +
        holderRateConst d γ * (L * M * T ^ (1 - γ / 2) * ((N : ℝ) + 1) ^ (-γ)) :=
      add_le_add (b1.trans d1) (b2.trans d2)
    _ = holderRateConst d γ * (B + L * M * T ^ (1 - γ / 2)) * ((N : ℝ) + 1) ^ (-γ) := by
      ring

/-- **The recursion with the factor `δ`**, for an arbitrary one-step bound `E`: if the
truncated and the exact Picard maps with nonlinearity `G` and initial datum `u₀` differ by at
most `E` on `U_M`, then the iterates differ by at most `(1 - δ^ℓ)/(1 - δ) E`. -/
@[blueprint "lem:torus-holder-rate-recursion"
  (title := /-- The recursion of the Fourier truncation error -/)
  (statement := /-- Assume \eqref{key_para}, let $G\in\mathcal F_{M,L}$, $u_0\in U_{0,R}$,
    $N\in\mathbb N$, and let $E\in\mathbb R$ satisfy
    $\|\mathcal T^N_{G,u_0}[w]-\mathcal T_{G,u_0}[w]\|_{L^\infty(Q_T)}\le E$ for all
    $w\in U_M$. Then for all $\ell\in\mathbb N$,
    \[
      \left\|u^{(\ell)}_{N,G,u_0}-u^{(\ell)}_{G,u_0}\right\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}\,E .
    \]
    This is the recursion $d_{N,j+1}\le\delta d_{N,j}+E$, $d_{N,0}=0$, of the proof of
    Proposition \ref{prop:F:fourier-rate}, for one $G$ and one $u_0$. -/)]
theorem dist_fnoIterate_iterate_le_of_forall (h : KeyPara R M L T δ) (N : ℕ)
    (G : lipClass M L) (u₀ : InitialData (UnitAddTorus (Fin d)) R) {E : ℝ}
    (hE : ∀ w : SolutionSpace (UnitAddTorus (Fin d)) T M,
      dist (approxPicardMap d N (extend G.val) u₀ w) (picardMap d G.val u₀ w) ≤ E) (ℓ : ℕ) :
    dist (fnoIterate d N h.M_nonneg (extend G.val) ℓ u₀) ((picardSystem d h).iterate G ℓ u₀) ≤
      (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * E := by
  have hδ1 : (δ : ℝ) < 1 := by exact_mod_cast h.δ_lt_one
  have hδ0 : (0 : ℝ) ≤ δ := δ.coe_nonneg
  /-- Step 1. Induction on $\ell$; both iterates are $0$ for $\ell=0$. -/
  induction ℓ with
  | zero =>
    rw [fnoIterate_zero, iterate_zero, dist_self, pow_zero, sub_self, zero_div, zero_mul]
  | succ ℓ ih =>
    /-- Step 2. By the triangle inequality, the $\delta$-contractivity of
    $\mathcal T^N_{G,u_0}$ (\eqref{eq:F:approx-picard-con}) and the one-step bound at
    $w=u^{(\ell)}_{G,u_0}$,
    $\|u^{(\ell+1)}_{N,G,u_0}-u^{(\ell+1)}_{G,u_0}\|
      \le\delta\|u^{(\ell)}_{N,G,u_0}-u^{(\ell)}_{G,u_0}\|+E$. -/
    have hG := extend_mem_nonlinClass G.property
    have e1 := dist_approxPicardMap_le d N h hG u₀
      (fnoIterate d N h.M_nonneg (extend G.val) ℓ u₀) ((picardSystem d h).iterate G ℓ u₀)
    have e2 := hE ((picardSystem d h).iterate G ℓ u₀)
    have e4 := dist_triangle
      (approxPicardMap d N (extend G.val) u₀ (fnoIterate d N h.M_nonneg (extend G.val) ℓ u₀))
      (approxPicardMap d N (extend G.val) u₀ ((picardSystem d h).iterate G ℓ u₀))
      (picardMap d G.val u₀ ((picardSystem d h).iterate G ℓ u₀))
    have e5 := mul_le_mul_of_nonneg_left ih hδ0
    /-- Step 3. $\delta\cdot\frac{1-\delta^\ell}{1-\delta}+1
      =\frac{1-\delta^{\ell+1}}{1-\delta}$. -/
    have e6 : (1 - (δ : ℝ) ^ (ℓ + 1)) / (1 - (δ : ℝ)) * E =
        (δ : ℝ) * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * E) + E := by
      have hne : (1 - (δ : ℝ)) ≠ 0 := by linarith
      field_simp
      ring
    rw [fnoIterate_succ, iterate_succ, e6]
    linarith

/-- **Fourier truncation of the Picard iterates with a rate, Hölder data**: for a `γ`-Hölder
initial datum with constant `B ≥ 0`,
`‖u^{(ℓ)}_{N,G,u₀} - u^{(ℓ)}_{G,u₀}‖ ≤ (1 - δ^ℓ)/(1 - δ) C^H_{γ,d} (B + L M T^{1-γ/2})
(N + 1)^{-γ}`. -/
@[blueprint "lem:torus-holder-rate-iterate"
  (title := /-- Fourier truncation of the Picard iterates with a rate, H\"older data -/)
  (statement := /-- Assume \eqref{key_para}, let $0<\gamma<1$, $B\ge0$, and let
    $u_0\in U_{0,R}$ satisfy $[u_0]_{C^{0,\gamma}}\le B$. Then for all
    $\ell,N\in\mathbb N$ and $G\in\mathcal F_{M,L}$,
    \[
      \left\|u^{(\ell)}_{N,G,u_0}-u^{(\ell)}_{G,u_0}\right\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}\,
        C^{\rm H}_{\gamma,d}\left(B+LMT^{1-\frac\gamma2}\right)(N+1)^{-\gamma} .
    \] -/)]
theorem dist_fnoIterate_iterate_le_of_isHolder (h : KeyPara R M L T δ) {γ B : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 ≤ B) (ℓ N : ℕ) (G : lipClass M L)
    {u₀ : InitialData (UnitAddTorus (Fin d)) R} (hu₀ : UnitAddTorus.IsHolder B γ u₀.val) :
    dist (fnoIterate d N h.M_nonneg (extend G.val) ℓ u₀) ((picardSystem d h).iterate G ℓ u₀) ≤
      (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) *
        (holderRateConst d γ * (B + L * M * T ^ (1 - γ / 2)) * ((N : ℝ) + 1) ^ (-γ)) :=
  /- The recursion with the one-step bound for Hölder data. -/
  dist_fnoIterate_iterate_le_of_forall d h N G u₀
    (dist_approxPicardMap_picardMap_le_of_isHolder d h N hγ0 hγ1 hB G hu₀) ℓ

/-- **The Fourier truncation rate on the Hölder ball** `K = holderData d R γ B`, without a
sign condition on `B` (with `max B 0`):
`a_{N,K}(ℓ) ≤ C^H_{γ,d} (1 - δ^ℓ)/(1 - δ) (max B 0 + L M T^{1-γ/2}) (N + 1)^{-γ}` for all
`N` and `ℓ`. -/
@[blueprint "lem:torus-holder-rate"
  (title := /-- Fourier truncation rate on the H\"older ball -/)
  (statement := /-- Assume \eqref{key_para}, let $0<\gamma<1$, $B\in\mathbb R$ and
    $K=\{v\in U_{0,R}:[v]_{C^{0,\gamma}}\le B\}$, and define $a_{N,K}(\ell)$ as $a_N(\ell)$
    (\eqref{eq:F:a-N-ell-definition}) with $U_0$ replaced by $K$. Then for all
    $\ell,N\in\mathbb N$,
    \[
      a_{N,K}(\ell)\le C^{\rm H}_{\gamma,d}\,\frac{1-\delta^\ell}{1-\delta}
      \left(\max\{B,0\}+LMT^{1-\frac\gamma2}\right)(N+1)^{-\gamma} ,
    \]
    with the explicit constant $C^{\rm H}_{\gamma,d}$ of
    Definition \ref{def:torus-holder-rate-const}. This is the proof of
    Proposition \ref{prop:F:fourier-rate} in which the initial term is bounded by
    $C_\gamma dB(N+1)^{-\gamma}$ and the Duhamel estimate is unchanged. (For $B<0$ and
    $d\ge1$ the set $K$ is empty and $a_{N,K}(\ell)=0$.) -/)]
theorem fourierError_holderData_le (h : KeyPara R M L T δ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (B : ℝ) (ℓ N : ℕ) :
    fourierError d h (holderData d R γ B) ℓ N ≤
      holderRateConst d γ * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ))) *
        (max B 0 + L * M * T ^ (1 - γ / 2)) * ((N : ℝ) + 1) ^ (-γ) := by
  have hc : 0 ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) := (picardSystem d h).geomFactor_nonneg ℓ
  have hC := holderRateConst_nonneg d hγ1
  have hrate : 0 ≤ ((N : ℝ) + 1) ^ (-γ) := Real.rpow_nonneg (by positivity) _
  have hLMT : 0 ≤ (L : ℝ) * M * T ^ (1 - γ / 2) :=
    mul_nonneg (mul_nonneg L.coe_nonneg h.M_nonneg) (Real.rpow_nonneg h.T_nonneg _)
  have hrhs : 0 ≤ holderRateConst d γ * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ))) *
      (max B 0 + L * M * T ^ (1 - γ / 2)) * ((N : ℝ) + 1) ^ (-γ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC hc) (add_nonneg (le_max_right _ _) hLMT)) hrate
  /-- The supremum defining $a_{N,K}(\ell)$ is over $G\in\mathcal F_{M,L}$ and $u_0\in K$;
  each $u_0\in K$ is $\gamma$-H\"older with the constant $\max\{B,0\}\ge0$, and each term is
  bounded by Lemma \ref{lem:torus-holder-rate-iterate}. The right-hand side is nonnegative
  (`Real.iSup\_le`). -/
  refine Real.iSup_le (fun p => ?_) hrhs
  obtain ⟨G, u₀, hu₀⟩ := p
  have hu₀' : UnitAddTorus.IsHolder (max B 0) γ u₀.val :=
    UnitAddTorus.IsHolder.mono hu₀ (le_max_left _ _)
  have h1 := dist_fnoIterate_iterate_le_of_isHolder d h hγ0 hγ1 (le_max_right B 0) ℓ N G hu₀'
  refine h1.trans (le_of_eq ?_)
  ring

/-- The Fourier truncation rate on the Hölder ball for `B ≥ 0`:
`a_{N,K}(ℓ) ≤ C^H_{γ,d} (1 - δ^ℓ)/(1 - δ) (B + L M T^{1-γ/2}) (N + 1)^{-γ}`. -/
@[blueprint "lem:torus-holder-rate"
  (statement := /-- (Nonnegative $B$.) Assume \eqref{key_para}, $0<\gamma<1$ and $B\ge0$.
    Then for all $\ell,N\in\mathbb N$,
    \[
      a_{N,K}(\ell)\le C^{\rm H}_{\gamma,d}\,\frac{1-\delta^\ell}{1-\delta}
      \left(B+LMT^{1-\frac\gamma2}\right)(N+1)^{-\gamma} .
    \] -/)]
theorem fourierError_holderData_le_of_nonneg (h : KeyPara R M L T δ) {γ B : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hB : 0 ≤ B) (ℓ N : ℕ) :
    fourierError d h (holderData d R γ B) ℓ N ≤
      holderRateConst d γ * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ))) *
        (B + L * M * T ^ (1 - γ / 2)) * ((N : ℝ) + 1) ^ (-γ) := by
  have h1 := fourierError_holderData_le d h hγ0 hγ1 B ℓ N
  rwa [max_eq_left hB] at h1

/-- The Fourier truncation rate on the Hölder ball in the form of the paper, with `N^{-γ}`,
for `1 ≤ N`. -/
@[blueprint "lem:torus-holder-rate-pos"
  (title := /-- Fourier truncation rate on the H\"older ball, form of the paper -/)
  (statement := /-- Assume \eqref{key_para}, $0<\gamma<1$ and $B\ge0$. Then for all
    $\ell\in\mathbb N$ and all integers $N\ge1$,
    \[
      a_{N,K}(\ell)\le C^{\rm H}_{\gamma,d}\,\frac{1-\delta^\ell}{1-\delta}
      \left(B+LMT^{1-\frac\gamma2}\right)N^{-\gamma} .
    \]
    ($N=0$ is excluded: $N^{-\gamma}$ is infinite there.) -/)]
theorem fourierError_holderData_le_of_pos (h : KeyPara R M L T δ) {γ B : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hB : 0 ≤ B) (ℓ : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    fourierError d h (holderData d R γ B) ℓ N ≤
      holderRateConst d γ * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ))) *
        (B + L * M * T ^ (1 - γ / 2)) * (N : ℝ) ^ (-γ) := by
  /-- $(N+1)^{-\gamma}\le N^{-\gamma}$ for $N\ge1$, and the coefficient is nonnegative. -/
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ((N : ℝ) + 1) ^ (-γ) ≤ (N : ℝ) ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos hN' (by linarith) (by linarith)
  have hc : 0 ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) := (picardSystem d h).geomFactor_nonneg ℓ
  have hcoef : 0 ≤ holderRateConst d γ * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ))) *
      (B + L * M * T ^ (1 - γ / 2)) :=
    mul_nonneg (mul_nonneg (holderRateConst_nonneg d hγ1) hc)
      (add_nonneg hB (mul_nonneg (mul_nonneg L.coe_nonneg h.M_nonneg)
        (Real.rpow_nonneg h.T_nonneg _)))
  exact (fourierError_holderData_le_of_nonneg d h hγ0 hγ1 hB ℓ N).trans
    (mul_le_mul_of_nonneg_left h1 hcoef)

/-- **The rate `a_{N,K}(ℓ) ≤ C (N + 1)^{-γ}`, uniformly in `ℓ`**, for all `N`: the constant
`C^H_{γ,d} (max B 0 + L M T^{1-γ/2}) / (1 - δ)` does not depend on `N`, `ℓ` (or `η`, `κ`). -/
@[blueprint "lem:torus-holder-rate-uniform"
  (title := /-- Fourier truncation rate on the H\"older ball, uniformly in the depth -/)
  (statement := /-- Assume \eqref{key_para}, let $0<\gamma<1$ and $B\in\mathbb R$. Then for
    all $\ell,N\in\mathbb N$,
    \[
      a_{N,K}(\ell)\le\frac{C^{\rm H}_{\gamma,d}}{1-\delta}
      \left(\max\{B,0\}+LMT^{1-\frac\gamma2}\right)(N+1)^{-\gamma} .
    \] -/)]
theorem fourierError_holderData_le_const_mul_rpow_add_one (h : KeyPara R M L T δ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (B : ℝ) (ℓ N : ℕ) :
    fourierError d h (holderData d R γ B) ℓ N ≤
      holderRateConst d γ / (1 - (δ : ℝ)) * (max B 0 + L * M * T ^ (1 - γ / 2)) *
        ((N : ℝ) + 1) ^ (-γ) := by
  have hδ1 : (δ : ℝ) < 1 := by exact_mod_cast h.δ_lt_one
  have hδ0 : (0 : ℝ) ≤ δ := δ.coe_nonneg
  have hC := holderRateConst_nonneg d hγ1
  have hLMT : 0 ≤ (L : ℝ) * M * T ^ (1 - γ / 2) :=
    mul_nonneg (mul_nonneg L.coe_nonneg h.M_nonneg) (Real.rpow_nonneg h.T_nonneg _)
  have hB : 0 ≤ max B 0 + L * M * T ^ (1 - γ / 2) := add_nonneg (le_max_right _ _) hLMT
  have hrate : 0 ≤ ((N : ℝ) + 1) ^ (-γ) := Real.rpow_nonneg (by positivity) _
  /-- $\frac{1-\delta^\ell}{1-\delta}\le\frac1{1-\delta}$; apply
  Lemma \ref{lem:torus-holder-rate}. -/
  have h2 : (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) ≤ 1 / (1 - (δ : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg hδ0 ℓ]) (by linarith)
  have h3 : holderRateConst d γ * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ))) ≤
      holderRateConst d γ / (1 - (δ : ℝ)) := by
    rw [div_eq_mul_one_div (holderRateConst d γ)]
    exact mul_le_mul_of_nonneg_left h2 hC
  exact (fourierError_holderData_le d h hγ0 hγ1 B ℓ N).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hB) hrate)

/-- **The rate `a_{N,K}(ℓ) ≤ C_γ N^{-γ}`, uniformly in `ℓ`** (and `κ`), for `N ≥ 1`. -/
@[blueprint "lem:torus-holder-rate-uniform"
  (statement := /-- (Form of the paper.) Assume \eqref{key_para}, let $0<\gamma<1$ and
    $B\in\mathbb R$. Then for all $\ell\in\mathbb N$ and all integers $N\ge1$,
    \[
      a_{N,K}(\ell)\le\frac{C^{\rm H}_{\gamma,d}}{1-\delta}
      \left(\max\{B,0\}+LMT^{1-\frac\gamma2}\right)N^{-\gamma} :
    \]
    $a_{N,K}(\ell)\le C_\gamma N^{-\gamma}$ uniformly in $\ell$ and $\kappa$, with a
    constant $C_\gamma$ that depends on $d,\gamma,B,M,L,T,\delta$ only. -/)]
theorem fourierError_holderData_le_const_mul_rpow (h : KeyPara R M L T δ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (B : ℝ) (ℓ : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    fourierError d h (holderData d R γ B) ℓ N ≤
      holderRateConst d γ / (1 - (δ : ℝ)) * (max B 0 + L * M * T ^ (1 - γ / 2)) *
        (N : ℝ) ^ (-γ) := by
  have hδ1 : (δ : ℝ) < 1 := by exact_mod_cast h.δ_lt_one
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ((N : ℝ) + 1) ^ (-γ) ≤ (N : ℝ) ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos hN' (by linarith) (by linarith)
  have hcoef : 0 ≤ holderRateConst d γ / (1 - (δ : ℝ)) *
      (max B 0 + L * M * T ^ (1 - γ / 2)) :=
    mul_nonneg (div_nonneg (holderRateConst_nonneg d hγ1) (by linarith))
      (add_nonneg (le_max_right _ _) (mul_nonneg (mul_nonneg L.coe_nonneg h.M_nonneg)
        (Real.rpow_nonneg h.T_nonneg _)))
  exact (fourierError_holderData_le_const_mul_rpow_add_one d h hγ0 hγ1 B ℓ N).trans
    (mul_le_mul_of_nonneg_left h1 hcoef)

/-! ### The local error and the block-wise risk of the oracle implementation

This section uses the bounds on a compact set of `NeuralOperator/Torus/Rollout.lean`
(`dist_fno_solution_le`, `localError_fno_oracle_le`, `blockRisk_fno_oracle_le`), in which the
truncation term is `M δ^ℓ`. -/

section OracleLocalError

/-- **The sup bound on the common compact set**: if the network `ρ` approximates
`F ∈ 𝓕_{M,L}` within `η`, then for every `v ∈ K = holderData d R γ B`,
`‖Γ^FNO_{N,ℓ,ρ}(v) - 𝒢_F(v)‖ ≤ M δ^ℓ + (1-δ^ℓ)/(1-δ) T η + a_{N,K}(ℓ)`. -/
@[blueprint "lem:torus-holder-oracle-sup"
  (title := /-- Sup bound on the common compact set -/)
  (statement := /-- Assume \eqref{key_para}. Let $F\in\mathcal F_{M,L}$, let the ReLU network
    $\rho_F$ satisfy \eqref{eq:F:rho-F-approx} with $\eta$, and let
    $K=\{v\in U_{0,R}:[v]_{C^{0,\gamma}}\le B\}$ ($\gamma,B\in\mathbb R$). Then for all
    $\ell$, $N$,
    \[
      \sup_{v\in K}
      \left\|\Gamma^{\rm FNO}_{N,\ell,\rho_F}(v)-\mathcal G_F(v)\right\|_{L^\infty(Q_T)}
      \le M\delta^\ell+\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_{N,K}(\ell) .
    \]
    (The implementation bound \eqref{eq:F:implementation-sup-error} with $U_0$ replaced by
    $K$ and the Picard truncation bound $\|u^{(\ell)}_{F,v}-\mathcal G_F(v)\|\le M\delta^\ell$;
    Lean: `dist\_fno\_solution\_le`.) -/)]
theorem dist_fno_solution_le_of_mem_holderData (h : KeyPara R M L T δ) {γ B : ℝ} (ℓ N : ℕ)
    {H : ℕ} {η : ℝ} {F : lipClass M L} {ρ : ShallowReLU H} (hρ : IsReLUApprox L η F.val ρ)
    {v : InitialData (UnitAddTorus (Fin d)) R} (hv : v ∈ holderData d R γ B) :
    dist (fno d N ℓ h.M_nonneg ρ v) ((picardSystem d h).solution F v) ≤
      M * (δ : ℝ) ^ ℓ + (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η +
        fourierError d h (holderData d R γ B) ℓ N :=
  dist_fno_solution_le d h ℓ N hρ hv

/-- **The rollout-relevant local error of the oracle Picard-type FNO**, for the Sobolev ball
of initial data: `ε_loc^{[κ]} ≤ M δ^ℓ + (1-δ^ℓ)/(1-δ) T η + a_{N,K}(ℓ)` with
`K = holderData d R γ (rolloutHolderConst …)`, without any hypothesis on the rollout states. -/
@[blueprint "lem:torus-holder-oracle-local-error"
  (title := /-- Local error of the oracle implementation -/)
  (statement := /-- Assume \eqref{key_para}, let $0<\gamma\le1$, $\gamma<s_0-d/2$, let $U_0$
    be the Sobolev ball of initial data and $K$ the common compact set of
    Lemma \ref{lem:torus-holder-states-sobolev}. Let $F_\ast\in\mathcal F_{M,L}$ and let
    $\rho_{F_\ast}$ satisfy \eqref{eq:F:rho-F-approx} for $F_\ast$ with $\eta$. Then for all
    $\kappa,N,\ell\in\mathbb N$,
    \[
      \varepsilon_{{\rm loc},N,\ell,\eta}^{[\kappa]}
      \le M\delta^\ell+\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_{N,K}(\ell) ,
    \]
    where $\varepsilon_{\rm loc}^{[\kappa]}$ is the rollout-relevant local error
    \eqref{local_error} of $\Gamma^{\rm FNO}_{N,\ell,\rho_{F_\ast}}$. The inclusion
    $\mathcal V_\kappa\subset K$ is proved (Lemma \ref{lem:torus-holder-states-sobolev}),
    not assumed. -/)]
theorem localError_fno_oracle_le_holder (h : KeyPara R M L T δ) {s₀ γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hγs : γ < s₀ - (d : ℝ) / 2) (R₀ : ℝ) (Fstar : lipClass M L) (κ N ℓ : ℕ)
    {H : ℕ} {η : ℝ} {ρ : ShallowReLU H} (hρ : IsReLUApprox L η Fstar.val ρ) :
    ((picardSystem d h).localError (torusTrace d h) Fstar (sobolevData d R s₀ R₀) κ
        (fno d N ℓ h.M_nonneg ρ)).toReal ≤
      M * (δ : ℝ) ^ ℓ + (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η +
        fourierError d h (holderData d R γ (rolloutHolderConst d s₀ γ R₀ R M L T)) ℓ N :=
  localError_fno_oracle_le d h Fstar κ N ℓ hρ
    (rolloutStates_sobolevData_subset_holderData d h hγ0 hγ1 hγs R₀ Fstar κ N ℓ hρ.mem)

/-- **The block-wise risk of the oracle Picard-type FNO**, for the Sobolev ball of initial
data: `L_j^block ≤ (∑_{r=0}^{j} (1/(1-δ))^r)² (M δ^ℓ + (1-δ^ℓ)/(1-δ) T η + a_{N,K}(ℓ))²`
with `K = holderData d R γ (rolloutHolderConst …)`, without any hypothesis on the rollout
states. -/
@[blueprint "lem:torus-holder-oracle-block-risk"
  (title := /-- Block-wise risk of the oracle implementation -/)
  (statement := /-- Assume \eqref{key_para}, let $0<\gamma\le1$, $\gamma<s_0-d/2$, let $U_0$
    be the Sobolev ball of initial data and $K$ the common compact set of
    Lemma \ref{lem:torus-holder-states-sobolev}. Let $F_\ast\in\mathcal F_{M,L}$, let
    $\rho_{F_\ast}$ satisfy \eqref{eq:F:rho-F-approx} for $F_\ast$ with $\eta$, and let
    $\Pi$, $\mu$ be probability measures on $U_{0,R}$ and $Q_T$ with
    $\Pi(U_0^{[\kappa]})>0$. Then for all $N,\ell\in\mathbb N$ and every
    $j=0,\ldots,\kappa-1$,
    \[
      L_j^{\rm block}\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{F_\ast}}\right]
      \le\left(\sum_{r=0}^j\left(\frac1{1-\delta}\right)^r\right)^2
      \left(M\delta^\ell+\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_{N,K}(\ell)\right)^2 .
    \] -/)]
theorem blockRisk_fno_oracle_le_holder (h : KeyPara R M L T δ) {s₀ γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hγs : γ < s₀ - (d : ℝ) / 2) (R₀ : ℝ) (Fstar : lipClass M L)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ] (κ N ℓ : ℕ)
    {H : ℕ} {η : ℝ} {ρ : ShallowReLU H} (hρ : IsReLUApprox L η Fstar.val ρ)
    (hpos : ν ((picardSystem d h).admissibleSet (torusTrace d h) Fstar
      (sobolevData d R s₀ R₀) κ) ≠ 0) {j : ℕ} (hj : j < κ) :
    (picardSystem d h).blockRisk (torusTrace d h) Fstar ν μ (sobolevData d R s₀ R₀) κ
        (fno d N ℓ h.M_nonneg ρ) j ≤
      (∑ r ∈ Finset.range (j + 1), (1 / (1 - (δ : ℝ))) ^ r) ^ 2 *
        (M * (δ : ℝ) ^ ℓ + (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η +
          fourierError d h (holderData d R γ (rolloutHolderConst d s₀ γ R₀ R M L T)) ℓ N) ^ 2 := by
  /-- $U_0$ is compact (Lemma \ref{lem:torus-sobolev-data-compact}, $s_0>d/2$), hence a Borel
  set; $\mathcal V_\kappa\subset K$ by Lemma \ref{lem:torus-holder-states-sobolev}; apply
  the long-time bound \eqref{eq:F:long-time-fno-bound} with the sup bound of
  Lemma \ref{lem:torus-holder-oracle-sup} (Lean: `blockRisk\_fno\_oracle\_le`). -/
  have hs : (d : ℝ) / 2 < s₀ := by linarith
  exact blockRisk_fno_oracle_le d h Fstar ν μ
    (isCompact_sobolevData hs R R₀).isClosed.measurableSet κ N ℓ hρ
    (rolloutStates_sobolevData_subset_holderData d h hγ0 hγ1 hγs R₀ Fstar κ N ℓ hρ.mem) hpos hj

/-- **The block-wise risk of the oracle Picard-type FNO with the explicit rate**: for
`N ≥ 1`, `L_j^block ≤ (∑_{r=0}^{j} (1/(1-δ))^r)² (M δ^ℓ + (1-δ^ℓ)/(1-δ) T η + C_γ N^{-γ})²`
with `C_γ = C^H_{γ,d} (B + L M T^{1-γ/2}) / (1 - δ)`, `B = rolloutHolderConst …`. -/
@[blueprint "lem:torus-holder-oracle-block-risk"
  (statement := /-- (With the rate.) Assume \eqref{key_para}, let $0<\gamma<1$,
    $\gamma<s_0-d/2$, and let $U_0$, $F_\ast$, $\rho_{F_\ast}$, $\eta$, $\Pi$, $\mu$,
    $\kappa$ be as above. Then for all $\ell\in\mathbb N$, all integers $N\ge1$ and every
    $j=0,\ldots,\kappa-1$,
    \[
      L_j^{\rm block}\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{F_\ast}}\right]
      \le\left(\sum_{r=0}^j\left(\frac1{1-\delta}\right)^r\right)^2
      \left(M\delta^\ell+\frac{1-\delta^\ell}{1-\delta}\,T\eta+C_\gamma N^{-\gamma}\right)^2,
      \qquad
      C_\gamma=\frac{C^{\rm H}_{\gamma,d}}{1-\delta}\left(B+LMT^{1-\frac\gamma2}\right),
    \]
    with $B$ of Definition \ref{def:torus-holder-rollout-const} and $C^{\rm H}_{\gamma,d}$ of
    Definition \ref{def:torus-holder-rate-const}. -/)]
theorem blockRisk_fno_oracle_le_holder_rate (h : KeyPara R M L T δ) {s₀ γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hγs : γ < s₀ - (d : ℝ) / 2) (R₀ : ℝ) (Fstar : lipClass M L)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ] (κ : ℕ)
    {N : ℕ} (hN : 1 ≤ N) (ℓ : ℕ) {H : ℕ} {η : ℝ} {ρ : ShallowReLU H}
    (hρ : IsReLUApprox L η Fstar.val ρ)
    (hpos : ν ((picardSystem d h).admissibleSet (torusTrace d h) Fstar
      (sobolevData d R s₀ R₀) κ) ≠ 0) {j : ℕ} (hj : j < κ) :
    (picardSystem d h).blockRisk (torusTrace d h) Fstar ν μ (sobolevData d R s₀ R₀) κ
        (fno d N ℓ h.M_nonneg ρ) j ≤
      (∑ r ∈ Finset.range (j + 1), (1 / (1 - (δ : ℝ))) ^ r) ^ 2 *
        (M * (δ : ℝ) ^ ℓ + (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η +
          holderRateConst d γ / (1 - (δ : ℝ)) *
            (rolloutHolderConst d s₀ γ R₀ R M L T + L * M * T ^ (1 - γ / 2)) *
              (N : ℝ) ^ (-γ)) ^ 2 := by
  have hM := h.M_nonneg
  have h0 : (0 : ℝ) ∈ Icc (-M) M := ⟨by linarith, hM⟩
  have hη : 0 ≤ η := (abs_nonneg _).trans (hρ.approx ⟨0, h0⟩)
  have hc : 0 ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) := (picardSystem d h).geomFactor_nonneg ℓ
  have hB0 := rolloutHolderConst_nonneg d h s₀ (by linarith : γ ≤ 2) R₀
  /-- Step 1. The bound in terms of $a_{N,K}(\ell)$
  (Lemma \ref{lem:torus-holder-oracle-block-risk}). -/
  have h1 := blockRisk_fno_oracle_le_holder d h hγ0 hγ1.le hγs R₀ Fstar ν μ κ N ℓ hρ hpos hj
  /-- Step 2. $a_{N,K}(\ell)\le C_\gamma N^{-\gamma}$
  (Lemma \ref{lem:torus-holder-rate-uniform}, $B\ge0$), and the three terms are
  nonnegative, so the square is monotone. -/
  have h2 := fourierError_holderData_le_const_mul_rpow d h hγ0 hγ1
    (rolloutHolderConst d s₀ γ R₀ R M L T) ℓ hN
  rw [max_eq_left hB0] at h2
  have ha := fourierError_nonneg d h
    (holderData d R γ (rolloutHolderConst d s₀ γ R₀ R M L T)) ℓ N
  have hnn : 0 ≤ M * (δ : ℝ) ^ ℓ + (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η +
      fourierError d h (holderData d R γ (rolloutHolderConst d s₀ γ R₀ R M L T)) ℓ N := by
    have h3 : 0 ≤ M * (δ : ℝ) ^ ℓ := mul_nonneg hM (pow_nonneg δ.coe_nonneg ℓ)
    have h4 : 0 ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η :=
      mul_nonneg (mul_nonneg hc h.T_nonneg) hη
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hnn (by linarith) 2) (sq_nonneg _))

/-- **Remark `rem:F:oracle-long-time-local-error` (Remark F.13, oracle local-error
specialization).** Let `U₀ = sobolevData d R s₀ R₀` and `0 < γ < min (s₀ - d/2, 1)`. There
are `B ≥ 0` and `C_γ > 0`, chosen before `F_*`, `N`, `ℓ`, `η`, the network and `κ`, such
that for `K = holderData d R γ B`: `K` is compact and contains `U₀`;
`a_{N,K}(ℓ) ≤ C_γ (N + 1)^{-γ}` for all `ℓ`, `N` and `a_{N,K}(ℓ) ≤ C_γ N^{-γ}` for `N ≥ 1`;
and for every `F_* ∈ 𝓕_{M,L}` and every network `ρ` that approximates `F_*` within `η`:
all rollout states, including the exact states, lie in `K`; the sup bound over `K` holds;
the rollout-relevant local error and the block-wise risks satisfy the bounds of the
remark. -/
@[blueprint "rem:F:oracle-long-time-local-error"
  (title := /-- Oracle local-error specialization -/)
  (statement := /-- Consider the oracle implementation
    $\Gamma^{\rm FNO}_{N,\ell,\rho_{F_\ast}}$ of
    Theorem \ref{thm:F:implementation-error-restated}. Fix
    $0<\gamma<\min\{s_0-d/2,1\}$. All its rollout states, including the exact states, lie in
    a common compact set $K\subset U_{0,R}$.

    Indeed, $U_0$ is bounded in $C^{0,\gamma}$ by Sobolev embedding. For any input in
    $U_{0,R}$, the exact solution and the Picard-type FNO have terminal values $w$
    satisfying
    \[
      [w]_{C^{0,\gamma}}\le C_{\gamma,d}
      \left(T^{-\gamma/2}R+LM\int_0^T(T-\tau)^{-\gamma/2}\,d\tau\right).
    \]
    This follows from the heat semigroup estimate in the proof of
    Proposition \ref{prop:F:fourier-rate} applied to the initial term and the Duhamel term.
    Both nonlinearities are bounded by $LM$ on $[-M,M]$, and neither Fej\'er averaging nor
    pointwise clipping increases the H\"older seminorm. Thus, for a sufficiently large $B$
    independent of $N,\ell,\eta$ and $\kappa$, we can take
    $K=\{v\in U_{0,R}:[v]_{C^{0,\gamma}}\le B\}$, which is closed and compact in
    $C(\mathbb T^d)$ by Arzel\`a--Ascoli.

    Define $a_{N,K}(\ell)$ as $a_N(\ell)$ with $U_0$ replaced by $K$. In the proof of
    Proposition \ref{prop:F:fourier-rate}, the initial term is now bounded by
    $C_{\gamma,d}BN^{-\gamma}$ and the Duhamel estimate is unchanged. Hence
    $a_{N,K}(\ell)\le C_\gamma N^{-\gamma}$ uniformly in $\ell$ and $\kappa$. Combining the
    implementation and Picard truncation bounds gives
    \[
      \sup_{v\in K}
      \left\|\Gamma^{\rm FNO}_{N,\ell,\rho_{F_\ast}}(v)-\mathcal G_\ast(v)
      \right\|_{L^\infty(Q_T)}
      \le M\delta^\ell+\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_{N,K}(\ell).
    \]
    Consequently, for this oracle Picard-type FNO,
    \[
      L_j^{\rm block}\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{F_\ast}}\right]
      \le\left(\sum_{r=0}^j\left(\frac1{1-\delta}\right)^r\right)^2
      \left(M\delta^\ell+\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_{N,K}(\ell)\right)^2 .
    \]
    This illustrates how the local Picard truncation error, scalar-network approximation
    error, and Fourier implementation error propagate over long time horizons. The Fourier
    rank still appears only through the local implementation error, and the rollout itself
    introduces no new statistical complexity term.

    \emph{Formalization.} Assume \eqref{key_para}, $0<\gamma<1$ and $\gamma<s_0-d/2$; $U_0$
    is the Sobolev ball of initial data (Definition \ref{def:torus-sobolev-data}), for any
    real $R_0$. There are $B\ge0$ and $C_\gamma>0$, which depend on
    $d,\gamma,s_0,R_0,R,M,L,T$ (and $\delta$ for $C_\gamma$) only, such that, with
    $K=\{v\in U_{0,R}:[v]_{C^{0,\gamma}}\le B\}$ (Definition \ref{def:torus-holder-data}):
    (i) $K$ is compact and $U_0\subset K$;
    (ii) $a_{N,K}(\ell)\le C_\gamma(N+1)^{-\gamma}$ for all $\ell,N$, and
    $a_{N,K}(\ell)\le C_\gamma N^{-\gamma}$ for all $\ell$ and $N\ge1$;
    (iii) for every $F_\ast\in\mathcal F_{M,L}$, all $N,\ell$, every $\eta$ and every
    network $\rho_{F_\ast}$ with \eqref{eq:F:rho-F-approx} for $F_\ast$ and $\eta$:
    $\mathcal V_\kappa(\Gamma^{\rm FNO}_{N,\ell,\rho_{F_\ast}})\subset K$ for every
    $\kappa$; the sup bound over $K$; the same bound for the rollout-relevant local error
    $\varepsilon_{\rm loc}^{[\kappa]}$ for every $\kappa$; and the bound of
    $L_j^{\rm block}$ for all probability measures $\Pi$, $\mu$ and all $j<\kappa$ with
    $\Pi(U_0^{[\kappa]})>0$.
    One can take $B=\max\{C^{\rm Sob}_{\gamma,d,s_0}R_0,B_{\rm term}\}$
    (Definition \ref{def:torus-holder-rollout-const}) and
    $C_\gamma=1+C^{\rm H}_{\gamma,d}(B+LMT^{1-\gamma/2})/(1-\delta)$
    (Lemma \ref{lem:torus-holder-rate-uniform}).
    Differences: (a) the terminal bound needs $T>0$
    (Lemmas \ref{lem:torus-holder-terminal-solution} and
    \ref{lem:torus-holder-terminal-fno}); \eqref{key_para} allows $T=0$, for which the
    statement above still holds because the H\"older constant of the input is propagated
    (Lemma \ref{lem:torus-holder-terminal-propagate}). (b) $B$ also dominates the H\"older
    constant of $U_0$ (the states with $j=0$). (c) The inclusion in $K$ holds for every
    network in $\mathcal N^{\rm ReLU}_{H,M,L}$, every initial datum in $K$ and every block
    index (Lemma \ref{lem:torus-holder-states}). (d) Unit torus and sup-norm distance; the
    constants are those of this normalization, with
    $C_{\gamma,d}=C^{\rm heat}_{\gamma,d}=2d\pi^{\gamma/2}$. (e) $N^{-\gamma}$ for $N\ge1$
    only. -/)]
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
                fourierError d h (holderData d R γ B) ℓ N) ^ 2 := by
  have hδ1 : (δ : ℝ) < 1 := by exact_mod_cast h.δ_lt_one
  /-- Step 1 (the set $K$). Take $B:=\max\{C^{\rm Sob}_{\gamma,d,s_0}R_0,B_{\rm term}\}\ge0$
  (Definition \ref{def:torus-holder-rollout-const}). $K$ is compact by Arzel\`a--Ascoli
  (Lemma \ref{lem:torus-holder-data-compact}) and contains $U_0$ by the Sobolev embedding
  (Lemma \ref{lem:torus-holder-data-sobolev}). -/
  have hB0 := rolloutHolderConst_nonneg d h s₀ (by linarith : γ ≤ 2) R₀
  have hLMT : 0 ≤ (L : ℝ) * M * T ^ (1 - γ / 2) :=
    mul_nonneg (mul_nonneg L.coe_nonneg h.M_nonneg) (Real.rpow_nonneg h.T_nonneg _)
  have hC' : 0 ≤ holderRateConst d γ / (1 - (δ : ℝ)) *
      (rolloutHolderConst d s₀ γ R₀ R M L T + L * M * T ^ (1 - γ / 2)) :=
    mul_nonneg (div_nonneg (holderRateConst_nonneg d hγ1) (by linarith))
      (add_nonneg hB0 hLMT)
  refine ⟨rolloutHolderConst d s₀ γ R₀ R M L T,
    holderRateConst d γ / (1 - (δ : ℝ)) *
      (rolloutHolderConst d s₀ γ R₀ R M L T + L * M * T ^ (1 - γ / 2)) + 1,
    hB0, by linarith, isCompact_holderData d hγ0 R _,
    sobolevData_subset_holderData_rolloutHolderConst d hγ0 hγ1.le hγs R₀ R M L T,
    fun ℓ N => ?_, fun ℓ N hN => ?_, fun Fstar N ℓ H η ρ hρ => ⟨fun κ => ?_, fun v hv => ?_,
      fun κ => ?_, ?_⟩⟩
  · /-- Step 2 (the rate). By Lemma \ref{lem:torus-holder-rate-uniform} with
    $\max\{B,0\}=B$, $a_{N,K}(\ell)\le C'_\gamma(N+1)^{-\gamma}$ with
    $C'_\gamma:=C^{\rm H}_{\gamma,d}(B+LMT^{1-\gamma/2})/(1-\delta)\ge0$; take
    $C_\gamma:=C'_\gamma+1>0$. -/
    have h1 := fourierError_holderData_le_const_mul_rpow_add_one d h hγ0 hγ1
      (rolloutHolderConst d s₀ γ R₀ R M L T) ℓ N
    rw [max_eq_left hB0] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (by positivity) _))
  · have h1 := fourierError_holderData_le_const_mul_rpow d h hγ0 hγ1
      (rolloutHolderConst d s₀ γ R₀ R M L T) ℓ hN
    rw [max_eq_left hB0] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  · /-- Step 3 (the states). All rollout states, including the exact states, lie in $K$
    (Lemma \ref{lem:torus-holder-states-sobolev}): the terminal values are
    $\gamma$-H\"older with constant $B_{\rm term}\le B$, and the clipping does not increase
    the H\"older seminorm. -/
    exact rolloutStates_sobolevData_subset_holderData d h hγ0 hγ1.le hγs R₀ Fstar κ N ℓ hρ.mem
  · /-- Step 4 (the bounds). The sup bound over $K$
    (Lemma \ref{lem:torus-holder-oracle-sup}), the bound of the local error
    (Lemma \ref{lem:torus-holder-oracle-local-error}) and the bound of the block-wise risk
    (Lemma \ref{lem:torus-holder-oracle-block-risk}). -/
    exact dist_fno_solution_le_of_mem_holderData d h ℓ N hρ hv
  · exact localError_fno_oracle_le_holder d h hγ0 hγ1.le hγs R₀ Fstar κ N ℓ hρ
  · intro ν _ μ _ κ j hpos hj
    exact blockRisk_fno_oracle_le_holder d h hγ0 hγ1.le hγs R₀ Fstar ν μ κ N ℓ hρ hpos hj

/-- Non-vacuity of the hypotheses of `blockRisk_fno_oracle_le_holder` and of part (iii) of
`rem_F_oracle_long_time_local_error_holder`: for `R₀ ≥ 0`, every `κ` and every `η > 0` there
are probability measures `ν`, `μ` and a network that approximates `F_*` within `η` with
`ν (U₀^{[κ]}) ≠ 0` (the Dirac measure at the zero initial datum, which belongs to the Sobolev
ball and is admissible). -/
example (h : KeyPara R M L T δ) (s₀ : ℝ) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (Fstar : lipClass M L)
    (κ : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (ν : Measure (InitialData (UnitAddTorus (Fin d)) R))
      (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) (H : ℕ) (ρ : ShallowReLU H),
      IsProbabilityMeasure ν ∧ IsProbabilityMeasure μ ∧ IsReLUApprox L η Fstar.val ρ ∧
        ν ((picardSystem d h).admissibleSet (torusTrace d h) Fstar
          (sobolevData d R s₀ R₀) κ) ≠ 0 := by
  obtain ⟨H, ρF, -, hρF⟩ := thm_torus_implementation_error_a h.M_nonneg L hη
  refine ⟨Measure.dirac ⟨0, mem_closedBall_self h.R_nonneg⟩,
    Measure.dirac (0, ⟨0, left_mem_Icc.2 h.T_nonneg⟩), H, ρF Fstar, inferInstance,
    inferInstance, hρF Fstar, ?_⟩
  rw [Measure.dirac_apply_of_mem (zero_mem_admissibleSet d h Fstar
    (zero_mem_sobolevData d s₀ h.R_nonneg hR₀) κ)]
  exact one_ne_zero

end OracleLocalError

end Torus

end NeuralOperator
