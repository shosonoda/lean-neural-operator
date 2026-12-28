import NeuralOperator.Extensions.SemilinearRademacher
import NeuralOperator.Torus.Implementation

/-!
# Extension of Theorem 7.2: approximation of the linear part of a semilinear equation

The paper proves the implementation error bound of the Picard-type Fourier neural operator,
Theorem 7.2 (restated in Appendix F.3 as `thm:F:implementation-error-restated`:
`a_N(ℓ) → 0` for a compact set of initial data), for the heat equation on the torus, where
the heat semigroup is replaced by `S_N(t) = P_N e^{tΔ}` with the Fejér operator `P_N`
(`Torus.thm_torus_implementation_error`, `Torus.tendsto_fourierError`, `Torus.rem_clip`).
This module proves the same statements for a semilinear equation on `C(X)`, `X` compact,
whose linear part `S₀` is approximated by any stable and consistent sequence `S_N` of
families of bounded operators: the parts of Theorem 7.2 that concern the truncation use
neither the torus, nor the heat semigroup, nor the Fejér kernel.

## Setting

`X` is a compact space, `S₀ : ℝ → C(X) →L C(X)` is the exact linear part, bounded by `C₀` and
strongly continuous on `[0, T]` (`Duhamel.IsBoundedStronglyContinuous`; no semigroup law), and
`S_N` is a sequence of approximating families that is

* **stable**: every `S_N` is bounded by one constant `C` and strongly continuous on `[0, T]`;
* **consistent**: `sup_{0 ≤ t ≤ T} ‖S_N(t) f - S₀(t) f‖ → 0` for every `f ∈ C(X)`

(`IsConsistentFamily S_N S₀ T C`). Then `S₀` is automatically bounded by `C` and strongly
continuous (`IsConsistentFamily.limit`), so `C₀ ≤ C` can always be arranged. The small-time
conditions are assumed with the constant `C` (`SmallTime C R M L T δ`). The nonlinearity of the
approximate equation is any function `ρ : ℝ → ℝ` with `ρ(0) = 0`, `Lip_{[-M,M]}(ρ) ≤ L`
(`Torus.nonlinClass M L`, a general definition despite its namespace).

## Statements

* `thm_semilinear_no_clipping` (general form of `rem_clip`): for a family bounded by `C` under the
  small-time conditions with `C`, the Picard maps are self-maps of `U_M`, `δ`-contractions and
  `C`-Lipschitz in `u₀`; the bounds do not depend on the family, hence are uniform in `N`
  (`picardMap_apply`, `norm_picardMap_le`: the guards of the total definitions are not hit).
* `thm_semilinear_sup_error` (general form of `eq:F:implementation-sup-error`): if
  `sup_{[-M,M]} |F - ρ| ≤ η`, the approximate `ℓ`-step iterate with `ρ` and the exact one with
  `F` differ on `K` by at most `(1 - δ^ℓ)/(1 - δ) · T C₀ η + a(ℓ)`, where `a(ℓ) = truncError`
  is the supremum over `F ∈ 𝓕_{M,L}` and `u₀ ∈ K` of the distance of the two iterates with the
  same `F`. The constant is `C₀`, the bound of the *exact* family, and `K` is any set.
* `dist_picardMap_family_le`, `truncError_succ_le`, `truncError_le` (quantitative): one Picard
  step with the approximate family differs from the exact one by `(1 + T) ε` if the two
  families differ by `ε` on the initial datum and on the nonlinear terms; hence
  `a(ℓ + 1) ≤ δ a(ℓ) + (1 + T) ε` and `a(ℓ) ≤ (1 - δ^ℓ)/(1 - δ) (1 + T) ε`.
* `tendsto_truncError` (general form of `Torus.tendsto_fourierError`): for a stable and
  consistent sequence and a compact `K`, `a_N(ℓ) → 0` for every fixed `ℓ`.
* `thm_semilinear_implementation_error_b`, `implError_le`,
  `thm_semilinear_implementation_error`: the general
  forms of parts (b), (c) and of the whole Theorem 7.2 (part (a), the ReLU approximation of
  `F`, does not involve the equation).
* **Projections.** `isConsistentFamily_comp`: if `‖P_N‖ ≤ C_P` and `P_N f → f` for every `f`,
  then `S_N(t) = P_N S₀(t)` is stable with the constant `C_P C₀` and consistent;
  `tendsto_truncError_comp`, `thm_semilinear_implementation_error_b_comp` are the theorems for this
  case, under the small-time conditions with `C_P C₀`.
* **Theorem 7.2 as a special case.** `tendsto_fourierError_of_general`,
  `thm_torus_implementation_error_b_of_general` and
  `thm_torus_implementation_error_of_general` derive the statements of
  `Torus.tendsto_fourierError`, `Torus.thm_torus_implementation_error_b` and
  `Torus.thm_torus_implementation_error` from the general theorems, with the Fejér cutoff
  (`C_P = 1`) and the heat semigroup (`C₀ = 1`).

## What is used of the torus example

Of the heat semigroup: `‖e^{tΔ}‖ ≤ 1` and strong continuity on `[0, T]`. Of the Fejér
operator: `‖P_N‖ ≤ 1` and `P_N f → f` for every continuous `f`. Neither positivity, nor the
Fourier multiplier form, nor the semigroup law, nor smoothing is used. The rate of
convergence of `a_N(ℓ)` for Sobolev initial data (Proposition F.6,
`thm:torus-implementation-error`) does use the Fejér kernel and is not generalized here.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace NeuralOperator

namespace Extensions

/-! ### Stable and consistent approximations of a family of operators -/

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {SN : ℕ → ℝ → E →L[ℝ] E} {S₀ : ℝ → E →L[ℝ] E} {T : ℝ} {C CP : ℝ≥0}

/-- A sequence `S_N` of families of bounded operators is a stable and consistent approximation
of the family `S₀` on `[0, T]`: every `S_N` is bounded by `C` and strongly continuous on
`[0, T]`, and `S_N(t) f → S₀(t) f` uniformly in `t ∈ [0, T]`, for every `f`. -/
@[blueprint "def:ext-consistent-family"
  (title := /-- Stable and consistent approximation of the linear part -/)
  (statement := /-- Let $E$ be a real Banach space and $(S_0(t))_t$ a family of bounded
    operators on $E$. A sequence of families $(S_N(t))_t$, $N\in\mathbb N$, is a
    \emph{stable and consistent approximation of $S_0$ on $[0,T]$ with the constant $C$} if
    \begin{itemize}
    \item (stability) for every $N$, $\|S_N(t)\|\le C$ for $0\le t\le T$ and
      $t\mapsto S_N(t)f$ is continuous on $[0,T]$ for every $f\in E$;
    \item (consistency) for every $f\in E$,
      $\sup_{0\le t\le T}\|S_N(t)f-S_0(t)f\|\to0$ as $N\to\infty$.
    \end{itemize}
    Example: $S_N(t)=P_Ne^{t\Delta_{\mathbb T^d}}$ with the Fej\'er operator $P_N$
    (\texttt{truncated\_heat\_semigroup}), with $C=1$. -/)]
structure IsConsistentFamily (SN : ℕ → ℝ → E →L[ℝ] E) (S₀ : ℝ → E →L[ℝ] E) (T : ℝ)
    (C : ℝ≥0) : Prop where
  /-- Stability: every `S_N` is bounded by `C` and strongly continuous on `[0, T]`. -/
  stable : ∀ N, Duhamel.IsBoundedStronglyContinuous (SN N) T C
  /-- Consistency: `S_N(t) f → S₀(t) f` uniformly in `t ∈ [0, T]`, for every `f`. -/
  consistent : ∀ (f : E) (ε : ℝ), 0 < ε →
    ∀ᶠ N in atTop, ∀ t ∈ Icc (0 : ℝ) T, ‖SN N t f - S₀ t f‖ ≤ ε

/-- The limit of a stable and consistent approximation is bounded by the same constant and
strongly continuous on `[0, T]`: no hypothesis on `S₀` is needed. -/
@[blueprint "lem:ext-consistent-limit"
  (title := /-- The limit family inherits the bound and the strong continuity -/)
  (statement := /-- If $(S_N)$ is a stable and consistent approximation of $S_0$ on $[0,T]$
    with the constant $C$, then $\|S_0(t)\|\le C$ for $0\le t\le T$ and $t\mapsto S_0(t)f$
    is continuous on $[0,T]$ for every $f\in E$. -/)]
theorem IsConsistentFamily.limit (hSN : IsConsistentFamily SN S₀ T C) :
    Duhamel.IsBoundedStronglyContinuous S₀ T C where
  norm_le t ht := by
    /-- For every $f$ and $\varepsilon>0$, for $N$ large,
    $\|S_0(t)f\|\le\|S_N(t)f\|+\|S_N(t)f-S_0(t)f\|\le C\|f\|+\varepsilon$. -/
    refine ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg fun f => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := (hSN.consistent f ε hε).exists
    have h1 := (hSN.stable N).norm_apply_le ht f
    have h2 := hN t ht
    have h3 : ‖S₀ t f‖ ≤ ‖SN N t f‖ + ‖SN N t f - S₀ t f‖ := by
      have := norm_sub_le (SN N t f) (SN N t f - S₀ t f)
      rwa [sub_sub_cancel] at this
    linarith
  continuousOn f := by
    /-- $t\mapsto S_0(t)f$ is the uniform limit on $[0,T]$ of the continuous functions
    $t\mapsto S_N(t)f$. -/
    have hu : TendstoUniformlyOn (fun N t => SN N t f) (fun t => S₀ t f) atTop
        (Icc (0 : ℝ) T) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hSN.consistent f (ε / 2) (half_pos hε)] with N hN t ht
      rw [dist_comm, dist_eq_norm]
      exact (hN t ht).trans_lt (half_lt_self hε)
    exact hu.continuousOn
      (Eventually.frequently (Eventually.of_forall fun N => (hSN.stable N).continuousOn f))

/-- A stable and consistent approximation converges uniformly on `[0, T] × 𝒦` for every compact
set `𝒦`. -/
@[blueprint "lem:ext-uniform-compact"
  (title := /-- Consistency is uniform on compact sets -/)
  (statement := /-- Let $(S_N)$ be a stable and consistent approximation of $S_0$ on $[0,T]$
    with the constant $C$. Then for every
    compact $\mathcal K\subset E$,
    \[
      \sup_{f\in\mathcal K}\sup_{0\le t\le T}\|S_N(t)f-S_0(t)f\|\to0\qquad(N\to\infty).
    \]
    (For $S_N=P_Ne^{t\Delta}$ this is $\alpha_N\to0$ and $\beta_{N,j}\to0$ in the proof of
    Theorem \ref{thm:F:implementation-error-restated}.) -/)]
theorem IsConsistentFamily.eventually_forall_norm_sub_le (hSN : IsConsistentFamily SN S₀ T C)
    {𝒦 : Set E} (h𝒦 : IsCompact 𝒦) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ f ∈ 𝒦, ∀ t ∈ Icc (0 : ℝ) T, ‖SN N t f - S₀ t f‖ ≤ ε := by
  have hS₀ := hSN.limit
  /-- Step 1. Put $r:=\varepsilon/(2(2C+1))>0$ and cover $\mathcal K$ by finitely many balls
  $B(f_k,r)$ with $f_k\in\mathcal K$. -/
  have hC : (0 : ℝ) ≤ C := C.coe_nonneg
  set r : ℝ := ε / (2 * (2 * C + 1)) with hr
  have hrpos : 0 < r := by positivity
  obtain ⟨s, -, hsfin, hscov⟩ := h𝒦.finite_cover_balls hrpos
  /-- Step 2. By consistency, for $N$ large
  $\sup_{0\le t\le T}\|S_N(t)f_k-S_0(t)f_k\|\le\varepsilon/2$ for all the finitely many
  centers. -/
  have hev : ∀ᶠ N in atTop, ∀ g ∈ s, ∀ t ∈ Icc (0 : ℝ) T, ‖SN N t g - S₀ t g‖ ≤ ε / 2 := by
    rw [eventually_all_finite hsfin]
    intro g _
    exact hSN.consistent g (ε / 2) (half_pos hε)
  /-- Step 3. For $f\in\mathcal K\cap B(f_k,r)$ and $t\in[0,T]$, by stability and since
  $\|S_0(t)\|\le C$ (Lemma \ref{lem:ext-consistent-limit}),
  $\|S_N(t)f-S_0(t)f\|\le\|S_N(t)(f-f_k)\|+\|S_N(t)f_k-S_0(t)f_k\|+\|S_0(t)(f-f_k)\|
    \le2Cr+\varepsilon/2\le\varepsilon$. -/
  filter_upwards [hev] with N hN f hf t ht
  obtain ⟨g, hg, hfg⟩ := mem_iUnion₂.1 (hscov hf)
  have hfg' : ‖f - g‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hfg
  have h1 : ‖SN N t (f - g)‖ ≤ C * ‖f - g‖ := (hSN.stable N).norm_apply_le ht _
  have h2 : ‖S₀ t (f - g)‖ ≤ C * ‖f - g‖ := hS₀.norm_apply_le ht _
  have h3 : SN N t f - S₀ t f = SN N t (f - g) + (SN N t g - S₀ t g) - S₀ t (f - g) := by
    rw [map_sub, map_sub]
    abel
  have h4 : (2 * C + 1) * r = ε / 2 := by
    rw [hr]
    field_simp
  have h5 := norm_sub_le (SN N t (f - g) + (SN N t g - S₀ t g)) (S₀ t (f - g))
  have h6 := norm_add_le (SN N t (f - g)) (SN N t g - S₀ t g)
  have h7 := hN g hg t ht
  have h8 : (C : ℝ) * ‖f - g‖ ≤ C * r := mul_le_mul_of_nonneg_left hfg'.le hC
  rw [h3]
  nlinarith

/-- The composition of a bounded strongly continuous family with one bounded operator is
bounded (by the product of the constants) and strongly continuous. -/
@[blueprint "lem:ext-family-comp"
  (statement := /-- If $(S_0(t))_t$ is bounded by $C$ and strongly continuous on $[0,T]$ and
    $A$ is a bounded operator with $\|A\|\le C_A$, then $(A\,S_0(t))_t$ is bounded by
    $C_AC$ and strongly continuous on $[0,T]$. -/)]
theorem isBoundedStronglyContinuous_comp (hS : Duhamel.IsBoundedStronglyContinuous S₀ T C)
    {A : E →L[ℝ] E} (hA : ‖A‖ ≤ CP) :
    Duhamel.IsBoundedStronglyContinuous (fun t => A.comp (S₀ t)) T (CP * C) where
  norm_le t ht := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [NNReal.coe_mul]
    exact mul_le_mul hA (hS.norm_le t ht) (norm_nonneg _) CP.coe_nonneg
  continuousOn f := A.continuous.comp_continuousOn (hS.continuousOn f)

/-- **Projections give stable and consistent approximations.** If `‖P_N‖ ≤ C_P` and
`P_N f → f` for every `f`, then `S_N(t) = P_N S₀(t)` is a stable and consistent approximation
of `S₀` with the constant `C_P C`. -/
@[blueprint "lem:ext-consistent-comp"
  (title := /-- Uniformly bounded, strongly convergent projections -/)
  (statement := /-- Let $(S_0(t))_t$ be bounded by $C$ and strongly continuous on $[0,T]$,
    and let $P_N$ be bounded operators on $E$ with $\sup_N\|P_N\|\le C_P$ and $P_Nf\to f$ for
    every $f\in E$. Then $S_N(t):=P_NS_0(t)$ is a stable and consistent approximation of
    $S_0$ on $[0,T]$ with the constant $C_PC$. (The Fej\'er operator on $C(\mathbb T^d)$
    has $C_P=1$; no other property of it is used.) -/)]
theorem isConsistentFamily_comp (hS : Duhamel.IsBoundedStronglyContinuous S₀ T C)
    {P : ℕ → E →L[ℝ] E} (hP : ∀ N, ‖P N‖ ≤ CP)
    (hlim : ∀ f, Tendsto (fun N => P N f) atTop (𝓝 f)) :
    IsConsistentFamily (fun N t => (P N).comp (S₀ t)) S₀ T (CP * C) where
  stable N := isBoundedStronglyContinuous_comp hS (hP N)
  consistent f ε hε := by
    /-- The orbit $\{S_0(t)f:0\le t\le T\}$ is compact (strong continuity), and a uniformly
    bounded strongly convergent sequence converges uniformly on compact sets
    (\texttt{lem:tm-strong-uniform-compact}). -/
    have hK : IsCompact ((fun t => S₀ t f) '' Icc (0 : ℝ) T) :=
      isCompact_Icc.image_of_continuousOn (hS.continuousOn f)
    filter_upwards [ContinuousLinearMap.eventually_forall_norm_sub_le_of_isCompact
      (C := (CP : ℝ)) hP hlim hK hε] with N hN t ht
    exact hN _ ⟨t, ht, rfl⟩

/-- A uniform bound of operators that converge strongly to the identity on a nontrivial space
is at least `1`. -/
@[blueprint "lem:ext-one-le-bound"
  (statement := /-- If $E\ne\{0\}$, $\sup_N\|P_N\|\le C_P$ and $P_Nf\to f$ for every $f$,
    then $C_P\ge1$. -/)]
theorem one_le_of_tendsto_apply [Nontrivial E] {P : ℕ → E →L[ℝ] E} (hP : ∀ N, ‖P N‖ ≤ CP)
    (hlim : ∀ f, Tendsto (fun N => P N f) atTop (𝓝 f)) : 1 ≤ CP := by
  /-- For $f\ne0$, $\|f\|=\lim\|P_Nf\|\le C_P\|f\|$. -/
  obtain ⟨f, hf⟩ := exists_ne (0 : E)
  have hf' : 0 < ‖f‖ := norm_pos_iff.2 hf
  have h1 : ‖f‖ ≤ CP * ‖f‖ :=
    le_of_tendsto (hlim f).norm (Eventually.of_forall fun N => (P N).le_of_opNorm_le (hP N) f)
  have h2 : (1 : ℝ) ≤ CP := by
    by_contra hc
    rw [not_le] at hc
    nlinarith
  exact_mod_cast h2

end Family

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {S₀ S : ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)} {SN : ℕ → ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)}
  {C₀ C CP : ℝ≥0} {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-! ### Picard iterates with an arbitrary nonlinearity -/

/-- The Picard iterates of the semilinear equation with the linear part `S` and an arbitrary
nonlinearity `ρ : ℝ → ℝ` (not clamped): `u^{(0)} = 0`, `u^{(j+1)} = 𝒯_{ρ,u₀}[u^{(j)}]`, where
`𝒯_{ρ,u₀}[v](t) = S(t) u₀ + ∫₀ᵗ S(t - τ) ρ(v(τ)) dτ`. Total definition
(`semilinearPicardMap`). -/
@[blueprint "def:ext-semilinear-iterate"
  (title := /-- Picard iterates of a semilinear equation -/)
  (statement := /-- For a family $(S(t))_t$ of bounded operators on $C(X)$, a function
    $\rho:\mathbb R\to\mathbb R$ and $u_0\in U_{0,R}$, define
    \[
      u^{(0)}_{S,\rho}[u_0]:=0,\qquad
      u^{(j+1)}_{S,\rho}[u_0](t):=S(t)u_0
        +\int_0^tS(t-\tau)\rho\bigl(u^{(j)}_{S,\rho}[u_0](\tau)\bigr)\,d\tau ,
    \]
    with values in $U_M$ (a total definition, as for the Picard-type FNO of
    Definition \ref{def:F:picard-type-fno}, which is the case
    $S=S_N=P_Ne^{t\Delta_{\mathbb T^d}}$). For $S=S_0$ and $\rho=F\in\mathcal F_{M,L}$ these
    are the iterates of the semilinear Picard system. -/)]
noncomputable def semilinearIterate (S : ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)) {R M T : ℝ} (hM : 0 ≤ M)
    (ρ : ℝ → ℝ) (j : ℕ) (u₀ : InitialData X R) : SolutionSpace X T M :=
  (semilinearPicardMap S ρ u₀)^[j] (SolutionSpace.zero T hM)

theorem semilinearIterate_zero (S : ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)) (hM : 0 ≤ M) (ρ : ℝ → ℝ)
    (u₀ : InitialData X R) :
    semilinearIterate S (T := T) hM ρ 0 u₀ = SolutionSpace.zero T hM := rfl

theorem semilinearIterate_succ (S : ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)) (hM : 0 ≤ M) (ρ : ℝ → ℝ) (j : ℕ)
    (u₀ : InitialData X R) :
    semilinearIterate S (T := T) hM ρ (j + 1) u₀ =
      semilinearPicardMap S ρ u₀ (semilinearIterate S hM ρ j u₀) :=
  Function.iterate_succ_apply' _ _ _

/-- The iterates of the semilinear Picard system are the iterates `semilinearIterate` with the
clamped extension of the nonlinearity. -/
theorem picardSystem_iterate (hS : Duhamel.IsBoundedStronglyContinuous S₀ T C)
    (h : SmallTime C R M L T δ) (F : lipClass M L) (j : ℕ) (u₀ : InitialData X R) :
    (picardSystem hS h).iterate F j u₀ =
      semilinearIterate S₀ h.M_nonneg (Torus.extend F.val) j u₀ := rfl

/-- The predictor `(u₀, z) ↦ u^{(ℓ)}_{S,ρ}[u₀](z)` of the `ℓ`-step iteration. -/
@[blueprint "def:ext-semilinear-predictor"
  (statement := /-- The predictor of the $\ell$-step Picard iteration with the linear part
    $S$ and the nonlinearity $\rho$ is $(u_0,z)\mapsto u^{(\ell)}_{S,\rho}[u_0](z)$,
    $u_0\in U_{0,R}$, $z\in Q_T$; it takes values in $[-M,M]$. For
    $S=P_Ne^{t\Delta_{\mathbb T^d}}$ and a ReLU network $\rho$ it is the predictor of the
    Picard-type FNO. -/)]
noncomputable def semilinearPredictor (S : ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)) {R M T : ℝ} (hM : 0 ≤ M)
    (ρ : ℝ → ℝ) (ℓ : ℕ) (u₀ : InitialData X R) (z : QuerySpace X T) : ℝ :=
  (semilinearIterate S hM ρ ℓ u₀).eval z

theorem abs_semilinearPredictor_le (S : ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)) (hM : 0 ≤ M) (ρ : ℝ → ℝ)
    (ℓ : ℕ) (u₀ : InitialData X R) (z : QuerySpace X T) :
    |semilinearPredictor S hM ρ ℓ u₀ z| ≤ M :=
  SolutionSpace.abs_eval_le _ z

/-! ### No clipping: the general form of Remark `rem_clip` -/

/-- Under the small-time conditions with the constant `C`, the class
`{(S, ρ) : ρ(0) = 0, Lip_{[-M,M]}(ρ) ≤ L}` with a linear part bounded by `C` satisfies the
hypotheses of Proposition B.1. -/
theorem SmallTime.isSemilinearClass_nonlin (h : SmallTime C R M L T δ)
    (hS : Duhamel.IsBoundedStronglyContinuous S T C) :
    IsSemilinearClass (fun _ : Torus.nonlinClass M L => S)
      (fun ρ : Torus.nonlinClass M L => ρ.val) T R M C L δ :=
  h.isSemilinearClass_of (fun _ => hS) (fun ρ => ρ.property.1) (fun ρ => ρ.property.2)

section NoClipping

variable {ρ ρ' : ℝ → ℝ}

/-- Duhamel form of the Picard map with an admissible nonlinearity: the guards of the total
definitions are not hit. -/
@[blueprint "lem:ext-duhamel-form"
  (title := /-- Duhamel form of the Picard map with an arbitrary nonlinearity -/)
  (statement := /-- Let $(S(t))_t$ be bounded by $C$ and strongly continuous on $[0,T]$,
    assume the small-time conditions with the constant $C$, and let $\rho(0)=0$,
    ${\rm Lip}_{[-M,M]}(\rho)\le L$. For $u_0\in U_{0,R}$, $v\in U_M$ and $t\in[0,T]$,
    \[
      \mathcal T^{S}_{\rho,u_0}[v](t)=S(t)u_0+\int_0^tS(t-\tau)\rho(v(\tau))\,d\tau
    \]
    in $C(X)$: the total definition does not return a junk value. -/)]
theorem picardMap_apply (hS : Duhamel.IsBoundedStronglyContinuous S T C)
    (h : SmallTime C R M L T δ) (hρ : ρ ∈ Torus.nonlinClass M L) (u₀ : InitialData X R)
    (u : SolutionSpace X T M) (t : Icc (0 : ℝ) T) :
    (semilinearPicardMap S ρ u₀ u).val t =
      S t u₀.val + ∫ τ in (0 : ℝ)..t,
        S (t - τ) (Duhamel.superposition ρ (IccExtend h.T_nonneg u.val τ)) :=
  semilinearPicardMap_apply (h.isSemilinearClass_nonlin hS) ⟨ρ, hρ⟩ u₀ u t

/-- Self-mapping: `‖𝒯^S_{ρ,u₀}[v]‖_{L^∞(Q_T)} ≤ C R + C T L M` (`≤ M`). -/
@[blueprint "lem:ext-self-map"
  (title := /-- The Picard map with an arbitrary nonlinearity maps $U_M$ into itself -/)
  (statement := /-- Under the hypotheses of Lemma \ref{lem:ext-duhamel-form}, for
    $u_0\in U_{0,R}$ and $v\in U_M$,
    $\|\mathcal T^{S}_{\rho,u_0}[v]\|_{L^\infty(Q_T)}\le CR+C\,T\,L\,M\le M$. -/)]
theorem norm_picardMap_le (hS : Duhamel.IsBoundedStronglyContinuous S T C)
    (h : SmallTime C R M L T δ) (hρ : ρ ∈ Torus.nonlinClass M L) (u₀ : InitialData X R)
    (u : SolutionSpace X T M) :
    ‖(semilinearPicardMap S ρ u₀ u).val‖ ≤ C * R + C * T * L * M := by
  /-- By the sup-norm bound of the Picard map: $\|S(t)u_0\|\le C\|u_0\|\le CR$ and the
  Duhamel integral is bounded by $T\,C\,L\,M$ since $\rho(0)=0$ and $|v|\le M$. -/
  have hc := h.isSemilinearClass_nonlin hS
  have h1 : (semilinearPicardMap S ρ u₀ u).val =
      Duhamel.picardMap S (Duhamel.superposition ρ) u₀.val u.val :=
    semilinearPicardMap_coe hc ⟨ρ, hρ⟩ u₀ u
  have h2 := Duhamel.norm_picardMap_le (hc.family ⟨ρ, hρ⟩) h.T_nonneg
    (hc.lipschitzOnWith_superposition ⟨ρ, hρ⟩)
    (Duhamel.superposition_zero (hc.nonlin_zero ⟨ρ, hρ⟩)) u₀.val u.norm_le
  have h3 : (C : ℝ) * ‖u₀.val‖ ≤ C * R := mul_le_mul_of_nonneg_left u₀.norm_le C.coe_nonneg
  rw [h1]
  linarith

/-- `δ`-contractivity: `‖𝒯^S_{ρ,u₀}[v] - 𝒯^S_{ρ,u₀}[w]‖ ≤ δ ‖v - w‖` on `U_M`. -/
@[blueprint "lem:ext-contraction"
  (statement := /-- Under the hypotheses of Lemma \ref{lem:ext-duhamel-form}, for
    $v,w\in U_M$,
    $\|\mathcal T^{S}_{\rho,u_0}[v]-\mathcal T^{S}_{\rho,u_0}[w]\|_{L^\infty(Q_T)}
      \le C\,T\,L\,\|v-w\|_{L^\infty(Q_T)}\le\delta\|v-w\|_{L^\infty(Q_T)}$. -/)]
theorem dist_picardMap_le (hS : Duhamel.IsBoundedStronglyContinuous S T C)
    (h : SmallTime C R M L T δ) (hρ : ρ ∈ Torus.nonlinClass M L) (u₀ : InitialData X R)
    (u v : SolutionSpace X T M) :
    dist (semilinearPicardMap S ρ u₀ u) (semilinearPicardMap S ρ u₀ v) ≤ δ * dist u v :=
  prop_ass_app_contraction (h.isSemilinearClass_nonlin hS) ⟨ρ, hρ⟩ u₀ u v

/-- Lipschitz continuity in the initial datum, with the constant `C`. -/
@[blueprint "lem:ext-init-lipschitz"
  (statement := /-- Under the hypotheses of Lemma \ref{lem:ext-duhamel-form}, for
    $u_0,\widetilde u_0\in U_{0,R}$ and $v\in U_M$,
    $\|\mathcal T^{S}_{\rho,u_0}[v]-\mathcal T^{S}_{\rho,\widetilde u_0}[v]\|_{L^\infty(Q_T)}
      \le C\|u_0-\widetilde u_0\|_{L^\infty(X)}$. -/)]
theorem dist_picardMap_init_le (hS : Duhamel.IsBoundedStronglyContinuous S T C)
    (h : SmallTime C R M L T δ) (hρ : ρ ∈ Torus.nonlinClass M L) (u₀ v₀ : InitialData X R)
    (u : SolutionSpace X T M) :
    dist (semilinearPicardMap S ρ u₀ u) (semilinearPicardMap S ρ v₀ u) ≤ C * dist u₀ v₀ :=
  prop_ass_app_init (h.isSemilinearClass_nonlin hS) ⟨ρ, hρ⟩ u₀ v₀ u

/-- Dependence on the nonlinearity:
`‖𝒯^S_{ρ,u₀}[v] - 𝒯^S_{ρ',u₀}[v]‖ ≤ T C ‖ρ - ρ'‖_{L^∞([-M,M])}`. -/
@[blueprint "lem:ext-nonlin-lipschitz"
  (statement := /-- Under the hypotheses of Lemma \ref{lem:ext-duhamel-form}, let
    $\rho,\rho'$ be admissible with $|\rho(r)-\rho'(r)|\le\eta$ for $r\in[-M,M]$. Then
    $\|\mathcal T^{S}_{\rho,u_0}[v]-\mathcal T^{S}_{\rho',u_0}[v]\|_{L^\infty(Q_T)}
      \le T\,C\,\eta$ for $u_0\in U_{0,R}$ and $v\in U_M$. -/)]
theorem dist_picardMap_nonlin_le (hS : Duhamel.IsBoundedStronglyContinuous S T C)
    (h : SmallTime C R M L T δ) (hρ : ρ ∈ Torus.nonlinClass M L)
    (hρ' : ρ' ∈ Torus.nonlinClass M L) {η : ℝ} (hη : ∀ r ∈ Icc (-M) M, |ρ r - ρ' r| ≤ η)
    (u₀ : InitialData X R) (u : SolutionSpace X T M) :
    dist (semilinearPicardMap S ρ u₀ u) (semilinearPicardMap S ρ' u₀ u) ≤ T * C * η :=
  dist_semilinearPicardMap_nonlin_le (h.isSemilinearClass_nonlin hS)
    (ω := ⟨ρ, hρ⟩) (ω' := ⟨ρ', hρ'⟩) rfl hη u₀ u

/-- The Picard map depends only on the values of the nonlinearity on `[-M, M]`. -/
theorem picardMap_congr (hS : Duhamel.IsBoundedStronglyContinuous S T C)
    (h : SmallTime C R M L T δ) (hρ : ρ ∈ Torus.nonlinClass M L) (hρ' : ρ' ∈ Torus.nonlinClass M L)
    (heq : ∀ r ∈ Icc (-M) M, ρ r = ρ' r) (u₀ : InitialData X R) (u : SolutionSpace X T M) :
    semilinearPicardMap S ρ u₀ u = semilinearPicardMap S ρ' u₀ u := by
  have h1 := dist_picardMap_nonlin_le hS h hρ hρ' (η := 0)
    (fun r hr => by rw [heq r hr, sub_self, abs_zero]) u₀ u
  rw [mul_zero] at h1
  exact dist_le_zero.1 h1

/-- The iterates depend only on the values of the nonlinearity on `[-M, M]`. -/
@[blueprint "lem:ext-iterate-congr"
  (statement := /-- Under the hypotheses of Lemma \ref{lem:ext-duhamel-form}, if two
    admissible nonlinearities agree on $[-M,M]$, then
    $u^{(j)}_{S,\rho}[u_0]=u^{(j)}_{S,\rho'}[u_0]$ for all $j$ and $u_0\in U_{0,R}$. -/)]
theorem semilinearIterate_congr (hS : Duhamel.IsBoundedStronglyContinuous S T C)
    (h : SmallTime C R M L T δ) (hM : 0 ≤ M) (hρ : ρ ∈ Torus.nonlinClass M L)
    (hρ' : ρ' ∈ Torus.nonlinClass M L) (heq : ∀ r ∈ Icc (-M) M, ρ r = ρ' r) (j : ℕ)
    (u₀ : InitialData X R) :
    semilinearIterate S (T := T) hM ρ j u₀ = semilinearIterate S hM ρ' j u₀ := by
  induction j with
  | zero => rw [semilinearIterate_zero, semilinearIterate_zero]
  | succ j ih =>
    rw [semilinearIterate_succ, semilinearIterate_succ, ih]
    exact picardMap_congr hS h hρ hρ' heq u₀ _

/-- **General form of Remark `rem_clip`.** For a linear part bounded by `C` and strongly
continuous, under the small-time conditions with the constant `C`, the Picard maps
`𝒯^S_{ρ,u₀}`, `ρ(0) = 0`, `Lip_{[-M,M]}(ρ) ≤ L`, form a Picard family with the constants `δ`
and `C`: they are `δ`-contractions of `U_M` and `C`-Lipschitz in `u₀`. The constants do not
depend on `S`: the statement is uniform over all families bounded by `C`. -/
@[blueprint "thm:ext-no-clipping"
  (title := /-- No clipping is required, for any bounded linear part -/)
  (statement := /-- Let $X$ be compact, let $(S(t))_t$ be a family of bounded operators on
    $C(X)$ that is bounded by $C$ and strongly continuous on $[0,T]$, and assume
    $R,T\ge0$, $CR+CTLM\le M$, $CTL\le\delta<1$. Then for every $\rho:\mathbb R\to\mathbb R$
    with $\rho(0)=0$ and ${\rm Lip}_{[-M,M]}(\rho)\le L$ and every $u_0\in U_{0,R}$, the map
    $\mathcal T^{S}_{\rho,u_0}[v](t)=S(t)u_0+\int_0^tS(t-\tau)\rho(v(\tau))\,d\tau$ sends
    $U_M$ into itself and is a $\delta$-contraction, and it is $C$-Lipschitz in $u_0$. The
    constants depend on $S$ only through $C$; in particular they are uniform in $N$ for a
    sequence $S_N$ with $\sup_N\sup_{0\le t\le T}\|S_N(t)\|\le C$. Remark \ref{rem_clip} is
    the case $S_N=P_Ne^{t\Delta_{\mathbb T^d}}$, $C=1$. -/)]
theorem thm_semilinear_no_clipping (hS : Duhamel.IsBoundedStronglyContinuous S T C)
    (h : SmallTime C R M L T δ) :
    IsPicardFamily (fun ρ : Torus.nonlinClass M L =>
      semilinearPicardMap (R := R) (T := T) (M := M) S ρ.val) δ C :=
  ⟨fun ρ u₀ u v => dist_picardMap_le hS h ρ.property u₀ u v,
    fun ρ u₀ v₀ u => dist_picardMap_init_le hS h ρ.property u₀ v₀ u⟩

end NoClipping

/-- **No clipping for a projected family**, uniformly in the projection: if `‖A‖ ≤ C_P` and
the small-time conditions hold with `C_P C₀`, the Picard maps of `A S₀(t)` form a Picard family
with the constants `δ` and `C_P C₀`. -/
@[blueprint "thm:ext-no-clipping-comp"
  (statement := /-- Let $(S_0(t))_t$ be bounded by $C_0$ and strongly continuous on $[0,T]$,
    let $A$ be a bounded operator on $C(X)$ with $\|A\|\le C_P$, and assume the small-time
    conditions with the constant $C_PC_0$. Then the Picard maps of the family $A\,S_0(t)$
    with admissible nonlinearities are self-maps and $\delta$-contractions of $U_M$ and are
    $C_PC_0$-Lipschitz in $u_0$; this is uniform over all $A$ with $\|A\|\le C_P$. -/)]
theorem thm_semilinear_no_clipping_comp (hS₀ : Duhamel.IsBoundedStronglyContinuous S₀ T C₀)
    {A : C(X, ℝ) →L[ℝ] C(X, ℝ)} (hA : ‖A‖ ≤ CP) (h : SmallTime (CP * C₀) R M L T δ) :
    IsPicardFamily (fun ρ : Torus.nonlinClass M L =>
      semilinearPicardMap (R := R) (T := T) (M := M) (fun t => A.comp (S₀ t)) ρ.val)
      δ (CP * C₀) :=
  thm_semilinear_no_clipping (isBoundedStronglyContinuous_comp hS₀ hA) h

/-! ### The truncation error and the sup error -/

/-- The truncation error
`a(ℓ) = sup_{G ∈ 𝓕_{M,L}} sup_{u₀ ∈ K} ‖u^{(ℓ)}_{S,G}[u₀] - u^{(ℓ)}_{S₀,G}[u₀]‖_{L^∞(Q_T)}`:
the distance between the Picard iterates of the approximate family `S` and of the exact family
`S₀` with the same nonlinearity, uniformly over the class and over `K`. -/
@[blueprint "def:ext-trunc-error"
  (title := /-- Truncation error of an approximate linear part -/)
  (statement := /-- For two families $S_0$ (exact) and $S$ (approximate) of bounded operators
    on $C(X)$, a set $K\subset U_{0,R}$ and $\ell\in\mathbb N$,
    \[
      a_{S}(\ell):=\sup_{G\in\mathcal F_{M,L}}\sup_{u_0\in K}
      \left\|u^{(\ell)}_{S,G}[u_0]-u^{(\ell)}_{S_0,G}[u_0]\right\|_{L^\infty(Q_T)} .
    \]
    It is a supremum of numbers in $[0,2M]$. For $S_0=e^{t\Delta_{\mathbb T^d}}$ and
    $S=P_Ne^{t\Delta_{\mathbb T^d}}$ it is the Fourier truncation error
    \eqref{eq:F:a-N-ell-definition}. -/)]
noncomputable def truncError (S₀ S : ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)) (T : ℝ) {R M : ℝ} (hM : 0 ≤ M)
    (L : ℝ≥0) (K : Set (InitialData X R)) (ℓ : ℕ) : ℝ :=
  ⨆ p : lipClass M L × K,
    dist (semilinearIterate S (T := T) hM (Torus.extend p.1.val) ℓ p.2.val)
      (semilinearIterate S₀ hM (Torus.extend p.1.val) ℓ p.2.val)

section TruncError

/-- The supremum defining the truncation error is over a family bounded by `2M` (for all
families `S₀`, `S`: the iterates lie in `U_M` by construction). -/
@[blueprint "lem:ext-trunc-error-bdd"
  (statement := /-- The supremum defining $a_S(\ell)$ is over a family of numbers in
    $[0,2M]$, for all families $S_0$, $S$. -/)]
theorem bddAbove_truncError (S₀ S : ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)) (T : ℝ) (hM : 0 ≤ M) (L : ℝ≥0)
    (K : Set (InitialData X R)) (ℓ : ℕ) :
    BddAbove (range fun p : lipClass M L × K =>
      dist (semilinearIterate S (T := T) hM (Torus.extend p.1.val) ℓ p.2.val)
        (semilinearIterate S₀ hM (Torus.extend p.1.val) ℓ p.2.val)) := by
  refine ⟨M + M, ?_⟩
  rintro _ ⟨p, rfl⟩
  beta_reduce
  rw [Subtype.dist_eq]
  have h1 := (semilinearIterate S (T := T) hM (Torus.extend p.1.val) ℓ p.2.val).norm_le
  have h2 := (semilinearIterate S₀ (T := T) hM (Torus.extend p.1.val) ℓ p.2.val).norm_le
  have h3 := dist_le_norm_add_norm
    (semilinearIterate S (T := T) hM (Torus.extend p.1.val) ℓ p.2.val).val
    (semilinearIterate S₀ (T := T) hM (Torus.extend p.1.val) ℓ p.2.val).val
  linarith

theorem truncError_nonneg (S₀ S : ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)) (T : ℝ) (hM : 0 ≤ M) (L : ℝ≥0)
    (K : Set (InitialData X R)) (ℓ : ℕ) :
    0 ≤ truncError S₀ S T hM L K ℓ :=
  Real.iSup_nonneg fun _ => dist_nonneg

/-- The two iterates with the same nonlinearity `G ∈ 𝓕_{M,L}` are within `a(ℓ)`, for
`u₀ ∈ K`. -/
@[blueprint "lem:ext-trunc-error-le"
  (statement := /-- For $G\in\mathcal F_{M,L}$ and $u_0\in K$,
    $\|u^{(\ell)}_{S,G}[u_0]-u^{(\ell)}_{S_0,G}[u_0]\|_{L^\infty(Q_T)}\le a_S(\ell)$. -/)]
theorem dist_le_truncError (hM : 0 ≤ M) {K : Set (InitialData X R)} {ℓ : ℕ} (G : lipClass M L)
    {u₀ : InitialData X R} (hu₀ : u₀ ∈ K) :
    dist (semilinearIterate S (T := T) hM (Torus.extend G.val) ℓ u₀)
        (semilinearIterate S₀ hM (Torus.extend G.val) ℓ u₀) ≤
      truncError S₀ S T hM L K ℓ :=
  le_ciSup (bddAbove_truncError S₀ S T hM L K ℓ) (G, ⟨u₀, hu₀⟩)

theorem truncError_zero (S₀ S : ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)) (T : ℝ) (hM : 0 ≤ M) (L : ℝ≥0)
    (K : Set (InitialData X R)) : truncError S₀ S T hM L K 0 = 0 := by
  unfold truncError
  simp only [semilinearIterate_zero, dist_self]
  exact Real.iSup_const_zero

end TruncError

/-- **Dependence of the exact Picard iterates on the nonlinearity**, with the constant of the
exact family: `‖u^{(ℓ)}_{S₀,F} - u^{(ℓ)}_{S₀,G}‖ ≤ (1 - δ^ℓ)/(1 - δ) T C₀ ‖F - G‖_∞`. -/
@[blueprint "lem:ext-iterate-nonlin"
  (title := /-- Dependence of the Picard iterates on the nonlinearity -/)
  (statement := /-- Let $(S_0(t))_t$ be bounded by $C_0$ and strongly continuous on $[0,T]$
    and assume the small-time conditions with the constant $C_0$. For
    $F,G\in\mathcal F_{M,L}$ and $u_0\in U_{0,R}$,
    \[
      \left\|u^{(\ell)}_{S_0,F}[u_0]-u^{(\ell)}_{S_0,G}[u_0]\right\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}\,T\,C_0\,\|F-G\|_{L^\infty([-M,M])} .
    \]
    (\texttt{eq:F:rho-F-picard-error} is the case $C_0=1$.) -/)]
theorem dist_semilinearIterate_le (hS₀ : Duhamel.IsBoundedStronglyContinuous S₀ T C₀)
    (h₀ : SmallTime C₀ R M L T δ) (hM : 0 ≤ M) (F G : lipClass M L) (ℓ : ℕ)
    (u₀ : InitialData X R) :
    dist (semilinearIterate S₀ (T := T) hM (Torus.extend F.val) ℓ u₀)
        (semilinearIterate S₀ hM (Torus.extend G.val) ℓ u₀) ≤
      (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * (T * C₀ * dist F G) := by
  /-- By the Lipschitz dependence of the Picard iterates on the parameter
  (Lemma \ref{lem:no-picard-param-lipschitz}) and
  $d_{\Omega_{\rm eq}}(F,G)\le T\,C_0\|F-G\|_{L^\infty([-M,M])}$
  (Lemma \ref{lem:ext-d-omega}). -/
  have hc : 0 ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) := (picardSystem hS₀ h₀).geomFactor_nonneg ℓ
  have h1 := lem_picard_param_lipschitz (picardSystem hS₀ h₀) F G ℓ u₀
  have h2 := paramEDist_le hS₀ h₀ F G
  have h3 : edist ((picardSystem hS₀ h₀).iterate F ℓ u₀) ((picardSystem hS₀ h₀).iterate G ℓ u₀) ≤
      ENNReal.ofReal ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * (T * C₀ * dist F G)) := by
    rw [ENNReal.ofReal_mul hc]
    refine h1.trans ?_
    rw [picardSystem_δ]
    gcongr
  exact (edist_le_ofReal (mul_nonneg hc
    (mul_nonneg (mul_nonneg h₀.T_nonneg C₀.coe_nonneg) dist_nonneg))).1 h3

/-- **General form of Theorem 7.2 (b), the inequality.** If `ρ(0) = 0`, `Lip_{[-M,M]}(ρ) ≤ L`
and `sup_{[-M,M]} |F - ρ| ≤ η`, then for every `u₀ ∈ K`
`‖u^{(ℓ)}_{S,ρ}[u₀] - u^{(ℓ)}_{S₀,F}[u₀]‖ ≤ (1 - δ^ℓ)/(1 - δ) T C₀ η + a_S(ℓ)`. -/
@[blueprint "thm:ext-sup-error"
  (title := /-- Sup error of the iteration with an approximate linear part and nonlinearity -/)
  (statement := /-- Let $X$ be compact. Let $(S_0(t))_t$ (exact) be bounded by $C_0$ and
    $(S(t))_t$ (approximate) be bounded by $C$, both strongly continuous on $[0,T]$, and
    assume the small-time conditions with the constant $C_0$ and with the constant $C$ (if
    $C_0\le C$ the latter imply the former). Let $F\in\mathcal F_{M,L}$ and let
    $\rho:\mathbb R\to\mathbb R$ satisfy
    \[
      \|F-\rho\|_{L^\infty([-M,M])}\le\eta,\quad\rho(0)=0,\quad{\rm Lip}_{[-M,M]}(\rho)\le L .
    \]
    Then for every $\ell$, every set $K\subset U_{0,R}$ and every $u_0\in K$,
    \[
      \left\|u^{(\ell)}_{S,\rho}[u_0]-u^{(\ell)}_{S_0,F}[u_0]\right\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}\,T\,C_0\,\eta+a_S(\ell),
    \]
    with the truncation error $a_S(\ell)$, which depends neither on $\eta$ nor on $\rho$.
    The estimate \eqref{eq:F:implementation-sup-error} is the case
    $S_0=e^{t\Delta_{\mathbb T^d}}$, $S=P_Ne^{t\Delta_{\mathbb T^d}}$, $C_0=C=1$. -/)]
theorem thm_semilinear_sup_error (hS₀ : Duhamel.IsBoundedStronglyContinuous S₀ T C₀)
    (h₀ : SmallTime C₀ R M L T δ) (hS : Duhamel.IsBoundedStronglyContinuous S T C)
    (h : SmallTime C R M L T δ) (hM : 0 ≤ M) {K : Set (InitialData X R)} (ℓ : ℕ) {η : ℝ}
    (F : lipClass M L) {ρ : ℝ → ℝ} (hρ : ρ ∈ Torus.nonlinClass M L)
    (hη : ∀ r : Icc (-M) M, |F.val r - ρ r| ≤ η) {u₀ : InitialData X R} (hu₀ : u₀ ∈ K) :
    dist (semilinearIterate S (T := T) hM ρ ℓ u₀)
        (semilinearIterate S₀ hM (Torus.extend F.val) ℓ u₀) ≤
      (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * (T * C₀ * η) + truncError S₀ S T hM L K ℓ := by
  /-- Step 1. Let $G:=\rho|_{[-M,M]}\in\mathcal F_{M,L}$. The iteration with the approximate
  family only uses the values of the nonlinearity on $[-M,M]$
  (Lemma \ref{lem:ext-iterate-congr}), so $u^{(\ell)}_{S,\rho}[u_0]=u^{(\ell)}_{S,G}[u_0]$, and
  \[
    \|u^{(\ell)}_{S,\rho}-u^{(\ell)}_{S_0,F}\|
    \le\|u^{(\ell)}_{S,G}-u^{(\ell)}_{S_0,G}\|+\|u^{(\ell)}_{S_0,G}-u^{(\ell)}_{S_0,F}\| .
  \] -/
  have hcont := Torus.continuousOn_of_mem_nonlinClass hρ
  set G : lipClass M L := ⟨Torus.restrictNonlin M ρ, Torus.restrictNonlin_mem_lipClass hρ⟩
    with hG
  have e1 : semilinearIterate S (T := T) hM ρ ℓ u₀ =
      semilinearIterate S hM (Torus.extend G.val) ℓ u₀ :=
    semilinearIterate_congr hS h hM hρ (Torus.extend_mem_nonlinClass G.property)
      (fun r hr => (Torus.extend_restrictNonlin hcont hr).symm) ℓ u₀
  /-- Step 2. The first term is at most $a_S(\ell)$ by definition. -/
  have h1 := dist_le_truncError (S₀ := S₀) (S := S) (T := T) (ℓ := ℓ) hM G hu₀
  /-- Step 3. $\|G-F\|_{L^\infty([-M,M])}\le\eta$, so the second term is at most
  $\frac{1-\delta^\ell}{1-\delta}T\,C_0\,\eta$ (Lemma \ref{lem:ext-iterate-nonlin}); only the
  exact family enters here. -/
  have h0 : (0 : ℝ) ∈ Icc (-M) M := ⟨by linarith, hM⟩
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη ⟨0, h0⟩)
  have hGF : dist G F ≤ η := by
    rw [Subtype.dist_eq, ContinuousMap.dist_le hη0]
    intro x
    rw [hG, Torus.restrictNonlin_apply hcont, Real.dist_eq, abs_sub_comm]
    exact hη x
  have hc : 0 ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) := (picardSystem hS₀ h₀).geomFactor_nonneg ℓ
  have h2 := dist_semilinearIterate_le hS₀ h₀ hM G F ℓ u₀
  have h3 : (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * (T * C₀ * dist G F) ≤
      (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * (T * C₀ * η) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hGF (mul_nonneg h₀.T_nonneg C₀.coe_nonneg)) hc
  rw [e1]
  have h4 := dist_triangle (semilinearIterate S (T := T) hM (Torus.extend G.val) ℓ u₀)
    (semilinearIterate S₀ hM (Torus.extend G.val) ℓ u₀)
    (semilinearIterate S₀ hM (Torus.extend F.val) ℓ u₀)
  linarith

/-! ### Compact families -/

/-- Continuity of the composition:
`‖G(f) - G'(f')‖_∞ ≤ ‖G - G'‖_{L^∞([-M,M])} + L ‖f - f'‖_∞` for `G, G' ∈ 𝓕_{M,L}` and
`f, f' ∈ C(X)`. -/
@[blueprint "lem:ext-composition-continuity"
  (statement := /-- For $G,G'\in\mathcal F_{M,L}$ (acting through their clamped extensions)
    and $f,f'\in C(X)$, $X$ compact,
    $\|G(f)-G'(f')\|_{L^\infty(X)}\le\|G-G'\|_{L^\infty([-M,M])}+L\|f-f'\|_{L^\infty(X)}$
    (\texttt{eq:F:composition-continuity} on a general compact space). -/)]
theorem norm_superposition_extend_sub_le (G G' : lipClass M L) (f f' : C(X, ℝ)) :
    ‖Duhamel.superposition (Torus.extend G.val) f -
        Duhamel.superposition (Torus.extend G'.val) f'‖ ≤ dist G G' + L * ‖f - f'‖ := by
  /-- Pointwise,
  $|\overline G(f(x))-\overline G'(f'(x))|
    \le|\overline G(f(x))-\overline G'(f(x))|+|\overline G'(f(x))-\overline G'(f'(x))|
    \le\|G-G'\|_\infty+L|f(x)-f'(x)|$. -/
  rw [ContinuousMap.norm_le _ (add_nonneg dist_nonneg (mul_nonneg L.coe_nonneg (norm_nonneg _)))]
  intro x
  rw [sub_apply,
    Duhamel.superposition_apply_of_continuous (Torus.continuous_extend G.val),
    Duhamel.superposition_apply_of_continuous (Torus.continuous_extend G'.val),
    Real.norm_eq_abs]
  have h1 := Torus.abs_extend_sub_le G.val G'.val (f x)
  have h2 := (Torus.lipschitzWith_extend G'.property.2).dist_le_mul (f x) (f' x)
  rw [Real.dist_eq, Real.dist_eq] at h2
  have h3 : |f x - f' x| ≤ ‖f - f'‖ := by
    have := (f - f').norm_coe_le_norm x
    rwa [sub_apply, Real.norm_eq_abs] at this
  have h4 : (L : ℝ) * |f x - f' x| ≤ L * ‖f - f'‖ := mul_le_mul_of_nonneg_left h3 L.coe_nonneg
  have h5 := abs_sub_le (Torus.extend G.val (f x)) (Torus.extend G'.val (f x))
    (Torus.extend G'.val (f' x))
  rw [Subtype.dist_eq]
  linarith

/-- The superposition operator of `G ∈ 𝓕_{M,L}` (clamped extension) is `L`-Lipschitz on
`C(X)`. -/
theorem lipschitzWith_superposition_extend (G : lipClass M L) :
    LipschitzWith L fun f : C(X, ℝ) => Duhamel.superposition (Torus.extend G.val) f := by
  refine LipschitzWith.of_dist_le_mul fun f f' => ?_
  have h := norm_superposition_extend_sub_le G G f f'
  rw [dist_self, zero_add] at h
  rw [dist_eq_norm, dist_eq_norm]
  exact h

/-- The nonlinear terms `G(w(τ))`, `G ∈ 𝓕_{M,L}`, `w` in a compact set of `U_M`, `τ ∈ [0, T]`,
form a compact subset of `C(X)`. -/
@[blueprint "lem:ext-nonlinear-compact"
  (title := /-- Compactness of the nonlinear terms -/)
  (statement := /-- Let $X$ be compact and $\mathcal C\subset U_M$ compact. Then
    $\{G(w(\tau)):G\in\mathcal F_{M,L},\ w\in\mathcal C,\ \tau\in[0,T]\}$ is a compact subset
    of $C(X)$: the continuous image of $\mathcal F_{M,L}\times\mathcal C\times[0,T]$
    (Lemma \ref{lem:no-fno-nonlinear-compact} on a general compact space). -/)]
theorem isCompact_superposition_image {𝒞 : Set (SolutionSpace X T M)} (h𝒞 : IsCompact 𝒞) :
    IsCompact ((fun p : lipClass M L × SolutionSpace X T M × Icc (0 : ℝ) T =>
      Duhamel.superposition (Torus.extend p.1.val) (p.2.1.val p.2.2)) '' (univ ×ˢ 𝒞 ×ˢ univ)) := by
  /-- Step 1. The map $(G,f)\mapsto G(f)$ is $1$-Lipschitz in $G$ and $L$-Lipschitz in $f$,
  uniformly, hence continuous on $\mathcal F_{M,L}\times C(X)$. -/
  have h1 : ∀ f : C(X, ℝ), LipschitzWith 1 fun G : lipClass M L =>
      Duhamel.superposition (Torus.extend G.val) f := by
    intro f
    refine LipschitzWith.of_dist_le_mul fun G G' => ?_
    have h := norm_superposition_extend_sub_le G G' f f
    rw [sub_self, norm_zero, mul_zero, add_zero] at h
    rw [dist_eq_norm, NNReal.coe_one, one_mul]
    exact h
  have h2 : ∀ G : lipClass M L, LipschitzWith L fun f : C(X, ℝ) =>
      Duhamel.superposition (Torus.extend G.val) f := lipschitzWith_superposition_extend
  have h3 : Continuous fun p : lipClass M L × C(X, ℝ) =>
      Duhamel.superposition (Torus.extend p.1.val) p.2 := (LipschitzWith.uncurry h1 h2).continuous
  /-- Step 2. The evaluation $(w,\tau)\mapsto w(\tau)$ is continuous from $U_M\times[0,T]$ to
  $C(X)$, so $(G,w,\tau)\mapsto G(w(\tau))$ is continuous. -/
  have h4 : Continuous fun p : lipClass M L × SolutionSpace X T M × Icc (0 : ℝ) T =>
      (p.1, p.2.1.val p.2.2) :=
    continuous_fst.prodMk (ContinuousEval.continuous_eval.comp
      ((continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))
  /-- Step 3. $\mathcal F_{M,L}$ and $[0,T]$ are compact spaces, so
  $\mathcal F_{M,L}\times\mathcal C\times[0,T]$ is compact, and so is its continuous
  image. -/
  exact (isCompact_univ.prod (h𝒞.prod isCompact_univ)).image (h3.comp h4)

/-- The exact Picard iterate `(F, u₀) ↦ u^{(ℓ)}_{S₀,F}[u₀]` is jointly continuous (Lipschitz)
from `𝓕_{M,L} × U_{0,R}` to `U_M`. -/
@[blueprint "lem:ext-iterate-continuous"
  (title := /-- Compact families generated by finitely many Picard steps -/)
  (statement := /-- Let $(S_0(t))_t$ be bounded by $C$ and strongly continuous on $[0,T]$ and
    assume the small-time conditions with the constant $C$. For every $\ell$ the map
    $(F,u_0)\mapsto u^{(\ell)}_{S_0,F}[u_0]$ is Lipschitz from
    $\mathcal F_{M,L}\times U_{0,R}$ to $U_M$,
    \[
      \|u^{(\ell)}_{S_0,F}[u_0]-u^{(\ell)}_{S_0,G}[v_0]\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}
        \bigl(T\,C\|F-G\|_{L^\infty([-M,M])}+C\|u_0-v_0\|_{L^\infty(X)}\bigr),
    \]
    so that $\{u^{(\ell)}_{S_0,F}[u_0]:F\in\mathcal F_{M,L},\ u_0\in K\}$ is compact in
    $U_M$ for every compact $K\subset U_{0,R}$. -/)]
theorem continuous_uncurry_iterate (hS₀ : Duhamel.IsBoundedStronglyContinuous S₀ T C)
    (h : SmallTime C R M L T δ) (ℓ : ℕ) :
    Continuous fun p : lipClass M L × InitialData X R =>
      (picardSystem hS₀ h).iterate p.1 ℓ p.2 := by
  /-- The iterate is Lipschitz in $F$ with constant $\frac{1-\delta^\ell}{1-\delta}TC$
  (Lemma \ref{lem:no-picard-param-lipschitz} and Lemma \ref{lem:ext-d-omega}) and in $u_0$
  with constant $\frac{1-\delta^\ell}{1-\delta}C$
  (Lemma \ref{lem:no-picard-init-lipschitz}), uniformly; a separately uniformly Lipschitz
  function is Lipschitz on the product. -/
  set P := picardSystem hS₀ h with hP
  set κ : ℝ := (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) with hκ
  have h1 : ∀ u₀, LipschitzWith (κ.toNNReal * (T * C).toNNReal) fun F : lipClass M L =>
      P.iterate F ℓ u₀ := by
    intro u₀ F G
    refine (lem_picard_param_lipschitz P F G ℓ u₀).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right (lipschitzWith_toParam_of P (mul_nonneg h.T_nonneg C.coe_nonneg)
      (paramEDist_le hS₀ h) F G) _
  have h2 : ∀ F : lipClass M L, LipschitzWith (κ * (P.CS : ℝ)).toNNReal (P.iterate F ℓ) := by
    intro F
    refine LipschitzWith.of_dist_le_mul fun v v' => ?_
    refine (dist_iterate_init_le P F ℓ v v').trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg
  exact (LipschitzWith.uncurry h1 h2).continuous

/-! ### Consistency of one Picard step and convergence of the truncation error -/

/-- **One Picard step, quantitatively.** If the approximate family `S` and the exact family
`S₀` differ by at most `ε` on the initial datum and on the nonlinear terms `G(w(τ))`, uniformly
on `[0, T]`, then the two Picard maps differ by at most `(1 + T) ε` at `w`. -/
@[blueprint "lem:ext-consistency"
  (title := /-- Consistency of one Picard step -/)
  (statement := /-- Let $S_0$ and $S$ be bounded by $C$ and strongly continuous on $[0,T]$,
    and assume the small-time conditions with the constant $C$. Let $G\in\mathcal F_{M,L}$,
    $u_0\in U_{0,R}$, $w\in U_M$ and $\varepsilon\in\mathbb R$ be such that for all
    $t,\tau\in[0,T]$
    \[
      \|S(t)u_0-S_0(t)u_0\|_{L^\infty(X)}\le\varepsilon,\qquad
      \|S(t)G(w(\tau))-S_0(t)G(w(\tau))\|_{L^\infty(X)}\le\varepsilon .
    \]
    Then
    $\|\mathcal T^{S}_{G,u_0}[w]-\mathcal T^{S_0}_{G,u_0}[w]\|_{L^\infty(Q_T)}
      \le(1+T)\varepsilon$.
    (In the paper: the terms $\alpha_N+\beta_{N,j}$ of the proof of
    Theorem \ref{thm:F:implementation-error-restated}.) -/)]
theorem dist_picardMap_family_le (hS₀ : Duhamel.IsBoundedStronglyContinuous S₀ T C)
    (hS : Duhamel.IsBoundedStronglyContinuous S T C) (h : SmallTime C R M L T δ)
    (G : lipClass M L) (u₀ : InitialData X R) (w : SolutionSpace X T M) {ε : ℝ}
    (h0 : ∀ t ∈ Icc (0 : ℝ) T, ‖S t u₀.val - S₀ t u₀.val‖ ≤ ε)
    (h1 : ∀ τ : Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      ‖S t (Duhamel.superposition (Torus.extend G.val) (w.val τ)) -
        S₀ t (Duhamel.superposition (Torus.extend G.val) (w.val τ))‖ ≤ ε) :
    dist (semilinearPicardMap S (Torus.extend G.val) u₀ w)
        (semilinearPicardMap S₀ (Torus.extend G.val) u₀ w) ≤ (1 + T) * ε := by
  have hT := h.T_nonneg
  have hε : 0 ≤ ε := (norm_nonneg _).trans (h0 0 ⟨le_rfl, hT⟩)
  have hG := Torus.extend_mem_nonlinClass G.property
  rw [Subtype.dist_eq, ContinuousMap.dist_le (mul_nonneg (by linarith) hε)]
  intro t
  have ht : (t : ℝ) ∈ Icc (0 : ℝ) T := t.property
  set g : ℝ → C(X, ℝ) :=
    fun τ => Duhamel.superposition (Torus.extend G.val) (IccExtend hT w.val τ) with hg
  have hgc : Continuous g :=
    (lipschitzWith_superposition_extend G).continuous.comp w.val.continuous.Icc_extend'
  /-- Step 1 (Duhamel forms). For $t\in[0,T]$,
  \[
    \mathcal T^{S}_{G,u_0}[w](t)-\mathcal T^{S_0}_{G,u_0}[w](t)
    =(S(t)-S_0(t))u_0+\int_0^t(S(t-\tau)-S_0(t-\tau))G(w(\tau))\,d\tau ;
  \]
  both integrands are continuous in $\tau$, hence interval integrable. -/
  have eA := picardMap_apply hS h hG u₀ w t
  have eB := picardMap_apply hS₀ h hG u₀ w t
  rw [dist_eq_norm, eA, eB]
  change ‖(S t u₀.val + ∫ τ in (0 : ℝ)..t, S (t - τ) (g τ)) -
    (S₀ t u₀.val + ∫ τ in (0 : ℝ)..t, S₀ (t - τ) (g τ))‖ ≤ (1 + T) * ε
  have hi1 : IntervalIntegrable (fun τ => S (t - τ) (g τ)) volume 0 t :=
    ((Duhamel.continuousOn_duhamel_integrand hS hgc.continuousOn ht).mono
      (uIcc_of_le ht.1).subset).intervalIntegrable
  have hi2 : IntervalIntegrable (fun τ => S₀ (t - τ) (g τ)) volume 0 t :=
    ((Duhamel.continuousOn_duhamel_integrand hS₀ hgc.continuousOn ht).mono
      (uIcc_of_le ht.1).subset).intervalIntegrable
  have e1 : (S t u₀.val + ∫ τ in (0 : ℝ)..t, S (t - τ) (g τ)) -
      (S₀ t u₀.val + ∫ τ in (0 : ℝ)..t, S₀ (t - τ) (g τ)) =
      (S t u₀.val - S₀ t u₀.val) +
        ∫ τ in (0 : ℝ)..t, (S (t - τ) (g τ) - S₀ (t - τ) (g τ)) := by
    rw [intervalIntegral.integral_sub hi1 hi2]
    abel
  rw [e1]
  /-- Step 2 (estimate). The first term is at most $\varepsilon$ and the integral is at most
  $t\varepsilon\le T\varepsilon$; take the supremum over $t\in[0,T]$. -/
  have b1 : ‖S t u₀.val - S₀ t u₀.val‖ ≤ ε := h0 t ht
  have b2 : ‖∫ τ in (0 : ℝ)..t, (S (t - τ) (g τ) - S₀ (t - τ) (g τ))‖ ≤ ε * |(t : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => by
      rw [uIoc_of_le ht.1] at hτ
      exact h1 (projIcc 0 T hT τ) (t - τ) ⟨sub_nonneg.2 hτ.2, by linarith [hτ.1, ht.2]⟩
  rw [sub_zero, abs_of_nonneg ht.1] at b2
  have b3 : ε * (t : ℝ) ≤ ε * T := mul_le_mul_of_nonneg_left ht.2 hε
  have b5 := norm_add_le (S t u₀.val - S₀ t u₀.val)
    (∫ τ in (0 : ℝ)..t, (S (t - τ) (g τ) - S₀ (t - τ) (g τ)))
  linarith

/-- **Recursion of the truncation error, quantitatively**:
`a(ℓ + 1) ≤ δ a(ℓ) + (1 + T) ε` if the two families differ by at most `ε` on `K` and on the
nonlinear terms of the exact `ℓ`-th iterates. -/
@[blueprint "lem:ext-trunc-error-succ"
  (title := /-- Recursion of the truncation error -/)
  (statement := /-- Let $S_0$ and $S$ be bounded by $C$ and strongly continuous on $[0,T]$,
    and assume the small-time conditions with the constant $C$. Let $K\subset U_{0,R}$ and
    $\varepsilon\ge0$ be such that for all $G\in\mathcal F_{M,L}$, $u_0\in K$ and
    $t,\tau\in[0,T]$
    \[
      \|(S(t)-S_0(t))u_0\|\le\varepsilon,\qquad
      \bigl\|(S(t)-S_0(t))\,G\bigl(u^{(\ell)}_{S_0,G}[u_0](\tau)\bigr)\bigr\|\le\varepsilon .
    \]
    Then $a_S(\ell+1)\le\delta\,a_S(\ell)+(1+T)\varepsilon$. (The recursion
    $d_{N,j+1}\le\delta d_{N,j}+\alpha_N+\beta_{N,j}$ of
    \texttt{eq:F:fourier-error-recursion}.) -/)]
theorem truncError_succ_le (hS₀ : Duhamel.IsBoundedStronglyContinuous S₀ T C)
    (hS : Duhamel.IsBoundedStronglyContinuous S T C) (h : SmallTime C R M L T δ) (hM : 0 ≤ M)
    {K : Set (InitialData X R)} (ℓ : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (h0 : ∀ u₀ ∈ K, ∀ t ∈ Icc (0 : ℝ) T, ‖S t u₀.val - S₀ t u₀.val‖ ≤ ε)
    (h1 : ∀ (G : lipClass M L), ∀ u₀ ∈ K, ∀ τ : Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      ‖S t (Duhamel.superposition (Torus.extend G.val)
          ((semilinearIterate S₀ (T := T) hM (Torus.extend G.val) ℓ u₀).val τ)) -
        S₀ t (Duhamel.superposition (Torus.extend G.val)
          ((semilinearIterate S₀ (T := T) hM (Torus.extend G.val) ℓ u₀).val τ))‖ ≤ ε) :
    truncError S₀ S T hM L K (ℓ + 1) ≤ δ * truncError S₀ S T hM L K ℓ + (1 + T) * ε := by
  /-- For $G\in\mathcal F_{M,L}$ and $u_0\in K$, by the triangle inequality, the
  $\delta$-contractivity of $\mathcal T^{S}_{G,u_0}$ (Theorem \ref{thm:ext-no-clipping}) and
  the consistency of one step (Lemma \ref{lem:ext-consistency}),
  \[
    \|u^{(\ell+1)}_{S,G}-u^{(\ell+1)}_{S_0,G}\|
    \le\|\mathcal T^{S}_{G,u_0}[u^{(\ell)}_{S,G}]-\mathcal T^{S}_{G,u_0}[u^{(\ell)}_{S_0,G}]\|
      +\|\mathcal T^{S}_{G,u_0}[u^{(\ell)}_{S_0,G}]-\mathcal T^{S_0}_{G,u_0}[u^{(\ell)}_{S_0,G}]\|
    \le\delta\,a_S(\ell)+(1+T)\varepsilon ;
  \]
  take the supremum. -/
  have hδ0 : (0 : ℝ) ≤ δ := δ.coe_nonneg
  have ha0 := truncError_nonneg S₀ S T hM L K ℓ
  have hrhs : 0 ≤ δ * truncError S₀ S T hM L K ℓ + (1 + T) * ε :=
    add_nonneg (mul_nonneg hδ0 ha0) (mul_nonneg (by linarith [h.T_nonneg]) hε)
  refine Real.iSup_le (fun p => ?_) hrhs
  obtain ⟨G, u₀, hu₀⟩ := p
  have hG := Torus.extend_mem_nonlinClass G.property
  have e1 := dist_picardMap_le hS h hG u₀
    (semilinearIterate S (T := T) hM (Torus.extend G.val) ℓ u₀)
    (semilinearIterate S₀ (T := T) hM (Torus.extend G.val) ℓ u₀)
  have e2 := dist_picardMap_family_le hS₀ hS h G u₀
    (semilinearIterate S₀ (T := T) hM (Torus.extend G.val) ℓ u₀) (h0 u₀ hu₀) (h1 G u₀ hu₀)
  have e3 := dist_le_truncError (S₀ := S₀) (S := S) (T := T) (ℓ := ℓ) hM G hu₀
  have e4 := dist_triangle
    (semilinearPicardMap S (Torus.extend G.val) u₀
      (semilinearIterate S (T := T) hM (Torus.extend G.val) ℓ u₀))
    (semilinearPicardMap S (Torus.extend G.val) u₀
      (semilinearIterate S₀ (T := T) hM (Torus.extend G.val) ℓ u₀))
    (semilinearPicardMap S₀ (Torus.extend G.val) u₀
      (semilinearIterate S₀ (T := T) hM (Torus.extend G.val) ℓ u₀))
  have e5 : (δ : ℝ) * dist (semilinearIterate S (T := T) hM (Torus.extend G.val) ℓ u₀)
      (semilinearIterate S₀ (T := T) hM (Torus.extend G.val) ℓ u₀) ≤
      δ * truncError S₀ S T hM L K ℓ := mul_le_mul_of_nonneg_left e3 hδ0
  change dist (semilinearIterate S (T := T) hM (Torus.extend G.val) (ℓ + 1) u₀)
    (semilinearIterate S₀ hM (Torus.extend G.val) (ℓ + 1) u₀) ≤ _
  rw [semilinearIterate_succ, semilinearIterate_succ]
  linarith

/-- **Quantitative bound of the truncation error**:
`a(ℓ) ≤ (1 - δ^ℓ)/(1 - δ) (1 + T) ε` if the two families differ by at most `ε` on `K` and on the
nonlinear terms of the exact iterates of depth `< ℓ`. -/
@[blueprint "thm:ext-trunc-error-quantitative"
  (title := /-- Quantitative bound of the truncation error -/)
  (statement := /-- Let $S_0$ and $S$ be bounded by $C$ and strongly continuous on $[0,T]$,
    and assume the small-time conditions with the constant $C$. Let $K\subset U_{0,R}$,
    $\ell\in\mathbb N$ and $\varepsilon\ge0$ be such that for all $j<\ell$,
    $G\in\mathcal F_{M,L}$, $u_0\in K$ and $t,\tau\in[0,T]$
    \[
      \|(S(t)-S_0(t))u_0\|\le\varepsilon,\qquad
      \bigl\|(S(t)-S_0(t))\,G\bigl(u^{(j)}_{S_0,G}[u_0](\tau)\bigr)\bigr\|\le\varepsilon .
    \]
    Then
    \[
      a_S(\ell)\le\frac{1-\delta^\ell}{1-\delta}\,(1+T)\,\varepsilon .
    \]
    The truncation error is controlled by the consistency error of the linear part on the
    data and on the nonlinear terms of the exact Picard iterates; no property of the
    approximate iterates is needed. -/)]
theorem truncError_le (hS₀ : Duhamel.IsBoundedStronglyContinuous S₀ T C)
    (hS : Duhamel.IsBoundedStronglyContinuous S T C) (h : SmallTime C R M L T δ) (hM : 0 ≤ M)
    {K : Set (InitialData X R)} (ℓ : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (h0 : ∀ u₀ ∈ K, ∀ t ∈ Icc (0 : ℝ) T, ‖S t u₀.val - S₀ t u₀.val‖ ≤ ε)
    (h1 : ∀ j < ℓ, ∀ (G : lipClass M L), ∀ u₀ ∈ K, ∀ τ : Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      ‖S t (Duhamel.superposition (Torus.extend G.val)
          ((semilinearIterate S₀ (T := T) hM (Torus.extend G.val) j u₀).val τ)) -
        S₀ t (Duhamel.superposition (Torus.extend G.val)
          ((semilinearIterate S₀ (T := T) hM (Torus.extend G.val) j u₀).val τ))‖ ≤ ε) :
    truncError S₀ S T hM L K ℓ ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * ((1 + T) * ε) := by
  /-- Induction on $\ell$ with the recursion of Lemma \ref{lem:ext-trunc-error-succ}:
  $a_S(0)=0$ and
  $a_S(\ell+1)\le\delta\frac{1-\delta^\ell}{1-\delta}(1+T)\varepsilon+(1+T)\varepsilon
    =\frac{1-\delta^{\ell+1}}{1-\delta}(1+T)\varepsilon$. -/
  have hδ : (δ : ℝ) < 1 := by exact_mod_cast h.δ_lt_one
  have hδ' : 1 - (δ : ℝ) ≠ 0 := (sub_pos.2 hδ).ne'
  induction ℓ with
  | zero => simp [truncError_zero]
  | succ ℓ ih =>
    have ih' := ih fun j hj => h1 j (Nat.lt_succ_of_lt hj)
    have hrec := truncError_succ_le hS₀ hS h hM (K := K) ℓ hε h0 (h1 ℓ (Nat.lt_succ_self ℓ))
    have e : (δ : ℝ) * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * ((1 + T) * ε)) + (1 + T) * ε =
        (1 - (δ : ℝ) ^ (ℓ + 1)) / (1 - (δ : ℝ)) * ((1 + T) * ε) := by
      field_simp
      ring
    have h2 := mul_le_mul_of_nonneg_left ih' δ.coe_nonneg
    linarith

/-- **General form of `Torus.tendsto_fourierError`.** For a stable and consistent
approximation `S_N` of the linear part `S₀`, a compact set `K` of initial data and a fixed
depth `ℓ`, the truncation error `a_N(ℓ)` tends to `0` as `N → ∞`. -/
@[blueprint "thm:ext-trunc-error-tendsto"
  (title := /-- The truncation error of a stable and consistent approximation tends to zero -/)
  (statement := /-- Let $X$ be compact, let $(S_N)_N$ be a stable and consistent
    approximation on $[0,T]$, with the constant $C$, of a family $(S_0(t))_t$ of bounded
    operators on $C(X)$, and assume $R,T\ge0$, $CR+CTLM\le M$,
    $CTL\le\delta<1$. Then for every compact $K\subset U_{0,R}$ and every fixed
    $\ell\in\mathbb N$,
    \[
      a_N(\ell)=\sup_{G\in\mathcal F_{M,L}}\sup_{u_0\in K}
      \left\|u^{(\ell)}_{S_N,G}[u_0]-u^{(\ell)}_{S_0,G}[u_0]\right\|_{L^\infty(Q_T)}\to0
      \qquad(N\to\infty).
    \]
    The convergence $a_N(\ell)\to0$ of Theorem \ref{thm:F:implementation-error-restated} is the
    case $S_N=P_Ne^{t\Delta_{\mathbb T^d}}$. -/)]
theorem tendsto_truncError (hSN : IsConsistentFamily SN S₀ T C) (h : SmallTime C R M L T δ)
    (hM : 0 ≤ M) {K : Set (InitialData X R)} (hK : IsCompact K) (ℓ : ℕ) :
    Tendsto (fun N : ℕ => truncError S₀ (SN N) T hM L K ℓ) atTop (𝓝 0) := by
  have hS₀ : Duhamel.IsBoundedStronglyContinuous S₀ T C := hSN.limit
  /-- Step 1. Induction on $\ell$; $a_N(0)=0$. -/
  induction ℓ with
  | zero =>
    simp only [truncError_zero]
    exact tendsto_const_nhds
  | succ ℓ ih =>
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hT := h.T_nonneg
    /-- Step 2. $\mathcal C_\ell:=\{u^{(\ell)}_{S_0,G}[u_0]:G\in\mathcal F_{M,L},u_0\in K\}$
    is compact in $U_M$ (Lemma \ref{lem:ext-iterate-continuous}), hence so is the set of the
    nonlinear terms $G(w(\tau))$, $w\in\mathcal C_\ell$ (Lemma \ref{lem:ext-nonlinear-compact}).
    By the uniform consistency on compact sets (Lemma \ref{lem:ext-uniform-compact}) and the
    induction hypothesis, for $N$ large the two families differ by at most
    $\varepsilon':=\varepsilon/(4(1+T))$ on $K$ and on these nonlinear terms, and
    $a_N(\ell)<\varepsilon/4$. -/
    have h𝒞 : IsCompact ((fun p : lipClass M L × InitialData X R =>
        (picardSystem hS₀ h).iterate p.1 ℓ p.2) '' (univ ×ˢ K)) :=
      (isCompact_univ.prod hK).image (continuous_uncurry_iterate hS₀ h ℓ)
    have hK₁ : IsCompact (Subtype.val '' K : Set C(X, ℝ)) := hK.image continuous_subtypeVal
    have hK₂ := isCompact_superposition_image (L := L) h𝒞
    have hε' : 0 < ε / (4 * (1 + T)) := by positivity
    have h1 := hSN.eventually_forall_norm_sub_le (hK₁.union hK₂) hε'
    have h2 : ∀ᶠ N in atTop, truncError S₀ (SN N) T hM L K ℓ < ε / 4 :=
      ih.eventually_lt_const (by positivity)
    obtain ⟨N₀, hN₀⟩ := (h1.and h2).exists_forall_of_atTop
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨hcons, herr⟩ := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (truncError_nonneg S₀ (SN N) T hM L K (ℓ + 1))]
    have hδ : (δ : ℝ) ≤ 1 := by exact_mod_cast h.δ_lt_one.le
    have ha0 := truncError_nonneg S₀ (SN N) T hM L K ℓ
    /-- Step 3. By the recursion (Lemma \ref{lem:ext-trunc-error-succ}),
    $a_N(\ell+1)\le\delta a_N(\ell)+(1+T)\varepsilon'\le\varepsilon/4+\varepsilon/4
    <\varepsilon$. -/
    have hrec := truncError_succ_le hS₀ (hSN.stable N) h hM (K := K) ℓ hε'.le
      (fun u₀ hu₀ t ht => hcons _ (Or.inl ⟨u₀, hu₀, rfl⟩) t ht)
      (fun G u₀ hu₀ τ t ht => hcons _ (Or.inr
        ⟨(G, semilinearIterate S₀ (T := T) hM (Torus.extend G.val) ℓ u₀, τ),
          ⟨mem_univ _, ⟨(G, u₀), ⟨mem_univ _, hu₀⟩, rfl⟩, mem_univ _⟩, rfl⟩) t ht)
    have e1 : (1 + T) * (ε / (4 * (1 + T))) = ε / 4 := by
      field_simp
    have e2 : (δ : ℝ) * truncError S₀ (SN N) T hM L K ℓ ≤ 1 * (ε / 4) :=
      mul_le_mul hδ herr.le ha0 zero_le_one
    linarith

/-! ### The general form of Theorem 7.2 (b) -/

/-- **General form of Theorem 7.2 (b).** For a stable and consistent approximation `S_N` of
the linear part, a compact set `K` of initial data and a fixed `ℓ`, there is a sequence
`a_N(ℓ) → 0`, independent of `η` and of the nonlinearities, such that
`‖u^{(ℓ)}_{S_N,ρ}[u₀] - u^{(ℓ)}_{S₀,F}[u₀]‖ ≤ (1 - δ^ℓ)/(1 - δ) T C₀ η + a_N(ℓ)` for all `N`,
`η`, `F ∈ 𝓕_{M,L}`, all admissible `ρ` with `sup_{[-M,M]} |F - ρ| ≤ η`, and all `u₀ ∈ K`. -/
@[blueprint "thm:ext-implementation-error-b"
  (title := /-- Sup error for a stable and consistent approximation of the linear part -/)
  (statement := /-- Let $X$ be compact. Let $(S_0(t))_t$ be bounded by $C_0$ and strongly
    continuous on $[0,T]$, let $(S_N)_N$ be a stable and consistent approximation of $S_0$ on
    $[0,T]$ with a constant $C\ge C_0$, and assume $R,T\ge0$, $CR+CTLM\le M$,
    $CTL\le\delta<1$. Let $K\subset U_{0,R}$ be compact. For each fixed $\ell\in\mathbb N$
    there exists a sequence $a_N(\ell)\to0$ such that
    \[
      \sup_{u_0\in K}
      \left\|u^{(\ell)}_{S_N,\rho}[u_0]-\mathcal T^{[\ell]}_{F,u_0}[0]\right\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}\,T\,C_0\,\eta+a_N(\ell)
    \]
    for all $N$, all $\eta$, all $F\in\mathcal F_{M,L}$ and all
    $\rho:\mathbb R\to\mathbb R$ with $\rho(0)=0$, ${\rm Lip}_{[-M,M]}(\rho)\le L$ and
    $\|F-\rho\|_{L^\infty([-M,M])}\le\eta$. (One may always take $C_0=C$, by
    Lemma \ref{lem:ext-consistent-limit}.) Part (b) of
    Theorem \ref{thm:F:implementation-error-restated} is the case
    $S_0=e^{t\Delta_{\mathbb T^d}}$, $S_N=P_Ne^{t\Delta_{\mathbb T^d}}$, $C_0=C=1$. -/)]
theorem thm_semilinear_implementation_error_b (hS₀ : Duhamel.IsBoundedStronglyContinuous S₀ T C₀)
    (hC : C₀ ≤ C) (hSN : IsConsistentFamily SN S₀ T C) (h : SmallTime C R M L T δ)
    {K : Set (InitialData X R)} (hK : IsCompact K) (ℓ : ℕ) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      ∀ (N : ℕ) (η : ℝ) (F : lipClass M L) (ρ : ℝ → ℝ), ρ ∈ Torus.nonlinClass M L →
        (∀ r : Icc (-M) M, |F.val r - ρ r| ≤ η) → ∀ u₀ ∈ K,
          dist (semilinearIterate (SN N) h.M_nonneg ρ ℓ u₀)
              ((picardSystem hS₀ (h.mono hC)).iterate F ℓ u₀) ≤
            (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * (T * C₀ * η) + a N :=
  ⟨fun N => truncError S₀ (SN N) T h.M_nonneg L K ℓ,
    tendsto_truncError hSN h h.M_nonneg hK ℓ,
    fun N _ F _ hρ hη _ hu₀ =>
      thm_semilinear_sup_error hS₀ (h.mono hC) (hSN.stable N) h h.M_nonneg ℓ F hρ hη hu₀⟩

/-! ### Projections of the linear part -/

/-- **The truncation error of a projected linear part tends to zero.** If `‖P_N‖ ≤ C_P`,
`P_N f → f` for every `f ∈ C(X)` and the small-time conditions hold with `C_P C₀`, then the
truncation error of `S_N(t) = P_N S₀(t)` on a compact set `K` tends to `0`. -/
@[blueprint "thm:ext-trunc-error-comp"
  (title := /-- Truncation by uniformly bounded, strongly convergent projections -/)
  (statement := /-- Let $X$ be compact, let $(S_0(t))_t$ be bounded by $C_0$ and strongly
    continuous on $[0,T]$, and let $P_N$ be bounded operators on $C(X)$ with
    $\sup_N\|P_N\|\le C_P$ and $P_Nf\to f$ for every $f\in C(X)$. Assume $R,T\ge0$,
    $C_PC_0R+C_PC_0TLM\le M$ and $C_PC_0TL\le\delta<1$. Then for $S_N(t):=P_NS_0(t)$, every
    compact $K\subset U_{0,R}$ and every fixed $\ell$, $a_N(\ell)\to0$ as $N\to\infty$.
    (\texttt{eq:F:fourier-error-recursion} is the case of the Fej\'er operator,
    $C_P=C_0=1$.) -/)]
theorem tendsto_truncError_comp (hS₀ : Duhamel.IsBoundedStronglyContinuous S₀ T C₀)
    {P : ℕ → C(X, ℝ) →L[ℝ] C(X, ℝ)} (hP : ∀ N, ‖P N‖ ≤ CP)
    (hlim : ∀ f, Tendsto (fun N => P N f) atTop (𝓝 f)) (h : SmallTime (CP * C₀) R M L T δ)
    (hM : 0 ≤ M) {K : Set (InitialData X R)} (hK : IsCompact K) (ℓ : ℕ) :
    Tendsto (fun N : ℕ => truncError S₀ (fun t => (P N).comp (S₀ t)) T hM L K ℓ) atTop
      (𝓝 0) := by
  /-- $S_N=P_NS_0$ is a stable and consistent approximation of $S_0$ with the constant
  $C_PC_0$ (Lemma \ref{lem:ext-consistent-comp}); apply
  Theorem \ref{thm:ext-trunc-error-tendsto}. No lower bound on $C_P$ is needed: the limit
  family is automatically bounded by $C_PC_0$ (Lemma \ref{lem:ext-consistent-limit}). -/
  exact tendsto_truncError (isConsistentFamily_comp hS₀ hP hlim) h hM hK ℓ

/-- **General form of Theorem 7.2 (b) for projections.** If `‖P_N‖ ≤ C_P`, `P_N f → f` for
every `f` and the small-time conditions hold with `C_P C₀`, then for a compact `K` and fixed
`ℓ` there is `a_N(ℓ) → 0` with
`‖u^{(ℓ)}_{P_N S₀,ρ}[u₀] - u^{(ℓ)}_{S₀,F}[u₀]‖ ≤ (1 - δ^ℓ)/(1 - δ) T C₀ η + a_N(ℓ)`. -/
@[blueprint "thm:ext-implementation-error-b-comp"
  (title := /-- Sup error for a projected linear part -/)
  (statement := /-- Let $X$ be compact, let $(S_0(t))_t$ be bounded by $C_0$ and strongly
    continuous on $[0,T]$, and let $P_N$ be bounded operators on $C(X)$ with
    $\sup_N\|P_N\|\le C_P$ and $P_Nf\to f$ for every $f\in C(X)$. Assume $R,T\ge0$,
    $C_PC_0R+C_PC_0TLM\le M$ and $C_PC_0TL\le\delta<1$, and let $K\subset U_{0,R}$ be
    compact. For each fixed $\ell$ there exists $a_N(\ell)\to0$ such that, with
    $S_N(t):=P_NS_0(t)$,
    \[
      \sup_{u_0\in K}
      \left\|u^{(\ell)}_{S_N,\rho}[u_0]-u^{(\ell)}_{S_0,F}[u_0]\right\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}\,T\,C_0\,\eta+a_N(\ell)
    \]
    for all $N$, $\eta$, $F\in\mathcal F_{M,L}$ and all $\rho$ with $\rho(0)=0$,
    ${\rm Lip}_{[-M,M]}(\rho)\le L$, $\|F-\rho\|_{L^\infty([-M,M])}\le\eta$. The constant in
    front of $\eta$ is $C_0$, not $C_PC_0$. -/)]
theorem thm_semilinear_implementation_error_b_comp
    (hS₀ : Duhamel.IsBoundedStronglyContinuous S₀ T C₀)
    {P : ℕ → C(X, ℝ) →L[ℝ] C(X, ℝ)} (hP : ∀ N, ‖P N‖ ≤ CP)
    (hlim : ∀ f, Tendsto (fun N => P N f) atTop (𝓝 f)) (h : SmallTime (CP * C₀) R M L T δ)
    {K : Set (InitialData X R)} (hK : IsCompact K) (ℓ : ℕ) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      ∀ (N : ℕ) (η : ℝ) (F : lipClass M L) (ρ : ℝ → ℝ), ρ ∈ Torus.nonlinClass M L →
        (∀ r : Icc (-M) M, |F.val r - ρ r| ≤ η) → ∀ u₀ ∈ K,
          dist (semilinearIterate (fun t => (P N).comp (S₀ t)) (T := T) h.M_nonneg ρ ℓ u₀)
              (semilinearIterate S₀ h.M_nonneg (Torus.extend F.val) ℓ u₀) ≤
            (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * (T * C₀ * η) + a N := by
  refine ⟨fun N => truncError S₀ (fun t => (P N).comp (S₀ t)) T h.M_nonneg L K ℓ,
    tendsto_truncError_comp hS₀ hP hlim h h.M_nonneg hK ℓ, fun N η F ρ hρ hη u₀ hu₀ => ?_⟩
  rcases subsingleton_or_nontrivial C(X, ℝ) with hsub | hnt
  · /-- If $C(X)=\{0\}$ the left-hand side is $0$ and the right-hand side is nonnegative
    ($\eta\ge|F(0)-\rho(0)|\ge0$). -/
    have hss : Subsingleton (SolutionSpace X T M) :=
      ⟨fun a b => Subtype.ext (ContinuousMap.ext fun t => Subsingleton.elim _ _)⟩
    have hM := h.M_nonneg
    have h0 : (0 : ℝ) ∈ Icc (-M) M := ⟨by linarith, hM⟩
    have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη ⟨0, h0⟩)
    have hδ : (δ : ℝ) < 1 := by exact_mod_cast h.δ_lt_one
    have hc : 0 ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) :=
      div_nonneg (sub_nonneg.2 (pow_le_one₀ δ.coe_nonneg hδ.le)) (by linarith)
    rw [Subsingleton.elim
      (semilinearIterate (fun t => (P N).comp (S₀ t)) (T := T) h.M_nonneg ρ ℓ u₀)
      (semilinearIterate S₀ h.M_nonneg (Torus.extend F.val) ℓ u₀), dist_self]
    exact add_nonneg (mul_nonneg hc (mul_nonneg (mul_nonneg h.T_nonneg C₀.coe_nonneg) hη0))
      (truncError_nonneg _ _ _ _ _ _ _)
  · /-- Otherwise $C_P\ge1$, the small-time conditions hold with $C_0\le C_PC_0$, and the
    inequality is Theorem \ref{thm:ext-sup-error}. -/
    have hCP : 1 ≤ CP := one_le_of_tendsto_apply hP hlim
    exact thm_semilinear_sup_error hS₀ (h.mono (le_mul_of_one_le_left' hCP))
      (isBoundedStronglyContinuous_comp hS₀ (hP N)) h h.M_nonneg ℓ F hρ hη hu₀

/-! ### The implementation risk (general form of Theorem 7.2 (c)) -/

/-- The predictor of the iteration with an admissible nonlinearity is jointly continuous. -/
theorem continuous_uncurry_semilinearPredictor (hS : Duhamel.IsBoundedStronglyContinuous S T C)
    (h : SmallTime C R M L T δ) (hM : 0 ≤ M) {ρ : ℝ → ℝ} (hρ : ρ ∈ Torus.nonlinClass M L)
    (ℓ : ℕ) :
    Continuous (Function.uncurry (semilinearPredictor S (R := R) (T := T) hM ρ ℓ)) :=
  continuous_uncurry_b (semilinearPicardSystem (h.isSemilinearClass_nonlin hS)) rfl ⟨ρ, hρ⟩ ℓ

section Risk

variable [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- The predictor of the iteration with an admissible nonlinearity is jointly measurable. -/
@[blueprint "lem:ext-predictor-measurable"
  (statement := /-- Let $X$ be a second-countable compact space with its Borel
    $\sigma$-algebra. Under the hypotheses of Lemma \ref{lem:ext-duhamel-form} the predictor
    $(u_0,z)\mapsto u^{(\ell)}_{S,\rho}[u_0](z)$ is continuous, hence measurable, on
    $U_{0,R}\times Q_T$. -/)]
theorem measurable_uncurry_semilinearPredictor (hS : Duhamel.IsBoundedStronglyContinuous S T C)
    (h : SmallTime C R M L T δ) (hM : 0 ≤ M) {ρ : ℝ → ℝ} (hρ : ρ ∈ Torus.nonlinClass M L)
    (ℓ : ℕ) :
    Measurable (Function.uncurry (semilinearPredictor S (R := R) (T := T) hM ρ ℓ)) :=
  measurable_uncurry_b (semilinearPicardSystem (h.isSemilinearClass_nonlin hS)) rfl ⟨ρ, hρ⟩ ℓ

/-- **General form of Theorem 7.2 (c).** If the law `ν` of the initial data is concentrated on
`K` and `ρ_F` approximates `F` within `η` on `[-M, M]` for every `F ∈ 𝓕_{M,L}`, the
implementation error of the embedding `b_{F,ℓ} ↦ u^{(ℓ)}_{S,ρ_F}` is at most
`4 M ((1 - δ^ℓ)/(1 - δ) T C₀ η + a_S(ℓ))`. -/
@[blueprint "thm:ext-impl-error"
  (title := /-- Implementation error for an approximate linear part and nonlinearity -/)
  (statement := /-- Let $X$ be a second-countable compact space. Under the hypotheses of
    Theorem \ref{thm:ext-sup-error}, let $\rho_F$, $F\in\mathcal F_{M,L}$, satisfy
    $\rho_F(0)=0$, ${\rm Lip}_{[-M,M]}(\rho_F)\le L$ and
    $\|F-\rho_F\|_{L^\infty([-M,M])}\le\eta$, let $\nu$ be a probability measure on
    $U_{0,R}$ with $\nu(U_{0,R}\setminus K)=0$, $\mu$ a probability measure on $Q_T$, and
    let the risk $L[\cdot]$ be taken with respect to a jointly measurable target with values
    in $[-M,M]$. Then the implementation error of
    $\operatorname{embed}(b_{F,\ell}):=u^{(\ell)}_{S,\rho_F}$ satisfies
    \[
      \varepsilon_{\rm imp}
      =\sup_{F\in\mathcal F_{M,L}}\bigl|L[u^{(\ell)}_{S,\rho_F}]-L[b_{F,\ell}]\bigr|
      \le4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\,C_0\,\eta+a_S(\ell)\right\}.
    \]
    (\texttt{eq:F:fno-implementation-error} is the case of the torus, $C_0=1$.) -/)]
theorem implError_le (hS₀ : Duhamel.IsBoundedStronglyContinuous S₀ T C₀)
    (h₀ : SmallTime C₀ R M L T δ) (hS : Duhamel.IsBoundedStronglyContinuous S T C)
    (h : SmallTime C R M L T δ) (hM : 0 ≤ M)
    (ν : Measure (InitialData X R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace X T)) [IsProbabilityMeasure μ]
    {K : Set (InitialData X R)} (hν : ν Kᶜ = 0)
    {g : InitialData X R → QuerySpace X T → ℝ}
    (hg : ∀ u₀ z, |g u₀ z| ≤ M) (hg_meas : Measurable (Function.uncurry g)) (ℓ : ℕ)
    {η : ℝ} {ρF : lipClass M L → ℝ → ℝ} (hρF : ∀ F, ρF F ∈ Torus.nonlinClass M L)
    (hη : ∀ (F : lipClass M L) (r : Icc (-M) M), |F.val r - ρF F r| ≤ η) :
    implError ν μ g (fun F : lipClass M L => (picardSystem hS₀ h₀).b F ℓ)
        (fun F : lipClass M L => semilinearPredictor S hM (ρF F) ℓ) ≤
      4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * (T * C₀ * η) +
        truncError S₀ S T hM L K ℓ) := by
  /-- For every $F$, the two predictors are $[-M,M]$-valued, jointly measurable, and differ
  by at most $\frac{1-\delta^\ell}{1-\delta}TC_0\eta+a_S(\ell)$ on $K\times Q_T$
  (Theorem \ref{thm:ext-sup-error}), which carries $\nu\otimes\mu$; the risk is
  $4M$-Lipschitz for the sup norm on the support (Lemma \ref{lem:no-risk-ae-lipschitz}).
  Take the supremum over $F$. -/
  refine ciSup_le fun F => ?_
  refine abs_risk_sub_le_of_ae ν μ hM hg
    (fun u₀ z => abs_semilinearPredictor_le S hM (ρF F) ℓ u₀ z)
    (fun u₀ z => (picardSystem hS₀ h₀).abs_eval_le _ z) hg_meas
    (measurable_uncurry_semilinearPredictor hS h hM (hρF F) ℓ)
    (measurable_uncurry_b (picardSystem hS₀ h₀) rfl F ℓ) hν (fun u₀ hu₀ z => ?_)
  have h1 := SolutionSpace.dist_eval_le (semilinearIterate S (T := T) hM (ρF F) ℓ u₀)
    ((picardSystem hS₀ h₀).iterate F ℓ u₀) z
  rw [Real.dist_eq] at h1
  exact h1.trans (thm_semilinear_sup_error hS₀ h₀ hS h hM ℓ F (hρF F) (hη F) hu₀)

/-- **General form of Theorem 7.2.** Let `S_N` be a stable and consistent approximation of the
linear part `S₀` and `K ⊂ U_{0,R}` compact. For each fixed `ℓ` there is a sequence
`a_N(ℓ) → 0` such that for every `η > 0` there are a width `H ≤ 3 (1 + M L / η)` and ReLU
networks `ρ_F : ShallowReLU H`, `F ∈ 𝓕_{M,L}`, with (a) `‖F - ρ_F‖_{L^∞([-M,M])} ≤ η`,
`ρ_F(0) = 0`, `Lip_{[-M,M]}(ρ_F) ≤ L`; (b) the sup error bound; (c) the bound of the
implementation error for every law `ν` concentrated on `K` and every target `𝒢_{F_*}`. -/
@[blueprint "thm:ext-implementation-error"
  (title := /-- Implementation error for a stable and consistent approximation -/)
  (statement := /-- Let $X$ be a second-countable compact space. Let $(S_0(t))_t$ be a
    family of bounded operators on $C(X)$ that is bounded by $C_0$ and strongly continuous on
    $[0,T]$, let $(S_N)_N$ be a stable and consistent approximation of $S_0$ on $[0,T]$ with
    a constant $C\ge C_0$, and assume $R,T\ge0$, $CR+CTLM\le M$, $CTL\le\delta<1$. Let
    $K\subset U_{0,R}$ be compact. Then for each fixed $\ell\in\mathbb N$ there exists a
    sequence $a_N(\ell)\to0$ such that for every $\eta>0$ there are one-dimensional ReLU
    networks $\rho_F$, $F\in\mathcal F_{M,L}$, of one width $H\le3(1+ML\eta^{-1})$ with
    \[
      \|F-\rho_F\|_{L^\infty([-M,M])}\le\eta,\quad\rho_F(0)=0,\quad
      {\rm Lip}_{[-M,M]}(\rho_F)\le L,
    \]
    \[
      \sup_{F\in\mathcal F_{M,L}}\sup_{u_0\in K}
      \left\|u^{(\ell)}_{S_N,\rho_F}[u_0]-\mathcal T_{F,u_0}^{[\ell]}[0]\right\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}\,T\,C_0\,\eta+a_N(\ell),
    \]
    and, for every probability measure $\nu$ on $U_{0,R}$ with $\nu(U_{0,R}\setminus K)=0$,
    every probability measure $\mu$ on $Q_T$ and every target $\mathcal G_{F_\ast}$,
    $F_\ast\in\mathcal F_{M,L}$,
    \[
      \varepsilon_{\rm imp}(N,\ell,\eta)
      \le4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\,C_0\,\eta+a_N(\ell)\right\}.
    \]
    Theorem \ref{thm:F:implementation-error-restated} is the case $X=\mathbb T^d$,
    $S_0=e^{t\Delta_{\mathbb T^d}}$, $S_N=P_Ne^{t\Delta_{\mathbb T^d}}$, $C_0=C=1$. -/)]
theorem thm_semilinear_implementation_error (hS₀ : Duhamel.IsBoundedStronglyContinuous S₀ T C₀)
    (hC : C₀ ≤ C) (hSN : IsConsistentFamily SN S₀ T C) (h : SmallTime C R M L T δ)
    {K : Set (InitialData X R)} (hK : IsCompact K) (ℓ : ℕ) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ η : ℝ, 0 < η →
      ∃ (H : ℕ) (ρF : lipClass M L → ShallowReLU H),
        (H : ℝ) ≤ 3 * (1 + M * L / η) ∧
        (∀ F : lipClass M L, Torus.IsReLUApprox L η F.val (ρF F)) ∧
        (∀ (N : ℕ) (F : lipClass M L), ∀ u₀ ∈ K,
          dist (semilinearIterate (SN N) h.M_nonneg (ρF F).eval ℓ u₀)
              ((picardSystem hS₀ (h.mono hC)).iterate F ℓ u₀) ≤
            (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * (T * C₀ * η) + a N) ∧
        ∀ (N : ℕ) (ν : Measure (InitialData X R)) [IsProbabilityMeasure ν]
          (μ : Measure (QuerySpace X T)) [IsProbabilityMeasure μ],
          ν Kᶜ = 0 → ∀ Fstar : lipClass M L,
            implError ν μ ((picardSystem hS₀ (h.mono hC)).solutionEval Fstar)
                (fun F : lipClass M L => (picardSystem hS₀ (h.mono hC)).b F ℓ)
                (fun F : lipClass M L =>
                  semilinearPredictor (SN N) h.M_nonneg (ρF F).eval ℓ) ≤
              4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * (T * C₀ * η) + a N) := by
  /-- Step 1. Take $a_N(\ell)$ to be the truncation error of $S_N$; it tends to $0$
  (Theorem \ref{thm:ext-trunc-error-tendsto}). -/
  refine ⟨fun N => truncError S₀ (SN N) T h.M_nonneg L K ℓ,
    tendsto_truncError hSN h h.M_nonneg hK ℓ, fun η hη => ?_⟩
  /-- Step 2. Part (a) of Theorem \ref{thm:F:implementation-error-restated}, which does not
  involve the equation, gives the width $H$ and the networks $\rho_F$. -/
  obtain ⟨H, ρF, hH, hρF⟩ := Torus.thm_torus_implementation_error_a h.M_nonneg L hη
  refine ⟨H, ρF, hH, hρF, fun N F u₀ hu₀ =>
    thm_semilinear_sup_error hS₀ (h.mono hC) (hSN.stable N) h h.M_nonneg ℓ F (hρF F).mem
      (hρF F).approx hu₀, ?_⟩
  /-- Step 3. Theorem \ref{thm:ext-impl-error} for the target $\mathcal G_{F_\ast}$, which is
  $[-M,M]$-valued and jointly measurable. -/
  intro N ν _ μ _ hν Fstar
  exact implError_le hS₀ (h.mono hC) (hSN.stable N) h h.M_nonneg ν μ hν
    (fun u₀ z => (picardSystem hS₀ (h.mono hC)).abs_eval_le _ z)
    (measurable_uncurry_solutionEval (picardSystem hS₀ (h.mono hC)) rfl Fstar) ℓ
    (fun F => (hρF F).mem) (fun F => (hρF F).approx)

end Risk

/-! ### The statements of the paper as special cases -/

/-- The Fourier truncation error of the torus is the truncation error of the family
`P_N e^{tΔ}` with respect to the heat semigroup. -/
@[blueprint "lem:ext-fourier-error-eq"
  (statement := /-- The Fourier truncation error \eqref{eq:F:a-N-ell-definition} of the
    torus is the truncation error $a_S(\ell)$ of $S=P_Ne^{t\Delta_{\mathbb T^d}}$ with
    respect to $S_0=e^{t\Delta_{\mathbb T^d}}$, and the iterates of the Picard-type FNO are
    the iterates $u^{(j)}_{S,\rho}$. -/)]
theorem fourierError_eq (d : ℕ) (h : Torus.KeyPara R M L T δ)
    (U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)) (ℓ N : ℕ) :
    Torus.fourierError d h U₀ ℓ N =
      truncError (UnitAddTorus.heatSemigroup (Fin d))
        (fun t => (UnitAddTorus.fejerCutoff (Fin d) N).comp (UnitAddTorus.heatSemigroup (Fin d) t))
        T h.M_nonneg L U₀ ℓ := by
  unfold Torus.fourierError truncError
  rw [picardSystem_torus_eq d h]
  rfl

/-- **`Torus.tendsto_fourierError` is a special case of the general theorem**: the convergence
`a_N(ℓ) → 0` of Theorem 7.2, derived from `tendsto_truncError_comp` with the Fejér cutoff
(`C_P = 1`, `P_N f → f`) and the heat semigroup (`C₀ = 1`). -/
@[blueprint "thm:ext-fourier-error-torus"
  (title := /-- The Fourier truncation error of the torus is a special case -/)
  (statement := /-- The convergence $a_N(\ell)\to0$ of
    Theorem \ref{thm:F:implementation-error-restated} follows from
    Theorem \ref{thm:ext-trunc-error-comp} for $X=\mathbb T^d$,
    $S_0(t)=e^{t\Delta_{\mathbb T^d}}$ ($C_0=1$) and the Fej\'er operator $P_N$
    ($C_P=1$): of the Fej\'er operator only $\|P_N\|\le1$ and $P_Nf\to f$ are used, and of
    the heat semigroup only $\|e^{t\Delta}\|\le1$ and its strong continuity. -/)]
theorem tendsto_fourierError_of_general (d : ℕ) (h : Torus.KeyPara R M L T δ)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsCompact U₀) (ℓ : ℕ) :
    Tendsto (fun N : ℕ => Torus.fourierError d h U₀ ℓ N) atTop (𝓝 0) := by
  have h' : SmallTime ((1 : ℝ≥0) * 1) R M L T δ := by
    rw [one_mul]
    exact SmallTime.of_keyPara h
  have h1 := tendsto_truncError_comp (Torus.isBoundedStronglyContinuous_heatSemigroup d T)
    (P := fun N => UnitAddTorus.fejerCutoff (Fin d) N) (CP := 1)
    (fun N => (UnitAddTorus.norm_fejerCutoff_le N).trans_eq NNReal.coe_one.symm)
    UnitAddTorus.tendsto_fejerCutoff_apply h' h.M_nonneg hU₀ ℓ
  exact h1.congr fun N => (fourierError_eq d h U₀ ℓ N).symm

/-- **`Torus.thm_torus_implementation_error_b` is a special case of the general theorem**:
part (b) of Theorem 7.2, with the statement of the torus module, derived from
`thm_semilinear_implementation_error_b_comp`. -/
@[blueprint "thm:ext-implementation-error-b-torus"
  (title := /-- Part (b) of Theorem 7.2 is a special case -/)
  (statement := /-- Part (b) of Theorem \ref{thm:F:implementation-error-restated} (the sup error
    of the Picard-type FNO with $a_N(\ell)\to0$) follows from
    Theorem \ref{thm:ext-implementation-error-b-comp} for $X=\mathbb T^d$, the heat semigroup
    and the Fej\'er operator, with $C_0=C_P=1$. -/)]
theorem thm_torus_implementation_error_b_of_general (d : ℕ) (h : Torus.KeyPara R M L T δ)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsCompact U₀) (ℓ : ℕ) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      ∀ (N H : ℕ) (η : ℝ) (F : lipClass M L) (ρ : ShallowReLU H),
        Torus.IsReLUApprox L η F.val ρ → ∀ u₀ ∈ U₀,
          dist (Torus.fno d N ℓ h.M_nonneg ρ u₀) ((Torus.picardSystem d h).iterate F ℓ u₀) ≤
            (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a N := by
  have h' : SmallTime ((1 : ℝ≥0) * 1) R M L T δ := by
    rw [one_mul]
    exact SmallTime.of_keyPara h
  obtain ⟨a, ha, hb⟩ := thm_semilinear_implementation_error_b_comp
    (Torus.isBoundedStronglyContinuous_heatSemigroup d T)
    (P := fun N => UnitAddTorus.fejerCutoff (Fin d) N) (CP := 1)
    (fun N => (UnitAddTorus.norm_fejerCutoff_le N).trans_eq NNReal.coe_one.symm)
    UnitAddTorus.tendsto_fejerCutoff_apply h' hU₀ ℓ
  refine ⟨a, ha, fun N H η F ρ hρ u₀ hu₀ => ?_⟩
  have h1 := hb N η F ρ.eval hρ.mem hρ.approx u₀ hu₀
  have e : (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * (T * ((1 : ℝ≥0) : ℝ) * η) =
      (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η := by
    rw [NNReal.coe_one]
    ring
  rw [e] at h1
  rw [picardSystem_torus_eq d h]
  exact h1

/-- The truncated heat semigroups `P_N e^{tΔ}` are a stable and consistent approximation of the
heat semigroup of the torus, with the constant `1`. -/
@[blueprint "lem:ext-consistent-torus"
  (statement := /-- On $C(\mathbb T^d)$, $S_N(t)=P_Ne^{t\Delta_{\mathbb T^d}}$ (Fej\'er
    operator) is a stable and consistent approximation of
    $S_0(t)=e^{t\Delta_{\mathbb T^d}}$ on $[0,T]$ with the constant $1$, for every $T$
    (Lemma \ref{lem:ext-consistent-comp} with $C_P=C_0=1$). -/)]
theorem isConsistentFamily_truncatedHeatSemigroup (d : ℕ) (T : ℝ) :
    IsConsistentFamily
      (fun N t => (UnitAddTorus.fejerCutoff (Fin d) N).comp (UnitAddTorus.heatSemigroup (Fin d) t))
      (UnitAddTorus.heatSemigroup (Fin d)) T 1 := by
  have h1 := isConsistentFamily_comp (Torus.isBoundedStronglyContinuous_heatSemigroup d T)
    (P := fun N => UnitAddTorus.fejerCutoff (Fin d) N) (CP := 1)
    (fun N => (UnitAddTorus.norm_fejerCutoff_le N).trans_eq NNReal.coe_one.symm)
    UnitAddTorus.tendsto_fejerCutoff_apply
  rwa [one_mul] at h1

/-- **`Torus.thm_torus_implementation_error` is a special case of the general theorem**:
Theorem 7.2 of the paper in the form restated in Appendix F.3
(`thm:F:implementation-error-restated`), with the statement of the torus module, derived from
`thm_semilinear_implementation_error`. -/
@[blueprint "thm:ext-implementation-error-torus"
  (title := /-- Theorem 7.2 is a special case -/)
  (statement := /-- Theorem \ref{thm:F:implementation-error-restated} (implementation error of
    the Picard-type FNO) follows from Theorem \ref{thm:ext-implementation-error} for
    $X=\mathbb T^d$, $S_0=e^{t\Delta_{\mathbb T^d}}$ and
    $S_N=P_Ne^{t\Delta_{\mathbb T^d}}$, with $C_0=C=1$. -/)]
theorem thm_torus_implementation_error_of_general (d : ℕ) (h : Torus.KeyPara R M L T δ)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsCompact U₀) (ℓ : ℕ) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ η : ℝ, 0 < η →
      ∃ (H : ℕ) (ρF : lipClass M L → ShallowReLU H),
        (H : ℝ) ≤ 3 * (1 + M * L / η) ∧
        (∀ F : lipClass M L, Torus.IsReLUApprox L η F.val (ρF F)) ∧
        (∀ (N : ℕ) (F : lipClass M L), ∀ u₀ ∈ U₀,
          dist (Torus.fno d N ℓ h.M_nonneg (ρF F) u₀)
              ((Torus.picardSystem d h).iterate F ℓ u₀) ≤
            (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a N) ∧
        ∀ (N : ℕ) (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
          (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ],
          ν U₀ᶜ = 0 → ∀ Fstar : lipClass M L,
            implError ν μ ((Torus.picardSystem d h).solutionEval Fstar)
                (fun F : lipClass M L => (Torus.picardSystem d h).b F ℓ)
                (Torus.fnoEmbed d N ℓ h.M_nonneg ρF) ≤
              4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a N) := by
  obtain ⟨a, ha, hb⟩ := thm_semilinear_implementation_error
    (Torus.isBoundedStronglyContinuous_heatSemigroup d T) le_rfl
    (isConsistentFamily_truncatedHeatSemigroup d T) (SmallTime.of_keyPara h) hU₀ ℓ
  refine ⟨a, ha, fun η hη => ?_⟩
  obtain ⟨H, ρF, hH, hρF, h1, h2⟩ := hb η hη
  have e : (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * (T * ((1 : ℝ≥0) : ℝ) * η) =
      (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η := by
    rw [NNReal.coe_one]
    ring
  rw [e] at h1 h2
  refine ⟨H, ρF, hH, hρF, fun N F u₀ hu₀ => ?_, fun N ν _ μ _ hν Fstar => ?_⟩
  · rw [picardSystem_torus_eq d h]
    exact h1 N F u₀ hu₀
  · rw [picardSystem_torus_eq d h]
    exact h2 N ν μ hν Fstar

end Extensions

end NeuralOperator
