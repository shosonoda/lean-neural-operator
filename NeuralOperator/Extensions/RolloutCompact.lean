import NeuralOperator.Torus.Rollout

/-!
# Extension of Remark F.13: the rollout states stay in one compact set for any compact data

Remark F.13 of the paper (`rem:F:oracle-long-time-local-error`, the oracle local-error
specialization of the long-time rollout of the Picard-type FNO) takes a Sobolev ball `U₀` of
initial data and shows that all rollout states, the exact ones `v_j` and the approximate ones
`v̂_j = Φ̂^j(u₀)` of every Fourier cutoff `N`, lie in one ball `K` of Hölder functions, which is
compact; the long-time bound then holds with the Fourier truncation error `a_{N,K}(ℓ)`, at a
rate `N^{-γ}`. That argument uses the regularity of the initial data. This module proves the
qualitative part for an arbitrary compact set `U₀ ⊂ U_{0,R}` of initial data, with no
regularity: for every number `κ` of blocks and every Picard depth `ℓ` there is one compact set
that contains the rollout-relevant states of the Picard-type FNO for all `N`, all networks
and all true nonlinearities, and hence one sequence `a_N → 0` with which the bounds of the
remark hold. It also shows that compactness of the admissible initial data is necessary for
such a set to exist. There is no rate in this generality, and the compact set depends on `κ`
and `ℓ`.

In the library, Remark F.13 is `Torus.rem_F_oracle_long_time_local_error_holder`
(`NeuralOperator.Torus.RolloutHolder`), and its two displays for a given compact set `K` are
`Torus.rem_F_oracle_long_time_local_error` (`NeuralOperator.Torus.Rollout`, label
`lem:F:oracle-local-error-on-compact`). In the latter, the inclusion
`𝒱_κ(Γ^FNO_{N,ℓ,ρ}) ⊂ K` of the rollout-relevant states is a hypothesis, for each `N`
separately; the statements below remove it.

## Contents

1. **One compact set for all Fourier cutoffs** (`Torus.exists_isCompact_rolloutStates_fno`,
   `thm:ext-rollout-states-compact`). If the set `U₀` of initial data is compact (the standing
   assumption of Theorem 7.2 for the Fourier error), then for every `κ` and `ℓ` there is *one*
   compact set `𝒦 ⊂ U_{0,R}` that contains `𝒱_κ(Γ^FNO_{N,ℓ,ρ})` for *all* Fourier cutoffs `N`,
   all widths `H`, all networks `ρ ∈ 𝒩^ReLU_{H,M,L}` and all true nonlinearities
   `F_* ∈ 𝓕_{M,L}`. `𝒦` depends on `d, R, M, L, T, U₀, κ, ℓ` only.
2. **The bounds of the remark for compact `U₀`**
   (`Torus.rem_F_oracle_long_time_local_error_compact`, `thm:ext-oracle-long-time-compact`):
   there is one sequence `a_N → 0`, which does not depend on `H`, `η`, the network or `F_*`,
   such that the rollout-relevant local error and the block-wise risks of every oracle
   Picard-type FNO satisfy the bounds of the remark with `a_N`. No measurability hypothesis on
   `U₀` is needed (a compact set is closed).
3. **Limit form** (`Torus.rem_F_oracle_long_time_local_error_limit`,
   `thm:ext-oracle-long-time-limit`): for every `ε > 0` there is `N₀` such that for all
   `N ≥ N₀` the bounds hold with `a_N` replaced by `ε`; `N₀` does not depend on `η`, on the
   network, on `F_*`, on the laws `Π`, `μ` or on the block `j`.
4. **Existence** (`Torus.exists_fno_longTime_le`, `thm:ext-oracle-long-time-exists`): for every
   `η > 0` and `ε > 0` there is `N₀` such that for every `N ≥ N₀` and every `F_*` some network
   of width `2 max(1, ⌈M L / (2 η)⌉) + 1` satisfies the bounds: no hypothesis on a network is
   left.
5. **Necessity of compactness** (`Torus.exists_isCompact_rolloutStates_fno_of_subset`,
   `Torus.exists_isCompact_rolloutStates_fno_iff`, `thm:ext-rollout-states-compact-iff`): in 1.
   it is enough that the admissible initial data `U₀^{[κ]}` lie in a compact set, and this is
   also necessary, because `U₀^{[κ]} ⊂ 𝒱_κ(Γ̂)` (`Torus.admissibleSet_subset_rolloutStates`).
   So the existence of a common compact set, for all `N`, is equivalent to a condition on the
   initial data alone.

## The argument

For `ρ ∈ 𝒩^ReLU_{H,M,L}` the FNO is the truncated Picard iteration with the nonlinearity
`G_ρ := ρ|_{[-M,M]} ∈ 𝓕_{M,L}` (`Torus.fno_eq_fnoIterate_restrictNonlin`). The approximate
transitions `Φ̂_{N,G} = 𝒫_R ∘ ψ ∘ u^{(ℓ)}_{N,G,·}` converge to
`Φ̂_{∞,G} = 𝒫_R ∘ ψ ∘ u^{(ℓ)}_{G,·}` uniformly on `𝓕_{M,L} × 𝒦'` for every compact `𝒦'`, with
error at most the Fourier error `a_{N,𝒦'}(ℓ)` (`Torus.dist_learnedTransition_fnoIterate_le`,
`Torus.tendsto_fourierError`); they are jointly continuous in `(G, v)`
(`Torus.continuous_uncurry_fnoIterate`, `Torus.continuous_uncurry_iterate`) and `𝓕_{M,L}` is
compact. A sequence of continuous maps that converges uniformly on a compact set has a totally
bounded union of images (`totallyBounded_iUnion_image_of_dist_le`,
`isCompact_closure_iUnion_image_of_dist_le`). By induction on `j`, the states `v̂_j(u₀)`,
`u₀ ∈ U₀`, of all `(N, G)` lie in one compact set `W_j`
(`Torus.exists_isCompact_learnedState_fnoIterate`). The exact states `v_j(u₀)` of all
`F_* ∈ 𝓕_{M,L}` lie in a compact set because `(F, u₀) ↦ v_j(u₀)` is continuous
(`Torus.continuous_uncurry_trueState`).

## Hypotheses that remain

* `key_para` (`KeyPara R M L T δ`), as everywhere on the torus; `T = 0` is allowed.
* `U₀` compact. Some compactness is necessary by 5. In the paper `U₀` is a Sobolev ball,
  compact in `C(𝕋^d)`.
* The network belongs to `𝒩^ReLU_{H,M,L}` (in the bounds: `IsReLUApprox L η F_* ρ`, the
  condition `eq:F:rho-F-approx` of the remark); `H` and `η` are arbitrary.
* `Π(U₀^{[κ]}) ≠ 0` for the block-wise risk, as in the paper (it depends on `Π`; without it
  the conditional law `Π_κ` is the zero measure).

## Junk values

`localError` is a supremum in `ℝ≥0∞` and its real value is taken with `ENNReal.toReal`; it is
finite (`Torus.localError_ne_top`, at most `2M`), so this is the genuine supremum. The
block-wise risk is a Bochner integral of a bounded measurable function
(`Torus.integrable_blockIntegrand`; the FNO is continuous). The sequence `a_N` is the Fourier
error `fourierError d h 𝒦 ℓ N`, a supremum of a family bounded by `2M`
(`Torus.bddAbove_fourierError`).
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace NeuralOperator

/-! ### Uniformly convergent families have totally bounded unions of images -/

/-- If `f_N → g` uniformly on `S` (with rate `a_N → 0`), the image `g(S)` is totally bounded
and every image `f_N(S)` is totally bounded, then `⋃_N f_N(S)` is totally bounded. -/
@[blueprint "lem:ext-rollout-totally-bounded"
  (title := /-- Images of a uniformly convergent sequence of maps -/)
  (statement := /-- Let $Y$ be a pseudo-metric space, $S$ a subset of a set $X$,
    $f_N,g:X\to Y$ ($N\in\mathbb N$) and $a_N\to0$ with
    $\sup_{x\in S}d(f_N(x),g(x))\le a_N$ for all $N$. If $g(S)$ and every $f_N(S)$ are
    totally bounded, then $\bigcup_{N\in\mathbb N}f_N(S)$ is totally bounded. -/)]
theorem totallyBounded_iUnion_image_of_dist_le {X Y : Type*} [PseudoMetricSpace Y]
    {f : ℕ → X → Y} {g : X → Y} {S : Set X} {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hfg : ∀ N, ∀ x ∈ S, dist (f N x) (g x) ≤ a N) (hg : TotallyBounded (g '' S))
    (hf : ∀ N, TotallyBounded (f N '' S)) : TotallyBounded (⋃ N, f N '' S) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  /-- Step 1. Let $\varepsilon>0$ and choose $N_0$ with $a_N<\varepsilon/2$ for $N\ge N_0$.
  Cover $g(S)$ by finitely many balls of radius $\varepsilon/2$ with centres in $t_0$, and the
  finite union $\bigcup_{N<N_0}f_N(S)$, which is totally bounded, by finitely many balls of
  radius $\varepsilon$ with centres in $t_1$. -/
  obtain ⟨N₀, hN₀⟩ := (ha.eventually_lt_const (half_pos hε)).exists_forall_of_atTop
  obtain ⟨t₀, ht₀, hcov₀⟩ := Metric.totallyBounded_iff.1 hg (ε / 2) (half_pos hε)
  have hfin : TotallyBounded (⋃ N ∈ (Finset.range N₀ : Set ℕ), f N '' S) :=
    (totallyBounded_biUnion (Finset.finite_toSet _)).2 fun N _ => hf N
  obtain ⟨t₁, ht₁, hcov₁⟩ := Metric.totallyBounded_iff.1 hfin ε hε
  refine ⟨t₀ ∪ t₁, ht₀.union ht₁, ?_⟩
  intro y hy
  obtain ⟨N, x, hx, rfl⟩ := mem_iUnion.1 hy
  /-- Step 2. Let $y=f_N(x)$, $x\in S$. If $N<N_0$, $y$ is in a ball of radius $\varepsilon$
  around a point of $t_1$. If $N\ge N_0$, take $c\in t_0$ with $d(g(x),c)<\varepsilon/2$; then
  $d(f_N(x),c)\le a_N+d(g(x),c)<\varepsilon$. So the balls of radius $\varepsilon$ around the
  finite set $t_0\cup t_1$ cover the union. -/
  by_cases hN : N < N₀
  · have hmem : f N x ∈ ⋃ N ∈ (Finset.range N₀ : Set ℕ), f N '' S :=
      mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hN)) ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hcov₁ hmem)
    exact mem_iUnion₂.2 ⟨c, Or.inr hc, hyc⟩
  · obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hcov₀ ⟨x, hx, rfl⟩)
    refine mem_iUnion₂.2 ⟨c, Or.inl hc, ?_⟩
    rw [Metric.mem_ball] at hyc ⊢
    calc dist (f N x) c ≤ dist (f N x) (g x) + dist (g x) c := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 :=
        add_lt_add_of_le_of_lt ((hfg N x hx).trans (hN₀ N (not_lt.1 hN)).le) hyc
      _ = ε := add_halves ε

/-- If continuous maps `f_N` converge uniformly on a compact set `S` to a continuous map `g`,
then the closure of `⋃_N f_N(S)` is compact (in a complete space). -/
@[blueprint "lem:ext-rollout-compact-closure"
  (title := /-- Compactness for a uniformly convergent sequence of continuous maps -/)
  (statement := /-- Let $X$ be a topological space, $S\subset X$ compact, $Y$ a complete
    pseudo-metric space, and let $f_N,g:X\to Y$ ($N\in\mathbb N$) be continuous on $S$ with
    $\sup_{x\in S}d(f_N(x),g(x))\le a_N$, $a_N\to0$. Then
    $\overline{\bigcup_{N\in\mathbb N}f_N(S)}$ is compact. -/)]
theorem isCompact_closure_iUnion_image_of_dist_le {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] [CompleteSpace Y] {f : ℕ → X → Y} {g : X → Y} {S : Set X}
    {a : ℕ → ℝ} (hS : IsCompact S) (hf : ∀ N, ContinuousOn (f N) S) (hg : ContinuousOn g S)
    (ha : Tendsto a atTop (𝓝 0)) (hfg : ∀ N, ∀ x ∈ S, dist (f N x) (g x) ≤ a N) :
    IsCompact (closure (⋃ N, f N '' S)) := by
  /-- The images $g(S)$ and $f_N(S)$ are compact, hence totally bounded; by
  Lemma \ref{lem:ext-rollout-totally-bounded} the union is totally bounded, so is its closure,
  and a closed totally bounded subset of a complete space is compact. -/
  exact (totallyBounded_iUnion_image_of_dist_le ha hfg
    (hS.image_of_continuousOn hg).totallyBounded
    fun N => (hS.image_of_continuousOn (hf N)).totallyBounded).closure.isCompact_of_isClosed
      isClosed_closure

namespace Torus

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-! ### The truncated Picard iterates as functions of the nonlinearity and the initial datum -/

/-- The FNO of a network `ρ ∈ 𝒩^ReLU_{H,M,L}` is the truncated Picard iteration with the
nonlinearity `ρ|_{[-M,M]} ∈ 𝓕_{M,L}` (clamped extension). -/
@[blueprint "lem:ext-rollout-fno-restrict"
  (title := /-- The FNO as a truncated Picard iteration of the class -/)
  (statement := /-- Assume \eqref{key_para} and let $\rho\in\mathcal N^{\rm ReLU}_{H,M,L}$.
    Then $G_\rho:=\rho|_{[-M,M]}\in\mathcal F_{M,L}$ and
    \[
      \Gamma^{\rm FNO}_{N,\ell,\rho}(u_0)=u^{(\ell)}_{N,G_\rho,u_0}
      \qquad(u_0\in U_{0,R}),
    \]
    the truncated Picard iterate \eqref{eq:F:a-N-ell-definition} with the nonlinearity
    $G_\rho$: the approximate Picard iteration only uses the values of the nonlinearity on
    $[-M,M]$. -/)]
theorem fno_eq_fnoIterate_restrictNonlin (N ℓ : ℕ) (h : KeyPara R M L T δ) {H : ℕ}
    {ρ : ShallowReLU H} (hρ : ρ ∈ reluClass H M L) :
    fno d N ℓ (R := R) (T := T) h.M_nonneg ρ =
      fnoIterate d N h.M_nonneg (extend (restrictNonlin M ρ.eval)) ℓ := by
  /-- $\rho$ and the clamped extension of $G_\rho$ are admissible nonlinearities that agree
  on $[-M,M]$; apply Lemma \ref{lem:no-fno-nonlin-lipschitz}. -/
  exact funext fun u₀ => fnoIterate_congr d N h hρ
    (extend_mem_nonlinClass (restrictNonlin_mem_lipClass hρ))
    (fun r hr => (extend_restrictNonlin (continuousOn_of_mem_nonlinClass hρ) hr).symm) ℓ u₀

/-- Dependence of the truncated Picard iterates on the nonlinearity:
`‖u^{(ℓ)}_{N,G,u₀} - u^{(ℓ)}_{N,G',u₀}‖ ≤ (1 - δ^ℓ)/(1 - δ) T ‖G - G'‖_{L^∞([-M,M])}`. -/
@[blueprint "lem:ext-rollout-fno-nonlin"
  (title := /-- Dependence of the truncated Picard iterates on the nonlinearity -/)
  (statement := /-- Assume \eqref{key_para}. For $G,G'\in\mathcal F_{M,L}$, $N,\ell\in\mathbb N$
    and $u_0\in U_{0,R}$,
    \[
      \left\|u^{(\ell)}_{N,G,u_0}-u^{(\ell)}_{N,G',u_0}\right\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}\,T\,\|G-G'\|_{L^\infty([-M,M])},
    \]
    uniformly in $N$ (the analogue of \eqref{eq:F:rho-F-picard-error} for the truncated
    iteration). -/)]
theorem dist_fnoIterate_extend_le (N : ℕ) (h : KeyPara R M L T δ) (G G' : lipClass M L) (ℓ : ℕ)
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) :
    dist (fnoIterate d N (T := T) h.M_nonneg (extend G.val) ℓ u₀)
        (fnoIterate d N h.M_nonneg (extend G'.val) ℓ u₀) ≤
      (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * (T * dist G G') := by
  /-- The truncated iterates are the iterates of the Picard system of the FNO
  (Definition \ref{def:no-fno-system}). Its parameter distance between the clamped
  extensions of $G$ and $G'$ is at most $T\|G-G'\|_{L^\infty([-M,M])}$
  (Lemma \ref{lem:no-semilinear-param} with $C=1$); apply
  Lemma \ref{lem:no-picard-param-lipschitz}. -/
  have hc : 0 ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) := (picardSystem d h).geomFactor_nonneg ℓ
  have h1 := lem_picard_param_lipschitz (fnoSystem d N h)
    ⟨extend G.val, extend_mem_nonlinClass G.property⟩
    ⟨extend G'.val, extend_mem_nonlinClass G'.property⟩ ℓ u₀
  have h2 : (fnoSystem d N h).paramEDist ⟨extend G.val, extend_mem_nonlinClass G.property⟩
      ⟨extend G'.val, extend_mem_nonlinClass G'.property⟩ ≤ ENNReal.ofReal (T * dist G G') := by
    have h3 := paramEDist_semilinear_le (isSemilinearClass_fno d N h)
      (ω := ⟨extend G.val, extend_mem_nonlinClass G.property⟩)
      (ω' := ⟨extend G'.val, extend_mem_nonlinClass G'.property⟩) rfl (η := dist G G')
      (fun r _ => abs_extend_sub_le G.val G'.val r)
    rwa [NNReal.coe_one, mul_one] at h3
  have h4 : edist (fnoIterate d N (T := T) h.M_nonneg (extend G.val) ℓ u₀)
      (fnoIterate d N h.M_nonneg (extend G'.val) ℓ u₀) ≤
      ENNReal.ofReal ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * (T * dist G G')) := by
    rw [ENNReal.ofReal_mul hc]
    refine le_trans h1 ?_
    rw [fnoSystem_δ]
    gcongr
  exact (edist_le_ofReal (mul_nonneg hc (mul_nonneg h.T_nonneg dist_nonneg))).1 h4

/-- For fixed `N`, the truncated Picard iterate `(G, u₀) ↦ u^{(ℓ)}_{N,G,u₀}` is jointly
continuous (Lipschitz) from `𝓕_{M,L} × U_{0,R}` to `U_M`. -/
@[blueprint "lem:ext-rollout-fno-continuous"
  (title := /-- Joint continuity of the truncated Picard iterates -/)
  (statement := /-- Assume \eqref{key_para}. For all $N,\ell\in\mathbb N$ the map
    $(G,u_0)\mapsto u^{(\ell)}_{N,G,u_0}$ is Lipschitz from $\mathcal F_{M,L}\times U_{0,R}$
    (sup metrics) to $U_M$:
    \[
      \left\|u^{(\ell)}_{N,G,u_0}-u^{(\ell)}_{N,G',v_0}\right\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}
        \bigl(T\|G-G'\|_{L^\infty([-M,M])}+\|u_0-v_0\|_{L^\infty(\mathbb T^d)}\bigr),
    \]
    with a constant that does not depend on $N$. -/)]
theorem continuous_uncurry_fnoIterate (N ℓ : ℕ) (h : KeyPara R M L T δ) :
    Continuous fun p : lipClass M L × InitialData (UnitAddTorus (Fin d)) R =>
      fnoIterate d N (T := T) h.M_nonneg (extend p.1.val) ℓ p.2 := by
  /-- The iterate is Lipschitz in $G$ with constant $\frac{1-\delta^\ell}{1-\delta}T$
  (Lemma \ref{lem:ext-rollout-fno-nonlin}) and in $u_0$ with constant
  $\frac{1-\delta^\ell}{1-\delta}$ (Lemma \ref{lem:no-picard-init-lipschitz} for the Picard
  system of the FNO, $C_S=1$), uniformly; a separately uniformly Lipschitz function is
  Lipschitz on the product (`LipschitzWith.uncurry`). -/
  have h1 : ∀ u₀ : InitialData (UnitAddTorus (Fin d)) R,
      LipschitzWith ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T).toNNReal fun G : lipClass M L =>
        fnoIterate d N (T := T) h.M_nonneg (extend G.val) ℓ u₀ := fun u₀ =>
    LipschitzWith.of_dist_le_mul fun G G' => by
      refine (dist_fnoIterate_extend_le d N h G G' ℓ u₀).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg
  have h2 : ∀ G : lipClass M L,
      LipschitzWith ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ))).toNNReal
        (fnoIterate d N (R := R) (T := T) h.M_nonneg (extend G.val) ℓ) := fun G =>
    LipschitzWith.of_dist_le_mul fun v v' => by
      have h3 := dist_iterate_init_le (fnoSystem d N h)
        ⟨extend G.val, extend_mem_nonlinClass G.property⟩ ℓ v v'
      rw [fnoSystem_CS, NNReal.coe_one, one_mul, fnoSystem_δ] at h3
      exact h3.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  exact (LipschitzWith.uncurry h1 h2).continuous

/-! ### The approximate transitions converge uniformly on compact sets -/

/-- The approximate transition of the truncated Picard iteration with nonlinearity `G` is
within the Fourier error `a_{N,𝒦}(ℓ)` of the approximate transition of the exact Picard
iteration, on `𝒦`. -/
@[blueprint "lem:ext-rollout-transition-error"
  (title := /-- Fourier error of the approximate transitions -/)
  (statement := /-- Assume \eqref{key_para}. For $G\in\mathcal F_{M,L}$ put
    \[
      \widehat\Phi_{N,G}:=\mathcal P_R\circ\psi\circ u^{(\ell)}_{N,G,\cdot},\qquad
      \widehat\Phi_{\infty,G}:=\mathcal P_R\circ\psi\circ u^{(\ell)}_{G,\cdot}
      \qquad(U_{0,R}\to U_{0,R}),
    \]
    the approximate transitions \eqref{eq:F:approx-rollout-transition} of the truncated and of
    the exact Picard iteration with the nonlinearity $G$. Then for every
    $\mathcal K\subset U_{0,R}$, $v\in\mathcal K$, $G\in\mathcal F_{M,L}$ and $N$,
    \[
      \left\|\widehat\Phi_{N,G}(v)-\widehat\Phi_{\infty,G}(v)\right\|_{L^\infty(\mathbb T^d)}
      \le a_{N,\mathcal K}(\ell),
    \]
    the Fourier truncation error \eqref{eq:F:a-N-ell-definition} with $U_0$ replaced by
    $\mathcal K$. The bound does not depend on $G$. -/)]
theorem dist_learnedTransition_fnoIterate_le (h : KeyPara R M L T δ)
    {K : Set (InitialData (UnitAddTorus (Fin d)) R)} (ℓ N : ℕ) (G : lipClass M L)
    {v : InitialData (UnitAddTorus (Fin d)) R} (hv : v ∈ K) :
    dist (PicardSystem.learnedTransition (torusTrace d h)
          (fnoIterate d N h.M_nonneg (extend G.val) ℓ) v)
        (PicardSystem.learnedTransition (torusTrace d h) ((picardSystem d h).iterate G ℓ) v) ≤
      fourierError d h K ℓ N := by
  /-- $\mathcal P_R$ and $\psi$ are $1$-Lipschitz (\eqref{eq:F:terminal-trace-lipschitz}), and
  $\|u^{(\ell)}_{N,G,v}-u^{(\ell)}_{G,v}\|_{L^\infty(Q_T)}\le a_{N,\mathcal K}(\ell)$ for
  $v\in\mathcal K$ by the definition of the Fourier error
  (Lemma \ref{lem:no-fourier-error-basic}). -/
  have h1 := (torusTrace d h).lipschitz_clip.dist_le_mul
    ((torusTrace d h).ψ (fnoIterate d N h.M_nonneg (extend G.val) ℓ v))
    ((torusTrace d h).ψ ((picardSystem d h).iterate G ℓ v))
  rw [NNReal.coe_one, one_mul] at h1
  exact h1.trans ((dist_torusTrace_ψ_le d h _ _).trans
    (dist_fnoIterate_iterate_le d h ℓ N G hv))

/-- The approximate transitions `(G, v) ↦ Φ̂_{N,G}(v)` and `(G, v) ↦ Φ̂_{∞,G}(v)` are jointly
continuous on `𝓕_{M,L} × U_{0,R}`. -/
@[blueprint "lem:ext-rollout-transition-continuous"
  (title := /-- Joint continuity of the approximate transitions -/)
  (statement := /-- Assume \eqref{key_para}. For all $N,\ell\in\mathbb N$ the maps
    $(G,v)\mapsto\widehat\Phi_{N,G}(v)$ and $(G,v)\mapsto\widehat\Phi_{\infty,G}(v)$ of
    Lemma \ref{lem:ext-rollout-transition-error} are continuous from
    $\mathcal F_{M,L}\times U_{0,R}$ to $U_{0,R}$. This statement: the truncated
    transitions $\widehat\Phi_{N,G}$. -/)]
theorem continuous_uncurry_learnedTransition_fnoIterate (N ℓ : ℕ) (h : KeyPara R M L T δ) :
    Continuous fun p : lipClass M L × InitialData (UnitAddTorus (Fin d)) R =>
      PicardSystem.learnedTransition (torusTrace d h)
        (fnoIterate d N h.M_nonneg (extend p.1.val) ℓ) p.2 :=
  ((torusTrace d h).lipschitz_clip.continuous.comp
    (torusTrace d h).lipschitz_ψ.continuous).comp (continuous_uncurry_fnoIterate d N ℓ h)

/-- The limit transitions `(G, v) ↦ Φ̂_{∞,G}(v)` are jointly continuous. -/
@[blueprint "lem:ext-rollout-transition-continuous-limit"
  (statement := /-- (The limit transitions.) Assume \eqref{key_para}. For every $\ell$ the map
    $(G,v)\mapsto\widehat\Phi_{\infty,G}(v)
      =\mathcal P_R\bigl(\psi\bigl(u^{(\ell)}_{G,v}\bigr)\bigr)$
    is continuous from $\mathcal F_{M,L}\times U_{0,R}$ to $U_{0,R}$
    (Lemma \ref{lem:no-torus-iterate-compact}). -/)]
theorem continuous_uncurry_learnedTransition_iterate (ℓ : ℕ) (h : KeyPara R M L T δ) :
    Continuous fun p : lipClass M L × InitialData (UnitAddTorus (Fin d)) R =>
      PicardSystem.learnedTransition (torusTrace d h) ((picardSystem d h).iterate p.1 ℓ) p.2 :=
  ((torusTrace d h).lipschitz_clip.continuous.comp
    (torusTrace d h).lipschitz_ψ.continuous).comp (continuous_uncurry_iterate d h ℓ)

/-! ### The approximate states stay in a compact set -/

/-- **The approximate states of all truncated Picard iterations stay in one compact set.** For
a compact set `U₀` of initial data and every `j`, there is a compact `W ⊂ U_{0,R}` that
contains `v̂_j(u₀)` for all `u₀ ∈ U₀`, all Fourier cutoffs `N` and all nonlinearities
`G ∈ 𝓕_{M,L}`. -/
@[blueprint "lem:ext-rollout-learned-states-compact"
  (title := /-- The approximate states stay in a compact set, uniformly in $N$ -/)
  (statement := /-- Assume \eqref{key_para}, let $U_0\subset U_{0,R}$ be compact and
    $\ell,j\in\mathbb N$. There is a compact set $W_j\subset U_{0,R}$ such that
    \[
      \widehat\Phi_{N,G}^{\,j}(u_0)\in W_j
      \qquad\text{for all }N\in\mathbb N,\ G\in\mathcal F_{M,L},\ u_0\in U_0,
    \]
    where $\widehat\Phi_{N,G}=\mathcal P_R\circ\psi\circ u^{(\ell)}_{N,G,\cdot}$ is the
    approximate transition of the truncated Picard iteration with the nonlinearity $G$
    (so $\widehat\Phi_{N,G}^{\,j}(u_0)$ is the approximate state $\widehat v_j(u_0)$ of the
    local model $u_0\mapsto u^{(\ell)}_{N,G,u_0}$). -/)]
theorem exists_isCompact_learnedState_fnoIterate (h : KeyPara R M L T δ)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsCompact U₀) (ℓ j : ℕ) :
    ∃ W : Set (InitialData (UnitAddTorus (Fin d)) R), IsCompact W ∧
      ∀ (N : ℕ) (G : lipClass M L), ∀ u₀ ∈ U₀,
        PicardSystem.learnedState (torusTrace d h)
          (fnoIterate d N h.M_nonneg (extend G.val) ℓ) j u₀ ∈ W := by
  /-- Step 1. Induction on $j$; $W_0:=U_0$. -/
  induction j with
  | zero => exact ⟨U₀, hU₀, fun N G u₀ hu₀ => hu₀⟩
  | succ j ih =>
    obtain ⟨W, hW, hmem⟩ := ih
    /-- Step 2. Given the compact set $W_j$, put
    \[
      W_{j+1}:=\overline{\bigcup_{N\in\mathbb N}
        \bigl\{\widehat\Phi_{N,G}(v):G\in\mathcal F_{M,L},\ v\in W_j\bigr\}} .
    \]
    The set $\mathcal F_{M,L}\times W_j$ is compact ($\mathcal F_{M,L}$ is compact by the
    Ascoli--Arzel\`a theorem), the maps $(G,v)\mapsto\widehat\Phi_{N,G}(v)$ and
    $(G,v)\mapsto\widehat\Phi_{\infty,G}(v)$ are continuous
    (Lemma \ref{lem:ext-rollout-transition-continuous}), and
    $\sup_{G,\,v\in W_j}\|\widehat\Phi_{N,G}(v)-\widehat\Phi_{\infty,G}(v)\|
      \le a_{N,W_j}(\ell)\to0$ as $N\to\infty$
    (Lemma \ref{lem:ext-rollout-transition-error}, \eqref{eq:F:fourier-error-recursion} for
    the compact set $W_j$). By Lemma \ref{lem:ext-rollout-compact-closure} ($U_{0,R}$ is
    complete), $W_{j+1}$ is compact. -/
    refine ⟨closure (⋃ N : ℕ,
      (fun p : lipClass M L × InitialData (UnitAddTorus (Fin d)) R =>
        PicardSystem.learnedTransition (torusTrace d h)
          (fnoIterate d N h.M_nonneg (extend p.1.val) ℓ) p.2) '' (univ ×ˢ W)), ?_, ?_⟩
    · have hcomp : IsCompact
          (univ ×ˢ W : Set (lipClass M L × InitialData (UnitAddTorus (Fin d)) R)) :=
        isCompact_univ.prod hW
      have hfg : ∀ N : ℕ,
          ∀ p ∈ (univ ×ˢ W : Set (lipClass M L × InitialData (UnitAddTorus (Fin d)) R)),
            dist (PicardSystem.learnedTransition (torusTrace d h)
                (fnoIterate d N h.M_nonneg (extend p.1.val) ℓ) p.2)
              (PicardSystem.learnedTransition (torusTrace d h)
                ((picardSystem d h).iterate p.1 ℓ) p.2) ≤ fourierError d h W ℓ N :=
        fun N p hp => dist_learnedTransition_fnoIterate_le d h ℓ N p.1 (mem_prod.1 hp).2
      exact isCompact_closure_iUnion_image_of_dist_le hcomp
        (fun N => (continuous_uncurry_learnedTransition_fnoIterate d N ℓ h).continuousOn)
        (continuous_uncurry_learnedTransition_iterate d ℓ h).continuousOn
        (tendsto_fourierError d h hW ℓ) hfg
    /-- Step 3. For $u_0\in U_0$,
    $\widehat\Phi_{N,G}^{\,j+1}(u_0)=\widehat\Phi_{N,G}\bigl(\widehat\Phi_{N,G}^{\,j}(u_0)\bigr)$
    with $\widehat\Phi_{N,G}^{\,j}(u_0)\in W_j$, so it belongs to $W_{j+1}$. -/
    · intro N G u₀ hu₀
      have hx : (G, PicardSystem.learnedState (torusTrace d h)
          (fnoIterate d N h.M_nonneg (extend G.val) ℓ) j u₀) ∈
          (univ ×ˢ W : Set (lipClass M L × InitialData (UnitAddTorus (Fin d)) R)) :=
        mk_mem_prod (mem_univ G) (hmem N G u₀ hu₀)
      have hstep : PicardSystem.learnedState (torusTrace d h)
          (fnoIterate d N h.M_nonneg (extend G.val) ℓ) (j + 1) u₀ =
          (fun p : lipClass M L × InitialData (UnitAddTorus (Fin d)) R =>
            PicardSystem.learnedTransition (torusTrace d h)
              (fnoIterate d N h.M_nonneg (extend p.1.val) ℓ) p.2)
            (G, PicardSystem.learnedState (torusTrace d h)
              (fnoIterate d N h.M_nonneg (extend G.val) ℓ) j u₀) :=
        PicardSystem.learnedState_succ _ _ j u₀
      rw [hstep]
      exact subset_closure (mem_iUnion.2 ⟨N, mem_image_of_mem _ hx⟩)

/-! ### The exact states as functions of the nonlinearity and the initial datum -/

/-- Dependence of the solution operator on the nonlinearity:
`‖𝒢_F(v) - 𝒢_G(v)‖_{L^∞(Q_T)} ≤ T ‖F - G‖_{L^∞([-M,M])} / (1 - δ)`. -/
@[blueprint "lem:ext-rollout-solution-nonlin"
  (title := /-- Dependence of the solution operator on the nonlinearity -/)
  (statement := /-- Assume \eqref{key_para}. For $F,G\in\mathcal F_{M,L}$ and
    $v\in U_{0,R}$,
    \[
      \left\|\mathcal G_F(v)-\mathcal G_G(v)\right\|_{L^\infty(Q_T)}
      \le\frac{T}{1-\delta}\,\|F-G\|_{L^\infty([-M,M])} .
    \] -/)]
theorem dist_solution_nonlin_le (h : KeyPara R M L T δ) (F G : lipClass M L)
    (v : InitialData (UnitAddTorus (Fin d)) R) :
    dist ((picardSystem d h).solution F v) ((picardSystem d h).solution G v) ≤
      T * dist F G / (1 - (δ : ℝ)) := by
  /-- $\mathcal G_F(v)$ and $\mathcal G_G(v)$ are the fixed points of the
  $\delta$-contractions $\mathcal T_{F,v}$ and $\mathcal T_{G,v}$ of $U_M$, which are at
  uniform distance at most $d_{\Omega_{\rm eq}}(F,G)\le T\|F-G\|_{L^\infty([-M,M])}$
  (Lemma \ref{lem:d-omega-torus}); fixed points of nearby contractions are at distance at
  most the uniform distance divided by $1-\delta$
  (`ContractingWith.fixedPoint\_lipschitz\_in\_map`). -/
  have : Nonempty (SolutionSpace (UnitAddTorus (Fin d)) T M) := ⟨(picardSystem d h).base⟩
  have h1 : ∀ u, dist ((picardSystem d h).T F v u) ((picardSystem d h).T G v u) ≤
      T * dist F G := fun u =>
    (edist_le_ofReal (mul_nonneg h.T_nonneg dist_nonneg)).1
      (((picardSystem d h).edist_T_le_paramEDist F G v u).trans (lem_d_omega_torus d h F G))
  exact ((picardSystem d h).contracting F v).fixedPoint_lipschitz_in_map
    ((picardSystem d h).contracting G v) h1

/-- The solution operator `(F, v) ↦ 𝒢_F(v)` is jointly continuous (Lipschitz) from
`𝓕_{M,L} × U_{0,R}` to `U_M`. -/
@[blueprint "lem:ext-rollout-solution-continuous"
  (title := /-- Joint continuity of the solution operator -/)
  (statement := /-- Assume \eqref{key_para}. The map $(F,v)\mapsto\mathcal G_F(v)$ is
    Lipschitz from $\mathcal F_{M,L}\times U_{0,R}$ (sup metrics) to $U_M$:
    \[
      \left\|\mathcal G_F(u_0)-\mathcal G_G(v_0)\right\|_{L^\infty(Q_T)}
      \le\frac1{1-\delta}
        \bigl(T\|F-G\|_{L^\infty([-M,M])}+\|u_0-v_0\|_{L^\infty(\mathbb T^d)}\bigr).
    \] -/)]
theorem continuous_uncurry_solution (h : KeyPara R M L T δ) :
    Continuous fun p : lipClass M L × InitialData (UnitAddTorus (Fin d)) R =>
      (picardSystem d h).solution p.1 p.2 := by
  /-- Lipschitz in $F$ (Lemma \ref{lem:ext-rollout-solution-nonlin}) and in $v$
  (\eqref{eq:F:torus-solution-lipschitz-for-rollout}), uniformly
  (`LipschitzWith.uncurry`). -/
  have h1 : ∀ v : InitialData (UnitAddTorus (Fin d)) R,
      LipschitzWith (T / (1 - (δ : ℝ))).toNNReal fun F : lipClass M L =>
        (picardSystem d h).solution F v := fun v =>
    LipschitzWith.of_dist_le_mul fun F G => by
      refine (dist_solution_nonlin_le d h F G v).trans ?_
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg
  have h2 : ∀ F : lipClass M L, LipschitzWith (1 / (1 - (δ : ℝ))).toNNReal
      ((picardSystem d h).solution F) := fun F =>
    LipschitzWith.of_dist_le_mul fun v v' => (dist_solution_le d h F v v').trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  exact (LipschitzWith.uncurry h1 h2).continuous

/-- The exact states `(F, u₀) ↦ v_j(u₀)` (for the true nonlinearity `F`) are jointly continuous
on `𝓕_{M,L} × U_{0,R}`. -/
@[blueprint "lem:ext-rollout-true-state-continuous"
  (title := /-- Joint continuity of the exact states -/)
  (statement := /-- Assume \eqref{key_para}. For every $j$ the map
    $(F,u_0)\mapsto v_j(u_0)$, where $v_0=u_0$ and
    $v_{j+1}=\mathcal P_R\bigl(\psi(\mathcal G_F(v_j))\bigr)$ are the exact states for the
    nonlinearity $F$, is continuous from $\mathcal F_{M,L}\times U_{0,R}$ to $U_{0,R}$. -/)]
theorem continuous_uncurry_trueState (h : KeyPara R M L T δ) (j : ℕ) :
    Continuous fun p : lipClass M L × InitialData (UnitAddTorus (Fin d)) R =>
      (picardSystem d h).trueState (torusTrace d h) p.1 j p.2 := by
  /-- Induction on $j$: $v_{j+1}$ is the composition of $(F,u_0)\mapsto(F,v_j(u_0))$ with the
  continuous maps $(F,v)\mapsto\mathcal G_F(v)$
  (Lemma \ref{lem:ext-rollout-solution-continuous}), $\psi$ and $\mathcal P_R$. -/
  induction j with
  | zero => exact continuous_snd
  | succ j ih =>
    simp only [PicardSystem.trueState_succ, PicardSystem.trueTransition]
    exact ((torusTrace d h).lipschitz_clip.continuous.comp
      (torusTrace d h).lipschitz_ψ.continuous).comp
        ((continuous_uncurry_solution d h).comp (continuous_fst.prodMk ih))

/-! ### The rollout-relevant states stay in one compact set -/

/-- The admissible initial data are rollout-relevant states (`v₀(u₀) = u₀`), for every local
model: a set that contains `𝒱_κ(Γ̂)` contains `U₀^{[κ]}`. -/
@[blueprint "lem:ext-rollout-admissible-subset"
  (title := /-- The admissible initial data are rollout-relevant states -/)
  (statement := /-- Assume \eqref{key_para} and let $F_\ast\in\mathcal F_{M,L}$. For every
    $U_0\subset U_{0,R}$, $\kappa\in\mathbb N$ and every local model
    $\widehat\Gamma:U_{0,R}\to U_M$,
    \[
      U_0^{[\kappa]}\subset\mathcal V_\kappa(\widehat\Gamma)
    \]
    (take $j=0$: $v_0(u_0)=u_0$). Hence, if $\mathcal V_\kappa(\widehat\Gamma)$ is contained
    in a compact set, so is $U_0^{[\kappa]}$. -/)]
theorem admissibleSet_subset_rolloutStates (h : KeyPara R M L T δ) (Fstar : lipClass M L)
    (U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)) (κ : ℕ)
    (Γhat : InitialData (UnitAddTorus (Fin d)) R → SolutionSpace (UnitAddTorus (Fin d)) T M) :
    (picardSystem d h).admissibleSet (torusTrace d h) Fstar U₀ κ ⊆
      (picardSystem d h).rolloutStates (torusTrace d h) Fstar U₀ κ Γhat :=
  fun u₀ hu₀ => ⟨u₀, hu₀, 0, Nat.zero_le κ, Or.inl rfl⟩

/-- **The rollout-relevant states stay in one compact set (general form).** Let `C ⊂ U_{0,R}`
be compact. For every `κ` and `ℓ` there is a compact set `𝒦 ⊂ U_{0,R}` that contains the
rollout-relevant states `𝒱_κ(Γ^FNO_{N,ℓ,ρ})` for every true nonlinearity `F_* ∈ 𝓕_{M,L}`, every
set `U₀` of initial data whose admissible part `U₀^{[κ]}` lies in `C` (for instance `U₀ ⊂ C`),
every Fourier cutoff `N`, every width `H` and every network `ρ ∈ 𝒩^ReLU_{H,M,L}`. -/
@[blueprint "lem:ext-rollout-states-compact-subset"
  (title := /-- The rollout states stay in a compact set (admissible data in a compact set) -/)
  (statement := /-- Assume \eqref{key_para}, let $C\subset U_{0,R}$ be compact and
    $\kappa,\ell\in\mathbb N$. There is a compact set $\mathcal K\subset U_{0,R}$, depending
    on $d,R,M,L,T,C,\kappa,\ell$ only, such that
    \[
      \mathcal V_\kappa\bigl(\Gamma^{\rm FNO}_{N,\ell,\rho}\bigr)\subset\mathcal K
    \]
    for every $F_\ast\in\mathcal F_{M,L}$, every $U_0\subset U_{0,R}$ with
    $U_0^{[\kappa]}\subset C$ (for instance $U_0\subset C$), every $N,H\in\mathbb N$ and every
    $\rho\in\mathcal N^{\rm ReLU}_{H,M,L}$ (the sets $U_0^{[\kappa]}$ and $\mathcal V_\kappa$
    are formed with $U_0$ and $\mathcal G_\ast=\mathcal G_{F_\ast}$). -/)]
theorem exists_isCompact_rolloutStates_fno_of_subset (h : KeyPara R M L T δ)
    {C : Set (InitialData (UnitAddTorus (Fin d)) R)} (hC : IsCompact C) (κ ℓ : ℕ) :
    ∃ K : Set (InitialData (UnitAddTorus (Fin d)) R), IsCompact K ∧
      ∀ (Fstar : lipClass M L) (U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)),
        (picardSystem d h).admissibleSet (torusTrace d h) Fstar U₀ κ ⊆ C →
        ∀ (N H : ℕ) (ρ : ShallowReLU H), ρ ∈ reluClass H M L →
          (picardSystem d h).rolloutStates (torusTrace d h) Fstar U₀ κ
            (fno d N ℓ h.M_nonneg ρ) ⊆ K := by
  /-- Step 1. For $j\le\kappa$ let $W_j$ be the compact set of
  Lemma \ref{lem:ext-rollout-learned-states-compact} for $C$, and let
  $E_j:=\{v_j(u_0):F\in\mathcal F_{M,L},\ u_0\in C\}$ be the set of the $j$-th exact states
  for all nonlinearities, which is compact as the image of the compact set
  $\mathcal F_{M,L}\times C$ under a continuous map
  (Lemma \ref{lem:ext-rollout-true-state-continuous}). Put
  $\mathcal K:=\bigcup_{j\le\kappa}(E_j\cup W_j)$, a finite union of compact sets. -/
  choose W hW hmem using fun j => exists_isCompact_learnedState_fnoIterate d h hC ℓ j
  refine ⟨⋃ j ∈ Finset.range (κ + 1),
    ((fun p : lipClass M L × InitialData (UnitAddTorus (Fin d)) R =>
      (picardSystem d h).trueState (torusTrace d h) p.1 j p.2) '' (univ ×ˢ C) ∪ W j), ?_, ?_⟩
  · exact (Finset.range (κ + 1)).isCompact_biUnion fun j _ =>
      ((isCompact_univ.prod hC).image (continuous_uncurry_trueState d h j)).union (hW j)
  /-- Step 2. Let $v\in\mathcal V_\kappa(\Gamma^{\rm FNO}_{N,\ell,\rho})$: there are
  $u_0\in U_0^{[\kappa]}\subset C$ and $j\le\kappa$ with $v=v_j(u_0)$ or
  $v=\widehat v_j(u_0)$. In the first case $v\in E_j$. In the second case, by
  Lemma \ref{lem:ext-rollout-fno-restrict} the local model is
  $u_0\mapsto u^{(\ell)}_{N,G_\rho,u_0}$ with $G_\rho=\rho|_{[-M,M]}\in\mathcal F_{M,L}$, so
  $v=\widehat\Phi_{N,G_\rho}^{\,j}(u_0)\in W_j$. -/
  · intro Fstar U₀ hU₀ N H ρ hρ v hv
    obtain ⟨u₀, hu₀, j, hj, hv | hv⟩ := hv
    · rw [hv]
      exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
        (Or.inl ⟨(Fstar, u₀), ⟨mem_univ _, hU₀ hu₀⟩, rfl⟩)
    · rw [hv, fno_eq_fnoIterate_restrictNonlin d N ℓ h hρ]
      exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
        (Or.inr (hmem j N ⟨restrictNonlin M ρ.eval, restrictNonlin_mem_lipClass hρ⟩ u₀
          (hU₀ hu₀)))

/-- **The rollout-relevant states of the Picard-type FNO stay in one compact set, for all
`N`.** If the set `U₀` of initial data is compact, then for every `κ` and `ℓ` there is a
compact set `𝒦 ⊂ U_{0,R}` with `𝒱_κ(Γ^FNO_{N,ℓ,ρ}) ⊂ 𝒦` for every Fourier cutoff `N`, every
width `H`, every network `ρ ∈ 𝒩^ReLU_{H,M,L}` and every true nonlinearity `F_* ∈ 𝓕_{M,L}`: the
hypothesis of `rem_F_oracle_long_time_local_error` on the rollout states holds automatically.
Remark F.13 proves this for a Sobolev ball `U₀`, with a ball of Hölder functions as `𝒦`
(`rem_F_oracle_long_time_local_error_holder`); here `U₀` is any compact set. -/
@[blueprint "thm:ext-rollout-states-compact"
  (title := /-- The rollout-relevant states stay in one compact set -/)
  (statement := /-- Assume \eqref{key_para}, let $U_0\subset U_{0,R}$ be compact (in
    $C(\mathbb T^d)$) and $\kappa,\ell\in\mathbb N$. There is a compact set
    $\mathcal K_\kappa\subset U_{0,R}$, depending on $d,R,M,L,T,U_0,\kappa,\ell$ only, such
    that
    \[
      \mathcal V_\kappa\bigl(\Gamma^{\rm FNO}_{N,\ell,\rho}\bigr)
      =\bigl\{v_j(u_0),\widehat v_j(u_0):u_0\in U_0^{[\kappa]},\ j=0,\ldots,\kappa\bigr\}
      \subset\mathcal K_\kappa
    \]
    for every $F_\ast\in\mathcal F_{M,L}$, every $N,H\in\mathbb N$ and every
    $\rho\in\mathcal N^{\rm ReLU}_{H,M,L}$. In particular the hypothesis ``all rollout
    states lie in $K$'' of Lemma \ref{lem:F:oracle-local-error-on-compact} holds for all $N$
    simultaneously, with a compact set that does not depend on the network.
    Remark \ref{rem:F:oracle-long-time-local-error} shows this for a Sobolev ball $U_0$, with
    a ball of H\"older functions as the compact set; here $U_0$ is any compact set, and no
    regularity of the initial data is used. -/)]
theorem exists_isCompact_rolloutStates_fno (h : KeyPara R M L T δ)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsCompact U₀) (κ ℓ : ℕ) :
    ∃ K : Set (InitialData (UnitAddTorus (Fin d)) R), IsCompact K ∧
      ∀ (Fstar : lipClass M L) (N H : ℕ) (ρ : ShallowReLU H), ρ ∈ reluClass H M L →
        (picardSystem d h).rolloutStates (torusTrace d h) Fstar U₀ κ
          (fno d N ℓ h.M_nonneg ρ) ⊆ K := by
  /-- Lemma \ref{lem:ext-rollout-states-compact-subset} with $C=U_0$, since
  $U_0^{[\kappa]}\subset U_0$. -/
  obtain ⟨K, hK, hsub⟩ := exists_isCompact_rolloutStates_fno_of_subset d h hU₀ κ ℓ
  exact ⟨K, hK, fun Fstar => hsub Fstar U₀ fun u₀ hu₀ => hu₀.1⟩

/-- **A common compact set exists for all `N` if and only if the admissible initial data are
relatively compact.** For fixed `F_*`, `U₀`, `κ`, `ℓ`: there is a compact set that contains
`𝒱_κ(Γ^FNO_{N,ℓ,ρ})` for all `N`, `H` and `ρ ∈ 𝒩^ReLU_{H,M,L}` if and only if `U₀^{[κ]}` is
contained in a compact set. -/
@[blueprint "thm:ext-rollout-states-compact-iff"
  (title := /-- Characterization of the existence of a common compact set -/)
  (statement := /-- Assume \eqref{key_para}, let $F_\ast\in\mathcal F_{M,L}$,
    $U_0\subset U_{0,R}$ and $\kappa,\ell\in\mathbb N$. The following are equivalent:
    \begin{enumerate}
    \item[\rm (i)] there is a compact set $\mathcal K\subset U_{0,R}$ with
      $\mathcal V_\kappa\bigl(\Gamma^{\rm FNO}_{N,\ell,\rho}\bigr)\subset\mathcal K$ for all
      $N,H\in\mathbb N$ and all $\rho\in\mathcal N^{\rm ReLU}_{H,M,L}$;
    \item[\rm (ii)] the set $U_0^{[\kappa]}$ of admissible initial data is contained in a
      compact subset of $U_{0,R}$ (it is relatively compact in $C(\mathbb T^d)$).
    \end{enumerate}
    Thus the hypothesis of Lemma \ref{lem:F:oracle-local-error-on-compact} on the rollout
    states, for all $N$, is a condition on the initial data only, and compactness of $U_0$
    (or of $U_0^{[\kappa]}$) cannot be dropped. -/)]
theorem exists_isCompact_rolloutStates_fno_iff (h : KeyPara R M L T δ) (Fstar : lipClass M L)
    (U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)) (κ ℓ : ℕ) :
    (∃ K : Set (InitialData (UnitAddTorus (Fin d)) R), IsCompact K ∧
      ∀ (N H : ℕ) (ρ : ShallowReLU H), ρ ∈ reluClass H M L →
        (picardSystem d h).rolloutStates (torusTrace d h) Fstar U₀ κ
          (fno d N ℓ h.M_nonneg ρ) ⊆ K) ↔
      ∃ C : Set (InitialData (UnitAddTorus (Fin d)) R), IsCompact C ∧
        (picardSystem d h).admissibleSet (torusTrace d h) Fstar U₀ κ ⊆ C := by
  constructor
  · /-- (i) $\Rightarrow$ (ii): the zero network of width $0$ belongs to
    $\mathcal N^{\rm ReLU}_{0,M,L}$, and
    $U_0^{[\kappa]}\subset\mathcal V_\kappa(\Gamma^{\rm FNO}_{0,\ell,0})\subset\mathcal K$
    (Lemma \ref{lem:ext-rollout-admissible-subset}). -/
    rintro ⟨K, hK, hsub⟩
    exact ⟨K, hK, (admissibleSet_subset_rolloutStates d h Fstar U₀ κ _).trans
      (hsub 0 0 (zeroReLU 0) (zeroReLU_mem_reluClass 0 M L))⟩
  · /-- (ii) $\Rightarrow$ (i): Lemma \ref{lem:ext-rollout-states-compact-subset}. -/
    rintro ⟨C, hC, hsub⟩
    obtain ⟨K, hK, hK'⟩ := exists_isCompact_rolloutStates_fno_of_subset d h hC κ ℓ
    exact ⟨K, hK, hK' Fstar U₀ hsub⟩

/-! ### The bounds of Remark F.13 for a compact set of initial data -/

/-- The deterministic part `M δ^ℓ + (1-δ^ℓ)/(1-δ) T η` of the oracle bound is nonnegative when
a network approximates `F` within `η` (then `η ≥ 0`). -/
@[blueprint "lem:ext-rollout-oracle-bound-nonneg"
  (statement := /-- Assume \eqref{key_para}. If a network $\rho$ satisfies
    \eqref{eq:F:rho-F-approx} for some $F\in C([-M,M])$ with $\eta$, then $\eta\ge0$ and
    $M\delta^\ell+\frac{1-\delta^\ell}{1-\delta}\,T\eta\ge0$. -/)]
theorem oracleBound_nonneg (h : KeyPara R M L T δ) (ℓ : ℕ) {H : ℕ} {η : ℝ}
    {F : C(Icc (-M) M, ℝ)} {ρ : ShallowReLU H} (hρ : IsReLUApprox L η F ρ) :
    0 ≤ M * (δ : ℝ) ^ ℓ + (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η := by
  have hM := h.M_nonneg
  have hδ : (0 : ℝ) < 1 - (δ : ℝ) := sub_pos.2 (by exact_mod_cast h.δ_lt_one)
  have h0 : (0 : ℝ) ∈ Icc (-M) M := ⟨by linarith, hM⟩
  have hη : 0 ≤ η := (abs_nonneg _).trans (hρ.approx ⟨0, h0⟩)
  have hc : 0 ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) :=
    div_nonneg (sub_nonneg.2 (pow_le_one₀ δ.coe_nonneg (by linarith))) hδ.le
  have h1 : 0 ≤ M * (δ : ℝ) ^ ℓ := mul_nonneg hM (pow_nonneg δ.coe_nonneg ℓ)
  have h2 : 0 ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η :=
    mul_nonneg (mul_nonneg hc h.T_nonneg) hη
  linarith

/-- **The bounds of Remark F.13 for a compact set of initial data.** Let `U₀` be compact and
`κ`, `ℓ` fixed. There is one sequence `a_N → 0` such that for every true
nonlinearity `F_*`, every `N`, every `η` and every network `ρ` that approximates `F_*` within
`η`: (a) the rollout-relevant local error of `Γ^FNO_{N,ℓ,ρ}` is at most
`M δ^ℓ + (1-δ^ℓ)/(1-δ) T η + a_N`, and (b) the block-wise risks satisfy the long-time
bound with this quantity. Compared with `rem_F_oracle_long_time_local_error`: the hypothesis
`𝒱_κ(Γ^FNO_{N,ℓ,ρ}) ⊂ 𝒦` is removed. Compared with Remark F.13
(`rem_F_oracle_long_time_local_error_holder`): `U₀` is any compact set instead of a Sobolev
ball, and there is no rate for `a_N`. -/
@[blueprint "thm:ext-oracle-long-time-compact"
  (title := /-- Oracle long-time bound for compact sets of initial data -/)
  (statement := /-- Assume \eqref{key_para}, let $U_0\subset U_{0,R}$ be compact and
    $\kappa,\ell\in\mathbb N$. There is a sequence $a_N\to0$ ($N\to\infty$), depending on
    $d,R,M,L,T,U_0,\kappa,\ell$ only, such that for every $F_\ast\in\mathcal F_{M,L}$
    (with $\mathcal G_\ast=\mathcal G_{F_\ast}$), every $N,H\in\mathbb N$, every $\eta$ and
    every ReLU network $\rho$ of width $H$ that satisfies \eqref{eq:F:rho-F-approx} for
    $F_\ast$ with $\eta$:
    \begin{enumerate}
    \item[\rm (a)] the rollout-relevant local error \eqref{local_error} of
      $\Gamma^{\rm FNO}_{N,\ell,\rho}$ satisfies
      \[
        \varepsilon_{{\rm loc},N,\ell,\rho}^{[\kappa]}
        \le M\delta^\ell+\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N ;
      \]
    \item[\rm (b)] for all probability measures $\Pi$ on $U_{0,R}$ and $\mu$ on $Q_T$ with
      $\Pi(U_0^{[\kappa]})>0$ and every $j=0,\ldots,\kappa-1$,
      \[
        L_j^{\rm block}\left[\Gamma^{\rm FNO}_{N,\ell,\rho}\right]
        \le\left(\sum_{r=0}^j\left(\frac1{1-\delta}\right)^r\right)^2
        \left(M\delta^\ell+\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N\right)^2 .
      \]
    \end{enumerate}
    Here $a_N=a_{N,\mathcal K_\kappa}(\ell)$ is the Fourier truncation error
    \eqref{eq:F:a-N-ell-definition} over the compact set $\mathcal K_\kappa$ of
    Theorem \ref{thm:ext-rollout-states-compact}. These are the two bounds of
    Remark \ref{rem:F:oracle-long-time-local-error} for an arbitrary compact set $U_0$ of
    initial data in place of a Sobolev ball: no regularity of the initial data is used; in
    exchange there is no rate for $a_N$, and $a_N$ depends on $\kappa$. -/)]
theorem rem_F_oracle_long_time_local_error_compact (h : KeyPara R M L T δ)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsCompact U₀) (κ ℓ : ℕ) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      ∀ (Fstar : lipClass M L) (N H : ℕ) (η : ℝ) (ρ : ShallowReLU H),
        IsReLUApprox L η Fstar.val ρ →
        ((picardSystem d h).localError (torusTrace d h) Fstar U₀ κ
            (fno d N ℓ h.M_nonneg ρ)).toReal ≤
          M * (δ : ℝ) ^ ℓ + (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a N ∧
        ∀ (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
          (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ] (j : ℕ),
          ν ((picardSystem d h).admissibleSet (torusTrace d h) Fstar U₀ κ) ≠ 0 → j < κ →
          (picardSystem d h).blockRisk (torusTrace d h) Fstar ν μ U₀ κ
              (fno d N ℓ h.M_nonneg ρ) j ≤
            (∑ r ∈ Finset.range (j + 1), (1 / (1 - (δ : ℝ))) ^ r) ^ 2 *
              (M * (δ : ℝ) ^ ℓ +
                (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a N) ^ 2 := by
  /-- Step 1. Let $\mathcal K_\kappa$ be the compact set of
  Theorem \ref{thm:ext-rollout-states-compact} and $a_N:=a_{N,\mathcal K_\kappa}(\ell)$ the
  Fourier truncation error \eqref{eq:F:a-N-ell-definition} over $\mathcal K_\kappa$; it tends
  to $0$ because $\mathcal K_\kappa$ is compact (\eqref{eq:F:fourier-error-recursion}). -/
  obtain ⟨K, hK, hsub⟩ := exists_isCompact_rolloutStates_fno d h hU₀ κ ℓ
  refine ⟨fun N => fourierError d h K ℓ N, tendsto_fourierError d h hK ℓ,
    fun Fstar N H η ρ hρ => ?_⟩
  /-- Step 2. Since $\mathcal V_\kappa(\Gamma^{\rm FNO}_{N,\ell,\rho})\subset\mathcal K_\kappa$
  for every $N$ and every $\rho\in\mathcal N^{\rm ReLU}_{H,M,L}$, the two bounds are those of
  Lemmas \ref{lem:no-torus-oracle-local-error} and \ref{lem:no-torus-oracle-block-risk} with
  $K=\mathcal K_\kappa$; $U_0$ is compact, hence closed and Borel. -/
  refine ⟨localError_fno_oracle_le d h Fstar κ N ℓ hρ (hsub Fstar N H ρ hρ.mem), ?_⟩
  intro ν _ μ _ j hpos hj
  exact blockRisk_fno_oracle_le d h Fstar ν μ hU₀.isClosed.measurableSet κ N ℓ hρ
    (hsub Fstar N H ρ hρ.mem) hpos hj

/-- **Limit form of the bounds of Remark F.13.** Let `U₀` be compact and `κ`, `ℓ` fixed. For
every `ε > 0` there is `N₀` such that for all `N ≥ N₀`, every true nonlinearity `F_*`, every
`η` and every network `ρ` that approximates `F_*` within `η`, the rollout-relevant local error
is at most `M δ^ℓ + (1-δ^ℓ)/(1-δ) T η + ε` and the block-wise risks satisfy the long-time
bound with this quantity. `N₀` does not depend on `F_*`, `η`, `ρ`, `Π`, `μ` or `j`. -/
@[blueprint "thm:ext-oracle-long-time-limit"
  (title := /-- Oracle long-time bound: the limit of large Fourier cutoff -/)
  (statement := /-- Assume \eqref{key_para}, let $U_0\subset U_{0,R}$ be compact,
    $\kappa,\ell\in\mathbb N$ and $\varepsilon>0$. There is $N_0\in\mathbb N$, depending on
    $d,R,M,L,T,U_0,\kappa,\ell,\varepsilon$ only, such that for every $N\ge N_0$, every
    $F_\ast\in\mathcal F_{M,L}$, every $H\in\mathbb N$, every $\eta$ and every ReLU network
    $\rho$ of width $H$ that satisfies \eqref{eq:F:rho-F-approx} for $F_\ast$ with $\eta$,
    \[
      \varepsilon_{{\rm loc},N,\ell,\rho}^{[\kappa]}
      \le M\delta^\ell+\frac{1-\delta^\ell}{1-\delta}\,T\eta+\varepsilon,
    \]
    and for all probability measures $\Pi$ on $U_{0,R}$ and $\mu$ on $Q_T$ with
    $\Pi(U_0^{[\kappa]})>0$ and every $j=0,\ldots,\kappa-1$,
    \[
      L_j^{\rm block}\left[\Gamma^{\rm FNO}_{N,\ell,\rho}\right]
      \le\left(\sum_{r=0}^j\left(\frac1{1-\delta}\right)^r\right)^2
      \left(M\delta^\ell+\frac{1-\delta^\ell}{1-\delta}\,T\eta
        +\varepsilon\right)^2 .
    \]
    Thus, for large Fourier cutoff, only the Picard truncation error and the scalar-network
    approximation error propagate over the long time horizon, uniformly in the target and in
    the network. -/)]
theorem rem_F_oracle_long_time_local_error_limit (h : KeyPara R M L T δ)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsCompact U₀) (κ ℓ : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (Fstar : lipClass M L) (H : ℕ) (η : ℝ) (ρ : ShallowReLU H),
        IsReLUApprox L η Fstar.val ρ →
        ((picardSystem d h).localError (torusTrace d h) Fstar U₀ κ
            (fno d N ℓ h.M_nonneg ρ)).toReal ≤
          M * (δ : ℝ) ^ ℓ + (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + ε ∧
        ∀ (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
          (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ] (j : ℕ),
          ν ((picardSystem d h).admissibleSet (torusTrace d h) Fstar U₀ κ) ≠ 0 → j < κ →
          (picardSystem d h).blockRisk (torusTrace d h) Fstar ν μ U₀ κ
              (fno d N ℓ h.M_nonneg ρ) j ≤
            (∑ r ∈ Finset.range (j + 1), (1 / (1 - (δ : ℝ))) ^ r) ^ 2 *
              (M * (δ : ℝ) ^ ℓ +
                (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + ε) ^ 2 := by
  /-- Step 1. Let $\mathcal K_\kappa$ be the compact set of
  Theorem \ref{thm:ext-rollout-states-compact}. Since
  $a_{N,\mathcal K_\kappa}(\ell)\to0$ (\eqref{eq:F:fourier-error-recursion}), there is $N_0$
  with $0\le a_{N,\mathcal K_\kappa}(\ell)\le\varepsilon$ for $N\ge N_0$. -/
  obtain ⟨K, hK, hsub⟩ := exists_isCompact_rolloutStates_fno d h hU₀ κ ℓ
  obtain ⟨N₀, hN₀⟩ :=
    ((tendsto_fourierError d h hK ℓ).eventually_le_const hε).exists_forall_of_atTop
  refine ⟨N₀, fun N hN Fstar H η ρ hρ => ?_⟩
  have ha : fourierError d h K ℓ N ≤ ε := hN₀ N hN
  have ha0 := fourierError_nonneg d h K ℓ N
  have hb := oracleBound_nonneg h ℓ hρ
  /-- Step 2. For $N\ge N_0$ the bounds of Lemmas \ref{lem:no-torus-oracle-local-error} and
  \ref{lem:no-torus-oracle-block-risk} with $K=\mathcal K_\kappa$ hold with
  $a_{N,\mathcal K_\kappa}(\ell)$; replace it by $\varepsilon$, using that
  $M\delta^\ell+\frac{1-\delta^\ell}{1-\delta}T\eta\ge0$ for the square. -/
  refine ⟨(localError_fno_oracle_le d h Fstar κ N ℓ hρ (hsub Fstar N H ρ hρ.mem)).trans
    (by linarith), ?_⟩
  intro ν _ μ _ j hpos hj
  refine (blockRisk_fno_oracle_le d h Fstar ν μ hU₀.isClosed.measurableSet κ N ℓ hρ
    (hsub Fstar N H ρ hρ.mem) hpos hj).trans ?_
  gcongr

/-- **Existence of a Picard-type FNO with small long-time error.** Let `U₀` be compact,
`κ`, `ℓ` fixed, `η > 0` and `ε > 0`. There is `N₀` such that for every `N ≥ N₀` and every true
nonlinearity `F_* ∈ 𝓕_{M,L}` there is a network `ρ ∈ 𝒩^ReLU_{H,M,L}` of width
`H = 2 max(1, ⌈M L / (2 η)⌉) + 1` whose FNO `Γ^FNO_{N,ℓ,ρ}` has rollout-relevant local error at
most `M δ^ℓ + (1-δ^ℓ)/(1-δ) T η + ε` and block-wise risks bounded accordingly. -/
@[blueprint "thm:ext-oracle-long-time-exists"
  (title := /-- Existence of a Picard-type FNO with small long-time error -/)
  (statement := /-- Assume \eqref{key_para}, let $U_0\subset U_{0,R}$ be compact,
    $\kappa,\ell\in\mathbb N$, $\eta>0$ and $\varepsilon>0$, and put
    $H:=2\max\{1,\lceil ML/(2\eta)\rceil\}+1\le3(1+ML\eta^{-1})$. There is
    $N_0\in\mathbb N$ such that for every $N\ge N_0$ and every $F_\ast\in\mathcal F_{M,L}$
    there exists $\rho\in\mathcal N^{\rm ReLU}_{H,M,L}$ with
    \[
      \varepsilon_{{\rm loc},N,\ell,\rho}^{[\kappa]}
      \le M\delta^\ell+\frac{1-\delta^\ell}{1-\delta}\,T\eta+\varepsilon
    \]
    and, for all probability measures $\Pi$ on $U_{0,R}$ and $\mu$ on $Q_T$ with
    $\Pi(U_0^{[\kappa]})>0$ and every $j=0,\ldots,\kappa-1$,
    \[
      L_j^{\rm block}\left[\Gamma^{\rm FNO}_{N,\ell,\rho}\right]
      \le\left(\sum_{r=0}^j\left(\frac1{1-\delta}\right)^r\right)^2
      \left(M\delta^\ell+\frac{1-\delta^\ell}{1-\delta}\,T\eta
        +\varepsilon\right)^2 .
    \]
    The network $\rho=\rho_{F_\ast}$ is the one of
    Theorem \ref{thm:F:implementation-error-restated} (a); it depends on $F_\ast$ and $\eta$
    only. -/)]
theorem exists_fno_longTime_le (h : KeyPara R M L T δ)
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hU₀ : IsCompact U₀) (κ ℓ : ℕ) {η ε : ℝ}
    (hη : 0 < η) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Fstar : lipClass M L,
      ∃ ρ : ShallowReLU (reluWidth M L η), ρ ∈ reluClass (reluWidth M L η) M L ∧
        ((picardSystem d h).localError (torusTrace d h) Fstar U₀ κ
            (fno d N ℓ h.M_nonneg ρ)).toReal ≤
          M * (δ : ℝ) ^ ℓ + (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + ε ∧
        ∀ (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
          (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ] (j : ℕ),
          ν ((picardSystem d h).admissibleSet (torusTrace d h) Fstar U₀ κ) ≠ 0 → j < κ →
          (picardSystem d h).blockRisk (torusTrace d h) Fstar ν μ U₀ κ
              (fno d N ℓ h.M_nonneg ρ) j ≤
            (∑ r ∈ Finset.range (j + 1), (1 / (1 - (δ : ℝ))) ^ r) ^ 2 *
              (M * (δ : ℝ) ^ ℓ +
                (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + ε) ^ 2 := by
  /-- Take $N_0$ from Theorem \ref{thm:ext-oracle-long-time-limit}, and for $F_\ast$ the
  network $\rho_{F_\ast}$ of Lemma \ref{lem:no-relu-approx-exists}, which satisfies
  \eqref{eq:F:rho-F-approx} for $F_\ast$ with $\eta$. -/
  obtain ⟨N₀, hN₀⟩ := rem_F_oracle_long_time_local_error_limit d h hU₀ κ ℓ hε
  refine ⟨N₀, fun N hN Fstar => ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_reluApprox (L := L) h.M_nonneg hη Fstar.property
  exact ⟨ρ, hρ.mem, hN₀ N hN Fstar _ η ρ hρ⟩

/-- Non-vacuity of the hypotheses of the theorems above: for every `κ` there are a compact set
`U₀` of initial data that is not a singleton (the constants of absolute value at most `R`) and
a probability measure `ν` with `ν (U₀^{[κ]}) ≠ 0` (the Dirac measure at the zero initial datum).
Networks with `IsReLUApprox L η F_* ρ` exist for every `η > 0` (`exists_reluApprox`, used in
`exists_fno_longTime_le`). -/
example (h : KeyPara R M L T δ) (Fstar : lipClass M L) (κ : ℕ) :
    ∃ (U₀ : Set (InitialData (UnitAddTorus (Fin d)) R))
      (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)),
      IsCompact U₀ ∧ IsProbabilityMeasure ν ∧
        ν ((picardSystem d h).admissibleSet (torusTrace d h) Fstar U₀ κ) ≠ 0 := by
  have h0 : (⟨0, mem_closedBall_self h.R_nonneg⟩ : InitialData (UnitAddTorus (Fin d)) R) ∈
      {u₀ : InitialData (UnitAddTorus (Fin d)) R |
        u₀.val ∈ (fun c : ℝ => ContinuousMap.const (UnitAddTorus (Fin d)) c) '' Icc (-R) R} :=
    ⟨0, ⟨by linarith [h.R_nonneg], h.R_nonneg⟩, rfl⟩
  refine ⟨{u₀ : InitialData (UnitAddTorus (Fin d)) R |
      u₀.val ∈ (fun c : ℝ => ContinuousMap.const (UnitAddTorus (Fin d)) c) '' Icc (-R) R},
    Measure.dirac ⟨0, mem_closedBall_self h.R_nonneg⟩,
    isCompact_initialData_of_isCompact R ((isCompact_Icc).image ContinuousMap.continuous_const'),
    inferInstance, ?_⟩
  rw [Measure.dirac_apply_of_mem (zero_mem_admissibleSet d h Fstar h0 κ)]
  exact one_ne_zero

end Torus

end NeuralOperator
