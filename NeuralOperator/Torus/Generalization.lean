import NeuralOperator.Torus.Implementation
import NeuralOperator.Torus.Rademacher
import NeuralOperator.Generalization.Main
import NeuralOperator.Generalization.ERM

/-!
# Generalization error bound for the Picard-type FNO (Theorem 7.4, Appendix F.5)

Theorem module for `thm:torus-fno-generalization` (restated as
`thm:F:torus-fno-generalization-restated`): the specialization of Theorem 5.1 (i)
(`thm_generalization_i`) to the torus Picard system, with the implementation maps
`embed_{N,η}(b_{F,ℓ}) = Γ^FNO_{N,ℓ,ρ_F}`, the implementation error of Theorem 7.2 and the
Rademacher bound of Lemma 7.3.

The Picard depth `ℓ` is fixed. The event of probability at least `1 - ζ` is the event of
Theorem 5.1 (i): it is determined by the Picard class `𝓑_ℓ` and the sample only, so the bound
holds on it simultaneously for all Fourier cutoffs `N`, all accuracies `η` and all choices of
the ReLU networks, which may therefore be chosen after learning, depending on the sample.

## Statements

* `exists_isERM`: for every target, depth and sample the empirical risk attains its minimum over
  the Picard class `{b_{F,ℓ} : F ∈ 𝓕_{M,L}}` (first paragraph of the proof of Theorem F.9).
* `torus_fno_generalization_of_family`: for `ℓ`, `n, q ≥ 1` and `0 < ζ < 1` there is a
  measurable event of probability at least `1 - ζ` on which, for all `N`, all widths `H`, all
  `η`, all families `F ↦ ρ_F` of ReLU networks with `‖F - ρ_F‖_{L^∞([-M,M])} ≤ η`,
  `ρ_F(0) = 0`, `Lip_{[-M,M]}(ρ_F) ≤ L`, and every `η_erm`-approximate empirical risk minimizer
  `F̂` over the Picard class,
  `L[Γ^FNO_{N,ℓ,ρ_F̂}] ≤ 4M((1-δ^ℓ)/(1-δ) T η + a_N(ℓ)) + M² δ^{2ℓ}
     + 16 C₀ M² √(L T (1-δ^ℓ)/((1-δ) n)) + 16 M² √(log(4/ζ)/(2n)) + η_erm`,
  with `C₀ = 24 √(12 log 3)` and `a_N(ℓ) = fourierError d h U₀ ℓ N`.
* `torus_fno_generalization_of_family_1408`: the same with `16 C₀ ≤ 1408`.
* `thm_torus_fno_generalization` (Theorem 7.4): the same event and bound for a compact `U₀`,
  together with `a_N(ℓ) → 0` and the existence, for every `η > 0`, of such a family of networks
  of width `H ≤ 3 (1 + M L / η)`.
* `torus_fno_generalization_of_family_paper`, `thm_torus_fno_generalization_paper`: the same
  two statements in the form of the paper, with the statistical terms
  `C M² √(L T (1-δ^ℓ)/((1-δ) n)) + C M² √(log(2/ζ)/n)` and the universal constant `C = 1408`
  in both.
* `thm_torus_fno_generalization_argmin`, `thm_torus_fno_generalization_argmin_paper`: the
  statement with `b̂_ℓ ∈ argmin`: the `argmin` is nonempty for every sample, and on the event
  every exact empirical risk minimizer satisfies the bound without the term `η_erm`.

## Deviations from the paper

* **Constants.** The paper has an unspecified universal `C` in the two statistical terms
  `C M² √(L T (1-δ^ℓ)/((1-δ) n))` and `C M² √(log(2/ζ)/n)`. The main statements keep the
  constants of Theorem 5.1 (i) of this library, `16 C₀ M² √(…)` and
  `16 M² √(log(4/ζ)/(2n))`; the statements with the suffix `_paper` have the paper's form with
  `C = 1408`, because `16 C₀ ≤ 1408` and
  `16 √(log(4/ζ)/(2n)) ≤ 16 √(log(2/ζ)/n) ≤ 1408 √(log(2/ζ)/n)` for `0 < ζ ≤ 1`
  (`sqrt_log_four_div_le`).
* **The networks.** A choice of ReLU networks is a family `F ↦ ρ_F` of one-hidden-layer
  networks of one width `H` with `IsReLUApprox L η F (ρ_F)` for all `F ∈ 𝓕_{M,L}`
  (`eq:F:rho-F-approx`), for any `H` and any `η` (necessarily `η ≥ 0`). The size condition
  `eq:F:rho-F-size` is not assumed: the bound does not depend on the size of the networks.
* **`a_N(ℓ)`** is the Fourier truncation error `fourierError d h U₀ ℓ N` of Theorem 7.2, which
  does not depend on `η` or on the networks. Only `a_N(ℓ) → 0` (for a compact `U₀`) is stated
  here; the rate `a_N(ℓ) ≤ C_γ N^{-γ}` of Theorem 7.2 is not used.
* **The minimizer and the representatives.** The paper takes `b̂_ℓ ∈ argmin` and embeds it
  through a fixed representative `F` of the predictor. In the main statements `b̂_ℓ` is replaced
  by an arbitrary `η_erm`-approximate empirical risk minimizer `F̂ ∈ 𝓕_{M,L}` (a parameter, not
  a function `b`), and the statement is uniform over all of them on one event; the additive
  term `η_erm` appears on the right. Every representative of an empirical risk minimizer
  `b̂_ℓ` is such an `F̂` with `η_erm = 0`, so the bound holds for every choice of
  representatives, and no measurable choice of the minimizer is needed. The statements with
  `argmin` are the case `η_erm = 0`, with the existence of a minimizer.
* **The sample.** "With probability at least `1 - ζ`" is the measure of an event under
  `blockMeasure ν μ n q`: `n` independent blocks `(u_{0,i}, z_{i,1}, …, z_{i,q}) ∼ ν ⊗ μ^{⊗q}`.
  The law `ν` of the initial data is a probability measure on `U_{0,R}` with
  `ν (U₀ᶜ) = 0`; the target is `𝒢_{F_*}` with `F_* ∈ 𝓕_{M,L}`.
* **Compactness** of `U₀` is used only for `a_N(ℓ) → 0`, not for the inequality.
* **Indices.** `ℓ = 0` and `N = 0` are allowed (the paper's `ℕ` starts at `1`).
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace NeuralOperator

namespace Torus

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-! ### Existence of an empirical risk minimizer -/

/-- **Existence of an empirical risk minimizer on the torus** (first paragraph of the proof of
Theorem F.9). Under `key_para`, for every target `g` (no boundedness, no measurability), every
depth `ℓ` and every sample, the empirical risk attains its minimum over the Picard class
`{b_{F,ℓ} : F ∈ 𝓕_{M,L}}`: the `argmin` of Theorem 7.4 is nonempty. -/
@[blueprint "lem:F:torus-erm-exists"
  (title := /-- Existence of an empirical risk minimizer on the torus -/)
  (statement := /-- Assume \eqref{key_para}. By Appendix F.1, $\mathcal F_{M,L}$ is compact
    in the uniform norm. For each sample, the Picard contraction estimate gives
    \[
      \sup_{u_0\in U_0}\|b_{F,\ell}(u_0,\cdot)-b_{G,\ell}(u_0,\cdot)\|_\infty
      \le T(1-\delta^\ell)\|F-G\|_\infty/(1-\delta),
    \]
    so $F\mapsto\widehat L_{n,q}[b_{F,\ell}]$ is continuous and attains its minimum:
    $\operatorname*{argmin}_{b\in\mathcal B_\ell^{\Omega_{\rm eq}}}\widehat L_{n,q}[b]
      \neq\emptyset$.

    \emph{Formalization.} For every target $g:U_{0,R}\times Q_T\to\mathbb R$ (bounded or not,
    measurable or not; in Theorem \ref{thm:torus-fno-generalization} it is
    $\mathcal G_{F_\ast}$), every $\ell\ge0$, all $n,q\ge0$ and every sample (points of
    $U_{0,R}\times Q_T^q$) there is $\widehat F\in\mathcal F_{M,L}$ with
    $\widehat L_{n,q}[b_{\widehat F,\ell}]\le\widehat L_{n,q}[b_{F,\ell}]$ for all
    $F\in\mathcal F_{M,L}$. -/)]
theorem exists_isERM (h : KeyPara R M L T δ) {n q : ℕ}
    (g : InitialData (UnitAddTorus (Fin d)) R → QuerySpace (UnitAddTorus (Fin d)) T → ℝ)
    (ℓ : ℕ)
    (S : BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
      (QuerySpace (UnitAddTorus (Fin d)) T)) :
    ∃ Fhat : lipClass M L,
      IsERM g (fun F : lipClass M L => (picardSystem d h).b F ℓ) S Fhat := by
  /-- $(\Omega_{\rm eq},d_{\Omega_{\rm eq}})$ is compact
  (Lemma \ref{lem:no-torus-param-separable}) and nonempty ($0\in\mathcal F_{M,L}$), and the
  values $b_{F,\ell}(u_0,z)$ are Lipschitz in $F$ with respect to $d_{\Omega_{\rm eq}}$; apply
  Lemma \ref{lem:no-erm-exists-picard}. -/
  have := compactSpace_param d h
  exact exists_isERM_picard (picardSystem d h) g ℓ S

/-! ### The bound on one event for all implementations -/

/-- **Theorem 7.4, the bound** (`eq:F:torus-fno-generalization-bound-corrected`): the
generalization error bound of the Picard-type FNO on one event of probability at least `1 - ζ`,
simultaneously for all Fourier cutoffs `N`, all accuracies `η` and all families `F ↦ ρ_F` of
ReLU approximations within `η` (of any width), with the embedding
`embed_{N,η}(b_{F,ℓ}) = Γ^FNO_{N,ℓ,ρ_F}`. -/
@[blueprint "eq:F:torus-fno-generalization-bound-corrected"
  (title := /-- Generalization bound of the Picard-type FNO for all families of networks -/)
  (statement := /-- Assume \eqref{key_para}. Let $\nu$ be a probability measure on $U_{0,R}$
    with $\nu(U_{0,R}\setminus U_0)=0$, $\mu$ a probability measure on $Q_T$,
    $F_\ast\in\mathcal F_{M,L}$, $\ell\in\mathbb N$ and $n,q\ge1$. Then for every
    $0<\zeta<1$ there is a measurable event of probability at least $1-\zeta$ over the
    trajectory-level sample $\mathcal S_{n,q}^{U_0}$ on which the following bound holds
    simultaneously for all $N$, all $\eta$, all families $F\mapsto\rho_F$ of ReLU networks
    (of any width $H$) with \eqref{eq:F:rho-F-approx}, all $\eta_{\rm erm}$ and all
    $\eta_{\rm erm}$-approximate empirical risk minimizers $\widehat F$ over
    $\mathcal B_\ell^{\Omega_{\rm eq}}$:
    \[
    \begin{aligned}
      L\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}\right]\le\;&
      4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell)\right\}
      +M^2\delta^{2\ell}\\
      &+16\,C_0M^2\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}}
      +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta_{\rm erm},
    \end{aligned}
    \]
    where $C_0=24\sqrt{12\log3}$ and $a_N(\ell)$ is the Fourier truncation error
    \eqref{eq:F:a-N-ell-definition}. The event depends on $\ell$, $n$, $q$, $\zeta$, $\nu$,
    $\mu$ and $F_\ast$ only; the size condition \eqref{eq:F:rho-F-size} is not assumed. -/)]
theorem torus_fno_generalization_of_family (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hν : ν U₀ᶜ = 0) (Fstar : lipClass M L)
    (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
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
            16 * M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + ηerm := by
  /-- Step 1 (the event). Apply Theorem \ref{thm:generalization} (i) to the torus Picard
  system (constants $\delta$, $C_S=1$, $M$) and the target $\mathcal G_{F_\ast}$: the
  parameter space $(\Omega_{\rm eq},d_\Omega)$ is separable
  (Lemma \ref{lem:no-torus-param-separable}), the Picard models and the target are jointly
  measurable (Lemma \ref{lem:no-torus-measurable}), and every solution lies within $M$ of the
  base point (Lemma \ref{lem:no-torus-ball}). Its event does not depend on the implementation
  map. -/
  have := separableSpace_param d h
  obtain ⟨G, hG, hGprob, hGbound⟩ := thm_generalization_i (picardSystem d h) ν μ Fstar ℓ hn hq
    (fun F => measurable_uncurry_b d h F ℓ) (measurable_uncurry_solutionEval d h Fstar)
    (fun _ => dist_base_le d h _) hζ hζ1
  refine ⟨G, hG, hGprob, fun S hS N H η ρF hρF ηerm Fhat hFhat => ?_⟩
  /-- Step 2 (the implementation map). On the event, take
  $\operatorname{embed}_{N,\eta}(b_{F,\ell}):=\Gamma^{\rm FNO}_{N,\ell,\rho_F}$: the embedded
  predictors are $[-M,M]$-valued and jointly measurable
  (Lemma \ref{lem:no-fno-continuous}). -/
  have h1 := hGbound S hS (fnoEmbed d N ℓ h.M_nonneg ρF)
    (fun F u₀ z => abs_fnoPredictor_le d N ℓ h.M_nonneg (ρF F) u₀ z)
    (fun F => measurable_uncurry_fnoPredictor d N ℓ h (hρF F).mem) ηerm Fhat hFhat
  /-- Step 3. Bound the implementation error by
  Theorem \ref{thm:F:implementation-error-restated}
  (\eqref{eq:F:fno-implementation-error}), which uses only \eqref{eq:F:rho-F-approx}. -/
  have h2 := implError_fno_le d h ν μ hν (g := (picardSystem d h).solutionEval Fstar)
    (fun u₀ z => (picardSystem d h).abs_eval_le _ z)
    (measurable_uncurry_solutionEval d h Fstar) ℓ N hρF
  /-- Step 4. Bound the Rademacher term by Lemma \ref{lem:rademacher-torus}:
  $16M\,\widehat{\mathfrak R}^{\Omega_{\rm eq}}
    \le16M\cdot C_0M\sqrt{LT(1-\delta^\ell)/((1-\delta)n)}$. -/
  have h3 := lem_rademacher_torus d h ℓ S
  have h4 : 16 * M * empRademacher (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ≤
      16 * (24 * √(12 * Real.log 3)) * M ^ 2 *
        √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) := by
    have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) h.M_nonneg)
    calc 16 * M * empRademacher (fun F : lipClass M L => (picardSystem d h).b F ℓ) S
        ≤ 16 * M * (24 * √(12 * Real.log 3) * M *
            √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n))) := h5
      _ = 16 * (24 * √(12 * Real.log 3)) * M ^ 2 *
            √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) := by ring
  rw [picardSystem_M, picardSystem_δ] at h1
  linarith

/-- **Theorem 7.4, the bound with the numerical constant `1408`** (`16 · 88`). -/
@[blueprint "lem:no-torus-fno-generalization-family-1408"
  (title := /-- Generalization bound for all families of networks, numerical constant -/)
  (statement := /-- In the setting of \eqref{eq:F:torus-fno-generalization-bound-corrected},
    the same statement holds with $16\,C_0\le16\cdot88=1408$: on the event, for all $N$,
    $\eta$, families $F\mapsto\rho_F$ with \eqref{eq:F:rho-F-approx} and
    $\eta_{\rm erm}$-approximate empirical risk minimizers $\widehat F$,
    \[
      L\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}\right]\le
      4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell)\right\}
      +M^2\delta^{2\ell}
      +1408\,M^2\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}}
      +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta_{\rm erm}.
    \] -/)]
theorem torus_fno_generalization_of_family_1408 (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hν : ν U₀ᶜ = 0) (Fstar : lipClass M L)
    (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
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
            16 * M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + ηerm := by
  /-- Take the event of \eqref{eq:F:torus-fno-generalization-bound-corrected} and use
  $C_0=24\sqrt{12\log3}\le88$. -/
  obtain ⟨G, hG, hGprob, hGbound⟩ :=
    torus_fno_generalization_of_family d h ν μ hν Fstar ℓ hn hq hζ hζ1
  refine ⟨G, hG, hGprob, fun S hS N H η ρF hρF ηerm Fhat hFhat =>
    (hGbound S hS N H η ρF hρF ηerm Fhat hFhat).trans ?_⟩
  have h1 : 0 ≤ M ^ 2 * √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) :=
    mul_nonneg (sq_nonneg M) (Real.sqrt_nonneg _)
  have h2 : 16 * (24 * √(12 * Real.log 3)) ≤ 1408 := by
    have := rademacherConst_le
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 h1
  linarith

/-- **Theorem 7.4 (generalization error bound for the Picard-type FNO)**
(`thm:torus-fno-generalization`, `thm:F:torus-fno-generalization-restated`). Let `U₀ ⊂ U_{0,R}`
be compact, assume `key_para`, let the law `ν` of the initial data be concentrated on `U₀`, and
fix `ℓ`, `n, q ≥ 1` and `0 < ζ < 1`. There is a measurable event of probability at least
`1 - ζ` on which, simultaneously for all `N`, all `η` and all choices `F ↦ ρ_F` of ReLU networks
with `eq:F:rho-F-approx` (of any width), every `η_erm`-approximate empirical risk minimizer `F̂`
over the Picard class satisfies the bound `eq:F:torus-fno-generalization-bound-corrected`.
Moreover `a_N(ℓ) → 0`, and for every `η > 0` there is such a choice of networks, of width
`H ≤ 3 (1 + M L / η)`. -/
@[blueprint "thm:torus-fno-generalization"
  (title := /-- Generalization error bound for the Picard-type FNO -/)
  (statement := /-- Assume the setting of Appendix F.1 and
    Theorem \ref{thm:F:implementation-error-restated}. Fix $\ell\in\mathbb N$ and one
    representative $F$ for each abstract predictor as in
    Theorem \ref{thm:F:implementation-error-restated}. For each $N\in\mathbb N$,
    $\eta\in(0,1)$, and each choice of ReLU networks satisfying \eqref{eq:F:rho-F-approx} and
    \eqref{eq:F:rho-F-size}, define
    \[
      \operatorname{embed}_{N,\eta}\left(b_{F,\ell}\right)
      :=\Gamma^{\rm FNO}_{N,\ell,\rho_F} .
    \]
    Let
    $\widehat b_\ell\in\operatorname*{argmin}_{b\in\mathcal B_\ell^{\Omega_{\rm eq}}}
      \widehat L_{n,q}[b]$,
    and set
    $\widehat\Gamma^{\rm FNO}_{N,\ell,\eta}:=\operatorname{embed}_{N,\eta}(\widehat b_\ell)$.
    Then there exists a universal constant $C>0$ such that, for any $0<\zeta<1$, there is a
    measurable event of probability at least $1-\zeta$ over the trajectory-level sample
    $\mathcal S_{n,q}^{U_0}$ on which the following bound holds simultaneously for all such
    $N$, $\eta$, and ReLU networks.
    \[
    \begin{aligned}
      L\left[\widehat\Gamma^{\rm FNO}_{N,\ell,\eta}\right]\le\;&
      4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell)\right\}
      +M^2\delta^{2\ell}\\
      &+CM^2\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}}
      +CM^2\sqrt{\frac{\log(2/\zeta)}{n}} .
    \end{aligned}
    \]
    Here, $a_N(\ell)\to0$ as $N\to\infty$ is the Fourier implementation error from
    Theorem \ref{thm:torus-implementation-error}. In particular, the statistical term is
    uniformly bounded in the Picard depth $\ell$ and is independent of the Fourier cutoff
    $N$.

    \emph{Formalization.} $\mathbb T^d$ is the unit torus $(\mathbb R/\mathbb Z)^d$;
    $U_0\subset U_{0,R}$ is compact, $\nu(U_{0,R}\setminus U_0)=0$, the target is
    $\mathcal G_{F_\ast}$ with $F_\ast\in\mathcal F_{M,L}$, and $n,q\ge1$; $\ell=0$ and
    $N=0$ are allowed. The statement has three parts.
    \begin{enumerate}
    \item There is a measurable event of probability at least $1-\zeta$, depending on
      $\ell,n,q,\zeta,\nu,\mu,F_\ast$ only, on which for all $N$, all widths $H$, all $\eta$,
      all families $F\mapsto\rho_F$ of one-hidden-layer ReLU networks of width $H$ with
      \eqref{eq:F:rho-F-approx}, all $\eta_{\rm erm}$ and all $\eta_{\rm erm}$-approximate
      empirical risk minimizers $\widehat F$ over $\mathcal B_\ell^{\Omega_{\rm eq}}$,
      \[
      \begin{aligned}
        L\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}\right]\le\;&
        4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell)\right\}
        +M^2\delta^{2\ell}\\
        &+16\,C_0M^2\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}}
        +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta_{\rm erm},
        \qquad C_0=24\sqrt{12\log3}\le88 .
      \end{aligned}
      \]
    \item $a_N(\ell)\to0$ as $N\to\infty$, where $a_N(\ell)$ is the Fourier truncation error
      \eqref{eq:F:a-N-ell-definition}.
    \item For every $\eta>0$ there is such a family of networks, of one width
      $H\le3(1+ML\eta^{-1})$.
    \end{enumerate}
    The networks have one hidden layer and any width (the paper allows any depth with at
    most $H$ hidden units), and the size condition \eqref{eq:F:rho-F-size} is not assumed in
    the first part: the bound does not depend on the size of the networks, and $\eta$ is any
    number for which such a family exists (then $\eta\ge0$). The embedding is indexed by all
    $F\in\mathcal F_{M,L}$ (no representative is chosen). The bound is stated for every
    $\eta_{\rm erm}$-approximate empirical risk minimizer, with the additional term
    $\eta_{\rm erm}$; an exact minimizer ($\eta_{\rm erm}=0$) exists for every sample
    (Lemma \ref{lem:F:torus-erm-exists}), and the statement with
    $\widehat b_\ell\in\operatorname*{argmin}$ is
    Theorem \ref{thm:torus-fno-generalization-argmin}. The constants are those of
    Theorem \ref{thm:generalization} (i) of the formalization; the form of the paper, with
    $C=1408$ in both statistical terms and $\log(2/\zeta)$, is
    Theorem \ref{thm:torus-fno-generalization-paper}. -/)]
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
        (H : ℝ) ≤ 3 * (1 + M * L / η) ∧ ∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F) := by
  /-- Step 1. The event and the bound are those of
  \eqref{eq:F:torus-fno-generalization-bound-corrected}. -/
  refine ⟨torus_fno_generalization_of_family d h ν μ hν Fstar ℓ hn hq hζ hζ1, ?_, ?_⟩
  · /-- Step 2. The Fourier truncation error $a_N(\ell)$ of \eqref{eq:F:a-N-ell-definition}
    tends to $0$ because $U_0$ is compact
    (Theorem \ref{thm:F:implementation-error-restated}). -/
    exact tendsto_fourierError d h hU₀ ℓ
  · /-- Step 3. The networks $\rho_F$ exist by part (a) of
    Theorem \ref{thm:F:implementation-error-restated}. -/
    exact fun η hη => thm_torus_implementation_error_a h.M_nonneg L hη

/-! ### The form of the paper -/

/-- **Theorem 7.4, the bound in the form of the paper**: the statistical terms are
`C M² √(L T (1-δ^ℓ)/((1-δ) n)) + C M² √(log(2/ζ)/n)` with `C = 1408`. -/
@[blueprint "lem:no-torus-fno-generalization-family-paper"
  (title := /-- Generalization bound for all families of networks, in the form of the paper -/)
  (statement := /-- Assume \eqref{key_para}. Let $\nu$ be a probability measure on $U_{0,R}$
    with $\nu(U_{0,R}\setminus U_0)=0$, $\mu$ a probability measure on $Q_T$,
    $F_\ast\in\mathcal F_{M,L}$, $\ell\in\mathbb N$ and $n,q\ge1$. Then for any
    $0<\zeta<1$ there is a measurable event of probability at least $1-\zeta$ over the
    trajectory-level sample $\mathcal S_{n,q}^{U_0}$ on which the following bound holds
    simultaneously for all $N$, all $\eta$, all families $F\mapsto\rho_F$ of ReLU networks
    (of any width $H$) with \eqref{eq:F:rho-F-approx}, all $\eta_{\rm erm}$ and all
    $\eta_{\rm erm}$-approximate empirical risk minimizers $\widehat F$ over
    $\mathcal B_\ell^{\Omega_{\rm eq}}$:
    \[
    \begin{aligned}
      L\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}\right]\le\;&
      4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell)\right\}
      +M^2\delta^{2\ell}\\
      &+CM^2\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}}
      +CM^2\sqrt{\frac{\log(2/\zeta)}{n}}+\eta_{\rm erm},
      \qquad C=1408,
    \end{aligned}
    \]
    where $a_N(\ell)$ is the Fourier truncation error \eqref{eq:F:a-N-ell-definition}. -/)]
theorem torus_fno_generalization_of_family_paper (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hν : ν U₀ᶜ = 0) (Fstar : lipClass M L)
    (ℓ : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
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
            1408 * M ^ 2 * √(Real.log (2 / ζ) / n) + ηerm := by
  /-- Step 1. Take the event of the bound with the constants $1408$ and $16$
  (Lemma \ref{lem:no-torus-fno-generalization-family-1408}). -/
  obtain ⟨G, hG, hGprob, hGbound⟩ :=
    torus_fno_generalization_of_family_1408 d h ν μ hν Fstar ℓ hn hq hζ hζ1
  refine ⟨G, hG, hGprob, fun S hS N H η ρF hρF ηerm Fhat hFhat =>
    (hGbound S hS N H η ρF hρF ηerm Fhat hFhat).trans ?_⟩
  /-- Step 2. For $0<\zeta\le1$,
  $16M^2\sqrt{\log(4/\zeta)/(2n)}\le16M^2\sqrt{\log(2/\zeta)/n}
    \le1408M^2\sqrt{\log(2/\zeta)/n}$ (Lemma \ref{lem:no-confidence-term}). -/
  have h1 := mul_le_mul_of_nonneg_left (sqrt_log_four_div_le hζ hζ1.le n)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg M))
  have h2 : 0 ≤ M ^ 2 * √(Real.log (2 / ζ) / n) := mul_nonneg (sq_nonneg M) (Real.sqrt_nonneg _)
  linarith

/-- **Theorem 7.4 (generalization error bound for the Picard-type FNO), in the form of the
paper** (`thm:torus-fno-generalization`): the statement of `thm_torus_fno_generalization` with
the statistical terms `C M² √(L T (1-δ^ℓ)/((1-δ) n)) + C M² √(log(2/ζ)/n)` and the universal
constant `C = 1408`. -/
@[blueprint "thm:torus-fno-generalization-paper"
  (title := /-- Generalization error bound for the Picard-type FNO, in the form of the paper -/)
  (statement := /-- Assume \eqref{key_para} and fix $\ell\in\mathbb N$. Let
    $\widehat b_\ell\in\operatorname*{argmin}_{b\in\mathcal B_\ell^{\Omega_{\rm eq}}}
      \widehat L_{n,q}[b]$
    and set
    $\widehat\Gamma^{\rm FNO}_{N,\ell,\eta}:=\operatorname{embed}_{N,\eta}(\widehat b_\ell)$.
    Then there exists a universal constant $C>0$ such that, for any $0<\zeta<1$, there is a
    measurable event of probability at least $1-\zeta$ on which the following bound holds
    simultaneously for all $N\in\mathbb N$, $\eta\in(0,1)$, and all choices of ReLU networks
    satisfying the conditions in Theorem \ref{thm:torus-implementation-error}.
    \[
    \begin{aligned}
      L\!\left[\widehat\Gamma^{\rm FNO}_{N,\ell,\eta}\right]\le\;&
      4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell)\right\}
      +M^2\delta^{2\ell}\\
      &+CM^2\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}}
      +CM^2\sqrt{\frac{\log(2/\zeta)}{n}} .
    \end{aligned}
    \]

    \emph{Formalization.} The numerical constant $1408$ plays the role of $C$ in both
    statistical terms ($1408=16\cdot88\ge16\cdot24\sqrt{12\log3}$ for the Rademacher term,
    and $16\sqrt{\log(4/\zeta)/(2n)}\le1408\sqrt{\log(2/\zeta)/n}$ for the confidence
    term). The statement has the three parts and the quantifiers of
    Theorem \ref{thm:torus-fno-generalization}: $U_0\subset U_{0,R}$ is compact,
    $\nu(U_{0,R}\setminus U_0)=0$, the target is $\mathcal G_{F_\ast}$ with
    $F_\ast\in\mathcal F_{M,L}$, and $n,q\ge1$; there is a measurable event of probability
    at least $1-\zeta$ on which, for all $N$, all $\eta$ and all families $F\mapsto\rho_F$
    of one-hidden-layer ReLU networks of one width $H$ with \eqref{eq:F:rho-F-approx}, every
    $\eta_{\rm erm}$-approximate empirical risk minimizer $\widehat F$ (in place of a
    minimizer $\widehat b_\ell$ and its representative) satisfies the bound for
    $\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}$ with the additional term
    $\eta_{\rm erm}$; $a_N(\ell)\to0$; and for every $\eta>0$ there is such a family with
    $H\le3(1+ML\eta^{-1})$. -/)]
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
        (H : ℝ) ≤ 3 * (1 + M * L / η) ∧ ∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F) := by
  /-- The event and the bound are those of
  Lemma \ref{lem:no-torus-fno-generalization-family-paper}; the other two parts are those of
  Theorem \ref{thm:torus-fno-generalization}. -/
  exact ⟨torus_fno_generalization_of_family_paper d h ν μ hν Fstar ℓ hn hq hζ hζ1,
    tendsto_fourierError d h hU₀ ℓ, fun η hη => thm_torus_implementation_error_a h.M_nonneg L hη⟩

/-! ### Exact empirical risk minimizers -/

/-- **Theorem 7.4 with `b̂_ℓ ∈ argmin`.** For every sample the empirical risk attains its
minimum over the Picard class, and on one event of probability at least `1 - ζ` every exact
empirical risk minimizer satisfies the bound (no term `η_erm`), simultaneously for all `N`, all
`η` and all choices of the ReLU networks. -/
@[blueprint "thm:torus-fno-generalization-argmin"
  (title := /-- Theorem 7.4 with exact minimizers -/)
  (statement := /-- Assume the setting of Theorem \ref{thm:torus-fno-generalization}
    (\eqref{key_para}, $U_0\subset U_{0,R}$ compact, $\nu(U_{0,R}\setminus U_0)=0$, target
    $\mathcal G_{F_\ast}$ with $F_\ast\in\mathcal F_{M,L}$), and let $\ell\in\mathbb N$,
    $n,q\ge1$ and $0<\zeta<1$. Then:
    \begin{enumerate}
    \item for every sample,
      $\operatorname*{argmin}_{b\in\mathcal B_\ell^{\Omega_{\rm eq}}}\widehat L_{n,q}[b]
        \neq\emptyset$;
    \item there is a measurable event of probability at least $1-\zeta$ on which, for all
      $N$, all $\eta$, all families $F\mapsto\rho_F$ of ReLU networks (of any width $H$) with
      \eqref{eq:F:rho-F-approx} and every
      $\widehat b_\ell=b_{\widehat F,\ell}\in\operatorname*{argmin}_{b\in
        \mathcal B_\ell^{\Omega_{\rm eq}}}\widehat L_{n,q}[b]$,
      \[
      \begin{aligned}
        L\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}\right]\le\;&
        4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell)\right\}
        +M^2\delta^{2\ell}\\
        &+16\,C_0M^2\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}}
        +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}},
        \qquad C_0=24\sqrt{12\log3}\le88 ;
      \end{aligned}
      \]
    \item $a_N(\ell)\to0$ as $N\to\infty$, and for every $\eta>0$ there is such a family of
      networks, of one width $H\le3(1+ML\eta^{-1})$.
    \end{enumerate} -/)]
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
        (H : ℝ) ≤ 3 * (1 + M * L / η) ∧ ∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F) := by
  /-- Step 1. A minimizer exists for every sample by Lemma \ref{lem:F:torus-erm-exists}. -/
  refine ⟨fun S => exists_isERM d h _ ℓ S, ?_, tendsto_fourierError d h hU₀ ℓ,
    fun η hη => thm_torus_implementation_error_a h.M_nonneg L hη⟩
  /-- Step 2. An exact minimizer is a $0$-approximate minimizer: apply
  \eqref{eq:F:torus-fno-generalization-bound-corrected} with $\eta_{\rm erm}=0$. -/
  obtain ⟨G, hG, hGprob, hGbound⟩ :=
    torus_fno_generalization_of_family d h ν μ hν Fstar ℓ hn hq hζ hζ1
  refine ⟨G, hG, hGprob, fun S hS N H η ρF hρF Fhat hFhat => ?_⟩
  have h1 := hGbound S hS N H η ρF hρF 0 Fhat (isApproxERM_zero_iff.2 hFhat)
  linarith

/-- **Theorem 7.4 with `b̂_ℓ ∈ argmin`, in the form of the paper**: the statement of
`thm_torus_fno_generalization_argmin` with the statistical terms
`C M² √(L T (1-δ^ℓ)/((1-δ) n)) + C M² √(log(2/ζ)/n)` and `C = 1408`. This is the statement of
the paper for one-hidden-layer networks, with the existence of the minimizer. -/
@[blueprint "thm:torus-fno-generalization-argmin-paper"
  (title := /-- Theorem 7.4 with exact minimizers, in the form of the paper -/)
  (statement := /-- Assume the setting of Theorem \ref{thm:torus-fno-generalization}
    (\eqref{key_para}, $U_0\subset U_{0,R}$ compact, $\nu(U_{0,R}\setminus U_0)=0$, target
    $\mathcal G_{F_\ast}$ with $F_\ast\in\mathcal F_{M,L}$), and let $\ell\in\mathbb N$,
    $n,q\ge1$ and $0<\zeta<1$. Then
    $\operatorname*{argmin}_{b\in\mathcal B_\ell^{\Omega_{\rm eq}}}\widehat L_{n,q}[b]
      \neq\emptyset$
    for every sample, and there is a measurable event of probability at least $1-\zeta$ on
    which the following bound holds simultaneously for all $N$, all $\eta$, all families
    $F\mapsto\rho_F$ of ReLU networks (of any width $H$) with \eqref{eq:F:rho-F-approx} and
    every
    $\widehat b_\ell=b_{\widehat F,\ell}\in\operatorname*{argmin}_{b\in
      \mathcal B_\ell^{\Omega_{\rm eq}}}\widehat L_{n,q}[b]$:
    \[
    \begin{aligned}
      L\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}\right]\le\;&
      4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell)\right\}
      +M^2\delta^{2\ell}\\
      &+CM^2\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}}
      +CM^2\sqrt{\frac{\log(2/\zeta)}{n}},
      \qquad C=1408 .
    \end{aligned}
    \]
    Moreover $a_N(\ell)\to0$ as $N\to\infty$, and for every $\eta>0$ there is such a family
    of networks, of one width $H\le3(1+ML\eta^{-1})$. -/)]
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
        (H : ℝ) ≤ 3 * (1 + M * L / η) ∧ ∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F) := by
  /-- As for Theorem \ref{thm:torus-fno-generalization-argmin}, with the bound of
  Lemma \ref{lem:no-torus-fno-generalization-family-paper} for $\eta_{\rm erm}=0$. -/
  refine ⟨fun S => exists_isERM d h _ ℓ S, ?_, tendsto_fourierError d h hU₀ ℓ,
    fun η hη => thm_torus_implementation_error_a h.M_nonneg L hη⟩
  obtain ⟨G, hG, hGprob, hGbound⟩ :=
    torus_fno_generalization_of_family_paper d h ν μ hν Fstar ℓ hn hq hζ hζ1
  refine ⟨G, hG, hGprob, fun S hS N H η ρF hρF Fhat hFhat => ?_⟩
  have h1 := hGbound S hS N H η ρF hρF 0 Fhat (isApproxERM_zero_iff.2 hFhat)
  linarith

/-! ### Non-vacuity -/

/-- Non-vacuity of the hypotheses of Theorem 7.4: for the parameters `R = 1`, `M = 2`, `L = 1`,
`T = 1/2`, `δ = 1/2` (`key_para`), the compact set `U₀ = {0}`, the Dirac measures at the zero
initial datum and at a query point, the target `F_* = 0`, `ℓ = 1`, `n = q = 1` and `ζ = 1/2`,
all hypotheses hold; hence the conclusion of the theorem holds for them. In particular there is
an event of probability at least `1/2`, hence a sample, on which the bound holds, an empirical
risk minimizer exists for it, and for every `η > 0` there is a family of networks to which the
bound applies. -/
example (d : ℕ) :
    ∃ h : KeyPara (1 : ℝ) 2 1 (1 / 2) (1 / 2),
      (∀ S : BlockSample 1 1 (InitialData (UnitAddTorus (Fin d)) 1)
          (QuerySpace (UnitAddTorus (Fin d)) (1 / 2)),
        ∃ Fhat : lipClass 2 1, IsERM ((picardSystem d h).solutionEval default)
          (fun F : lipClass 2 1 => (picardSystem d h).b F 1) S Fhat) ∧
      ∀ η : ℝ, 0 < η → ∃ (H : ℕ) (ρF : lipClass 2 1 → ShallowReLU H),
        (H : ℝ) ≤ 3 * (1 + 2 * ((1 : ℝ≥0) : ℝ) / η) ∧
        ∀ F : lipClass 2 1, IsReLUApprox 1 η F.val (ρF F) := by
  have h : KeyPara 1 2 1 (1 / 2) (1 / 2) :=
    ⟨zero_le_one, by norm_num, by push_cast; norm_num, by push_cast; norm_num,
      by rw [← NNReal.coe_lt_coe]; push_cast; norm_num⟩
  let z : QuerySpace (UnitAddTorus (Fin d)) (1 / 2) :=
    (0, ⟨0, left_mem_Icc.2 (by norm_num)⟩)
  have hU₀ : IsCompact ({⟨0, mem_closedBall_self zero_le_one⟩} :
      Set (InitialData (UnitAddTorus (Fin d)) 1)) := isCompact_singleton
  have : IsProbabilityMeasure
      (Measure.dirac (⟨0, mem_closedBall_self zero_le_one⟩ :
        InitialData (UnitAddTorus (Fin d)) 1)) := Measure.dirac.isProbabilityMeasure
  have : IsProbabilityMeasure (Measure.dirac z) := Measure.dirac.isProbabilityMeasure
  have hν : Measure.dirac (⟨0, mem_closedBall_self zero_le_one⟩ :
      InitialData (UnitAddTorus (Fin d)) 1)
      ({⟨0, mem_closedBall_self zero_le_one⟩} : Set (InitialData (UnitAddTorus (Fin d)) 1))ᶜ
      = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    simp
  obtain ⟨hmin, -, -, hnet⟩ := thm_torus_fno_generalization_argmin d h
    (Measure.dirac (⟨0, mem_closedBall_self zero_le_one⟩ :
      InitialData (UnitAddTorus (Fin d)) 1)) (Measure.dirac z) hU₀ hν default 1
    (n := 1) (q := 1) one_pos one_pos (ζ := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨h, hmin, hnet⟩

end Torus

end NeuralOperator
