import NeuralOperator.Torus.Implementation
import NeuralOperator.Torus.Rademacher
import NeuralOperator.Generalization.Main

/-!
# Generalization error bound for the Picard-type FNO (Theorem 7.4, Appendix F.5)

Theorem module for `thm:torus-fno-generalization` (restated as
`thm:F:torus-fno-generalization-restated`): the specialization of Theorem 5.1 (i)
(`thm_generalization_i`) to the torus Picard system, with the implementation embedding
`embed_{N,η}(b_{F,ℓ}) = Γ^FNO_{N,ℓ,ρ_F}`, the implementation error of Theorem 7.2 and the
Rademacher bound of Lemma 7.3.

## Statements

* `torus_fno_generalization_of_family`: for every family `F ↦ ρ_F` of ReLU networks with
  `‖F - ρ_F‖_{L^∞([-M,M])} ≤ η`, `ρ_F(0) = 0`, `Lip_{[-M,M]}(ρ_F) ≤ L`, every `N`, `ℓ`,
  `n, q ≥ 1` and `0 < ζ < 1`, there is a measurable event of probability at least `1 - ζ` on
  which every `η_erm`-approximate empirical risk minimizer `F̂` over the Picard class satisfies
  `L[Γ^FNO_{N,ℓ,ρ_F̂}] ≤ 4M((1-δ^ℓ)/(1-δ) T η + a_N(ℓ)) + M² δ^{2ℓ}/(1-δ)²
     + 16 C₀ M² √(L T (1-δ^ℓ)/((1-δ) n)) + 16 M² √(log(4/ζ)/(2n)) + η_erm`,
  with `C₀ = 24 √(12 log 3)` and `a_N(ℓ) = fourierError d h U₀ ℓ N`.
* `torus_fno_generalization_of_family_1408`: the same with `16 C₀ ≤ 1408`.
* `thm_torus_fno_generalization` (Theorem 7.4): for a compact `U₀` and fixed `ℓ` there is a
  sequence `a_N(ℓ) → 0` such that for every `η > 0` there are networks `ρ_F` of width
  `H ≤ 3 (1 + M L / η)` for which the bound holds for all `N`, `n`, `q`, `ζ`.
* `torus_fno_generalization_of_family_paper`, `thm_torus_fno_generalization_paper`: the same
  two statements in the form of the paper, with the statistical terms
  `C M² √(L T (1-δ^ℓ)/((1-δ) n)) + C M² √(log(2/ζ)/n)` and the universal constant `C = 1408`
  in both.

## Deviations from the paper

* **Constants.** The paper has an unspecified universal `C` in the two statistical terms
  `C M² √(L T (1-δ^ℓ)/((1-δ) n))` and `C M² √(log(2/ζ)/n)`. The main statements keep the
  constants of Theorem 5.1 (i) of this library, `16 C₀ M² √(…)` and
  `16 M² √(log(4/ζ)/(2n))`; the statements with the suffix `_paper` have the paper's form with
  `C = 1408`, because `16 C₀ ≤ 1408` and
  `16 √(log(4/ζ)/(2n)) ≤ 16 √(log(2/ζ)/n) ≤ 1408 √(log(2/ζ)/n)` for `0 < ζ ≤ 1`
  (`sqrt_log_four_div_le`).
* **`a_N(ℓ)`** is the Fourier truncation error `fourierError d h U₀ ℓ N` of Theorem 7.2, which
  does not depend on `η`. Only `a_N(ℓ) → 0` (for a compact `U₀`) is stated here; the rate
  `a_N(ℓ) ≤ C_γ N^{-γ}` of Theorem 7.2 is not used.
* **The minimizer and the representatives.** The paper takes `b̂_ℓ ∈ argmin` (it assumes that a
  minimizer exists and is chosen measurably) and embeds it through a fixed representative `F`
  of the predictor. Here `b̂_ℓ` is replaced by an arbitrary `η_erm`-approximate empirical
  risk minimizer `F̂ ∈ 𝓕_{M,L}` (a parameter, not a function `b`), and the statement is
  uniform over all of them on one event; the additive term `η_erm` appears on the right. No
  minimizer has to exist, and every representative of an empirical risk minimizer `b̂_ℓ` is
  such an `F̂` with `η_erm = 0`, so the bound holds for every choice of representatives.
* **The sample.** "With probability at least `1 - ζ`" is the measure of an event under
  `blockMeasure ν μ n q`: `n` independent blocks `(u_{0,i}, z_{i,1}, …, z_{i,q}) ∼ ν ⊗ μ^{⊗q}`.
  The law `ν` of the initial data is a probability measure on `U_{0,R}` with
  `ν (U₀ᶜ) = 0`; the target is `𝒢_{F_*}` with `F_* ∈ 𝓕_{M,L}`.
* **Compactness** of `U₀` is used only for `a_N(ℓ) → 0`, not for the inequality.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace NeuralOperator

namespace Torus

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-- **Theorem 7.4, for a given family of networks**: the generalization error bound of the
Picard-type FNO with the embedding `embed_{N,η}(b_{F,ℓ}) = Γ^FNO_{N,ℓ,ρ_F}`, for any family
`F ↦ ρ_F` of ReLU approximations within `η`. -/
@[blueprint "eq:F:torus-fno-generalization-bound-corrected"
  (title := /-- Generalization bound of the Picard-type FNO for a family of networks -/)
  (statement := /-- Assume \eqref{key_para}. Let $\nu$ be a probability measure on $U_{0,R}$
    with $\nu(U_{0,R}\setminus U_0)=0$, $\mu$ a probability measure on $Q_T$,
    $F_\ast\in\mathcal F_{M,L}$, $\ell,N\in\mathbb N$, $n,q\ge1$, and let
    $F\mapsto\rho_F$ be a family of ReLU networks of width $H$ with \eqref{eq:F:rho-F-approx}
    for some $\eta$. Then for every $0<\zeta<1$ there is a measurable event of probability at
    least $1-\zeta$ over the trajectory-level sample $\mathcal S_{n,q}^{U_0}$ on which, for
    every $\eta_{\rm erm}$ and every $\eta_{\rm erm}$-approximate empirical risk minimizer
    $\widehat F$ over $\mathcal B_\ell^{\Omega_{\rm eq}}$,
    \[
    \begin{aligned}
      L\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}\right]\le\;&
      4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell)\right\}
      +\frac{M^2\delta^{2\ell}}{(1-\delta)^2}\\
      &+16\,C_0M^2\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}}
      +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta_{\rm erm},
    \end{aligned}
    \]
    where $C_0=24\sqrt{12\log3}$ and $a_N(\ell)$ is the Fourier truncation error
    \eqref{eq:F:a-N-ell-definition}. -/)]
theorem torus_fno_generalization_of_family (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hν : ν U₀ᶜ = 0) (Fstar : lipClass M L)
    (ℓ N : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {H : ℕ} {η : ℝ}
    {ρF : lipClass M L → ShallowReLU H} (hρF : ∀ F, IsReLUApprox L η F.val (ρF F)) {ζ : ℝ}
    (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
        (QuerySpace (UnitAddTorus (Fin d)) T)),
      MeasurableSet G ∧ 1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ (ηerm : ℝ) (Fhat : lipClass M L),
        IsApproxERM ((picardSystem d h).solutionEval Fstar)
          (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ηerm Fhat →
        risk ν μ ((picardSystem d h).solutionEval Fstar)
            (fnoEmbed d N ℓ h.M_nonneg ρF Fhat) ≤
          4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + fourierError d h U₀ ℓ N) +
            M ^ 2 * (δ : ℝ) ^ (2 * ℓ) / (1 - (δ : ℝ)) ^ 2 +
            16 * (24 * √(12 * Real.log 3)) * M ^ 2 *
              √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) +
            16 * M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + ηerm := by
  /-- Step 1. Apply Theorem \ref{thm:generalization} (i) to the torus Picard system
  (constants $\delta$, $C_S=1$, $M$), the target $\mathcal G_{F_\ast}$ and the embedding
  $\operatorname{embed}_{N,\eta}$: the parameter space $(\Omega_{\rm eq},d_\Omega)$ is
  separable (Lemma \ref{lem:no-torus-param-separable}), the Picard models, the target and
  the embedded predictors are jointly measurable
  (Lemma \ref{lem:no-torus-measurable}, Lemma \ref{lem:no-fno-continuous}), and the embedded
  predictors are $[-M,M]$-valued. -/
  have := separableSpace_param d h
  obtain ⟨G, hG, hGprob, hGbound⟩ := thm_generalization_i (picardSystem d h) ν μ Fstar ℓ hn hq
    (fnoEmbed d N ℓ h.M_nonneg ρF)
    (fun F u₀ z => abs_fnoPredictor_le d N ℓ h.M_nonneg (ρF F) u₀ z)
    (fun F => measurable_uncurry_fnoPredictor d N ℓ h (hρF F).mem)
    (fun F => measurable_uncurry_b d h F ℓ) (measurable_uncurry_solutionEval d h Fstar) hζ hζ1
  refine ⟨G, hG, hGprob, fun S hS ηerm Fhat hFhat => ?_⟩
  have h1 := hGbound S hS ηerm Fhat hFhat
  /-- Step 2. Bound the implementation error by
  Theorem \ref{thm:F:implementation-error-restated}
  (\eqref{eq:F:fno-implementation-error}). -/
  have h2 := implError_fno_le d h ν μ hν (g := (picardSystem d h).solutionEval Fstar)
    (fun u₀ z => (picardSystem d h).abs_eval_le _ z)
    (measurable_uncurry_solutionEval d h Fstar) ℓ N hρF
  /-- Step 3. Bound the Rademacher term by Lemma \ref{lem:rademacher-torus}:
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

/-- **Theorem 7.4 for a given family of networks, with the numerical constant `1408`**
(`16 · 88`). -/
@[blueprint "eq:F:torus-fno-generalization-bound-corrected"
  (statement := /-- (Numerical constant.) The same statement with
    $16\,C_0\le16\cdot88=1408$:
    \[
      L\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}\right]\le
      4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell)\right\}
      +\frac{M^2\delta^{2\ell}}{(1-\delta)^2}
      +1408\,M^2\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}}
      +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta_{\rm erm}.
    \] -/)]
theorem torus_fno_generalization_of_family_1408 (h : KeyPara R M L T δ)
    (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
    (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ]
    {U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)} (hν : ν U₀ᶜ = 0) (Fstar : lipClass M L)
    (ℓ N : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {H : ℕ} {η : ℝ}
    {ρF : lipClass M L → ShallowReLU H} (hρF : ∀ F, IsReLUApprox L η F.val (ρF F)) {ζ : ℝ}
    (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
        (QuerySpace (UnitAddTorus (Fin d)) T)),
      MeasurableSet G ∧ 1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ (ηerm : ℝ) (Fhat : lipClass M L),
        IsApproxERM ((picardSystem d h).solutionEval Fstar)
          (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ηerm Fhat →
        risk ν μ ((picardSystem d h).solutionEval Fstar)
            (fnoEmbed d N ℓ h.M_nonneg ρF Fhat) ≤
          4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + fourierError d h U₀ ℓ N) +
            M ^ 2 * (δ : ℝ) ^ (2 * ℓ) / (1 - (δ : ℝ)) ^ 2 +
            1408 * M ^ 2 * √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) +
            16 * M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + ηerm := by
  obtain ⟨G, hG, hGprob, hGbound⟩ :=
    torus_fno_generalization_of_family d h ν μ hν Fstar ℓ N hn hq hρF hζ hζ1
  refine ⟨G, hG, hGprob, fun S hS ηerm Fhat hFhat => (hGbound S hS ηerm Fhat hFhat).trans ?_⟩
  have h1 : 0 ≤ M ^ 2 * √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) :=
    mul_nonneg (sq_nonneg M) (Real.sqrt_nonneg _)
  have h2 : 16 * (24 * √(12 * Real.log 3)) ≤ 1408 := by
    have := rademacherConst_le
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 h1
  linarith

/-- **Theorem 7.4 (generalization error bound for the Picard-type FNO)**
(`thm:torus-fno-generalization`, `thm:F:torus-fno-generalization-restated`). Let `U₀ ⊂ U_{0,R}`
be compact, assume `key_para`, and let the law `ν` of the initial data be concentrated on
`U₀`. For each fixed `ℓ` there is a sequence `a_N(ℓ) → 0` such that for every `η > 0` there are
a width `H ≤ 3 (1 + M L / η)` and ReLU networks `ρ_F` as in Theorem 7.2 for which, for all
`N`, `n, q ≥ 1` and `0 < ζ < 1`, with probability at least `1 - ζ` every `η_erm`-approximate
empirical risk minimizer `F̂` over the Picard class satisfies the bound
`eq:F:torus-fno-generalization-bound-corrected`. -/
@[blueprint "thm:torus-fno-generalization"
  (title := /-- Generalization error bound for the Picard-type FNO -/)
  (statement := /-- Assume the setting of Appendix F.1 and
    Theorem \ref{thm:F:implementation-error-restated}. Let $\eta\in(0,1)$ and
    $\ell,N\in\mathbb N$. Using the same representatives and ReLU networks as in
    Theorem \ref{thm:F:implementation-error-restated}, define
    \[
      \operatorname{embed}_{N,\eta}\left(b_{F,\ell}\right)
      :=\Gamma^{\rm FNO}_{N,\ell,\rho_F} .
    \]
    Let
    $\widehat b_\ell\in\operatorname*{argmin}_{b\in\mathcal B_\ell^{\Omega_{\rm eq}}}
      \widehat L_{n,q}[b]$,
    and set
    $\widehat\Gamma^{\rm FNO}_{N,\ell,\eta}:=\operatorname{embed}_{N,\eta}(\widehat b_\ell)$.
    Then there exists a universal constant $C>0$ such that, for any $0<\zeta<1$, with
    probability at least $1-\zeta$ over the trajectory-level sample
    $\mathcal S_{n,q}^{U_0}$,
    \[
    \begin{aligned}
      L\left[\widehat\Gamma^{\rm FNO}_{N,\ell,\eta}\right]\le\;&
      4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell)\right\}
      +\frac{M^2\delta^{2\ell}}{(1-\delta)^2}\\
      &+CM^2\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}}
      +CM^2\sqrt{\frac{\log(2/\zeta)}{n}} .
    \end{aligned}
    \]
    Here, $a_N(\ell)\to0$ as $N\to\infty$ is the Fourier implementation error from
    Theorem \ref{thm:torus-implementation-error}. In particular, the statistical term is
    uniformly bounded in the Picard depth $\ell$ and is independent of the Fourier cutoff
    $N$.

    \emph{Formalization.} $U_0\subset U_{0,R}$ is compact, $\nu(U_{0,R}\setminus U_0)=0$,
    the target is $\mathcal G_{F_\ast}$, $F_\ast\in\mathcal F_{M,L}$, and $n,q\ge1$. The
    embedding is indexed by all $F\in\mathcal F_{M,L}$ (no representative is chosen), and no
    empirical risk minimizer is assumed to exist: the bound is stated for every
    $\eta_{\rm erm}$-approximate empirical risk minimizer, with the additional term
    $\eta_{\rm erm}$. The constants are those of Theorem \ref{thm:generalization} (i) of the
    formalization; the form of the paper, with $C=1408$ in both statistical terms and
    $\log(2/\zeta)$, is Theorem \ref{thm:torus-fno-generalization-paper}. For each
    $\ell$ there is a sequence $a_N(\ell)\to0$ (independent of $\eta$) such that for every
    $\eta>0$ there are networks $\rho_F$ of one width $H\le3(1+ML\eta^{-1})$ with
    \eqref{eq:F:rho-F-approx} for which: for all $N$, $n$, $q$ and $0<\zeta<1$ there is a
    measurable event of probability at least $1-\zeta$ on which every
    $\eta_{\rm erm}$-approximate empirical risk minimizer $\widehat F$ satisfies
    \[
    \begin{aligned}
      L\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}\right]\le\;&
      4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell)\right\}
      +\frac{M^2\delta^{2\ell}}{(1-\delta)^2}\\
      &+16\,C_0M^2\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}}
      +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta_{\rm erm},
      \qquad C_0=24\sqrt{12\log3}\le88 .
    \end{aligned}
    \] -/)]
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
                  16 * M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) + ηerm := by
  /-- Step 1. Take the Fourier truncation error $a_N(\ell)$ of
  \eqref{eq:F:a-N-ell-definition}, which tends to $0$ because $U_0$ is compact
  (Theorem \ref{thm:F:implementation-error-restated}). -/
  refine ⟨fun N => fourierError d h U₀ ℓ N, tendsto_fourierError d h hU₀ ℓ, fun η hη => ?_⟩
  /-- Step 2. Choose the networks $\rho_F$ by part (a) of
  Theorem \ref{thm:F:implementation-error-restated}. -/
  obtain ⟨H, ρF, hH, hρF⟩ := thm_torus_implementation_error_a h.M_nonneg L hη
  /-- Step 3. Apply the bound for a given family of networks. -/
  exact ⟨H, ρF, hH, hρF, fun N n q hn hq ζ hζ hζ1 =>
    torus_fno_generalization_of_family d h ν μ hν Fstar ℓ N hn hq hρF hζ hζ1⟩

/-! ### The form of the paper -/

/-- **Theorem 7.4 for a given family of networks, in the form of the paper**: the statistical
terms are `C M² √(L T (1-δ^ℓ)/((1-δ) n)) + C M² √(log(2/ζ)/n)` with `C = 1408`. -/
@[blueprint "lem:no-torus-fno-generalization-family-paper"
  (title := /-- Generalization bound for a family of networks, in the form of the paper -/)
  (statement := /-- Assume \eqref{key_para}. Let $\nu$ be a probability measure on $U_{0,R}$
    with $\nu(U_{0,R}\setminus U_0)=0$, $\mu$ a probability measure on $Q_T$,
    $F_\ast\in\mathcal F_{M,L}$, $\ell,N\in\mathbb N$, $n,q\ge1$, and let
    $F\mapsto\rho_F$ be a family of ReLU networks of width $H$ with \eqref{eq:F:rho-F-approx}
    for some $\eta$. Then for any $0<\zeta<1$ there is a measurable event of probability at
    least $1-\zeta$ over the trajectory-level sample $\mathcal S_{n,q}^{U_0}$ on which, for
    every $\eta_{\rm erm}$ and every $\eta_{\rm erm}$-approximate empirical risk minimizer
    $\widehat F$ over $\mathcal B_\ell^{\Omega_{\rm eq}}$,
    \[
    \begin{aligned}
      L\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}\right]\le\;&
      4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell)\right\}
      +\frac{M^2\delta^{2\ell}}{(1-\delta)^2}\\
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
    (ℓ N : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {H : ℕ} {η : ℝ}
    {ρF : lipClass M L → ShallowReLU H} (hρF : ∀ F, IsReLUApprox L η F.val (ρF F)) {ζ : ℝ}
    (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
        (QuerySpace (UnitAddTorus (Fin d)) T)),
      MeasurableSet G ∧ 1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ (ηerm : ℝ) (Fhat : lipClass M L),
        IsApproxERM ((picardSystem d h).solutionEval Fstar)
          (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ηerm Fhat →
        risk ν μ ((picardSystem d h).solutionEval Fstar)
            (fnoEmbed d N ℓ h.M_nonneg ρF Fhat) ≤
          4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + fourierError d h U₀ ℓ N) +
            M ^ 2 * (δ : ℝ) ^ (2 * ℓ) / (1 - (δ : ℝ)) ^ 2 +
            1408 * M ^ 2 * √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) +
            1408 * M ^ 2 * √(Real.log (2 / ζ) / n) + ηerm := by
  /-- Step 1. Take the event of the bound with the constants $1408$ and $16$. -/
  obtain ⟨G, hG, hGprob, hGbound⟩ :=
    torus_fno_generalization_of_family_1408 d h ν μ hν Fstar ℓ N hn hq hρF hζ hζ1
  refine ⟨G, hG, hGprob, fun S hS ηerm Fhat hFhat => (hGbound S hS ηerm Fhat hFhat).trans ?_⟩
  /-- Step 2. For $0<\zeta\le1$,
  $16M^2\sqrt{\log(4/\zeta)/(2n)}\le16M^2\sqrt{\log(2/\zeta)/n}
    \le1408M^2\sqrt{\log(2/\zeta)/n}$ (Lemma \ref{lem:no-confidence-term}). -/
  have h1 := mul_le_mul_of_nonneg_left (sqrt_log_four_div_le hζ hζ1.le n)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg M))
  have h2 : 0 ≤ M ^ 2 * √(Real.log (2 / ζ) / n) := mul_nonneg (sq_nonneg M) (Real.sqrt_nonneg _)
  linarith

/-- **Theorem 7.4 (generalization error bound for the Picard-type FNO), in the form of the
paper** (`thm:torus-fno-generalization`): the bound of `thm_torus_fno_generalization` with the
statistical terms `C M² √(L T (1-δ^ℓ)/((1-δ) n)) + C M² √(log(2/ζ)/n)` and the universal
constant `C = 1408`. -/
@[blueprint "thm:torus-fno-generalization-paper"
  (title := /-- Generalization error bound for the Picard-type FNO, in the form of the paper -/)
  (statement := /-- Assume \eqref{key_para}. Let
    $\widehat b_\ell\in\operatorname*{argmin}_{b\in\mathcal B_\ell^{\Omega_{\rm eq}}}
      \widehat L_{n,q}[b]$
    and set
    $\widehat\Gamma^{\rm FNO}_{N,\ell,\eta}:=\operatorname{embed}_{N,\eta}(\widehat b_\ell)$.
    Then there exists a universal constant $C>0$ such that, for any $0<\zeta<1$, with
    probability at least $1-\zeta$,
    \[
    \begin{aligned}
      L\!\left[\widehat\Gamma^{\rm FNO}_{N,\ell,\eta}\right]\le\;&
      4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell)\right\}
      +\frac{M^2\delta^{2\ell}}{(1-\delta)^2}\\
      &+CM^2\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}}
      +CM^2\sqrt{\frac{\log(2/\zeta)}{n}} .
    \end{aligned}
    \]

    \emph{Formalization.} The numerical constant $1408$ plays the role of $C$ in both
    statistical terms ($1408=16\cdot88\ge16\cdot24\sqrt{12\log3}$ for the Rademacher term,
    and $16\sqrt{\log(4/\zeta)/(2n)}\le1408\sqrt{\log(2/\zeta)/n}$ for the confidence
    term). The statement has the quantifiers of Theorem \ref{thm:torus-fno-generalization}:
    $U_0\subset U_{0,R}$ is compact, $\nu(U_{0,R}\setminus U_0)=0$, the target is
    $\mathcal G_{F_\ast}$ with $F_\ast\in\mathcal F_{M,L}$, and $n,q\ge1$; for each $\ell$
    there is a sequence $a_N(\ell)\to0$ (independent of $\eta$) such that for every $\eta>0$
    there are networks $\rho_F$ of one width $H\le3(1+ML\eta^{-1})$ with
    \eqref{eq:F:rho-F-approx} for which, for all $N$, $n$, $q$ and $0<\zeta<1$, there is a
    measurable event of probability at least $1-\zeta$ on which every
    $\eta_{\rm erm}$-approximate empirical risk minimizer $\widehat F$ (in place of a
    minimizer $\widehat b_\ell$ and its representative; no minimizer is assumed to exist)
    satisfies the bound for $\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}$ with the
    additional term $\eta_{\rm erm}$. -/)]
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
                  1408 * M ^ 2 * √(Real.log (2 / ζ) / n) + ηerm := by
  /-- Step 1. Take the Fourier truncation error $a_N(\ell)$ of
  \eqref{eq:F:a-N-ell-definition}, which tends to $0$ because $U_0$ is compact. -/
  refine ⟨fun N => fourierError d h U₀ ℓ N, tendsto_fourierError d h hU₀ ℓ, fun η hη => ?_⟩
  /-- Step 2. Choose the networks $\rho_F$ by part (a) of
  Theorem \ref{thm:F:implementation-error-restated}. -/
  obtain ⟨H, ρF, hH, hρF⟩ := thm_torus_implementation_error_a h.M_nonneg L hη
  /-- Step 3. Apply the bound in the form of the paper for this family of networks
  (Lemma \ref{lem:no-torus-fno-generalization-family-paper}). -/
  exact ⟨H, ρF, hH, hρF, fun N n q hn hq ζ hζ hζ1 =>
    torus_fno_generalization_of_family_paper d h ν μ hν Fstar ℓ N hn hq hρF hζ hζ1⟩

/-! ### Non-vacuity -/

/-- Non-vacuity of the hypotheses of Theorem 7.4: for the parameters `R = 1`, `M = 2`, `L = 1`,
`T = 1/2`, `δ = 1/2` (`key_para`), the compact set `U₀ = {0}`, the Dirac measures at the zero
initial datum and at a query point, and the target `F_* = 0`, all hypotheses hold; hence the
conclusion of the theorem holds for them. -/
example (d : ℕ) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ η : ℝ, 0 < η →
      ∃ (H : ℕ) (ρF : lipClass 2 1 → ShallowReLU H),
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
  obtain ⟨a, ha, hbound⟩ := thm_torus_fno_generalization d h
    (Measure.dirac (⟨0, mem_closedBall_self zero_le_one⟩ :
      InitialData (UnitAddTorus (Fin d)) 1)) (Measure.dirac z) hU₀ hν default 1
  refine ⟨a, ha, fun η hη => ?_⟩
  obtain ⟨H, ρF, hH, hρF, -⟩ := hbound η hη
  exact ⟨H, ρF, hH, hρF⟩

end Torus

end NeuralOperator
