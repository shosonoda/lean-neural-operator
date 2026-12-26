import NeuralOperator.Torus.SobolevData
import NeuralOperator.Torus.Implementation

/-!
# The explicit Fourier truncation rate (Proposition F.6, Theorem 7.2)

Theorem module for `prop:F:fourier-rate` and for Theorem 7.2 of the camera-ready version
(`thm:torus-implementation-error`): for the Sobolev ball of initial data
`U₀ = sobolevData d R s₀ R₀` (`s₀ > d/2`) and every `0 < γ < min (s₀ - d/2, 1)`, the Fourier
truncation error `a_N(ℓ) = fourierError d h U₀ ℓ N` of the Picard-type FNO satisfies

  `a_N(ℓ) ≤ C_{γ,d,s₀} · (1 - δ^ℓ)/(1 - δ) · (R₀ + L M T^{1-γ/2}) · (N + 1)^{-γ}`

for all `N` and `ℓ`, with the explicit constant `C_{γ,d,s₀} = fourierRateConst d s₀ γ`.

## The argument

It is the argument of the paper (Appendix F.2), with the three general ingredients
`NeuralOperator/ToMathlib/FejerHolder.lean` (Fejér rate for Hölder functions),
`NeuralOperator/ToMathlib/TorusSobolev.lean` (Sobolev embedding `H^{s₀} ⊂ C^{0,γ}`) and
`NeuralOperator/ToMathlib/TorusHeatSmoothing.lean` (the heat semigroup does not increase the
Hölder seminorm, and `[S(s) f]_{C^{0,γ}} ≤ C s^{-γ/2} ‖f‖_∞`).

* **Initial term** (`α_N`), `norm_truncatedHeatSemigroup_sub_le_of_mem_sobolevBall`: for `u₀` in
  the Sobolev ball and every real `t`, `S(t) u₀` is `γ`-Hölder with the constant of `u₀`, so
  `‖(P_N - I) S(t) u₀‖ ≤ C_γ d C^{Sob} R₀ (N + 1)^{-γ}`.
* **Smoothing**, `norm_truncatedHeatSemigroup_sub_le_rpow`: for `s > 0` and every continuous
  `f`, `‖(P_N - I) S(s) f‖ ≤ C_γ d C^{heat} (N + 1)^{-γ} s^{-γ/2} ‖f‖`.
* **Duhamel term** (`β_{N,j}`), `norm_truncatedDuhamel_sub_duhamelIntegral_le`: for a continuous
  `g` with `‖g(τ)‖ ≤ G`, the difference `𝒦_N[g](t) - 𝒦[g](t)` is the integral of
  `(P_N - I) S(t - τ) g(τ)`, whose norm is at most the singular but integrable weight
  `C (N + 1)^{-γ} G (t - τ)^{-γ/2}` for `τ < t`; and `∫₀ᵗ (t - τ)^{-γ/2} dτ = t^{1-γ/2}/(1-γ/2)`
  (`integral_sub_rpow`). The nonlinear terms `G(u(τ))`, `G ∈ 𝓕_{M,L}`, `u ∈ U_M`, have norm at
  most `L M` (`norm_superposition_extend_le`).
* **One step**, `dist_approxPicardMap_picardMap_le_of_mem_sobolevData`: the truncated and the
  exact Picard maps differ by at most `E_N := C_{γ,d,s₀} (R₀ + L M T^{1-γ/2}) (N + 1)^{-γ}` on
  `U_M`, uniformly in `G ∈ 𝓕_{M,L}` and `u₀ ∈ U₀` (this is `α_N + β_{N,j} ≤ E_N`, uniformly in
  `j`).
* **Recursion**, `dist_fnoIterate_iterate_le_of_mem_sobolevData`: with the `δ`-contractivity of
  the truncated Picard map, `d_{N,j+1} ≤ δ d_{N,j} + E_N` and `d_{N,0} = 0`, hence
  `d_{N,ℓ} ≤ (1 - δ^ℓ)/(1 - δ) E_N`.

## Statements

* `prop_F_fourier_rate` (`prop:F:fourier-rate`), with `(N + 1)^{-γ}` and all `N`;
  `prop_F_fourier_rate_of_pos`, the form of the paper with `N^{-γ}` for `N ≥ 1`;
  `fourierError_sobolevData_le`, the same without the hypothesis `0 ≤ R₀` (with `max R₀ 0`);
  `fourierError_sobolevData_le_const_mul_rpow`, the form `a_N(ℓ) ≤ C_γ N^{-γ}` with a constant
  that does not depend on `N`, `ℓ`, `η`.
* `thm_torus_implementation_error_sobolev` (Theorem 7.2 of the camera-ready version): one family
  `a_N(ℓ)`, independent of `η`, with `a_N(ℓ) → 0` for every `ℓ`, the rate
  `a_N(ℓ) ≤ C_γ N^{-γ}`, the sup error bound and the bound of the implementation error for all
  `ℓ` and `N`. The earlier form of the theorem, for an arbitrary compact `U₀` and without a
  rate, is `thm_torus_implementation_error` in `NeuralOperator/Torus/Implementation.lean`.

## Deviations from the paper

* **`a_N(ℓ)`** is the supremum `d_{N,ℓ}` (`fourierError`), which is at most the paper's
  `∑_{j<ℓ} δ^{ℓ-1-j} (α_N + β_{N,j})`; the proof bounds `α_N` and `β_{N,j}` (uniformly in `j`)
  exactly as in the paper, so the bound of the proposition holds for the paper's sum as well.
* **`N = 0`.** The paper writes `N^{-γ}` "for any `N ∈ ℕ`". For `N = 0` this is infinite on
  paper and `0` in Lean (`(0 : ℝ) ^ (-γ) = 0`), for which the inequality is false; the Lean
  statements have `(N + 1)^{-γ}` for all `N`, or `N^{-γ}` for `N ≥ 1`.
* **`γ = 1` is excluded**, as in the paper (`γ < min (s₀ - d/2, 1)`): the Fejér means of a
  Lipschitz function converge at the rate `log N / N` only.
* **The torus** is the unit torus `(ℝ/ℤ)^d`; the `H^{s₀}` norm and the Hölder seminorm are the
  ones of the unit torus (see the three general modules), which changes the constant
  `C_{γ,d,s₀}` only.
* `R₀ ≥ 0` is a hypothesis of `prop_F_fourier_rate` (for `R₀ < 0` the set `U₀` is empty,
  `a_N(ℓ) = 0`, and the right-hand side can be negative).
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace NeuralOperator

namespace Torus

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-! ### The singular weight `(t - τ)^a`, `a > -1` -/

/-- The weight `τ ↦ (t - τ)^a` is integrable on `[0, t]` for `a > -1`. -/
@[blueprint "lem:torus-fourier-rate-weight-integrable"
  (title := /-- Integrability of the singular weight -/)
  (statement := /-- For $a>-1$ and $t\in\mathbb R$, the function $\tau\mapsto(t-\tau)^a$ is
    integrable on the interval between $0$ and $t$. -/)]
theorem intervalIntegrable_sub_rpow {a : ℝ} (ha : -1 < a) (t : ℝ) :
    IntervalIntegrable (fun τ : ℝ => (t - τ) ^ a) volume 0 t := by
  /-- $x\mapsto x^a$ is integrable on $[0,t]$ (`intervalIntegral.intervalIntegrable\_rpow'`);
  substitute $x=t-\tau$ (`IntervalIntegrable.comp\_sub\_left`). -/
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) ha).comp_sub_left t
  simpa using h.symm

/-- `∫₀ᵗ (t - τ)^a dτ = t^{a+1} / (a + 1)` for `a > -1`. -/
@[blueprint "lem:torus-fourier-rate-weight-integral"
  (title := /-- Integral of the singular weight -/)
  (statement := /-- For $a>-1$ and $t\in\mathbb R$,
    \[
      \int_0^t(t-\tau)^a\,d\tau=\frac{t^{a+1}}{a+1} .
    \]
    For $a=-\gamma/2$, $0<\gamma<2$: $\int_0^t(t-\tau)^{-\gamma/2}\,d\tau
      =\frac{t^{1-\gamma/2}}{1-\gamma/2}$. -/)]
theorem integral_sub_rpow {a : ℝ} (ha : -1 < a) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, (t - τ) ^ a = t ^ (a + 1) / (a + 1) := by
  /-- Substitute $x=t-\tau$ (`intervalIntegral.integral\_comp\_sub\_left`) and use
  $\int_0^tx^a\,dx=t^{a+1}/(a+1)$ (`integral\_rpow`). -/
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ a) t, sub_self, sub_zero,
    integral_rpow (Or.inl ha), Real.zero_rpow (by linarith), sub_zero]

/-! ### The initial term and the smoothing estimate -/

/-- **The initial term `α_N`**: for `u₀` in the Sobolev ball of order `s₀` and radius `R₀`,
`‖S_N(t) u₀ - e^{tΔ} u₀‖ ≤ C_γ d C^{Sob}_{γ,d,s₀} R₀ (N + 1)^{-γ}` for every `t`. -/
@[blueprint "lem:torus-fourier-rate-initial"
  (title := /-- Fourier truncation of the initial term -/)
  (statement := /-- Let $0<\gamma<1$, $\gamma<s_0-d/2$, and let $u_0$ be in the Sobolev ball
    of order $s_0$ and radius $R_0$ of the unit torus. Then for all $N\in\mathbb N$ and
    $t\in\mathbb R$,
    \[
      \|S_N(t)u_0-e^{t\Delta_{\mathbb T^d}}u_0\|_{L^\infty(\mathbb T^d)}
      =\|(P_N-I)e^{t\Delta_{\mathbb T^d}}u_0\|_{L^\infty(\mathbb T^d)}
      \le C_\gamma\,d\,C^{\rm Sob}_{\gamma,d,s_0}\,R_0\,(N+1)^{-\gamma} .
    \]
    This is the estimate $\alpha_N\le C_{\gamma,d,s_0}R_0N^{-\gamma}$ of the proof of
    Proposition \ref{prop:F:fourier-rate}. -/)]
theorem norm_truncatedHeatSemigroup_sub_le_of_mem_sobolevBall (N : ℕ) {s₀ γ R₀ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hγs : γ < s₀ - (d : ℝ) / 2) {f : C(UnitAddTorus (Fin d), ℝ)}
    (hf : f ∈ UnitAddTorus.sobolevBall s₀ R₀) (t : ℝ) :
    ‖truncatedHeatSemigroup d N t f - UnitAddTorus.heatSemigroup (Fin d) t f‖ ≤
      UnitAddTorus.fejerMomentConst γ * d * UnitAddTorus.sobolevHolderConst (Fin d) s₀ γ * R₀ *
        ((N : ℝ) + 1) ^ (-γ) := by
  /-- Step 1. By the Sobolev embedding (Lemma \ref{lem:torus-sobolev-holder}), $u_0$ is
  $\gamma$-H\"older with constant $C^{\rm Sob}_{\gamma,d,s_0}R_0$, and so is
  $e^{t\Delta}u_0$, because the heat semigroup does not increase the H\"older seminorm
  (Lemma \ref{lem:torus-heat-holder-preserved}). -/
  have hγs' : γ < s₀ - (Fintype.card (Fin d) : ℝ) / 2 := by rwa [Fintype.card_fin]
  have h1 := (UnitAddTorus.isHolder_of_mem_sobolevBall hγ0 hγ1.le hγs' hf).heatSemigroup t
  /-- Step 2. Apply the Fej\'er rate for H\"older functions (\ref{eq:F:fejer-holder-rate}) to
  $e^{t\Delta}u_0$; $S_N(t)u_0=P_N(e^{t\Delta}u_0)$. -/
  have h2 := UnitAddTorus.norm_fejerCutoff_sub_le_of_isHolder N hγ0 hγ1 h1
  rw [Fintype.card_fin] at h2
  rw [truncatedHeatSemigroup_apply]
  refine h2.trans (le_of_eq ?_)
  ring

/-- **Fourier truncation after smoothing**: for `s > 0` and every continuous `f`,
`‖S_N(s) f - e^{sΔ} f‖ ≤ C_γ d C^{heat}_{γ,d} (N + 1)^{-γ} s^{-γ/2} ‖f‖`. -/
@[blueprint "lem:torus-fourier-rate-smoothing"
  (title := /-- Fourier truncation after heat smoothing -/)
  (statement := /-- Let $0<\gamma<1$. For $s>0$, $N\in\mathbb N$ and
    $f\in C(\mathbb T^d)$,
    \[
      \|(P_N-I)S(s)f\|_{L^\infty}
      \le C_{\gamma,d}N^{-\gamma}s^{-\gamma/2}\|f\|_{L^\infty} .
    \]

    \emph{Formalization.} Unit torus, $S(s)=e^{s\Delta_{\mathbb T^d}}$, the rate is
    $(N+1)^{-\gamma}$ (all $N\ge0$), and the constant is explicit:
    $C_{\gamma,d}=C_\gamma\,d\,C^{\rm heat}_{\gamma,d}$ with $C_\gamma=1+\frac1{2(1-\gamma)}$
    and $C^{\rm heat}_{\gamma,d}=2d\,\pi^{\gamma/2}$. -/)]
theorem norm_truncatedHeatSemigroup_sub_le_rpow (N : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {s : ℝ} (hs : 0 < s) (f : C(UnitAddTorus (Fin d), ℝ)) :
    ‖truncatedHeatSemigroup d N s f - UnitAddTorus.heatSemigroup (Fin d) s f‖ ≤
      UnitAddTorus.fejerMomentConst γ * d * UnitAddTorus.heatHolderConst (Fin d) γ *
        ((N : ℝ) + 1) ^ (-γ) * (s ^ (-γ / 2) * ‖f‖) := by
  /-- By the H\"older smoothing estimate (Lemma \ref{lem:torus-heat-holder-smoothing}),
  $S(s)f$ is $\gamma$-H\"older with constant $C^{\rm heat}_{\gamma,d}s^{-\gamma/2}\|f\|_\infty$;
  apply the Fej\'er rate for H\"older functions (\ref{eq:F:fejer-holder-rate}). -/
  have h1 := UnitAddTorus.isHolder_heatSemigroup hs hγ0 hγ1.le f
  have h2 := UnitAddTorus.norm_fejerCutoff_sub_le_of_isHolder N hγ0 hγ1 h1
  rw [Fintype.card_fin] at h2
  rw [truncatedHeatSemigroup_apply]
  refine h2.trans (le_of_eq ?_)
  ring

/-! ### The Duhamel term -/

/-- **The Duhamel term `β_{N,j}`**: for a continuous `g : [0, T] → C(𝕋^d)` with `‖g(τ)‖ ≤ G` on
`[0, t]`,
`‖𝒦_N[g](t) - 𝒦[g](t)‖ ≤ C_γ d C^{heat}_{γ,d} (N + 1)^{-γ} G t^{1-γ/2} / (1 - γ/2)`. -/
@[blueprint "lem:torus-fourier-rate-duhamel"
  (title := /-- Fourier truncation of the Duhamel term -/)
  (statement := /-- Let $0<\gamma<1$, $0\le t\le T$, and let
    $g:[0,T]\to C(\mathbb T^d)$ be continuous with $\|g(\tau)\|_{L^\infty}\le G$ for
    $\tau\in[0,t]$. Then, with
    $\mathcal K[g](t)=\int_0^te^{(t-\tau)\Delta_{\mathbb T^d}}g(\tau)\,d\tau$,
    \[
      \|(\mathcal K_N-\mathcal K)[g](t)\|_{L^\infty(\mathbb T^d)}
      \le C_\gamma\,d\,C^{\rm heat}_{\gamma,d}\,(N+1)^{-\gamma}\,G
        \int_0^t(t-\tau)^{-\gamma/2}\,d\tau
      =C_\gamma\,d\,C^{\rm heat}_{\gamma,d}\,(N+1)^{-\gamma}\,G\,
        \frac{t^{1-\gamma/2}}{1-\gamma/2} .
    \]
    With $G=LM$ this is the estimate
    $\beta_{N,j}\le C_{\gamma,d}LMT^{1-\gamma/2}N^{-\gamma}$, uniformly in $j$, of the proof of
    Proposition \ref{prop:F:fourier-rate}. -/)]
theorem norm_truncatedDuhamel_sub_duhamelIntegral_le (N : ℕ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {g : ℝ → C(UnitAddTorus (Fin d), ℝ)}
    (hg : ContinuousOn g (Icc (0 : ℝ) T)) {G : ℝ} (hG : ∀ τ ∈ Icc (0 : ℝ) t, ‖g τ‖ ≤ G) :
    ‖truncatedDuhamel d N g t -
        Duhamel.duhamelIntegral (UnitAddTorus.heatSemigroup (Fin d)) g t‖ ≤
      UnitAddTorus.fejerMomentConst γ * d * UnitAddTorus.heatHolderConst (Fin d) γ *
        ((N : ℝ) + 1) ^ (-γ) * G * (t ^ (1 - γ / 2) / (1 - γ / 2)) := by
  set K : ℝ := UnitAddTorus.fejerMomentConst γ * d * UnitAddTorus.heatHolderConst (Fin d) γ *
    ((N : ℝ) + 1) ^ (-γ) with hK
  have hK0 : 0 ≤ K := by
    have h1 := (UnitAddTorus.fejerMomentConst_pos hγ1).le
    have h2 := UnitAddTorus.heatHolderConst_nonneg (Fin d) γ
    have h3 : 0 ≤ ((N : ℝ) + 1) ^ (-γ) := Real.rpow_nonneg (by positivity) _
    positivity
  /-- Step 1. Both integrands $\tau\mapsto S_N(t-\tau)g(\tau)$ and
  $\tau\mapsto S(t-\tau)g(\tau)$ are continuous on $[0,t]$ (Lemma
  \ref{lem:tm-duhamel-integrand}), hence
  $(\mathcal K_N-\mathcal K)[g](t)=\int_0^t(P_N-I)S(t-\tau)g(\tau)\,d\tau$. -/
  have hi1 : IntervalIntegrable (fun τ => truncatedHeatSemigroup d N (t - τ) (g τ)) volume 0 t :=
    ((Duhamel.continuousOn_duhamel_integrand
      (isBoundedStronglyContinuous_truncatedHeatSemigroup d N T) hg ht).mono
      (uIcc_of_le ht.1).subset).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun τ => UnitAddTorus.heatSemigroup (Fin d) (t - τ) (g τ)) volume 0 t :=
    ((Duhamel.continuousOn_duhamel_integrand
      (isBoundedStronglyContinuous_heatSemigroup d T) hg ht).mono
      (uIcc_of_le ht.1).subset).intervalIntegrable
  have e1 : truncatedDuhamel d N g t -
        Duhamel.duhamelIntegral (UnitAddTorus.heatSemigroup (Fin d)) g t =
      ∫ τ in (0 : ℝ)..t, (truncatedHeatSemigroup d N (t - τ) (g τ) -
        UnitAddTorus.heatSemigroup (Fin d) (t - τ) (g τ)) := by
    rw [intervalIntegral.integral_sub hi1 hi2]
    rfl
  /-- Step 2. For $0<\tau<t$, by the smoothing estimate
  (Lemma \ref{lem:torus-fourier-rate-smoothing}) with $s=t-\tau>0$,
  $\|(P_N-I)S(t-\tau)g(\tau)\|\le K\,G\,(t-\tau)^{-\gamma/2}$,
  $K:=C_\gamma dC^{\rm heat}_{\gamma,d}(N+1)^{-\gamma}$. This holds for almost every
  $\tau\in(0,t]$ (all $\tau\ne t$), and the weight is integrable because $-\gamma/2>-1$
  (Lemma \ref{lem:torus-fourier-rate-weight-integrable}). -/
  have ha : (-1 : ℝ) < -γ / 2 := by linarith
  have hw : IntervalIntegrable (fun τ : ℝ => K * G * (t - τ) ^ (-γ / 2)) volume 0 t :=
    (intervalIntegrable_sub_rpow ha t).const_mul (K * G)
  have hae : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Ioc (0 : ℝ) t →
      ‖truncatedHeatSemigroup d N (t - τ) (g τ) -
          UnitAddTorus.heatSemigroup (Fin d) (t - τ) (g τ)‖ ≤ K * G * (t - τ) ^ (-γ / 2) := by
    have hne : ∀ᵐ τ ∂(volume : Measure ℝ), τ ≠ t := compl_mem_ae_iff.2 (measure_singleton t)
    filter_upwards [hne] with τ hτ hτ'
    have hpos : 0 < t - τ := sub_pos.2 (lt_of_le_of_ne hτ'.2 hτ)
    have h1 := norm_truncatedHeatSemigroup_sub_le_rpow d N hγ0 hγ1 hpos (g τ)
    have h2 : (t - τ) ^ (-γ / 2) * ‖g τ‖ ≤ (t - τ) ^ (-γ / 2) * G :=
      mul_le_mul_of_nonneg_left (hG τ ⟨hτ'.1.le, hτ'.2⟩) (Real.rpow_nonneg hpos.le _)
    calc ‖truncatedHeatSemigroup d N (t - τ) (g τ) -
          UnitAddTorus.heatSemigroup (Fin d) (t - τ) (g τ)‖
        ≤ K * ((t - τ) ^ (-γ / 2) * ‖g τ‖) := h1
      _ ≤ K * ((t - τ) ^ (-γ / 2) * G) := mul_le_mul_of_nonneg_left h2 hK0
      _ = K * G * (t - τ) ^ (-γ / 2) := by ring
  /-- Step 3. Integrate (`intervalIntegral.norm\_integral\_le\_of\_norm\_le`) and use
  $\int_0^t(t-\tau)^{-\gamma/2}\,d\tau=t^{1-\gamma/2}/(1-\gamma/2)$
  (Lemma \ref{lem:torus-fourier-rate-weight-integral}). -/
  have h3 := intervalIntegral.norm_integral_le_of_norm_le ht.1 hae hw
  rw [intervalIntegral.integral_const_mul, integral_sub_rpow ha t] at h3
  have e2 : -γ / 2 + 1 = 1 - γ / 2 := by ring
  rw [e2] at h3
  rw [e1]
  exact h3

/-- The nonlinear terms are bounded by `L M`: `‖G(f)‖_∞ ≤ L M` for `G ∈ 𝓕_{M,L}` and
`‖f‖_∞ ≤ M`. -/
@[blueprint "lem:torus-fourier-rate-nonlinear-bound"
  (title := /-- Bound of the nonlinear terms -/)
  (statement := /-- For $G\in\mathcal F_{M,L}$ and $f\in C(\mathbb T^d)$ with
    $\|f\|_{L^\infty}\le M$, $\|G(f)\|_{L^\infty(\mathbb T^d)}\le LM$. In particular
    $\|g\|_{L^\infty(Q_T)}\le LM$ for every $g\in\mathcal D_j$ (the functions $G(u)$,
    $G\in\mathcal F_{M,L}$, $u\in U_M$). -/)]
theorem norm_superposition_extend_le (G : lipClass M L) {f : C(UnitAddTorus (Fin d), ℝ)}
    (hf : ‖f‖ ≤ M) : ‖Duhamel.superposition (extend G.val) f‖ ≤ L * M := by
  /-- $|G(f(x))|=|G(f(x))-G(0)|\le L|f(x)|\le LM$ since $G(0)=0$ and
  ${\rm Lip}(G)\le L$. -/
  have hM : 0 ≤ M := (norm_nonneg f).trans hf
  rw [ContinuousMap.norm_le _ (mul_nonneg L.coe_nonneg hM)]
  intro x
  rw [superposition_extend_apply, Real.norm_eq_abs]
  have h1 := (lipschitzWith_extend G.property.2).dist_le_mul (f x) 0
  rw [extend_zero G.property, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at h1
  have h2 : |f x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (f.norm_coe_le_norm x).trans hf
  exact h1.trans (mul_le_mul_of_nonneg_left h2 L.coe_nonneg)

/-! ### One step of the Picard iteration -/

/-- **Consistency of the Fourier truncation with a rate**: for `u₀` in the Sobolev ball of
initial data, the truncated and the exact Picard maps with the same nonlinearity
`G ∈ 𝓕_{M,L}` differ by at most `C_{γ,d,s₀} (R₀ + L M T^{1-γ/2}) (N + 1)^{-γ}` on `U_M`. -/
@[blueprint "lem:torus-fourier-rate-consistency"
  (title := /-- Consistency of the Fourier truncation with a rate -/)
  (statement := /-- Assume \eqref{key_para}, let $0<\gamma<1$, $\gamma<s_0-d/2$, and let
    $U_0$ be the Sobolev ball of initial data (Definition \ref{def:torus-sobolev-data}).
    Then for all $N\in\mathbb N$, $G\in\mathcal F_{M,L}$, $u_0\in U_0$ and $w\in U_M$,
    \[
      \left\|\mathcal T^N_{G,u_0}[w]-\mathcal T_{G,u_0}[w]\right\|_{L^\infty(Q_T)}
      \le C_{\gamma,d,s_0}\left(R_0+LMT^{1-\frac\gamma2}\right)(N+1)^{-\gamma} .
    \]
    In the notation of the paper this is
    $\alpha_N+\beta_{N,j}\le C_{\gamma,d,s_0}(R_0+LMT^{1-\gamma/2})N^{-\gamma}$, uniformly in
    $j$: the quantitative form of Lemma \ref{lem:no-fno-consistency}. -/)]
theorem dist_approxPicardMap_picardMap_le_of_mem_sobolevData (h : KeyPara R M L T δ) (N : ℕ)
    {s₀ γ R₀ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hγs : γ < s₀ - (d : ℝ) / 2) (G : lipClass M L)
    {u₀ : InitialData (UnitAddTorus (Fin d)) R} (hu₀ : u₀ ∈ sobolevData d R s₀ R₀)
    (w : SolutionSpace (UnitAddTorus (Fin d)) T M) :
    dist (approxPicardMap d N (extend G.val) u₀ w) (picardMap d G.val u₀ w) ≤
      fourierRateConst d s₀ γ * (R₀ + L * M * T ^ (1 - γ / 2)) * ((N : ℝ) + 1) ^ (-γ) := by
  have hT := h.T_nonneg
  have hM := h.M_nonneg
  have hR₀ : 0 ≤ R₀ := nonneg_of_mem_sobolevData hu₀
  have hC := fourierRateConst_nonneg d s₀ hγ1
  have hrate : 0 ≤ ((N : ℝ) + 1) ^ (-γ) := Real.rpow_nonneg (by positivity) _
  have hTp : 0 ≤ T ^ (1 - γ / 2) := Real.rpow_nonneg hT _
  have hLM : 0 ≤ (L : ℝ) * M := mul_nonneg L.coe_nonneg hM
  have hE : 0 ≤ fourierRateConst d s₀ γ * (R₀ + L * M * T ^ (1 - γ / 2)) *
      ((N : ℝ) + 1) ^ (-γ) :=
    mul_nonneg (mul_nonneg hC (add_nonneg hR₀ (mul_nonneg hLM hTp))) hrate
  rw [Subtype.dist_eq, ContinuousMap.dist_le hE]
  intro t
  have ht : (t : ℝ) ∈ Icc (0 : ℝ) T := t.property
  /-- Step 1 (Duhamel forms). Let $g(\tau):=G(w(\tau))$, a continuous function of $\tau$ with
  $\|g(\tau)\|_\infty\le LM$ (Lemma \ref{lem:torus-fourier-rate-nonlinear-bound}). By
  Lemma \ref{lem:no-fno-duhamel-form} and Lemma \ref{lem:no-torus-picard-map-apply}, for
  $t\in[0,T]$,
  \[
    \mathcal T^N_{G,u_0}[w](t)-\mathcal T_{G,u_0}[w](t)
    =(S_N(t)u_0-e^{t\Delta}u_0)+(\mathcal K_N-\mathcal K)[g](t) .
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
  /-- Step 2. The first term is at most $C_\gamma dC^{\rm Sob}_{\gamma,d,s_0}R_0(N+1)^{-\gamma}$
  (Lemma \ref{lem:torus-fourier-rate-initial}) and the second one at most
  $C_\gamma dC^{\rm heat}_{\gamma,d}(N+1)^{-\gamma}LM\,t^{1-\gamma/2}/(1-\gamma/2)$
  (Lemma \ref{lem:torus-fourier-rate-duhamel}), with $t^{1-\gamma/2}\le T^{1-\gamma/2}$. -/
  have b1 := norm_truncatedHeatSemigroup_sub_le_of_mem_sobolevBall d N hγ0 hγ1 hγs hu₀ (t : ℝ)
  have b2 := norm_truncatedDuhamel_sub_duhamelIntegral_le d N hγ0 hγ1 ht hgc.continuousOn hgG
  have hpow : (t : ℝ) ^ (1 - γ / 2) ≤ T ^ (1 - γ / 2) :=
    Real.rpow_le_rpow ht.1 ht.2 (by linarith)
  have htp : 0 ≤ (t : ℝ) ^ (1 - γ / 2) := Real.rpow_nonneg ht.1 _
  /-- Step 3. Both constants are at most $C_{\gamma,d,s_0}$ by its definition
  (Definition \ref{def:torus-fourier-rate-const}); add the two bounds. -/
  have c1 := fejerMomentConst_mul_sobolevHolderConst_le d s₀ hγ1
  have c2 := fejerMomentConst_mul_heatHolderConst_le d s₀ hγ1
  have d1 : UnitAddTorus.fejerMomentConst γ * d * UnitAddTorus.sobolevHolderConst (Fin d) s₀ γ *
      R₀ * ((N : ℝ) + 1) ^ (-γ) ≤ fourierRateConst d s₀ γ * (R₀ * ((N : ℝ) + 1) ^ (-γ)) := by
    have := mul_le_mul_of_nonneg_right c1 (mul_nonneg hR₀ hrate)
    calc UnitAddTorus.fejerMomentConst γ * d * UnitAddTorus.sobolevHolderConst (Fin d) s₀ γ *
          R₀ * ((N : ℝ) + 1) ^ (-γ)
        = UnitAddTorus.fejerMomentConst γ * d * UnitAddTorus.sobolevHolderConst (Fin d) s₀ γ *
          (R₀ * ((N : ℝ) + 1) ^ (-γ)) := by ring
      _ ≤ fourierRateConst d s₀ γ * (R₀ * ((N : ℝ) + 1) ^ (-γ)) := this
  have d2 : UnitAddTorus.fejerMomentConst γ * d * UnitAddTorus.heatHolderConst (Fin d) γ *
      ((N : ℝ) + 1) ^ (-γ) * (L * M) * ((t : ℝ) ^ (1 - γ / 2) / (1 - γ / 2)) ≤
      fourierRateConst d s₀ γ * (L * M * T ^ (1 - γ / 2) * ((N : ℝ) + 1) ^ (-γ)) := by
    have h1 : (L : ℝ) * M * (t : ℝ) ^ (1 - γ / 2) * ((N : ℝ) + 1) ^ (-γ) ≤
        L * M * T ^ (1 - γ / 2) * ((N : ℝ) + 1) ^ (-γ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hLM) hrate
    have h2 := mul_le_mul c2 h1 (mul_nonneg (mul_nonneg hLM htp) hrate) hC
    calc UnitAddTorus.fejerMomentConst γ * d * UnitAddTorus.heatHolderConst (Fin d) γ *
          ((N : ℝ) + 1) ^ (-γ) * (L * M) * ((t : ℝ) ^ (1 - γ / 2) / (1 - γ / 2))
        = UnitAddTorus.fejerMomentConst γ * d *
            (UnitAddTorus.heatHolderConst (Fin d) γ / (1 - γ / 2)) *
          (L * M * (t : ℝ) ^ (1 - γ / 2) * ((N : ℝ) + 1) ^ (-γ)) := by ring
      _ ≤ fourierRateConst d s₀ γ * (L * M * T ^ (1 - γ / 2) * ((N : ℝ) + 1) ^ (-γ)) := h2
  calc ‖(truncatedHeatSemigroup d N t u₀.val - UnitAddTorus.heatSemigroup (Fin d) t u₀.val) +
        (truncatedDuhamel d N g t -
          Duhamel.duhamelIntegral (UnitAddTorus.heatSemigroup (Fin d)) g t)‖
      ≤ ‖truncatedHeatSemigroup d N t u₀.val - UnitAddTorus.heatSemigroup (Fin d) t u₀.val‖ +
        ‖truncatedDuhamel d N g t -
          Duhamel.duhamelIntegral (UnitAddTorus.heatSemigroup (Fin d)) g t‖ := norm_add_le _ _
    _ ≤ fourierRateConst d s₀ γ * (R₀ * ((N : ℝ) + 1) ^ (-γ)) +
        fourierRateConst d s₀ γ * (L * M * T ^ (1 - γ / 2) * ((N : ℝ) + 1) ^ (-γ)) :=
      add_le_add (b1.trans d1) (b2.trans d2)
    _ = fourierRateConst d s₀ γ * (R₀ + L * M * T ^ (1 - γ / 2)) * ((N : ℝ) + 1) ^ (-γ) := by
      ring

/-! ### The recursion -/

/-- **The recursion with the factor `δ`**: for `u₀` in the Sobolev ball of initial data, the
truncated and the exact Picard iterates with the same nonlinearity `G ∈ 𝓕_{M,L}` satisfy
`‖u^{(ℓ)}_{N,G,u₀} - u^{(ℓ)}_{G,u₀}‖ ≤ (1 - δ^ℓ)/(1 - δ) E_N`,
`E_N = C_{γ,d,s₀} (R₀ + L M T^{1-γ/2}) (N + 1)^{-γ}`. -/
@[blueprint "lem:torus-fourier-rate-iterate"
  (title := /-- Fourier truncation of the Picard iterates with a rate -/)
  (statement := /-- Assume \eqref{key_para}, let $0<\gamma<1$, $\gamma<s_0-d/2$, and let
    $U_0$ be the Sobolev ball of initial data. Then for all $\ell,N\in\mathbb N$,
    $G\in\mathcal F_{M,L}$ and $u_0\in U_0$,
    \[
      \left\|u^{(\ell)}_{N,G,u_0}-u^{(\ell)}_{G,u_0}\right\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}\,
        C_{\gamma,d,s_0}\left(R_0+LMT^{1-\frac\gamma2}\right)(N+1)^{-\gamma} .
    \]
    This is the recursion \texttt{eq:F:fourier-error-recursion},
    $d_{N,j+1}\le\alpha_N+\beta_{N,j}+\delta d_{N,j}$, $d_{N,0}=0$, with the bound of
    $\alpha_N+\beta_{N,j}$ of Lemma \ref{lem:torus-fourier-rate-consistency}, summed:
    $\sum_{j=0}^{\ell-1}\delta^{\ell-1-j}=\frac{1-\delta^\ell}{1-\delta}$. -/)]
theorem dist_fnoIterate_iterate_le_of_mem_sobolevData (h : KeyPara R M L T δ) {s₀ γ R₀ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hγs : γ < s₀ - (d : ℝ) / 2) (ℓ N : ℕ) (G : lipClass M L)
    {u₀ : InitialData (UnitAddTorus (Fin d)) R} (hu₀ : u₀ ∈ sobolevData d R s₀ R₀) :
    dist (fnoIterate d N h.M_nonneg (extend G.val) ℓ u₀) ((picardSystem d h).iterate G ℓ u₀) ≤
      (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) *
        (fourierRateConst d s₀ γ * (R₀ + L * M * T ^ (1 - γ / 2)) * ((N : ℝ) + 1) ^ (-γ)) := by
  have hδ1 : (δ : ℝ) < 1 := by exact_mod_cast h.δ_lt_one
  have hδ0 : (0 : ℝ) ≤ δ := δ.coe_nonneg
  /-- Step 1. Induction on $\ell$; both iterates are $0$ for $\ell=0$. -/
  induction ℓ with
  | zero =>
    rw [fnoIterate_zero, iterate_zero, dist_self, pow_zero, sub_self, zero_div, zero_mul]
  | succ ℓ ih =>
    /-- Step 2. By the triangle inequality, the $\delta$-contractivity of
    $\mathcal T^N_{G,u_0}$ (\eqref{eq:F:approx-picard-con}) and the one-step bound
    (Lemma \ref{lem:torus-fourier-rate-consistency}) at $w=u^{(\ell)}_{G,u_0}$,
    \[
      \|u^{(\ell+1)}_{N,G,u_0}-u^{(\ell+1)}_{G,u_0}\|
      \le\delta\|u^{(\ell)}_{N,G,u_0}-u^{(\ell)}_{G,u_0}\|+E_N .
    \] -/
    have hG := extend_mem_nonlinClass G.property
    have e1 := dist_approxPicardMap_le d N h hG u₀
      (fnoIterate d N h.M_nonneg (extend G.val) ℓ u₀) ((picardSystem d h).iterate G ℓ u₀)
    have e2 := dist_approxPicardMap_picardMap_le_of_mem_sobolevData d h N hγ0 hγ1 hγs G hu₀
      ((picardSystem d h).iterate G ℓ u₀)
    have e4 := dist_triangle
      (approxPicardMap d N (extend G.val) u₀ (fnoIterate d N h.M_nonneg (extend G.val) ℓ u₀))
      (approxPicardMap d N (extend G.val) u₀ ((picardSystem d h).iterate G ℓ u₀))
      (picardMap d G.val u₀ ((picardSystem d h).iterate G ℓ u₀))
    have e5 := mul_le_mul_of_nonneg_left ih hδ0
    /-- Step 3. $\delta\cdot\frac{1-\delta^\ell}{1-\delta}+1=\frac{1-\delta^{\ell+1}}{1-\delta}$. -/
    have e6 : (1 - (δ : ℝ) ^ (ℓ + 1)) / (1 - (δ : ℝ)) *
        (fourierRateConst d s₀ γ * (R₀ + L * M * T ^ (1 - γ / 2)) * ((N : ℝ) + 1) ^ (-γ)) =
        (δ : ℝ) * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) *
          (fourierRateConst d s₀ γ * (R₀ + L * M * T ^ (1 - γ / 2)) * ((N : ℝ) + 1) ^ (-γ))) +
        fourierRateConst d s₀ γ * (R₀ + L * M * T ^ (1 - γ / 2)) * ((N : ℝ) + 1) ^ (-γ) := by
      have hne : (1 - (δ : ℝ)) ≠ 0 := by linarith
      field_simp
      ring
    rw [fnoIterate_succ, iterate_succ, e6]
    linarith

/-! ### Proposition F.6 -/

/-- The explicit Fourier truncation rate without a sign condition on `R₀` (with `max R₀ 0`;
for `R₀ < 0` the set of initial data is empty and `a_N(ℓ) = 0`). -/
@[blueprint "lem:torus-fourier-rate-all-radii"
  (title := /-- Explicit Fourier truncation rate, all radii -/)
  (statement := /-- Assume \eqref{key_para}, let $0<\gamma<1$, $\gamma<s_0-d/2$, and let
    $U_0$ be the Sobolev ball of initial data of radius $R_0\in\mathbb R$. Then for all
    $\ell,N\in\mathbb N$,
    \[
      a_N(\ell)\le C_{\gamma,d,s_0}\frac{1-\delta^\ell}{1-\delta}
      \left(\max\{R_0,0\}+LMT^{1-\frac\gamma2}\right)(N+1)^{-\gamma} .
    \]
    (For $R_0<0$ the set $U_0$ is empty and $a_N(\ell)=0$.) -/)]
theorem fourierError_sobolevData_le (h : KeyPara R M L T δ) {s₀ γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hγs : γ < s₀ - (d : ℝ) / 2) (R₀ : ℝ) (ℓ N : ℕ) :
    fourierError d h (sobolevData d R s₀ R₀) ℓ N ≤
      fourierRateConst d s₀ γ * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ))) *
        (max R₀ 0 + L * M * T ^ (1 - γ / 2)) * ((N : ℝ) + 1) ^ (-γ) := by
  have hc : 0 ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) := (picardSystem d h).geomFactor_nonneg ℓ
  have hC := fourierRateConst_nonneg d s₀ hγ1
  have hrate : 0 ≤ ((N : ℝ) + 1) ^ (-γ) := Real.rpow_nonneg (by positivity) _
  have hLMT : 0 ≤ (L : ℝ) * M * T ^ (1 - γ / 2) :=
    mul_nonneg (mul_nonneg L.coe_nonneg h.M_nonneg) (Real.rpow_nonneg h.T_nonneg _)
  have hrhs : 0 ≤ fourierRateConst d s₀ γ * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ))) *
      (max R₀ 0 + L * M * T ^ (1 - γ / 2)) * ((N : ℝ) + 1) ^ (-γ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC hc) (add_nonneg (le_max_right _ _) hLMT)) hrate
  /-- The supremum defining $a_N(\ell)$ is over $G\in\mathcal F_{M,L}$ and $u_0\in U_0$; if
  there is such a $u_0$ then $R_0\ge0$, and each term is bounded by
  Lemma \ref{lem:torus-fourier-rate-iterate}. The right-hand side is nonnegative
  (`Real.iSup\_le`). -/
  refine Real.iSup_le (fun p => ?_) hrhs
  obtain ⟨G, u₀, hu₀⟩ := p
  have hR₀ : 0 ≤ R₀ := nonneg_of_mem_sobolevData hu₀
  have h1 := dist_fnoIterate_iterate_le_of_mem_sobolevData d h hγ0 hγ1 hγs ℓ N G hu₀
  rw [max_eq_left hR₀]
  refine h1.trans (le_of_eq ?_)
  ring

/-- **Proposition F.6 (explicit Fourier truncation rate)** (`prop:F:fourier-rate`): for the
Sobolev ball of initial data and `0 < γ < min (s₀ - d/2, 1)`,
`a_N(ℓ) ≤ C_{γ,d,s₀} (1 - δ^ℓ)/(1 - δ) (R₀ + L M T^{1-γ/2}) (N + 1)^{-γ}` for all `N`, `ℓ`. -/
@[blueprint "prop:F:fourier-rate"
  (title := /-- Explicit Fourier truncation rate -/)
  (statement := /-- Assume the setting of Theorem \ref{thm:torus-implementation-error}.
    For any $0<\gamma<\min\{s_0-d/2,1\}$, there exists a constant $C_{\gamma,d,s_0}>0$ such
    that
    \[
      a_N(\ell)\le C_{\gamma,d,s_0}\frac{1-\delta^\ell}{1-\delta}
      \left(R_0+LMT^{1-\frac\gamma2}\right)N^{-\gamma}
    \]
    for any $N,\ell\in\mathbb N$. In particular, this bound is independent of $\eta$ and
    uniform in the Picard depth $\ell$.

    \emph{Formalization.} Assume \eqref{key_para}, $0<\gamma<1$, $\gamma<s_0-d/2$ and
    $R_0\ge0$. With $U_0$ the Sobolev ball of initial data
    (Definition \ref{def:torus-sobolev-data}), $a_N(\ell)$ the Fourier truncation error
    \eqref{eq:F:a-N-ell-definition} and the explicit constant $C_{\gamma,d,s_0}$ of
    Definition \ref{def:torus-fourier-rate-const},
    \[
      a_N(\ell)\le C_{\gamma,d,s_0}\frac{1-\delta^\ell}{1-\delta}
      \left(R_0+LMT^{1-\frac\gamma2}\right)(N+1)^{-\gamma}
      \qquad(\ell,N\in\mathbb N).
    \]
    Differences: (i) the rate is $(N+1)^{-\gamma}\le N^{-\gamma}$ and $N=0$ is included; the
    form with $N^{-\gamma}$ holds for $N\ge1$ (Lemma \ref{lem:torus-fourier-rate-pos}), and
    not for $N=0$, where the right-hand side of the paper is infinite. (ii) $a_N(\ell)$ is the
    supremum $d_{N,\ell}$, which is at most the paper's
    $\sum_{j<\ell}\delta^{\ell-1-j}(\alpha_N+\beta_{N,j})$; the proof bounds $\alpha_N$ and
    $\beta_{N,j}$ as in the paper (Lemmas \ref{lem:torus-fourier-rate-initial} and
    \ref{lem:torus-fourier-rate-duhamel}), so the same bound holds for that sum. (iii) The
    torus is the unit torus, and the $H^{s_0}$ norm and the H\"older seminorm are those of the
    unit torus; this changes the value of the constant only. $C_{\gamma,d,s_0}>0$ for
    $d\ge1$ (Lemma \ref{lem:torus-fourier-rate-const-pos}). (iv) $R,T,L,\delta\ge0$ as in
    \eqref{key_para}; $U_0$ is the Sobolev ball intersected with $U_{0,R}$. -/)]
theorem prop_F_fourier_rate (h : KeyPara R M L T δ) {s₀ γ R₀ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hγs : γ < s₀ - (d : ℝ) / 2) (hR₀ : 0 ≤ R₀) (ℓ N : ℕ) :
    fourierError d h (sobolevData d R s₀ R₀) ℓ N ≤
      fourierRateConst d s₀ γ * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ))) *
        (R₀ + L * M * T ^ (1 - γ / 2)) * ((N : ℝ) + 1) ^ (-γ) := by
  /-- Step 1 (initial term, $\alpha_N$). By the Sobolev embedding
  $[u_0]_{C^{0,\gamma}}\le C\|u_0\|_{H^{s_0}}$, the fact that the heat semigroup does not
  increase the H\"older seminorm, and the Fej\'er rate \eqref{eq:F:fejer-holder-rate}:
  Lemma \ref{lem:torus-fourier-rate-initial}. -/
  /-- Step 2 (Duhamel term, $\beta_{N,j}$). By
  $\|(P_N-I)S(s)f\|_\infty\le CN^{-\gamma}s^{-\gamma/2}\|f\|_\infty$,
  $\|g\|_{L^\infty(Q_T)}\le LM$ and
  $\int_0^t(t-\tau)^{-\gamma/2}d\tau=t^{1-\gamma/2}/(1-\gamma/2)$:
  Lemma \ref{lem:torus-fourier-rate-duhamel}. -/
  /-- Step 3 (recursion). Substituting into $d_{N,j+1}\le\alpha_N+\beta_{N,j}+\delta d_{N,j}$
  and summing the geometric series: Lemma \ref{lem:torus-fourier-rate-iterate} and
  Lemma \ref{lem:torus-fourier-rate-all-radii}, with $\max\{R_0,0\}=R_0$. -/
  have h1 := fourierError_sobolevData_le d h hγ0 hγ1 hγs R₀ ℓ N
  rwa [max_eq_left hR₀] at h1

/-- The explicit Fourier truncation rate in the form of the paper, with `N^{-γ}`, for `1 ≤ N`
(`N = 0` is excluded: in Lean `(0 : ℝ) ^ (-γ) = 0`, and on paper the bound is infinite). -/
@[blueprint "lem:torus-fourier-rate-pos"
  (title := /-- Explicit Fourier truncation rate, form of the paper -/)
  (statement := /-- Assume \eqref{key_para}, $0<\gamma<1$, $\gamma<s_0-d/2$ and $R_0\ge0$.
    Then for all $\ell\in\mathbb N$ and all integers $N\ge1$,
    \[
      a_N(\ell)\le C_{\gamma,d,s_0}\frac{1-\delta^\ell}{1-\delta}
      \left(R_0+LMT^{1-\frac\gamma2}\right)N^{-\gamma} .
    \] -/)]
theorem prop_F_fourier_rate_of_pos (h : KeyPara R M L T δ) {s₀ γ R₀ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hγs : γ < s₀ - (d : ℝ) / 2) (hR₀ : 0 ≤ R₀) (ℓ : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    fourierError d h (sobolevData d R s₀ R₀) ℓ N ≤
      fourierRateConst d s₀ γ * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ))) *
        (R₀ + L * M * T ^ (1 - γ / 2)) * (N : ℝ) ^ (-γ) := by
  /-- $(N+1)^{-\gamma}\le N^{-\gamma}$ for $N\ge1$ (`Real.rpow\_le\_rpow\_of\_nonpos`), and the
  coefficient is nonnegative; apply Proposition \ref{prop:F:fourier-rate}. -/
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ((N : ℝ) + 1) ^ (-γ) ≤ (N : ℝ) ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos hN' (by linarith) (by linarith)
  have hc : 0 ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) := (picardSystem d h).geomFactor_nonneg ℓ
  have hcoef : 0 ≤ fourierRateConst d s₀ γ * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ))) *
      (R₀ + L * M * T ^ (1 - γ / 2)) :=
    mul_nonneg (mul_nonneg (fourierRateConst_nonneg d s₀ hγ1) hc)
      (add_nonneg hR₀ (mul_nonneg (mul_nonneg L.coe_nonneg h.M_nonneg)
        (Real.rpow_nonneg h.T_nonneg _)))
  exact (prop_F_fourier_rate d h hγ0 hγ1 hγs hR₀ ℓ N).trans
    (mul_le_mul_of_nonneg_left h1 hcoef)

/-- **The rate `a_N(ℓ) ≤ C_γ N^{-γ}`, uniformly in `ℓ`**: the constant
`C_{γ,d,s₀} (max R₀ 0 + L M T^{1-γ/2}) / (1 - δ)` does not depend on `N`, `ℓ` (or `η`). -/
@[blueprint "lem:torus-fourier-rate-uniform"
  (title := /-- Fourier truncation rate, uniformly in the depth -/)
  (statement := /-- Assume \eqref{key_para}, $0<\gamma<1$ and $\gamma<s_0-d/2$, and let
    $U_0$ be the Sobolev ball of initial data of radius $R_0\in\mathbb R$. Then for all
    $\ell\in\mathbb N$ and all integers $N\ge1$,
    \[
      a_N(\ell)\le\frac{C_{\gamma,d,s_0}}{1-\delta}
      \left(\max\{R_0,0\}+LMT^{1-\frac\gamma2}\right)N^{-\gamma} :
    \]
    $a_N(\ell)\le C_\gamma N^{-\gamma}$ with a constant $C_\gamma$ independent of $N$, $\ell$
    and $\eta$, as in Theorem \ref{thm:torus-implementation-error}. -/)]
theorem fourierError_sobolevData_le_const_mul_rpow (h : KeyPara R M L T δ) {s₀ γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hγs : γ < s₀ - (d : ℝ) / 2) (R₀ : ℝ) (ℓ : ℕ) {N : ℕ}
    (hN : 1 ≤ N) :
    fourierError d h (sobolevData d R s₀ R₀) ℓ N ≤
      fourierRateConst d s₀ γ / (1 - (δ : ℝ)) * (max R₀ 0 + L * M * T ^ (1 - γ / 2)) *
        (N : ℝ) ^ (-γ) := by
  have hδ1 : (δ : ℝ) < 1 := by exact_mod_cast h.δ_lt_one
  have hδ0 : (0 : ℝ) ≤ δ := δ.coe_nonneg
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hC := fourierRateConst_nonneg d s₀ hγ1
  have hLMT : 0 ≤ (L : ℝ) * M * T ^ (1 - γ / 2) :=
    mul_nonneg (mul_nonneg L.coe_nonneg h.M_nonneg) (Real.rpow_nonneg h.T_nonneg _)
  have hB : 0 ≤ max R₀ 0 + L * M * T ^ (1 - γ / 2) := add_nonneg (le_max_right _ _) hLMT
  /-- $\frac{1-\delta^\ell}{1-\delta}\le\frac1{1-\delta}$ and
  $(N+1)^{-\gamma}\le N^{-\gamma}$ for $N\ge1$; apply
  Lemma \ref{lem:torus-fourier-rate-all-radii}. -/
  have h1 : ((N : ℝ) + 1) ^ (-γ) ≤ (N : ℝ) ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos hN' (by linarith) (by linarith)
  have h2 : (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) ≤ 1 / (1 - (δ : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg hδ0 ℓ]) (by linarith)
  have h3 : fourierRateConst d s₀ γ * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ))) ≤
      fourierRateConst d s₀ γ / (1 - (δ : ℝ)) := by
    rw [div_eq_mul_one_div (fourierRateConst d s₀ γ)]
    exact mul_le_mul_of_nonneg_left h2 hC
  have h4 : 0 ≤ fourierRateConst d s₀ γ / (1 - (δ : ℝ)) := div_nonneg hC (by linarith)
  calc fourierError d h (sobolevData d R s₀ R₀) ℓ N
      ≤ fourierRateConst d s₀ γ * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ))) *
          (max R₀ 0 + L * M * T ^ (1 - γ / 2)) * ((N : ℝ) + 1) ^ (-γ) :=
        fourierError_sobolevData_le d h hγ0 hγ1 hγs R₀ ℓ N
    _ ≤ fourierRateConst d s₀ γ / (1 - (δ : ℝ)) * (max R₀ 0 + L * M * T ^ (1 - γ / 2)) *
          (N : ℝ) ^ (-γ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h3 hB) h1
          (Real.rpow_nonneg (by positivity) _) (mul_nonneg h4 hB)

/-! ### Theorem 7.2 -/

/-- **Theorem 7.2 (implementation error for the Picard-type FNO, with the explicit rate)**
(`thm:torus-implementation-error`, camera-ready version). Let `s₀ > d/2`,
`U₀ = sobolevData d R s₀ R₀` and assume `key_para`. There are errors `a_N(ℓ)`, independent of
`η`, such that (i) `a_N(ℓ) → 0` as `N → ∞` for every `ℓ`; (ii) for every
`0 < γ < min (s₀ - d/2, 1)` there is `C_γ > 0`, independent of `N`, `ℓ`, `η`, with
`a_N(ℓ) ≤ C_γ N^{-γ}` for all `ℓ` and `N ≥ 1`; (iii) for every `η > 0` there are a width
`H ≤ 3 (1 + M L / η)` and ReLU networks `ρ_F : ShallowReLU H`, `F ∈ 𝓕_{M,L}`, with
`‖F - ρ_F‖_{L^∞([-M,M])} ≤ η`, `ρ_F(0) = 0`, `Lip_{[-M,M]}(ρ_F) ≤ L`, for which the sup error
bound and the bound of the implementation error hold for all `ℓ` and `N`. -/
@[blueprint "thm:torus-implementation-error"
  (title := /-- Implementation error for the Picard-type FNO -/)
  (statement := /-- Let $s_0>d/2$ and
    $U_0:=\{u_0\in H^{s_0}(\mathbb T^d):\|u_0\|_{H^{s_0}}\le R_0\}\subset U_{0,R}$.
    Assume \eqref{key_para}. Then, for any $\eta\in(0,1)$ and any $F\in\mathcal F_{M,L}$,
    there exists a one-dimensional ReLU network $\rho_F$ such that
    \[
      \|F-\rho_F\|_{L^\infty([-M,M])}\le\eta,\quad\rho_F(0)=0,\quad
      {\rm Lip}_{[-M,M]}(\rho_F)\le L,\quad H(\rho_F)\le C(1+ML\eta^{-1}).
    \]
    Moreover, there exist errors $a_N(\ell)$, independent of $\eta$, such that
    \[
      \sup_{F\in\mathcal F_{M,L}}\sup_{u_0\in U_0}
      \left\|\Gamma^{\rm FNO}_{N,\ell,\rho_F}(u_0)-\mathcal T_{F,u_0}^{[\ell]}[0]
      \right\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell).
    \]
    In addition, for any $0<\gamma<\min\{s_0-d/2,1\}$, there exists a constant
    $C_\gamma>0$, independent of $N,\ell,\eta$, such that
    \[
      a_N(\ell)\le C_\gamma N^{-\gamma}\quad\text{for any }N,\ell\in\mathbb N.
    \]
    Consequently, the implementation map
    $\operatorname{embed}_{N,\eta}(b_{(-\Delta_{\mathbb T^d},F),\ell})
      :=\Gamma^{\rm FNO}_{N,\ell,\rho_F}$,
    defined using one fixed representative $F$ for each predictor, satisfies
    \[
      \varepsilon_{\rm imp}^{\rm FNO}(N,\ell,\eta)
      \le4M\left\{\frac{1-\delta^\ell}{1-\delta}\,T\eta+a_N(\ell)\right\}.
    \]
    In particular, this error can be made arbitrarily small by choosing $\eta$ sufficiently
    small and $N$ sufficiently large, uniformly in $\ell$.

    \emph{Formalization.} $U_0$ is the Sobolev ball of initial data
    (Definition \ref{def:torus-sobolev-data}: the Sobolev ball of the unit torus intersected
    with $U_{0,R}$; no relation between $R_0$ and $R$ is assumed), for any real $R_0$. There
    is one family $a_N(\ell)$, $\ell,N\in\mathbb N$ (the Fourier truncation error
    \eqref{eq:F:a-N-ell-definition}), chosen before $\eta$, such that:
    (i) $a_N(\ell)\to0$ as $N\to\infty$ for every $\ell$ (stated in the proof and in
    Theorem 7.4 of the paper);
    (ii) for every $\gamma$ with $0<\gamma<1$ and $\gamma<s_0-d/2$ there is $C_\gamma>0$ with
    $a_N(\ell)\le C_\gamma N^{-\gamma}$ for all $\ell$ and all $N\ge1$ ($N=0$ is excluded:
    $N^{-\gamma}$ is infinite there); one can take
    $C_\gamma=1+C_{\gamma,d,s_0}(\max\{R_0,0\}+LMT^{1-\gamma/2})/(1-\delta)$
    (Lemma \ref{lem:torus-fourier-rate-uniform});
    (iii) for every $\eta>0$ ($\eta<1$ is not needed) there are networks $\rho_F$ with one
    hidden layer of one width $H\le3(1+ML\eta^{-1})$ (the size is the width, $C=3$) with
    \eqref{eq:F:rho-F-approx}, for which the sup error bound holds for all $\ell$, $N$, $F$
    and $u_0\in U_0$, and the bound of the implementation error holds for all $\ell$, $N$,
    all probability measures $\nu$ on $U_{0,R}$ with $\nu(U_{0,R}\setminus U_0)=0$ and $\mu$
    on $Q_T$, and every target $\mathcal G_{F_\ast}$, $F_\ast\in\mathcal F_{M,L}$. The
    embedding is indexed by $F$ (Definition \ref{eq:F:embed-N-eta-thm74-corrected}). -/)]
theorem thm_torus_implementation_error_sobolev (h : KeyPara R M L T δ) {s₀ : ℝ}
    (hs : (d : ℝ) / 2 < s₀) (R₀ : ℝ) :
    ∃ a : ℕ → ℕ → ℝ,
      (∀ ℓ : ℕ, Tendsto (a ℓ) atTop (𝓝 0)) ∧
      (∀ γ : ℝ, 0 < γ → γ < 1 → γ < s₀ - (d : ℝ) / 2 →
        ∃ Cγ : ℝ, 0 < Cγ ∧ ∀ ℓ N : ℕ, 1 ≤ N → a ℓ N ≤ Cγ * (N : ℝ) ^ (-γ)) ∧
      ∀ η : ℝ, 0 < η →
        ∃ (H : ℕ) (ρF : lipClass M L → ShallowReLU H),
          (H : ℝ) ≤ 3 * (1 + M * L / η) ∧
          (∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F)) ∧
          (∀ (ℓ N : ℕ) (F : lipClass M L), ∀ u₀ ∈ sobolevData d R s₀ R₀,
            dist (fno d N ℓ h.M_nonneg (ρF F) u₀) ((picardSystem d h).iterate F ℓ u₀) ≤
              (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a ℓ N) ∧
          ∀ (ℓ N : ℕ) (ν : Measure (InitialData (UnitAddTorus (Fin d)) R))
            [IsProbabilityMeasure ν] (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T))
            [IsProbabilityMeasure μ],
            ν (sobolevData d R s₀ R₀)ᶜ = 0 → ∀ Fstar : lipClass M L,
              implError ν μ ((picardSystem d h).solutionEval Fstar)
                  (fun F : lipClass M L => (picardSystem d h).b F ℓ)
                  (fnoEmbed d N ℓ h.M_nonneg ρF) ≤
                4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η + a ℓ N) := by
  /-- Step 1. Take $a_N(\ell)$ as in \eqref{eq:F:a-N-ell-definition}, for the Sobolev ball
  $U_0$. Since $s_0>d/2$, $U_0$ is compact (Lemma \ref{lem:torus-sobolev-data-compact}), so
  $a_N(\ell)\to0$ for every $\ell$ (\eqref{eq:F:fourier-error-recursion}). -/
  refine ⟨fun ℓ N => fourierError d h (sobolevData d R s₀ R₀) ℓ N,
    fun ℓ => tendsto_fourierError d h (isCompact_sobolevData hs R R₀) ℓ, ?_, fun η hη => ?_⟩
  · /-- Step 2 (the rate). By Proposition \ref{prop:F:fourier-rate} in the form of
    Lemma \ref{lem:torus-fourier-rate-uniform},
    $a_N(\ell)\le C'_\gamma N^{-\gamma}$ for $N\ge1$ with
    $C'_\gamma:=C_{\gamma,d,s_0}(\max\{R_0,0\}+LMT^{1-\gamma/2})/(1-\delta)\ge0$; take
    $C_\gamma:=C'_\gamma+1>0$. -/
    intro γ hγ0 hγ1 hγs
    have hδ1 : (δ : ℝ) < 1 := by exact_mod_cast h.δ_lt_one
    have hC' : 0 ≤ fourierRateConst d s₀ γ / (1 - (δ : ℝ)) *
        (max R₀ 0 + L * M * T ^ (1 - γ / 2)) :=
      mul_nonneg (div_nonneg (fourierRateConst_nonneg d s₀ hγ1) (by linarith))
        (add_nonneg (le_max_right _ _) (mul_nonneg (mul_nonneg L.coe_nonneg h.M_nonneg)
          (Real.rpow_nonneg h.T_nonneg _)))
    refine ⟨fourierRateConst d s₀ γ / (1 - (δ : ℝ)) *
      (max R₀ 0 + L * M * T ^ (1 - γ / 2)) + 1, by linarith, fun ℓ N hN => ?_⟩
    have h1 := fourierError_sobolevData_le_const_mul_rpow d h hγ0 hγ1 hγs R₀ ℓ hN
    have h2 : 0 ≤ (N : ℝ) ^ (-γ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ h2)
    linarith
  · /-- Step 3. Part (a) of the theorem (\eqref{eq:F:rho-F-size}) gives the width $H$ and the
    networks $\rho_F$; the sup error bound is \eqref{eq:F:implementation-sup-error} and the
    bound of the implementation error is \eqref{eq:F:fno-implementation-error}, for the
    target $\mathcal G_{F_\ast}$, which is $[-M,M]$-valued and jointly measurable. -/
    obtain ⟨H, ρF, hH, hρF⟩ := thm_torus_implementation_error_a h.M_nonneg L hη
    refine ⟨H, ρF, hH, hρF, fun ℓ N F u₀ hu₀ => dist_fno_iterate_le d h ℓ N (hρF F) hu₀, ?_⟩
    intro ℓ N ν _ μ _ hν Fstar
    exact implError_fno_le d h ν μ hν (fun u₀ z => (picardSystem d h).abs_eval_le _ z)
      (measurable_uncurry_solutionEval d h Fstar) ℓ N hρF

end Torus

end NeuralOperator
