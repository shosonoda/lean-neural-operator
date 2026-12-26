import NeuralOperator.Torus.Contraction
import NeuralOperator.Generalization.Entropy

/-!
# Rademacher complexity of the Picard class on the torus (Lemma 7.3, Appendix F.4)

Theorem module for `lem:rademacher-torus` (restated as `lem:F:rademacher-torus-restated`): for
every sample and every depth `ℓ`, the trajectory-normalized empirical Rademacher complexity of
the Picard class `𝓑_ℓ^{Ω_eq} = {b_{F,ℓ} : F ∈ 𝓕_{M,L}}` of the torus satisfies
`R̂^{Ω_eq} ≤ C₀ M √(L T (1 - δ^ℓ) / ((1 - δ) n))` with the explicit constant
`C₀ = 24 √(12 log 3) ≤ 88`.

## Statements

* `empCoveringNumber_b_le_lipClass` (`eq:F:covering-reduction-corrected`):
  `N(𝓑_ℓ, d_{S,2}, ε) ≤ N(𝓕_{M,L}, ‖·‖_∞, ε')` whenever `T (1 - δ^ℓ)/(1 - δ) ε' ≤ ε`.
* `empRademacher_le_entropyIntegral_lipClass` (`eq:F:dudley-picard-corrected`): for every
  scale `κ > 0` with `T (1 - δ^ℓ)/(1 - δ) κ ≤ 1`,
  `R̂^{Ω_eq} ≤ (12 / √n) ∫_0^{2M} √(log N(𝓕_{M,L}, ‖·‖_∞, κ ε)) dε`.
* `entropyIntegral_lipClass_le`: the entropy integral is at most
  `2 M √(12 log 3) √(L / κ)`, by `log N(𝓕_{M,L}, r) ≤ 6 log 3 · M L / r`
  (`eq:F:lipschitz-class-entropy`).
* `lem_rademacher_torus` (`eq:F:rademacher-torus-explicit`), `lem_rademacher_torus_88` (the
  same with the constant `88`), `lem_rademacher_torus_uniform`
  (`eq:F:rademacher-torus-uniform`).

## The constant

Dudley's bound of `NeuralOperator/Generalization/Entropy.lean` has the constant `12` and the
upper limit `2M`; the entropy bound is `6 log 3 · M L / r`; with
`κ = (1 - δ) / (T (1 - δ^ℓ))`,
`(12 / √n) ∫_0^{2M} √(6 log 3 · M L / (κ ε)) dε = (12 / √n) · 2 √(12 log 3 · M² L / κ)
  = 24 √(12 log 3) · M √(L T (1 - δ^ℓ) / ((1 - δ) n))`,
and `24 √(12 log 3) ≈ 87.14 ≤ 88`. (With the upper limit `M / 2`, which
`empRademacher_le_entropyIntegral_of_le` allows, the constant would be
`24 √(3 log 3) ≈ 43.6`.)

## Degenerate cases

The statement has no hypothesis besides `key_para`; it holds for every sample, every
`n, q ≥ 0` and every `ℓ ≥ 0`. If `T (1 - δ^ℓ) = 0` (that is `ℓ = 0` or `T = 0`) the scale `κ`
is not defined; then the reduction holds for every `κ > 0` and the bound follows by
`κ → ∞` (the class is a single function on the sample and its Rademacher complexity is `0`).
If `L = 0` or `M = 0` the entropy integral vanishes. If `n = 0` both sides are `0` in Lean
(`x / 0 = 0`).
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace NeuralOperator

namespace Torus

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-! ### The numerical constant -/

/-- `log 3 ≤ 121 / 108` (`≈ 1.1204`; `log 3 ≈ 1.0986`). -/
@[blueprint "lem:no-rademacher-torus-const"
  (statement := /-- (Numerical bound.) $\log3\le\frac{121}{108}$. -/)]
theorem log_three_le : Real.log 3 ≤ 121 / 108 := by
  /-- $\log3=1+\log(3/e)\le3/e$ and $e>2.7182818283$. -/
  have he := Real.exp_one_gt_d9
  have h1 : Real.log 3 = 1 + Real.log (3 / Real.exp 1) := by
    rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have h2 : Real.log (3 / Real.exp 1) ≤ 3 / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by norm_num) (Real.exp_pos 1))
  have h3 : 3 / Real.exp 1 ≤ 121 / 108 := by
    rw [div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  linarith

/-- The constant of Lemma 7.3: `24 √(12 log 3) ≤ 88`. -/
@[blueprint "lem:no-rademacher-torus-const"
  (title := /-- The constant of the Rademacher bound -/)
  (statement := /-- $C_0:=24\sqrt{12\log3}\le88$ (numerically $C_0\approx87.14$). -/)]
theorem rademacherConst_le : 24 * √(12 * Real.log 3) ≤ 88 := by
  /-- $12\log3\le121/9=(11/3)^2$ since $\log3\le121/108$. -/
  have h1 : √(12 * Real.log 3) ≤ 11 / 3 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have := log_three_le
    linarith
  linarith

/-! ### Reduction to the covering numbers of `𝓕_{M,L}` -/

/-- **Covering-number reduction** (`eq:F:covering-reduction-corrected`):
`N(𝓑_ℓ, d_{S,2}, ε) ≤ N(𝓕_{M,L}, ‖·‖_∞, ε')` whenever `(1 - δ^ℓ)/(1 - δ) T ε' ≤ ε`. -/
@[blueprint "eq:F:covering-reduction-corrected"
  (title := /-- Covering-number reduction on the torus -/)
  (statement := /-- Assume \eqref{key_para}. For any sample $\mathcal S_{n,q}^{U_0}$,
    \[
      N\left(\mathcal B_\ell^{\Omega_{\rm eq}},d_{\mathcal S,2},\varepsilon\right)
      \le N\left(\mathcal F_{M,L},\|\cdot\|_{L^\infty([-M,M])},
        \frac{(1-\delta)\varepsilon}{T(1-\delta^\ell)}\right).
    \]

    \emph{Formalization.} For $\varepsilon,\varepsilon'\ge0$ with
    $\frac{1-\delta^\ell}{1-\delta}T\varepsilon'\le\varepsilon$,
    $N(\mathcal B_\ell^{\Omega_{\rm eq}},d_{\mathcal S,2},\varepsilon)
      \le N(\mathcal F_{M,L},\|\cdot\|_{L^\infty([-M,M])},\varepsilon')$ (internal covering
    numbers); this form also covers $T(1-\delta^\ell)=0$. -/)]
theorem empCoveringNumber_b_le_lipClass (h : KeyPara R M L T δ) (ℓ : ℕ) {n q : ℕ}
    (S : BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
      (QuerySpace (UnitAddTorus (Fin d)) T)) {ε ε' : ℝ≥0}
    (hε : (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * ε' ≤ ε) :
    empCoveringNumber (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ε ≤
      Metric.coveringNumber ε' (lipClass M L) := by
  /-- Combine the reduction to the parameter space
  ($N(\mathcal B_\ell,d_{\mathcal S,2},\varepsilon)\le N(\Omega_{\rm eq},d_\Omega,T\varepsilon')$
  since $\frac{1-\delta^\ell}{1-\delta}T\varepsilon'\le\varepsilon$) with
  Lemma \ref{lem:d-omega-torus}
  ($N(\Omega_{\rm eq},d_\Omega,T\varepsilon')\le N(\mathcal F_{M,L},\|\cdot\|_\infty,
  \varepsilon')$). -/
  have h1 : (1 - ((picardSystem d h).δ : ℝ) ^ ℓ) / (1 - ((picardSystem d h).δ : ℝ)) *
      ((T.toNNReal * ε' : ℝ≥0) : ℝ) ≤ ε := by
    rw [picardSystem_δ, NNReal.coe_mul, Real.coe_toNNReal T h.T_nonneg, ← mul_assoc]
    exact hε
  exact (empCoveringNumber_b_le (picardSystem d h) ℓ S h1).trans
    (paramCoveringNumber_le d h le_rfl)

/-- **Dudley's bound for the torus Picard class** (`eq:F:dudley-picard-corrected`): for every
scale `κ > 0` with `(1 - δ^ℓ)/(1 - δ) T κ ≤ 1`,
`R̂^{Ω_eq} ≤ (12 / √n) ∫_0^{2M} √(log N(𝓕_{M,L}, ‖·‖_∞, κ ε)) dε`. -/
@[blueprint "eq:F:dudley-picard-corrected"
  (title := /-- Dudley's bound for the torus Picard class -/)
  (statement := /-- By the trajectory-normalized Dudley entropy bound used in Section 5,
    \[
      \widehat{\mathfrak R}_{\mathcal S_{n,q}^{U_0}}
      \bigl(\mathcal B_\ell^{\Omega_{\rm eq}}\bigr)
      \le\frac{C}{\sqrt n}\int_0^{2M}
      \sqrt{\log N\left(\mathcal B_\ell^{\Omega_{\rm eq}},d_{\mathcal S,2},
        \varepsilon\right)}\,d\varepsilon .
    \]
    Here, every element of $\mathcal B_\ell^{\Omega_{\rm eq}}$ is $[-M,M]$-valued, since the
    Picard iterates stay in $U_M$.

    \emph{Formalization.} With $C=12$ and the covering-number reduction: for every
    $\kappa>0$ with $\frac{1-\delta^\ell}{1-\delta}T\kappa\le1$,
    \[
      \widehat{\mathfrak R}^{\Omega_{\rm eq}}\le\frac{12}{\sqrt n}\int_0^{2M}
      \sqrt{\log N\bigl(\mathcal F_{M,L},\|\cdot\|_{L^\infty([-M,M])},
        \kappa\varepsilon\bigr)}\,d\varepsilon .
    \] -/)]
theorem empRademacher_le_entropyIntegral_lipClass (h : KeyPara R M L T δ) (ℓ : ℕ) {n q : ℕ}
    (S : BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
      (QuerySpace (UnitAddTorus (Fin d)) T)) {κ : ℝ} (hκ : 0 < κ)
    (hκ' : (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * κ ≤ 1) :
    empRademacher (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ≤
      12 / √(n : ℝ) * entropyIntegral (fun ε => lipClassEntropy M L (κ * ε)) (2 * M) := by
  have hM := h.M_nonneg
  have hc : 0 ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T :=
    mul_nonneg ((picardSystem d h).geomFactor_nonneg ℓ) h.T_nonneg
  /-- Apply the transfer of Dudley's bound along a covering-number reduction
  (Lemma \ref{lem:no-dudley-param}) with $N_\Theta(\varepsilon)=N(\mathcal F_{M,L},
  \|\cdot\|_\infty,\varepsilon)$ and $\mathcal H=\log N_\Theta$: the class is bounded by $M$,
  the reduction holds at the scale $\kappa$ because
  $\frac{1-\delta^\ell}{1-\delta}T\varepsilon'\le\frac{1-\delta^\ell}{1-\delta}T\kappa
  \varepsilon\le\varepsilon$ for $\varepsilon'\le\kappa\varepsilon$, the covering numbers of
  $\mathcal F_{M,L}$ are finite, and $\varepsilon\mapsto\sqrt{\mathcal H(\kappa\varepsilon)}$
  is integrable on $[0,2M]$ (change of variables in
  \texttt{lem:tm-lipschitz-entropy-integrable}). -/
  refine empRademacher_le_of_coveringNumber_le _ S hM
    (fun F i j => (picardSystem d h).abs_eval_le _ _)
    (Ncov := fun ε' => Metric.coveringNumber ε' (lipClass M L)) hκ ?_
    (fun ε hε => coveringNumber_lipClass_ne_top M L hε.ne')
    (H := lipClassEntropy M L) (fun ε _ => le_rfl) ?_
  · intro ε ε' hεε'
    refine empCoveringNumber_b_le_lipClass d h ℓ S ?_
    calc (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * ε'
        ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * (κ * ε) :=
          mul_le_mul_of_nonneg_left hεε' hc
      _ = (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * κ * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hκ' ε.coe_nonneg
      _ = ε := one_mul _
  · have h1 := intervalIntegrable_sqrt_lipClassEntropy hM L (b := κ * (2 * M))
      (mul_nonneg hκ.le (by linarith))
    have h2 := h1.comp_mul_left (c := κ)
    rw [zero_div, mul_div_cancel_left₀ _ hκ.ne'] at h2
    exact h2

/-- The entropy integral of the Lipschitz class at the scale `κ`:
`∫_0^{2M} √(log N(𝓕_{M,L}, ‖·‖_∞, κ ε)) dε ≤ 2 M √(12 log 3) √(L / κ)`. -/
@[blueprint "eq:F:lipschitz-class-entropy"
  (title := /-- Entropy integral of the Lipschitz class at a scale -/)
  (statement := /-- We use the elementary entropy estimate for the one-dimensional Lipschitz
    class:
    \[
      \log N\left(\mathcal F_{M,L},\|\cdot\|_{L^\infty([-M,M])},r\right)\le C\frac{ML}{r},
      \quad r>0 .
    \]

    \emph{Formalization.} With $C=6\log3$ (\texttt{lem:tm-lipschitz-entropy}). Consequently,
    for $M\ge0$ and $\kappa>0$,
    \[
      \int_0^{2M}\sqrt{\log N\bigl(\mathcal F_{M,L},\|\cdot\|_{L^\infty([-M,M])},
        \kappa\varepsilon\bigr)}\,d\varepsilon
      \le\int_0^{2M}\sqrt{\frac{6\log3\cdot ML}{\kappa\varepsilon}}\,d\varepsilon
      =2M\sqrt{12\log3}\,\sqrt{L/\kappa} .
    \] -/)]
theorem entropyIntegral_lipClass_le (hM : 0 ≤ M) (L : ℝ≥0) {κ : ℝ} (hκ : 0 < κ) :
    entropyIntegral (fun ε => lipClassEntropy M L (κ * ε)) (2 * M) ≤
      2 * M * √(12 * Real.log 3) * √(L / κ) := by
  /-- Change variables $u=\kappa\varepsilon$:
  $\int_0^{2M}\sqrt{H(\kappa\varepsilon)}\,d\varepsilon
    =\kappa^{-1}\int_0^{2M\kappa}\sqrt{H(u)}\,du
    \le\kappa^{-1}\cdot2\sqrt{6\log3\cdot ML\cdot2M\kappa}$
  (\texttt{lem:tm-lipschitz-entropy-integral}), and simplify. -/
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  have h1 := intervalIntegral.integral_comp_mul_left
    (fun u => √(lipClassEntropy M L u)) hκ.ne' (a := 0) (b := 2 * M)
  have h2 := integral_sqrt_lipClassEntropy_le hM L (b := κ * (2 * M))
    (mul_nonneg hκ.le (by linarith))
  have e1 : 6 * Real.log 3 * M * L * (κ * (2 * M)) = 12 * Real.log 3 * (M ^ 2 * (L * κ)) := by
    ring
  have e2 : √(12 * Real.log 3 * (M ^ 2 * (L * κ))) = √(12 * Real.log 3) * (M * √(L * κ)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]
  have e3 : √(L / κ) = κ⁻¹ * √(L * κ) := by
    have e4 : (L : ℝ) / κ = L * κ / κ ^ 2 := by
      field_simp
    rw [e4, Real.sqrt_div (mul_nonneg hL hκ.le), Real.sqrt_sq hκ.le]
    ring
  unfold entropyIntegral
  rw [h1, mul_zero, smul_eq_mul]
  calc κ⁻¹ * ∫ u in (0 : ℝ)..κ * (2 * M), √(lipClassEntropy M L u)
      ≤ κ⁻¹ * (2 * √(6 * Real.log 3 * M * L * (κ * (2 * M)))) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hκ.le)
    _ = 2 * M * √(12 * Real.log 3) * √(L / κ) := by
        rw [e1, e2, e3]
        ring

/-! ### Lemma 7.3 -/

/-- **Lemma 7.3 (Rademacher complexity of the Picard class)** (`lem:rademacher-torus`,
`eq:F:rademacher-torus-explicit`): under `key_para`, for every sample and every `ℓ`,
`R̂^{Ω_eq} ≤ 24 √(12 log 3) · M √(L T (1 - δ^ℓ) / ((1 - δ) n))`. -/
@[blueprint "lem:rademacher-torus"
  (title := /-- Rademacher complexity of the Picard class -/)
  (statement := /-- Let
    $\mathcal S_{n,q}^{U_0}=\{(u_{0,i},\{z_{i,j}\}_{j=1}^q)\}_{i=1}^n$ be a trajectory-level
    sample as in Section 3.3. Assume \eqref{key_para}. Then, for any $\ell\in\mathbb N$, the
    trajectory-normalized empirical Rademacher complexity of the Picard class satisfies
    \[
      \widehat{\mathfrak R}^{\Omega_{\rm eq}}
      =\widehat{\mathfrak R}_{\mathcal S_{n,q}^{U_0}}
      \bigl(\mathcal B^{\Omega_{\rm eq}}_{\ell}\bigr)
      \le CM\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}},
    \]
    where $C>0$ is a universal constant. In particular,
    \[
      \widehat{\mathfrak R}^{\Omega_{\rm eq}}\le CM\sqrt{\frac{LT}{(1-\delta)n}},
    \]
    so the Rademacher term is uniformly bounded in the Picard depth $\ell$ and is
    independent of the Fourier cutoff $N$ of the Picard-type FNO implementation.

    \emph{Formalization.} $C=C_0=24\sqrt{12\log3}\le88$; the bound holds for every sample
    (points of $U_{0,R}\times Q_T^q$), every $n,q\ge0$ and every $\ell\ge0$. -/)]
theorem lem_rademacher_torus (h : KeyPara R M L T δ) (ℓ : ℕ) {n q : ℕ}
    (S : BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
      (QuerySpace (UnitAddTorus (Fin d)) T)) :
    empRademacher (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ≤
      24 * √(12 * Real.log 3) * M * √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) := by
  have hM := h.M_nonneg
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hg : 0 ≤ (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) := (picardSystem d h).geomFactor_nonneg ℓ
  set c : ℝ := (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T with hc
  have hc0 : 0 ≤ c := mul_nonneg hg h.T_nonneg
  have hA : 0 ≤ 12 / √(n : ℝ) * (2 * M * √(12 * Real.log 3)) := by positivity
  /-- Step 1. For every $\kappa>0$ with
  $c\kappa\le1$, $c:=\frac{1-\delta^\ell}{1-\delta}T$, Dudley's bound, the covering-number
  reduction and the entropy integral of $\mathcal F_{M,L}$ give
  $\widehat{\mathfrak R}^{\Omega_{\rm eq}}
    \le\frac{12}{\sqrt n}\cdot2M\sqrt{12\log3}\,\sqrt{L/\kappa}$. -/
  have key : ∀ κ : ℝ, 0 < κ → c * κ ≤ 1 →
      empRademacher (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ≤
        12 / √(n : ℝ) * (2 * M * √(12 * Real.log 3)) * √(L / κ) := by
    intro κ hκ hcκ
    have h1 := empRademacher_le_entropyIntegral_lipClass d h ℓ S hκ hcκ
    have h2 := entropyIntegral_lipClass_le hM L hκ
    calc empRademacher (fun F : lipClass M L => (picardSystem d h).b F ℓ) S
        ≤ 12 / √(n : ℝ) * entropyIntegral (fun ε => lipClassEntropy M L (κ * ε)) (2 * M) := h1
      _ ≤ 12 / √(n : ℝ) * (2 * M * √(12 * Real.log 3) * √(L / κ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 12 / √(n : ℝ) * (2 * M * √(12 * Real.log 3)) * √(L / κ) := by ring
  have hrhs : L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n) = L * c / n := by
    rw [hc, ← div_div]
    congr 1
    ring
  rw [hrhs]
  rcases hc0.eq_or_lt with hc' | hc'
  · /-- Step 2 (the degenerate case $c=0$, i.e. $\ell=0$ or $T=0$). Every $\kappa>0$ is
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
    have hle : empRademacher (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
      exact key κ hκ (by rw [← hc', zero_mul]; exact zero_le_one)
    rw [← hc', mul_zero, zero_div, Real.sqrt_zero, mul_zero]
    exact hle
  · /-- Step 3 (the main case $c>0$). Take $\kappa=1/c=\frac{1-\delta}{T(1-\delta^\ell)}$:
    $\sqrt{L/\kappa}=\sqrt{Lc}$, and
    $\frac{12}{\sqrt n}\cdot2M\sqrt{12\log3}\sqrt{Lc}
      =24\sqrt{12\log3}\,M\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}}$. -/
    have h1 := key c⁻¹ (inv_pos.2 hc') (mul_inv_cancel₀ hc'.ne').le
    have e1 : (L : ℝ) / c⁻¹ = L * c := by
      rw [div_inv_eq_mul]
    have e2 : √(L * c / n) = √(L * c) / √(n : ℝ) := Real.sqrt_div (mul_nonneg hL hc0) _
    rw [e1] at h1
    rw [e2]
    calc empRademacher (fun F : lipClass M L => (picardSystem d h).b F ℓ) S
        ≤ 12 / √(n : ℝ) * (2 * M * √(12 * Real.log 3)) * √(L * c) := h1
      _ = 24 * √(12 * Real.log 3) * M * (√(L * c) / √(n : ℝ)) := by ring

/-- **Lemma 7.3 with the constant `88`**:
`R̂^{Ω_eq} ≤ 88 M √(L T (1 - δ^ℓ) / ((1 - δ) n))`. -/
@[blueprint "lem:rademacher-torus"
  (statement := /-- (Numerical constant.) Under \eqref{key_para}, for every sample and every
    $\ell$,
    $\widehat{\mathfrak R}^{\Omega_{\rm eq}}
      \le88\,M\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}}$. -/)]
theorem lem_rademacher_torus_88 (h : KeyPara R M L T δ) (ℓ : ℕ) {n q : ℕ}
    (S : BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
      (QuerySpace (UnitAddTorus (Fin d)) T)) :
    empRademacher (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ≤
      88 * M * √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) := by
  refine (lem_rademacher_torus d h ℓ S).trans ?_
  have h1 : 0 ≤ M * √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) :=
    mul_nonneg h.M_nonneg (Real.sqrt_nonneg _)
  calc 24 * √(12 * Real.log 3) * M * √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n))
      = 24 * √(12 * Real.log 3) * (M * √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n))) := by
        ring
    _ ≤ 88 * (M * √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n))) :=
        mul_le_mul_of_nonneg_right rademacherConst_le h1
    _ = 88 * M * √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) := by ring

/-- **Lemma 7.3, uniform in the depth** (`eq:F:rademacher-torus-uniform`):
`R̂^{Ω_eq} ≤ 24 √(12 log 3) · M √(L T / ((1 - δ) n))` for every `ℓ`. -/
@[blueprint "eq:F:rademacher-torus-uniform"
  (title := /-- The Rademacher bound is uniform in the depth -/)
  (statement := /-- In particular,
    \[
      \widehat{\mathfrak R}^{\Omega_{\rm eq}}\le CM\sqrt{\frac{LT}{(1-\delta)n}},
    \]
    so the Rademacher term is uniformly bounded in the Picard depth $\ell$ and is
    independent of the Fourier cutoff $N$ of the Picard-type FNO implementation
    (with $C=24\sqrt{12\log3}\le88$). -/)]
theorem lem_rademacher_torus_uniform (h : KeyPara R M L T δ) (ℓ : ℕ) {n q : ℕ}
    (S : BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
      (QuerySpace (UnitAddTorus (Fin d)) T)) :
    empRademacher (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ≤
      24 * √(12 * Real.log 3) * M * √(L * T / ((1 - (δ : ℝ)) * n)) := by
  /-- $1-\delta^\ell\le1$ and the square root is monotone. -/
  refine (lem_rademacher_torus d h ℓ S).trans ?_
  have hδ : (δ : ℝ) < 1 := by exact_mod_cast h.δ_lt_one
  have hδ0 : (0 : ℝ) ≤ δ := δ.coe_nonneg
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h1 : L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n) ≤ L * T / ((1 - (δ : ℝ)) * n) := by
    have h2 : (0 : ℝ) ≤ L * T := mul_nonneg L.coe_nonneg h.T_nonneg
    have h3 : 0 ≤ (1 - (δ : ℝ)) * n := mul_nonneg (by linarith) (Nat.cast_nonneg n)
    have h4 : (0 : ℝ) ≤ (δ : ℝ) ^ ℓ := pow_nonneg hδ0 ℓ
    exact div_le_div_of_nonneg_right
      (by nlinarith [mul_nonneg h2 h4]) h3
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1)
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) h.M_nonneg)

end Torus

end NeuralOperator
