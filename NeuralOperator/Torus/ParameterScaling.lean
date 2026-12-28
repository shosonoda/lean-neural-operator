import NeuralOperator.Torus.FourierRate
import NeuralOperator.Torus.Generalization

/-!
# Parameter choices for a prescribed risk (Corollary F.10)

Theorem module for `cor:F:parameter-scaling`: for the Picard-type FNO on the torus with the
Sobolev ball of initial data `U₀ = sobolevData d R s₀ R₀` and a fixed
`0 < γ < min (s₀ - d/2, 1)`, the parameters can be chosen so that the risk of the estimator is
at most `ε` with probability at least `1 - ζ`, with

  `η ≍ ε`,  `H = O(ε⁻¹)`,  `ℓ = O(1 + log ε⁻¹)`,  `N = O(ε^{-1/γ})`,
  `n = O(ε⁻² log (2/ζ))`,  `|Λ_N| = (2N + 1)^d = O(ε^{-d/γ})`,

where the constants depend on `R, M, L, T, δ, R₀, d, s₀, γ` only.

## The argument

It is the argument of the paper.

* `torus_fno_risk_le_const_mul`: by Theorem 7.4 (`torus_fno_generalization_of_family`) and the
  explicit Fourier truncation rate (`fourierError_sobolevData_le_const_mul_rpow`) there is a
  constant `C ≥ 1`, depending on the fixed parameters only, such that with probability at
  least `1 - ζ`, simultaneously for all `N ≥ 1`, all `η` and all choices of the networks,

    `L[Γ̂] ≤ C (η + N^{-γ} + δ^{2ℓ} + √(log (2/ζ) / n)) + η_erm`.

  One can take
  `C = 1 + 4MT/(1-δ) + 4M C_a + M² + 16 C₀ M² √(2LT/(1-δ)) + 16 M²` with
  `C_a = C_{γ,d,s₀} (max R₀ 0 + L M T^{1-γ/2}) / (1 - δ)` and `C₀ = 24 √(12 log 3)`. The
  Rademacher term, which does not contain `ζ`, is absorbed into `√(log (2/ζ) / n)` by
  `1 ≤ 2 log 2 ≤ 2 log (2/ζ)`; this is the factor `2` under the square root.
* `cor_F_parameter_scaling`: choose the parameters so that each of the four terms is at most
  `ε / (4C)`: `η = ε / (4C)`; `N = ⌈(4C/ε)^{1/γ}⌉` (`exists_cutoff_rpow_le`);
  `ℓ = ⌈log (4C/ε) / (2 (1 - δ))⌉` (`exists_depth_pow_le`, which uses `δ ≤ e^{-(1-δ)}` and
  therefore needs no lower bound on `δ`: `δ = 0` is allowed); `n ≥ 16 C² log (2/ζ) / ε²`.
  The width is `H ≤ 3 (1 + M L / η) ≤ (3 + 12 C M L) / ε`.

## Deviations from the paper

* **The constants are quantified first**: there are `c_η, C_H, C_ℓ, C_N, C_n, C_Λ > 0` such that
  for every `ε ∈ (0, 1)` there are `H`, the networks `ρ_F`, `ℓ` and `N` (depending on `ε` only)
  with the stated bounds, such that for every `ζ ∈ (0, 1)`, every `n ≥ C_n log (2/ζ) / ε²`
  and every `q ≥ 1` the risk bound holds with probability at least `1 - ζ`. The constants do
  not depend on `ε`, `ζ`, `q`, `n`, the laws `ν`, `μ` or the target `F_*`.
* **`n = O(…)`** is stated as "every `n` above the threshold works" (so the smallest such `n`
  is `O(ε⁻² log (2/ζ))`; the threshold is positive because `log (2/ζ) ≥ log 2 > 0`).
* **The estimator** is any `η_erm`-approximate empirical risk minimizer `F̂` over the Picard
  class, embedded by `embed_{N,η}`, and the bound is `L[Γ̂] ≤ ε + η_erm` (`≤ ε` for exact
  minimizers), uniformly over all of them on one event.
* **`|Λ_N|`** is the cardinality of `UnitAddTorus.fejerBox (Fin d) N`, which is `(2N + 1)^d`
  (`card_fejerBox`).
* No sign condition on `R₀` (for `R₀ < 0` the set `U₀` is empty and no law `ν` is
  concentrated on it), and `R, T, L, δ ≥ 0`, `M ≥ 0` as in `key_para`: the cases `δ = 0`,
  `M = 0`, `T = 0`, `L = 0` are included.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace NeuralOperator

namespace Torus

/-! ### Elementary inequalities -/

/-- `x^n ≤ e^{-n(1-x)}` for `x ≥ 0`: the geometric decay in exponential form, without a lower
bound on `x`. -/
@[blueprint "lem:torus-parameter-scaling-pow-le-exp"
  (title := /-- Geometric decay in exponential form -/)
  (statement := /-- For $x\ge0$ and $n\in\mathbb N$, $x^n\le e^{-n(1-x)}$. -/)]
theorem pow_le_exp_neg_mul {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n ≤ Real.exp (-((n : ℝ) * (1 - x))) := by
  /-- $x\le e^{x-1}$ (`Real.add\_one\_le\_exp`); take $n$-th powers. -/
  have h1 : x ≤ Real.exp (x - 1) := by
    have := Real.add_one_le_exp (x - 1)
    linarith
  calc x ^ n ≤ Real.exp (x - 1) ^ n := pow_le_pow_left₀ hx h1 n
    _ = Real.exp (-((n : ℝ) * (1 - x))) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring

/-- **Choice of the depth**: for `0 ≤ δ < 1`, `K ≥ 1` and `0 < ε < 1` there is
`ℓ ≤ (1 + (log K + 1)/(2(1-δ))) (1 + log (1/ε))` with `δ^{2ℓ} ≤ ε / K`. -/
@[blueprint "lem:torus-parameter-scaling-depth"
  (title := /-- Choice of the Picard depth -/)
  (statement := /-- Let $0\le\delta<1$, $K\ge1$ and $0<\varepsilon<1$. Then
    $\ell:=\lceil\log(K/\varepsilon)/(2(1-\delta))\rceil$ satisfies $\ell\ge1$,
    \[
      \delta^{2\ell}\le\frac\varepsilon K,\qquad
      \ell\le\Bigl(1+\frac{\log K+1}{2(1-\delta)}\Bigr)\bigl(1+\log\varepsilon^{-1}\bigr) .
    \]
    ($\delta=0$ is allowed: the bound $\delta\le e^{-(1-\delta)}$ replaces
    $\log(1/\delta)$.) -/)]
theorem exists_depth_pow_le {δ K ε : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hK : 1 ≤ K) (hε : 0 < ε)
    (hε1 : ε < 1) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ δ ^ (2 * ℓ) ≤ ε / K ∧
      (ℓ : ℝ) ≤ (1 + (Real.log K + 1) / (2 * (1 - δ))) * (1 + Real.log (1 / ε)) := by
  have hK0 : 0 < K := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hKε : 1 < K / ε := by
    rw [lt_div_iff₀ hε]
    linarith
  have hlog : 0 < Real.log (K / ε) := Real.log_pos hKε
  have hx : 0 < Real.log (K / ε) / (2 * (1 - δ)) := by positivity
  /-- Step 1. $\ell:=\lceil x\rceil$ with $x:=\log(K/\varepsilon)/(2(1-\delta))>0$, so
  $\ell\ge1$ and $x\le\ell<x+1$. -/
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = ⌈Real.log (K / ε) / (2 * (1 - δ))⌉₊ := ⟨_, rfl⟩
  have hℓ0 : 1 ≤ ℓ := hℓ ▸ Nat.ceil_pos.2 hx
  have hℓ1 : Real.log (K / ε) / (2 * (1 - δ)) ≤ (ℓ : ℝ) := hℓ ▸ Nat.le_ceil _
  have hℓ2 : (ℓ : ℝ) < Real.log (K / ε) / (2 * (1 - δ)) + 1 := hℓ ▸ Nat.ceil_lt_add_one hx.le
  refine ⟨ℓ, hℓ0, ?_, ?_⟩
  · /-- Step 2. $\delta^{2\ell}\le e^{-2\ell(1-\delta)}\le e^{-\log(K/\varepsilon)}
    =\varepsilon/K$ (Lemma \ref{lem:torus-parameter-scaling-pow-le-exp}). -/
    have h1 := pow_le_exp_neg_mul hδ0 (2 * ℓ)
    have h3 : Real.log (K / ε) ≤ ((2 * ℓ : ℕ) : ℝ) * (1 - δ) := by
      rw [div_le_iff₀ (by positivity)] at hℓ1
      push_cast
      linarith
    have h4 : Real.exp (-(((2 * ℓ : ℕ) : ℝ) * (1 - δ))) ≤ Real.exp (-Real.log (K / ε)) :=
      Real.exp_le_exp.2 (by linarith)
    have h5 : Real.exp (-Real.log (K / ε)) = ε / K := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    exact h1.trans (h4.trans_eq h5)
  · /-- Step 3. $\ell\le x+1$ and
    $x=(\log K+\log\varepsilon^{-1})/(2(1-\delta))$, with $\log K\ge0$ and
    $\log\varepsilon^{-1}\ge0$. -/
    have hk : 0 ≤ Real.log K := Real.log_nonneg hK
    have hy : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by
      rw [le_div_iff₀ hε]
      linarith)
    have e1 : Real.log (K / ε) = Real.log K + Real.log (1 / ε) := by
      rw [Real.log_div hK0.ne' hε.ne', Real.log_div one_ne_zero hε.ne', Real.log_one]
      ring
    have hi : 0 < (2 * (1 - δ))⁻¹ := by positivity
    rw [e1, div_eq_mul_inv] at hℓ2
    rw [div_eq_mul_inv]
    nlinarith [mul_nonneg hk hi.le, mul_nonneg hy hi.le, mul_nonneg (mul_nonneg hk hi.le) hy]

/-- **Choice of the Fourier cutoff**: for `γ > 0`, `K ≥ 1` and `0 < ε < 1` there is
`1 ≤ N ≤ 2 K^{1/γ} ε^{-1/γ}` with `N^{-γ} ≤ ε / K`. -/
@[blueprint "lem:torus-parameter-scaling-cutoff"
  (title := /-- Choice of the Fourier cutoff -/)
  (statement := /-- Let $\gamma>0$, $K\ge1$ and $0<\varepsilon<1$. Then
    $N:=\lceil(K/\varepsilon)^{1/\gamma}\rceil$ satisfies
    \[
      N\ge1,\qquad N^{-\gamma}\le\frac\varepsilon K,\qquad
      N\le2K^{1/\gamma}\varepsilon^{-1/\gamma} .
    \] -/)]
theorem exists_cutoff_rpow_le {γ K ε : ℝ} (hγ : 0 < γ) (hK : 1 ≤ K) (hε : 0 < ε)
    (hε1 : ε < 1) :
    ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ) ^ (-γ) ≤ ε / K ∧ (N : ℝ) ≤ 2 * K ^ (1 / γ) * ε ^ (-1 / γ) := by
  have hK0 : 0 < K := by linarith
  have hKε : 1 ≤ K / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hKε0 : 0 < K / ε := by positivity
  /-- Step 1. $y:=(K/\varepsilon)^{1/\gamma}\ge1$ and $N:=\lceil y\rceil$, so $N\ge1$ and
  $y\le N<y+1\le2y$. -/
  have hy1 : 1 ≤ (K / ε) ^ (1 / γ) := Real.one_le_rpow hKε (by positivity)
  have hy0 : 0 < (K / ε) ^ (1 / γ) := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈(K / ε) ^ (1 / γ)⌉₊ := ⟨_, rfl⟩
  have hN0 : 1 ≤ N := hN ▸ Nat.ceil_pos.2 hy0
  have hN1 : (K / ε) ^ (1 / γ) ≤ (N : ℝ) := hN ▸ Nat.le_ceil _
  have hN2 : (N : ℝ) < (K / ε) ^ (1 / γ) + 1 := hN ▸ Nat.ceil_lt_add_one hy0.le
  refine ⟨N, hN0, ?_, ?_⟩
  · /-- Step 2. $N^{-\gamma}\le y^{-\gamma}=(K/\varepsilon)^{-1}=\varepsilon/K$. -/
    have h2 := Real.rpow_le_rpow_of_nonpos hy0 hN1 (by linarith : -γ ≤ 0)
    have h3 : ((K / ε) ^ (1 / γ)) ^ (-γ) = ε / K := by
      rw [← Real.rpow_mul hKε0.le]
      have e : 1 / γ * -γ = -1 := by
        field_simp
      rw [e, Real.rpow_neg_one, inv_div]
    exact h2.trans_eq h3
  · /-- Step 3. $N\le y+1\le2y=2K^{1/\gamma}\varepsilon^{-1/\gamma}$. -/
    have e1 : (K / ε) ^ (1 / γ) = K ^ (1 / γ) * ε ^ (-1 / γ) := by
      rw [Real.div_rpow hK0.le hε.le, neg_div, Real.rpow_neg hε.le, div_eq_mul_inv]
    rw [e1] at hN2 hy1
    linarith

/-- The number of frequencies kept by the Fejér cutoff: `|Λ_N| = (2N + 1)^d`. -/
@[blueprint "lem:torus-parameter-scaling-card-modes"
  (title := /-- Number of retained Fourier modes -/)
  (statement := /-- The set
    $\Lambda_N=\{\xi\in\mathbb Z^d:|\xi_r|\le N,\ r=1,\cdots,d\}$ of the Fourier modes retained
    by the Fej\'er cutoff $P_N$ has $|\Lambda_N|=(2N+1)^d$ elements. -/)]
theorem card_fejerBox (ι : Type*) [Fintype ι] (N : ℕ) :
    (UnitAddTorus.fejerBox ι N).card = (2 * N + 1) ^ Fintype.card ι := by
  classical
  have h1 : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
    rw [Int.card_Icc]
    omega
  rw [UnitAddTorus.fejerBox, Fintype.card_piFinset, Finset.prod_const, h1, Finset.card_univ]

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-! ### The risk bound with one constant -/

/-- **The risk bound of the proof of Corollary F.10**: there is a constant `C ≥ 1`, depending on
the fixed parameters only, such that with probability at least `1 - ζ`, simultaneously for all
`N ≥ 1`, all `η` and all choices of the networks,
`L[Γ̂] ≤ C (η + N^{-γ} + δ^{2ℓ} + √(log (2/ζ) / n)) + η_erm`. -/
@[blueprint "lem:torus-parameter-scaling-risk-bound"
  (title := /-- Risk bound with one constant -/)
  (statement := /-- Assume the setting of Theorem \ref{thm:torus-fno-generalization} and fix
    $0<\gamma<\min\{s_0-d/2,1\}$. By Proposition \ref{prop:F:fourier-rate} and
    Theorem \ref{thm:torus-fno-generalization}, there exists a constant $C>0$, depending only
    on the fixed parameters, such that
    \[
      L\!\left[\widehat\Gamma^{\rm FNO}_{N,\ell,\eta}\right]
      \le C\left(\eta+N^{-\gamma}+\delta^{2\ell}+\sqrt{\frac{\log(2/\zeta)}{n}}\right)
    \]
    with probability at least $1-\zeta$.

    \emph{Formalization.} Assume \eqref{key_para}, $0<\gamma<1$, $\gamma<s_0-d/2$, and let
    $U_0$ be the Sobolev ball of initial data of radius $R_0\in\mathbb R$. There is $C\ge1$,
    depending on $d,R,M,L,T,\delta,s_0,\gamma,R_0$ only, such that for all probability measures
    $\nu$ on $U_{0,R}$ with $\nu(U_{0,R}\setminus U_0)=0$ and $\mu$ on $Q_T$, every
    $F_\ast\in\mathcal F_{M,L}$, all $\ell$, $n\ge1$, $q\ge1$ and every $0<\zeta<1$, there is
    a measurable event of probability at least $1-\zeta$ on which, simultaneously for all
    $N\ge1$, all $\eta$, all families $F\mapsto\rho_F$ of ReLU networks (of any width) with
    \eqref{eq:F:rho-F-approx}, and all $\eta_{\rm erm}$-approximate empirical risk minimizers
    $\widehat F$ over the Picard class,
    \[
      L\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}\right]
      \le C\left(\eta+N^{-\gamma}+\delta^{2\ell}+\sqrt{\frac{\log(2/\zeta)}{n}}\right)
        +\eta_{\rm erm} .
    \]
    One can take
    $C=1+\frac{4MT}{1-\delta}+4MC_a+M^2
      +16C_0M^2\sqrt{\frac{2LT}{1-\delta}}+16M^2$ with
    $C_a=C_{\gamma,d,s_0}(\max\{R_0,0\}+LMT^{1-\gamma/2})/(1-\delta)$ and
    $C_0=24\sqrt{12\log3}$; the factor $2$ under the square root comes from
    $1\le2\log2\le2\log(2/\zeta)$, which absorbs the Rademacher term into
    $\sqrt{\log(2/\zeta)/n}$. -/)]
theorem torus_fno_risk_le_const_mul (h : KeyPara R M L T δ) {s₀ γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hγs : γ < s₀ - (d : ℝ) / 2) (R₀ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
        (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ],
        ν (sobolevData d R s₀ R₀)ᶜ = 0 → ∀ (Fstar : lipClass M L) (ℓ n q : ℕ),
        0 < n → 0 < q → ∀ ζ : ℝ, 0 < ζ → ζ < 1 →
          ∃ G : Set (BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
              (QuerySpace (UnitAddTorus (Fin d)) T)),
            MeasurableSet G ∧ 1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
            ∀ S ∈ G, ∀ (N H : ℕ) (η : ℝ) (ρF : lipClass M L → ShallowReLU H), 1 ≤ N →
              (∀ F : lipClass M L, IsReLUApprox L η F.val (ρF F)) →
              ∀ (ηerm : ℝ) (Fhat : lipClass M L),
              IsApproxERM ((picardSystem d h).solutionEval Fstar)
                (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ηerm Fhat →
              risk ν μ ((picardSystem d h).solutionEval Fstar)
                  (fnoEmbed d N ℓ h.M_nonneg ρF Fhat) ≤
                C * (η + (N : ℝ) ^ (-γ) + (δ : ℝ) ^ (2 * ℓ) +
                  √(Real.log (2 / ζ) / n)) + ηerm := by
  have hM := h.M_nonneg
  have hT := h.T_nonneg
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  have hδ1 : (δ : ℝ) < 1 := by exact_mod_cast h.δ_lt_one
  have hδ0 : (0 : ℝ) ≤ δ := δ.coe_nonneg
  have h1δ : 0 < 1 - (δ : ℝ) := by linarith
  have hCa : 0 ≤ fourierRateConst d s₀ γ / (1 - (δ : ℝ)) *
      (max R₀ 0 + L * M * T ^ (1 - γ / 2)) :=
    mul_nonneg (div_nonneg (fourierRateConst_nonneg d s₀ hγ1) h1δ.le)
      (add_nonneg (le_max_right _ _) (mul_nonneg (mul_nonneg hL hM) (Real.rpow_nonneg hT _)))
  have hC₀ : 0 ≤ 24 * √(12 * Real.log 3) := by positivity
  have hA : 0 ≤ (L : ℝ) * T / (1 - (δ : ℝ)) := div_nonneg (mul_nonneg hL hT) h1δ.le
  have hA2 : 0 ≤ 2 * (L : ℝ) * T / (1 - (δ : ℝ)) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two hL) hT) h1δ.le
  /-- Step 1 (the constant). Put
  $c_1:=4MT/(1-\delta)$, $c_2:=4MC_a$, $c_3:=M^2$,
  $c_4:=16C_0M^2\sqrt{2LT/(1-\delta)}+16M^2$ and $C:=c_1+c_2+c_3+c_4+1$; all $c_i\ge0$. -/
  have hc1 : 0 ≤ 4 * M * T / (1 - (δ : ℝ)) := div_nonneg (by positivity) h1δ.le
  have hc2 : 0 ≤ 4 * M * (fourierRateConst d s₀ γ / (1 - (δ : ℝ)) *
      (max R₀ 0 + L * M * T ^ (1 - γ / 2))) := mul_nonneg (by positivity) hCa
  have hc3 : 0 ≤ M ^ 2 := sq_nonneg M
  have hc4 : 0 ≤ 16 * (24 * √(12 * Real.log 3)) * M ^ 2 * √(2 * L * T / (1 - (δ : ℝ))) +
      16 * M ^ 2 := by positivity
  refine ⟨4 * M * T / (1 - (δ : ℝ)) +
      4 * M * (fourierRateConst d s₀ γ / (1 - (δ : ℝ)) * (max R₀ 0 + L * M * T ^ (1 - γ / 2))) +
      M ^ 2 +
      (16 * (24 * √(12 * Real.log 3)) * M ^ 2 * √(2 * L * T / (1 - (δ : ℝ))) + 16 * M ^ 2) + 1,
    by linarith, ?_⟩
  intro ν _ μ _ hν Fstar ℓ n q hn hq ζ hζ hζ1
  /-- Step 2. Take the event of the generalization bound
  (\eqref{eq:F:torus-fno-generalization-bound-corrected}), which has probability at least
  $1-\zeta$ and does not depend on $N$, $\eta$ or the networks: on it,
  $L[\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}]\le4M\{\frac{1-\delta^\ell}{1-\delta}T\eta
    +a_N(\ell)\}+M^2\delta^{2\ell}
    +16C_0M^2\sqrt{\frac{LT(1-\delta^\ell)}{(1-\delta)n}}
    +16M^2\sqrt{\frac{\log(4/\zeta)}{2n}}+\eta_{\rm erm}$. -/
  obtain ⟨G, hG, hGprob, hGbound⟩ :=
    torus_fno_generalization_of_family d h ν μ hν Fstar ℓ hn hq hζ hζ1
  refine ⟨G, hG, hGprob, fun S hS N H η ρF hN hρF ηerm Fhat hFhat =>
    (hGbound S hS N H η ρF hρF ηerm Fhat hFhat).trans ?_⟩
  have hη : 0 ≤ η := by
    have h0 : (0 : ℝ) ∈ Icc (-M) M := ⟨by linarith, hM⟩
    exact (abs_nonneg _).trans ((hρF default).approx ⟨0, h0⟩)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogζ : 1 ≤ 2 * Real.log (2 / ζ) := by
    have h1 : Real.log 2 ≤ Real.log (2 / ζ) := Real.log_le_log (by norm_num) (by
      rw [le_div_iff₀ hζ]
      linarith)
    have h2 := Real.log_two_gt_d9
    linarith
  have hP : 0 ≤ (N : ℝ) ^ (-γ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hD : 0 ≤ (δ : ℝ) ^ (2 * ℓ) := pow_nonneg hδ0 _
  have hX : 0 ≤ √(Real.log (2 / ζ) / n) := Real.sqrt_nonneg _
  have hpow : 0 ≤ (δ : ℝ) ^ ℓ := pow_nonneg hδ0 ℓ
  /-- Step 3 (the term with $\eta$). $\frac{1-\delta^\ell}{1-\delta}\le\frac1{1-\delta}$, so
  $4M\frac{1-\delta^\ell}{1-\delta}T\eta\le c_1\eta$. -/
  have t1 : 4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η) ≤
      4 * M * T / (1 - (δ : ℝ)) * η := by
    have h1 : (1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) ≤ 1 / (1 - (δ : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) h1δ.le
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hT hη)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * M)
    calc 4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * T * η)
        = 4 * M * ((1 - (δ : ℝ) ^ ℓ) / (1 - (δ : ℝ)) * (T * η)) := by ring
      _ ≤ 4 * M * (1 / (1 - (δ : ℝ)) * (T * η)) := h3
      _ = 4 * M * T / (1 - (δ : ℝ)) * η := by ring
  /-- Step 4 (the Fourier truncation error). By Proposition \ref{prop:F:fourier-rate} in
  the form of Lemma \ref{lem:torus-fourier-rate-uniform}, $a_N(\ell)\le C_aN^{-\gamma}$ for
  $N\ge1$, so $4Ma_N(\ell)\le c_2N^{-\gamma}$. -/
  have t2 : 4 * M * fourierError d h (sobolevData d R s₀ R₀) ℓ N ≤
      4 * M * (fourierRateConst d s₀ γ / (1 - (δ : ℝ)) *
        (max R₀ 0 + L * M * T ^ (1 - γ / 2))) * (N : ℝ) ^ (-γ) := by
    have h1 := fourierError_sobolevData_le_const_mul_rpow d h hγ0 hγ1 hγs R₀ ℓ hN
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * M)
    refine h2.trans (le_of_eq ?_)
    ring
  /-- Step 5 (the Picard truncation term) is $c_3\delta^{2\ell}=M^2\delta^{2\ell}$.

  Step 6 (the Rademacher term). Since $1-\delta^\ell\le1\le2\log2\le2\log(2/\zeta)$,
  $\frac{LT(1-\delta^\ell)}{(1-\delta)n}\le\frac{2LT}{1-\delta}\cdot\frac{\log(2/\zeta)}n$;
  take square roots. -/
  have t4 : 16 * (24 * √(12 * Real.log 3)) * M ^ 2 *
        √(L * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n)) ≤
      16 * (24 * √(12 * Real.log 3)) * M ^ 2 * √(2 * L * T / (1 - (δ : ℝ))) *
        √(Real.log (2 / ζ) / n) := by
    have e : (L : ℝ) * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n) =
        L * T / (1 - (δ : ℝ)) * ((1 - (δ : ℝ) ^ ℓ) / n) := by
      field_simp
    have e' : 2 * (L : ℝ) * T / (1 - (δ : ℝ)) * (Real.log (2 / ζ) / n) =
        L * T / (1 - (δ : ℝ)) * (2 * Real.log (2 / ζ) / n) := by
      field_simp
    have hle : (L : ℝ) * T * (1 - (δ : ℝ) ^ ℓ) / ((1 - (δ : ℝ)) * n) ≤
        2 * L * T / (1 - (δ : ℝ)) * (Real.log (2 / ζ) / n) := by
      rw [e, e']
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith) hn'.le) hA
    have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle)
      (by positivity : (0 : ℝ) ≤ 16 * (24 * √(12 * Real.log 3)) * M ^ 2)
    rw [Real.sqrt_mul hA2] at h1
    refine h1.trans (le_of_eq ?_)
    ring
  /-- Step 7 (the confidence term). For $0<\zeta\le1$,
  $\frac{\log(4/\zeta)}{2n}\le\frac{\log(2/\zeta)}n$ (Lemma \ref{lem:no-confidence-term}). -/
  have t5 : 16 * M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) ≤
      16 * M ^ 2 * √(Real.log (2 / ζ) / n) :=
    mul_le_mul_of_nonneg_left (sqrt_log_four_div_le hζ hζ1.le n) (by positivity)
  /-- Step 8. Add the five bounds; each coefficient $c_i$ is at most $C$ and the four
  quantities $\eta$, $N^{-\gamma}$, $\delta^{2\ell}$, $\sqrt{\log(2/\zeta)/n}$ are
  nonnegative. -/
  have s1 := mul_nonneg (add_nonneg (add_nonneg (add_nonneg hc2 hc3) hc4) zero_le_one) hη
  have s2 := mul_nonneg (add_nonneg (add_nonneg (add_nonneg hc1 hc3) hc4) zero_le_one) hP
  have s3 := mul_nonneg (add_nonneg (add_nonneg (add_nonneg hc1 hc2) hc4) zero_le_one) hD
  have s4 := mul_nonneg (add_nonneg (add_nonneg (add_nonneg hc1 hc2) hc3) zero_le_one) hX
  linarith

/-! ### Corollary F.10 -/

/-- **Corollary F.10 (parameter choices for a prescribed risk)** (`cor:F:parameter-scaling`).
For the fixed parameters there are constants `c_η, C_H, C_ℓ, C_N, C_n, C_Λ > 0` such that for
every `ε ∈ (0, 1)`, with `η = c_η ε`, there are networks `ρ_F` of width `H ≤ C_H / ε`, a depth
`ℓ ≤ C_ℓ (1 + log (1/ε))` and a cutoff `1 ≤ N ≤ C_N ε^{-1/γ}` with
`|Λ_N| ≤ C_Λ ε^{-d/γ}`, such that for every `ζ ∈ (0, 1)`, every
`n ≥ C_n log (2/ζ) / ε²` and every `q ≥ 1`, with probability at least `1 - ζ` every
`η_erm`-approximate empirical risk minimizer has risk at most `ε + η_erm`. -/
@[blueprint "cor:F:parameter-scaling"
  (title := /-- Parameter choices for a prescribed risk -/)
  (statement := /-- Assume the setting of Theorem \ref{thm:torus-fno-generalization}, and fix
    $0<\gamma<\min\{s_0-d/2,1\}$. For any $\varepsilon,\zeta\in(0,1)$, the parameters can be
    chosen so that
    \[
      L\!\left[\widehat\Gamma^{\rm FNO}_{N,\ell,\eta}\right]\le\varepsilon
    \]
    with probability at least $1-\zeta$. A sufficient choice has the scaling
    \[
      \eta\asymp\varepsilon,\quad H=O(\varepsilon^{-1}),\quad
      \ell=O\!\left(1+\log\varepsilon^{-1}\right),\quad
      N=O(\varepsilon^{-1/\gamma}),\quad
      n=O\!\left(\varepsilon^{-2}\log(2/\zeta)\right).
    \]
    The implied constants may depend on $R,M,L,T,\delta,R_0,d,s_0,\gamma$, but not on
    $\varepsilon,\zeta$, or $q$. The number of retained Fourier modes satisfies
    \[
      |\Lambda_N|=(2N+1)^d=O(\varepsilon^{-d/\gamma}).
    \]

    \emph{Formalization.} Assume \eqref{key_para}, $0<\gamma<1$, $\gamma<s_0-d/2$, and let
    $U_0$ be the Sobolev ball of initial data (Definition \ref{def:torus-sobolev-data}) of
    radius $R_0\in\mathbb R$. There exist constants
    $c_\eta,C_H,C_\ell,C_N,C_n,C_\Lambda>0$ (depending on
    $d,R,M,L,T,\delta,s_0,\gamma,R_0$ only) such that for every $\varepsilon\in(0,1)$ there are
    a width $H\le C_H\varepsilon^{-1}$, ReLU networks $\rho_F$ of width $H$ with
    \eqref{eq:F:rho-F-approx} for $\eta=c_\eta\varepsilon$, a depth
    $\ell\le C_\ell(1+\log\varepsilon^{-1})$ and a cutoff $N\ge1$ with
    $N\le C_N\varepsilon^{-1/\gamma}$ and
    $|\Lambda_N|\le C_\Lambda\varepsilon^{-d/\gamma}$, for which: for every $\zeta\in(0,1)$,
    every $n\ge C_n\varepsilon^{-2}\log(2/\zeta)$, every $q\ge1$, all probability measures
    $\nu$ on $U_{0,R}$ with $\nu(U_{0,R}\setminus U_0)=0$ and $\mu$ on $Q_T$, and every target
    $\mathcal G_{F_\ast}$, $F_\ast\in\mathcal F_{M,L}$, there is a measurable event of
    probability at least $1-\zeta$ over the trajectory-level sample on which every
    $\eta_{\rm erm}$-approximate empirical risk minimizer $\widehat F$ over the Picard class
    satisfies
    \[
      L\left[\Gamma^{\rm FNO}_{N,\ell,\rho_{\widehat F}}\right]\le\varepsilon+\eta_{\rm erm}
    \]
    (so $\le\varepsilon$ for exact minimizers). Differences: the constants are chosen before
    $\varepsilon$, $\zeta$, and $H$, $\rho_F$, $\ell$, $N$ depend on $\varepsilon$ only;
    ``$n=O(\cdot)$'' is ``every $n$ above the threshold''; $|\Lambda_N|$ is the cardinality of
    the set of retained modes (Lemma \ref{lem:torus-parameter-scaling-card-modes}); the cases
    $\delta=0$, $M=0$, $T=0$, $L=0$ are included. With the constant $C$ of
    Lemma \ref{lem:torus-parameter-scaling-risk-bound} one can take
    $c_\eta=\frac1{4C}$, $C_H=3+12CML$, $C_\ell=1+\frac{\log(4C)+1}{2(1-\delta)}$,
    $C_N=2(4C)^{1/\gamma}$, $C_n=16C^2$, $C_\Lambda=(3C_N)^d$. -/)]
theorem cor_F_parameter_scaling (h : KeyPara R M L T δ) {s₀ γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hγs : γ < s₀ - (d : ℝ) / 2) (R₀ : ℝ) :
    ∃ cη CH Cℓ CN Cn CΛ : ℝ, 0 < cη ∧ 0 < CH ∧ 0 < Cℓ ∧ 0 < CN ∧ 0 < Cn ∧ 0 < CΛ ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ (H : ℕ) (ρF : lipClass M L → ShallowReLU H) (ℓ N : ℕ),
          (∀ F : lipClass M L, IsReLUApprox L (cη * ε) F.val (ρF F)) ∧
          (H : ℝ) ≤ CH / ε ∧
          (ℓ : ℝ) ≤ Cℓ * (1 + Real.log (1 / ε)) ∧
          1 ≤ N ∧ (N : ℝ) ≤ CN * ε ^ (-1 / γ) ∧
          ((UnitAddTorus.fejerBox (Fin d) N).card : ℝ) ≤ CΛ * ε ^ (-(d : ℝ) / γ) ∧
          ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ n q : ℕ,
            Cn * Real.log (2 / ζ) / ε ^ 2 ≤ n → 0 < q →
            ∀ (ν : Measure (InitialData (UnitAddTorus (Fin d)) R)) [IsProbabilityMeasure ν]
              (μ : Measure (QuerySpace (UnitAddTorus (Fin d)) T)) [IsProbabilityMeasure μ],
              ν (sobolevData d R s₀ R₀)ᶜ = 0 → ∀ Fstar : lipClass M L,
                ∃ G : Set (BlockSample n q (InitialData (UnitAddTorus (Fin d)) R)
                    (QuerySpace (UnitAddTorus (Fin d)) T)),
                  MeasurableSet G ∧ 1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
                  ∀ S ∈ G, ∀ (ηerm : ℝ) (Fhat : lipClass M L),
                    IsApproxERM ((picardSystem d h).solutionEval Fstar)
                      (fun F : lipClass M L => (picardSystem d h).b F ℓ) S ηerm Fhat →
                    risk ν μ ((picardSystem d h).solutionEval Fstar)
                        (fnoEmbed d N ℓ h.M_nonneg ρF Fhat) ≤ ε + ηerm := by
  have hM := h.M_nonneg
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  have hδ1 : (δ : ℝ) < 1 := by exact_mod_cast h.δ_lt_one
  have hδ0 : (0 : ℝ) ≤ δ := δ.coe_nonneg
  have h1δ : 0 < 1 - (δ : ℝ) := by linarith
  /-- Step 1. Let $C\ge1$ be the constant of
  Lemma \ref{lem:torus-parameter-scaling-risk-bound}, and put $c_\eta:=\frac1{4C}$,
  $C_H:=3+12CML$, $C_\ell:=1+\frac{\log(4C)+1}{2(1-\delta)}$, $C_N:=2(4C)^{1/\gamma}$,
  $C_n:=16C^2$, $C_\Lambda:=(3C_N)^d$. -/
  obtain ⟨C, hC1, hbound⟩ := torus_fno_risk_le_const_mul d h hγ0 hγ1 hγs R₀
  have hC0 : 0 < C := by linarith
  have h4C : 1 ≤ 4 * C := by linarith
  have hCN : 0 < 2 * (4 * C) ^ (1 / γ) :=
    mul_pos two_pos (Real.rpow_pos_of_pos (by linarith) _)
  have hlog4C : 0 ≤ Real.log (4 * C) := Real.log_nonneg h4C
  refine ⟨1 / (4 * C), 3 + 12 * C * (M * L), 1 + (Real.log (4 * C) + 1) / (2 * (1 - (δ : ℝ))),
    2 * (4 * C) ^ (1 / γ), 16 * C ^ 2, (3 * (2 * (4 * C) ^ (1 / γ))) ^ d, by positivity,
    by positivity, by positivity, hCN, by positivity, by positivity, ?_⟩
  intro ε hε hε1
  /-- Step 2 (the networks). With $\eta:=\varepsilon/(4C)$, part (a) of
  Theorem \ref{thm:torus-implementation-error} gives networks $\rho_F$ of width
  $H\le3(1+ML\eta^{-1})=3(1+4CML\varepsilon^{-1})\le(3+12CML)\varepsilon^{-1}$, since
  $\varepsilon<1$. -/
  have hη : 0 < 1 / (4 * C) * ε := by positivity
  obtain ⟨H, ρF, hH, hρF⟩ := thm_torus_implementation_error_a hM L hη
  /-- Step 3 (depth and cutoff). Choose $\ell$ with $\delta^{2\ell}\le\varepsilon/(4C)$
  (Lemma \ref{lem:torus-parameter-scaling-depth}) and $N\ge1$ with
  $N^{-\gamma}\le\varepsilon/(4C)$ (Lemma \ref{lem:torus-parameter-scaling-cutoff}). -/
  obtain ⟨ℓ, -, hℓpow, hℓle⟩ := exists_depth_pow_le hδ0 hδ1 h4C hε hε1
  obtain ⟨N, hN1, hNpow, hNle⟩ := exists_cutoff_rpow_le hγ0 h4C hε hε1
  refine ⟨H, ρF, ℓ, N, hρF, ?_, hℓle, hN1, hNle, ?_, ?_⟩
  · rw [le_div_iff₀ hε]
    have e : 3 * (1 + M * L / (1 / (4 * C) * ε)) * ε = 3 * ε + 12 * C * (M * L) := by
      field_simp
      ring
    have h1 := mul_le_mul_of_nonneg_right hH hε.le
    rw [e] at h1
    linarith
  · /-- Step 4 (the number of modes). $|\Lambda_N|=(2N+1)^d\le(3N)^d
    \le(3C_N\varepsilon^{-1/\gamma})^d=C_\Lambda\varepsilon^{-d/\gamma}$. -/
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hεp : 0 ≤ ε ^ (-1 / γ) := Real.rpow_nonneg hε.le _
    have h1 : ((2 * N + 1 : ℕ) : ℝ) ≤ 3 * (2 * (4 * C) ^ (1 / γ)) * ε ^ (-1 / γ) := by
      push_cast
      nlinarith
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg (2 * N + 1)) h1 d
    have e : (ε ^ (-1 / γ)) ^ d = ε ^ (-(d : ℝ) / γ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
      congr 1
      ring
    rw [card_fejerBox, Fintype.card_fin, Nat.cast_pow]
    rw [mul_pow, e] at h2
    exact h2
  · /-- Step 5 (the sample size). $\log(2/\zeta)>0$, so if
    $n\ge16C^2\log(2/\zeta)\varepsilon^{-2}$ then $n\ge1$ and
    $\sqrt{\log(2/\zeta)/n}\le\varepsilon/(4C)$. -/
    intro ζ hζ hζ1 n q hn hq ν _ μ _ hν Fstar
    have hlogζ : 0 < Real.log (2 / ζ) := Real.log_pos (by
      rw [lt_div_iff₀ hζ]
      linarith)
    have hthr : 0 < 16 * C ^ 2 * Real.log (2 / ζ) / ε ^ 2 := by positivity
    have hn' : (0 : ℝ) < n := hthr.trans_le hn
    have hn0 : 0 < n := by exact_mod_cast hn'
    have hX : √(Real.log (2 / ζ) / n) ≤ ε / (4 * C) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hn']
      rw [div_le_iff₀ (by positivity)] at hn
      have e : (ε / (4 * C)) ^ 2 * n = n * ε ^ 2 / (16 * C ^ 2) := by
        field_simp
        ring
      rw [e, le_div_iff₀ (by positivity)]
      linarith
    /-- Step 6. Apply Lemma \ref{lem:torus-parameter-scaling-risk-bound} to the chosen $N$,
    $\eta$ and networks: each of the four terms is at most $\varepsilon/(4C)$, so the risk is
    at most $C\cdot4\cdot\frac\varepsilon{4C}+\eta_{\rm erm}=\varepsilon+\eta_{\rm erm}$. -/
    obtain ⟨G, hG, hGprob, hGbound⟩ := hbound ν μ hν Fstar ℓ n q hn0 hq ζ hζ hζ1
    refine ⟨G, hG, hGprob, fun S hS ηerm Fhat hFhat =>
      (hGbound S hS N H _ ρF hN1 hρF ηerm Fhat hFhat).trans ?_⟩
    have e1 : 1 / (4 * C) * ε = ε / (4 * C) := by ring
    have h1 : 1 / (4 * C) * ε + (N : ℝ) ^ (-γ) + (δ : ℝ) ^ (2 * ℓ) +
        √(Real.log (2 / ζ) / n) ≤ 4 * (ε / (4 * C)) := by
      rw [e1]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hC0.le
    have e2 : C * (4 * (ε / (4 * C))) = ε := by
      field_simp
    rw [e2] at h2
    linarith

/-! ### Non-vacuity -/

/-- Non-vacuity of the hypothesis on the law of the initial data: for `R, R₀ ≥ 0` there is a
probability measure on `U_{0,R}` concentrated on the Sobolev ball `U₀` (the Dirac measure at the
zero function). -/
example (d : ℕ) (s₀ : ℝ) {R R₀ : ℝ} (hR : 0 ≤ R) (hR₀ : 0 ≤ R₀) :
    ∃ ν : Measure (InitialData (UnitAddTorus (Fin d)) R),
      IsProbabilityMeasure ν ∧ ν (sobolevData d R s₀ R₀)ᶜ = 0 := by
  refine ⟨Measure.dirac ⟨0, mem_closedBall_self hR⟩, Measure.dirac.isProbabilityMeasure, ?_⟩
  rw [Measure.dirac_apply]
  simp [zero_mem_sobolevData d s₀ hR hR₀]

/-- Non-vacuity of the hypotheses of Corollary F.10: they hold for `d = 1`, `R = 1`, `M = 2`,
`L = 1`, `T = 1/2`, `δ = 1/2` (`key_para`), `s₀ = 1`, `γ = 1/4` (`0 < γ < min (s₀ - d/2, 1)`)
and `R₀ = 1`; hence the constants of the corollary exist for these parameters. -/
example : ∃ cη CH Cℓ CN Cn CΛ : ℝ, 0 < cη ∧ 0 < CH ∧ 0 < Cℓ ∧ 0 < CN ∧ 0 < Cn ∧ 0 < CΛ := by
  have h : KeyPara 1 2 1 (1 / 2) (1 / 2) :=
    ⟨zero_le_one, by norm_num, by push_cast; norm_num, by push_cast; norm_num,
      by rw [← NNReal.coe_lt_coe]; push_cast; norm_num⟩
  obtain ⟨cη, CH, Cℓ, CN, Cn, CΛ, h1, h2, h3, h4, h5, h6, -⟩ :=
    cor_F_parameter_scaling 1 h (s₀ := 1) (γ := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num) 1
  exact ⟨cη, CH, Cℓ, CN, Cn, CΛ, h1, h2, h3, h4, h5, h6⟩

end Torus

end NeuralOperator
