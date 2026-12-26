import NeuralOperator.Setting.Rademacher

/-!
# The product parameter space of the finite-observation class and the practical depth

Definition module for the finite-observation half of the paragraph "A more explicit form" of
Section 5 and for Corollary `cor:practical-scaling`. The paper says that
`R̂_m^{Ω_eq} ≲ 𝓘_{Ω,m} / √n`, "where `𝓘_{Ω,m}` is the entropy integral on `Ω_eq × 𝓔_m` defined
in Appendix D". This file contains the definitions of Appendix D:

* `PicardSystem.obsParamEDist`: the pseudometric
  `d_{Ω,m}((ω,E),(ω',E')) = d_Ω(ω,ω') + C_S · sup_a ‖E(a) - E'(a)‖` on
  `Θ_m = Ω_eq × 𝓔_m`;
* `PicardSystem.ObsParam`: the type synonym of `Ω × 𝓔` that carries it as a
  pseudo-extended-metric (like `PicardSystem.Param` for `d_Ω`);
* `PicardSystem.obsParamCoveringNumber`, `PicardSystem.obsParamEntropy`: its covering numbers
  `N(Ω_eq × 𝓔_m, d_{Ω,m}, ε)` (internal, closed balls, values in `ℕ∞`) and its metric entropy;
* `PicardSystem.obsEntropyIntegral`: the finite-observation entropy integral
  `𝓘_{Ω,m} = ∫_0^{2M} √(H_{Ω,m}((1 - δ) ε)) dε` of an entropy bound `H_{Ω,m}` of the product
  space (the analogue of `PicardSystem.entropyIntegral` with the universal constant `c = 1`);
* `PicardSystem.practicalDepth`: the depth `ℓ_n = ⌈log n / (4 |log δ|)⌉` of
  Corollary `cor:practical-scaling`.

## Deviations from the paper

* **The supremum over the observations.** The paper takes `sup_{a ∈ P_m(U₀)}` in `d_{Ω,m}`;
  here the supremum is over the whole observation type `A`. The paper's distance is the case
  `A = P_m(U₀)` (the observation type is arbitrary in all statements). For `A = ℝ^m` the
  distance of this file is larger, hence so are its covering numbers.
* **Entropy bound.** The paper defines `𝓘_{Ω,m}` with the entropy
  `log N(Θ_m, d_{Ω,m}, (1 - δ) ε)` itself; `obsEntropyIntegral` takes an entropy bound
  `H_{Ω,m}` (the paper's integral is the case `H_{Ω,m} = P.obsParamEntropy 𝓔`), as the paper
  does for `𝓘_Ω`.
* The weight `C_S` of the second term is the Lipschitz constant of the Picard map in the
  initial datum (Assumption 3.1), so that `(ω, E) ↦ b_{ω,E,ℓ}` is `1/(1 - δ)`-Lipschitz from
  `d_{Ω,m}` to the sup norm, for every `ℓ`.
* The distance takes values in `ℝ≥0∞` (the two suprema may be infinite).
* **Junk values.** `obsParamEntropy` is `log` of a covering number converted to a real number:
  `0` when the covering number is infinite. `obsEntropyIntegral` is an interval integral: `0`
  when the integrand is not interval-integrable. `practicalDepth` is `0` for `δ = 0` (division
  by `|log 0| = 0`). The theorems that use them assume finiteness of the covering numbers,
  `IntervalIntegrable` and `0 < δ`.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace NeuralOperator

namespace PicardSystem

variable {Ω V U Z A : Type*} [PseudoMetricSpace V] [MetricSpace U] (P : PicardSystem Ω V U Z)

/-! ### The product distance on `Ω_eq × 𝓔_m` -/

/-- The product parameter distance of the finite-observation class,
`d_{Ω,m}((ω,E),(ω',E')) = d_Ω(ω,ω') + C_S · sup_a ‖E(a) - E'(a)‖`, with values in `ℝ≥0∞`. -/
@[blueprint "def:no-obs-param-dist"
  (title := /-- Product parameter distance -/)
  (statement := /-- For $\theta=(\omega,E)$ and $\theta'=(\omega',E')$ in
    $\Theta_m:=\Omega_{\rm eq}\times\mathcal E_m$, define the pseudometric
    \[
      d_{\Omega,m}(\theta,\theta')
      :=d_\Omega(\omega,\omega')+C_S\sup_{a\in P_m(U_0)}\|E(a)-E'(a)\|_{L^\infty(D)} .
    \]

    \emph{Formalization.} The supremum is over all points $a$ of the observation space,
    which is an arbitrary set in the formal statements (the paper's distance is the case
    where the observation space is $P_m(U_0)$; on $\mathbb R^m$ the formal distance is
    larger). The suprema are taken in $[0,\infty]$, and $C_S$ is the constant of
    Assumption \ref{ass:contraction}. -/)]
noncomputable def obsParamEDist (𝓔 : Set (A → V)) (i i' : Ω × 𝓔) : ℝ≥0∞ :=
  P.paramEDist i.1 i'.1 + P.CS * ⨆ a, edist (i.2.val a) (i'.2.val a)

/-- The product parameter set `Ω_eq × 𝓔_m` as a type of its own, carrying `d_{Ω,m}` as a
pseudo-extended-metric: `edist i i' = P.obsParamEDist 𝓔 i i'`. -/
@[blueprint "def:no-obs-param-space"
  (statement := /-- The product parameter space
    $(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m})$: the set of pairs $(\omega,E)$
    with the pseudo-metric $d_{\Omega,m}$ (with values in $[0,\infty]$). -/)]
def ObsParam (_P : PicardSystem Ω V U Z) (𝓔 : Set (A → V)) : Type _ := Ω × 𝓔

/-- The identity map from `Ω × 𝓔` to the type synonym `P.ObsParam 𝓔`. -/
def toObsParam (𝓔 : Set (A → V)) : Ω × 𝓔 ≃ P.ObsParam 𝓔 := Equiv.refl _

noncomputable instance (𝓔 : Set (A → V)) : PseudoEMetricSpace (P.ObsParam 𝓔) where
  edist i i' := P.obsParamEDist 𝓔 ((P.toObsParam 𝓔).symm i) ((P.toObsParam 𝓔).symm i')
  edist_self i := by simp [obsParamEDist, paramEDist]
  edist_comm i i' := by simp only [obsParamEDist, paramEDist, edist_comm]
  edist_triangle i₁ i₂ i₃ := by
    have h1 : P.paramEDist ((P.toObsParam 𝓔).symm i₁).1 ((P.toObsParam 𝓔).symm i₃).1 ≤
        P.paramEDist ((P.toObsParam 𝓔).symm i₁).1 ((P.toObsParam 𝓔).symm i₂).1 +
          P.paramEDist ((P.toObsParam 𝓔).symm i₂).1 ((P.toObsParam 𝓔).symm i₃).1 :=
      edist_triangle (P.toParam ((P.toObsParam 𝓔).symm i₁).1)
        (P.toParam ((P.toObsParam 𝓔).symm i₂).1) (P.toParam ((P.toObsParam 𝓔).symm i₃).1)
    have h2 : ⨆ a, edist (((P.toObsParam 𝓔).symm i₁).2.val a)
          (((P.toObsParam 𝓔).symm i₃).2.val a) ≤
        (⨆ a, edist (((P.toObsParam 𝓔).symm i₁).2.val a)
            (((P.toObsParam 𝓔).symm i₂).2.val a)) +
          ⨆ a, edist (((P.toObsParam 𝓔).symm i₂).2.val a)
            (((P.toObsParam 𝓔).symm i₃).2.val a) :=
      iSup_le fun a => (edist_triangle _ (((P.toObsParam 𝓔).symm i₂).2.val a) _).trans
        (add_le_add (le_iSup (fun a => edist (((P.toObsParam 𝓔).symm i₁).2.val a)
            (((P.toObsParam 𝓔).symm i₂).2.val a)) a)
          (le_iSup (fun a => edist (((P.toObsParam 𝓔).symm i₂).2.val a)
            (((P.toObsParam 𝓔).symm i₃).2.val a)) a))
    calc P.obsParamEDist 𝓔 ((P.toObsParam 𝓔).symm i₁) ((P.toObsParam 𝓔).symm i₃)
        ≤ (P.paramEDist ((P.toObsParam 𝓔).symm i₁).1 ((P.toObsParam 𝓔).symm i₂).1 +
            P.paramEDist ((P.toObsParam 𝓔).symm i₂).1 ((P.toObsParam 𝓔).symm i₃).1) +
          P.CS * ((⨆ a, edist (((P.toObsParam 𝓔).symm i₁).2.val a)
              (((P.toObsParam 𝓔).symm i₂).2.val a)) +
            ⨆ a, edist (((P.toObsParam 𝓔).symm i₂).2.val a)
              (((P.toObsParam 𝓔).symm i₃).2.val a)) :=
          add_le_add h1 (mul_le_mul_right h2 _)
      _ = P.obsParamEDist 𝓔 ((P.toObsParam 𝓔).symm i₁) ((P.toObsParam 𝓔).symm i₂) +
            P.obsParamEDist 𝓔 ((P.toObsParam 𝓔).symm i₂) ((P.toObsParam 𝓔).symm i₃) := by
          simp only [obsParamEDist]
          ring

theorem edist_toObsParam (𝓔 : Set (A → V)) (i i' : Ω × 𝓔) :
    edist (P.toObsParam 𝓔 i) (P.toObsParam 𝓔 i') = P.obsParamEDist 𝓔 i i' := rfl

/-- The covering number `N(Ω_eq × 𝓔_m, d_{Ω,m}, ε)` of the product parameter space (internal,
closed balls; Mathlib's `Metric.coveringNumber`), with values in `ℕ∞`. -/
@[blueprint "def:no-obs-param-covering"
  (statement := /-- $N(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m},\varepsilon)$ is
    the smallest cardinality of a set $C$ of pairs such that every $(\omega,E)$ satisfies
    $d_{\Omega,m}((\omega,E),(\omega',E'))\le\varepsilon$ for some $(\omega',E')\in C$
    (possibly $\infty$). -/)]
noncomputable def obsParamCoveringNumber (𝓔 : Set (A → V)) (ε : ℝ≥0) : ℕ∞ :=
  Metric.coveringNumber ε (Set.univ : Set (P.ObsParam 𝓔))

/-- The metric entropy `log N(Ω_eq × 𝓔_m, d_{Ω,m}, ε)` of the product parameter space (`0`
when the covering number is infinite). -/
@[blueprint "def:no-obs-param-entropy"
  (statement := /-- The metric entropy of the product parameter space is
    $\varepsilon\mapsto\log N(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m},
      \varepsilon)$; an entropy bound is a function $\mathcal H_{\Omega,m}$ with
    $\log N(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m},\varepsilon)
      \le\mathcal H_{\Omega,m}(\varepsilon)$. -/)]
noncomputable def obsParamEntropy (𝓔 : Set (A → V)) (ε : ℝ) : ℝ :=
  Real.log ((P.obsParamCoveringNumber 𝓔 ε.toNNReal).toNat : ℝ)

/-- The finite-observation entropy integral
`𝓘_{Ω,m} = ∫_0^{2M} √(H_{Ω,m}((1 - δ) ε)) dε` for an entropy bound `H_{Ω,m}` of the product
parameter space `(Ω_eq × 𝓔_m, d_{Ω,m})`. With `H = P.obsParamEntropy 𝓔` it is the entropy
integral of the product space itself. -/
@[blueprint "def:no-entropy-integral-obs"
  (title := /-- Finite-observation entropy integral -/)
  (statement := /-- If
    $\log N(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m},\varepsilon)
      \le\mathcal H_{\Omega,m}(\varepsilon)$,
    the finite-observation entropy integral is
    $\mathcal I_{\Omega,m}
    :=\int_0^{2M}\sqrt{\mathcal H_{\Omega,m}((1-\delta)\varepsilon)}\,d\varepsilon$.

    \emph{Formalization.} The paper defines
    $\mathcal I_{\Omega,m}:=\int_0^{2M}
      \sqrt{\log N\bigl(\Theta_m,d_{\Omega,m},(1-\delta)\varepsilon\bigr)}\,d\varepsilon$:
    this is the case
    $\mathcal H_{\Omega,m}(\varepsilon)=\log N(\Theta_m,d_{\Omega,m},\varepsilon)$.
    The formal definition takes an entropy bound, as for $\mathcal I_\Omega$. -/)]
noncomputable def obsEntropyIntegral (H : ℝ → ℝ) : ℝ :=
  NeuralOperator.entropyIntegral (fun ε => H ((1 - P.δ) * ε)) (2 * P.M)

/-! ### The practical depth -/

/-- The practical Picard depth `ℓ_n = ⌈log n / (4 |log δ|)⌉` of Corollary
`cor:practical-scaling`: the smallest depth with `ℓ ≥ log n / (4 |log δ|)`, for which
`δ^{2ℓ} ≤ n^{-1/2}` (for `0 < δ < 1`). -/
@[blueprint "def:no-practical-depth"
  (title := /-- Practical depth -/)
  (statement := /-- The practical Picard depth is
    $\ell_n:=\left\lceil \log n/(4|\log\delta|)\right\rceil$ ($0<\delta<1$). -/)]
noncomputable def practicalDepth (n : ℕ) : ℕ :=
  ⌈Real.log n / (4 * |Real.log (P.δ : ℝ)|)⌉₊

end PicardSystem

end NeuralOperator
