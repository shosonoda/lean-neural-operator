import NeuralOperator.Setting.Risk
import NeuralOperator.Picard.Covering

/-!
# Existence of empirical risk minimizers

Theorem module for the existence of the minimizers `b̂_ℓ ∈ argmin_{b ∈ 𝓑_ℓ} L̂_{n,q}[b]` and
`b̂_{m,ℓ} ∈ argmin_{b ∈ 𝓑_{m,ℓ}} L̂_{m,n,q}[b]` of Theorem 5.1. The paper assumes that they exist
(Appendix D) and proves it in the torus example (Appendix F.1 and the first paragraph of the
proof of Theorem F.9): the class of nonlinearities is compact and the empirical risk depends
continuously on the parameter. This module contains the general argument; the torus is
`Torus.exists_isERM` (`NeuralOperator/Torus/Generalization.lean`).

## Statements

* `continuous_empRisk`: for a class indexed by a topological space whose values at the sample
  points depend continuously on the parameter, the empirical risk is continuous in the
  parameter, for every target.
* `exists_isERM_of_continuous`: if moreover the parameter space is compact and nonempty, an
  exact empirical risk minimizer exists.
* `PicardSystem.lipschitzWith_b_param`: the value `b_{ω,ℓ}(v, z)` of the Picard model is
  `(1 - δ^ℓ) / (1 - δ)`-Lipschitz in `ω ∈ (Ω_eq, d_Ω)`.
* `exists_isERM_picard`: if `(Ω_eq, d_Ω)` is compact and nonempty, the empirical risk attains
  its minimum over the `ℓ`-step Picard class, for every target, depth and sample.
* `exists_isERM_picard_obs`: the same for the finite-observation Picard class, when the class
  of reconstruction maps is nonempty and compact for pointwise convergence.

## Deviations from the paper

* **Parameters instead of functions.** A minimizer is a parameter `ω̂` (or `(ω̂, Ê)`) with
  `L̂[b_ω̂] ≤ L̂[b_ω]` for all `ω` (`IsERM`); the function `b_ω̂` is then a minimizer over the
  class of functions.
* **Nothing is assumed on the target or on the sample**: no boundedness, no measurability, and
  `n = 0` or `q = 0` are allowed. No measurable dependence of the minimizer on the sample is
  claimed: the generalization bounds of this library hold for every minimizer of every sample
  of an event, so that no measurable selection is needed.
* **The topology of the parameter space** is that of the equation metric `d_Ω`
  (`PicardSystem.Param`), which is a pseudo-metric: compactness of `(Ω_eq, d_Ω)` follows from
  compactness of the index set for any topology for which `ω ↦ ω` is continuous into
  `(Ω_eq, d_Ω)` (on the torus: the sup norm of `𝓕_{M,L}`).
* **Finite observations.** The class `𝓔` of reconstruction maps `ℝ^m → U_{0,R}` is compact for
  the topology of pointwise convergence (a subset of the product space `A → V`); the paper
  does not discuss the existence of minimizers over `𝓑_{m,ℓ}`.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace NeuralOperator

/-! ### A compact class with continuous values -/

section Abstract

variable {V Z ι : Type*} {n q : ℕ}

/-- The empirical risk depends continuously on the parameter as soon as the values of the class
at the `n q` sample points do. Nothing is assumed on the target. -/
@[blueprint "lem:no-emp-risk-continuous"
  (title := /-- Continuity of the empirical risk in the parameter -/)
  (statement := /-- Let $\{b_i\}_{i\in I}$ be a class indexed by a topological space $I$ and
    $\mathcal S=\{(a_k,\{z_{k,j}\}_{j=1}^q)\}_{k=1}^n$ a sample such that
    $i\mapsto b_i(a_k,z_{k,j})$ is continuous for all $k,j$. Then, for every target $g$
    (bounded or not), $i\mapsto\widehat L_{n,q}[b_i]$ is continuous. -/)]
theorem continuous_empRisk [TopologicalSpace ι] (g : V → Z → ℝ) (b : ι → V → Z → ℝ)
    (S : BlockSample n q V Z)
    (hb : ∀ i j, Continuous fun k => b k (S i).1 ((S i).2 j)) :
    Continuous fun k => empRisk g (b k) S := by
  /-- The empirical risk is a finite sum of the functions
  $i\mapsto|b_i(a_k,z_{k,j})-g(a_k,z_{k,j})|^2$ with constant coefficients. -/
  unfold empRisk sqLoss
  fun_prop

/-- **Existence of an exact empirical risk minimizer over a compact class.** If the index
space is compact and nonempty and the values of the class at the sample points depend
continuously on the parameter, the empirical risk attains its minimum, for every target and
every sample (also for `n = 0` or `q = 0`). -/
@[blueprint "lem:no-erm-exists-compact"
  (title := /-- Existence of an empirical risk minimizer over a compact class -/)
  (statement := /-- Let $\{b_i\}_{i\in I}$ be a class indexed by a nonempty compact space $I$
    and $\mathcal S$ a sample such that $i\mapsto b_i(a_k,z_{k,j})$ is continuous for all
    sample points. Then for every target $g$ there is $\widehat\imath\in I$ with
    $\widehat L_{n,q}[b_{\widehat\imath}]\le\widehat L_{n,q}[b_i]$ for all $i\in I$:
    $\operatorname*{argmin}_{b\in\mathcal B}\widehat L_{n,q}[b]\neq\emptyset$. -/)]
theorem exists_isERM_of_continuous [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]
    (g : V → Z → ℝ) (b : ι → V → Z → ℝ) (S : BlockSample n q V Z)
    (hb : ∀ i j, Continuous fun k => b k (S i).1 ((S i).2 j)) :
    ∃ ihat, IsERM g b S ihat := by
  /-- A continuous real function on a nonempty compact space attains its minimum (extreme
  value theorem); apply it to $i\mapsto\widehat L_{n,q}[b_i]$
  (Lemma \ref{lem:no-emp-risk-continuous}). -/
  obtain ⟨ihat, -, h⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_empRisk g b S hb).continuousOn
  exact ⟨ihat, fun i' => isMinOn_iff.1 h i' (Set.mem_univ i')⟩

end Abstract

/-! ### The Picard classes -/

section Picard

variable {Ω V U Z : Type*} [PseudoMetricSpace V] [MetricSpace U] (P : PicardSystem Ω V U Z)

/-- The value `b_{ω,ℓ}(v, z)` of the Picard model is `(1 - δ^ℓ) / (1 - δ)`-Lipschitz in the
parameter `ω ∈ (Ω_eq, d_Ω)`. -/
@[blueprint "lem:no-picard-value-param-lipschitz"
  (title := /-- The values of the Picard models are Lipschitz in the parameter -/)
  (statement := /-- Under Assumption \ref{ass:contraction}, for every $\ell\in\mathbb N$,
    $v\in U_{0,R}$ and $z\in Q_T$, the function $\omega\mapsto b_{\omega,\ell}(v,z)$ is
    $\frac{1-\delta^\ell}{1-\delta}$-Lipschitz on $(\Omega_{\rm eq},d_\Omega)$; in particular
    it is continuous. -/)]
theorem PicardSystem.lipschitzWith_b_param (ℓ : ℕ) (v : V) (z : Z) :
    LipschitzWith (Real.toNNReal ((1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ))))
      (fun ω : P.Param => P.b (P.toParam.symm ω) ℓ v z) := by
  /-- This is Lemma \ref{lem:no-picard-class-lipschitz}, read in the pseudo-metric space
  $(\Omega_{\rm eq},d_\Omega)$. -/
  exact fun ω ω' => edist_b_le_paramEDist P (P.toParam.symm ω) (P.toParam.symm ω') ℓ v z

/-- **Existence of an exact empirical risk minimizer over the Picard class.** If the parameter
space `(Ω_eq, d_Ω)` is compact and nonempty, then for every target `g` (no boundedness, no
measurability), every depth `ℓ` and every sample there is an exact empirical risk minimizer
over the `ℓ`-step Picard class: the `argmin` of Theorem 5.1 (i) is nonempty. -/
@[blueprint "lem:no-erm-exists-picard"
  (title := /-- Existence of an empirical risk minimizer over the Picard class -/)
  (statement := /-- Suppose that Assumption \ref{ass:contraction} holds and that
    $(\Omega_{\rm eq},d_\Omega)$ is compact and nonempty. Then for every target
    $g:U_{0,R}\times Q_T\to\mathbb R$ (bounded or not, measurable or not), every $\ell$ and
    every sample $\mathcal S_{n,q}^{U_0}$ there is $\widehat\omega\in\Omega_{\rm eq}$ with
    $\widehat L_{n,q}[b_{\widehat\omega,\ell}]\le\widehat L_{n,q}[b_{\omega,\ell}]$ for all
    $\omega\in\Omega_{\rm eq}$, that is
    $\operatorname*{argmin}_{b\in\mathcal B^{\Omega_{\rm eq}}_{\ell}}\widehat L_{n,q}[b]
      \neq\emptyset$. -/)]
theorem exists_isERM_picard [CompactSpace P.Param] [Nonempty Ω] {n q : ℕ} (g : V → Z → ℝ)
    (ℓ : ℕ) (S : BlockSample n q V Z) :
    ∃ ωhat : Ω, IsERM g (fun ω => P.b ω ℓ) S ωhat := by
  /-- By Lemma \ref{lem:no-picard-value-param-lipschitz},
  $\omega\mapsto b_{\omega,\ell}(v,z)$ is continuous on $(\Omega_{\rm eq},d_\Omega)$ for all
  $v$, $z$, so $\omega\mapsto\widehat L_{n,q}[b_{\omega,\ell}]$ is continuous; since
  $(\Omega_{\rm eq},d_\Omega)$ is compact, it attains its minimum
  (Lemma \ref{lem:no-erm-exists-compact}). -/
  have : Nonempty P.Param := ‹Nonempty Ω›
  obtain ⟨ωhat, h⟩ := exists_isERM_of_continuous (ι := P.Param) g
    (fun ω : P.Param => P.b (P.toParam.symm ω) ℓ) S
    (fun i j => (P.lipschitzWith_b_param ℓ _ _).continuous)
  exact ⟨P.toParam.symm ωhat, h⟩

/-- **Existence of an exact empirical risk minimizer over the finite-observation Picard
class.** If `(Ω_eq, d_Ω)` is compact and nonempty and the class `𝓔` of reconstruction maps is
nonempty and compact for the topology of pointwise convergence on the observation space, then
for every target, every depth and every sample there is an exact empirical risk minimizer
`(ω̂, Ê)`: the `argmin` of Theorem 5.1 (ii) is nonempty. -/
@[blueprint "lem:no-erm-exists-picard-obs"
  (title := /-- Existence of an empirical risk minimizer, finite observations -/)
  (statement := /-- Suppose that Assumption \ref{ass:contraction} holds, that
    $(\Omega_{\rm eq},d_\Omega)$ is compact and nonempty, and that the class
    $\mathcal E_m\subset\{E:\mathbb R^m\to U_{0,R}\}$ of reconstruction maps is nonempty and
    compact for the topology of pointwise convergence. Then for every target $g$, every
    $\ell$ and every sample there is
    $(\widehat\omega,\widehat E)\in\Omega_{\rm eq}\times\mathcal E_m$ with
    $\widehat L_{m,n,q}[b_{\widehat\omega,\widehat E,\ell}]
      \le\widehat L_{m,n,q}[b_{\omega,E,\ell}]$ for all $(\omega,E)$, that is
    $\operatorname*{argmin}_{b\in\mathcal B^{\Omega_{\rm eq}}_{m,\ell}}\widehat L_{m,n,q}[b]
      \neq\emptyset$. -/)]
theorem exists_isERM_picard_obs [CompactSpace P.Param] [Nonempty Ω] {A : Type*} {n q : ℕ}
    (obs : V → A) {𝓔 : Set (A → V)} (h𝓔 : IsCompact 𝓔) (h𝓔_ne : 𝓔.Nonempty)
    (g : V → Z → ℝ) (ℓ : ℕ) (S : BlockSample n q V Z) :
    ∃ ihat : Ω × 𝓔, IsERM g (fun i : Ω × 𝓔 => lift obs (P.bObs i.1 i.2.val ℓ)) S ihat := by
  have : Nonempty P.Param := ‹Nonempty Ω›
  have : CompactSpace 𝓔 := isCompact_iff_compactSpace.1 h𝓔
  have : Nonempty 𝓔 := h𝓔_ne.to_subtype
  /-- Step 1. The value $b_{\omega,\ell}(v,z)$ is Lipschitz in $\omega$ for $d_\Omega$
  (Lemma \ref{lem:no-picard-value-param-lipschitz}) and in $v$
  (Lemma \ref{lem:no-picard-init-lipschitz}), uniformly, hence jointly continuous in
  $(\omega,v)$. Since $E\mapsto E(a)$ is continuous for pointwise convergence,
  $(\omega,E)\mapsto b_{\omega,E,\ell}(a,z)=b_{\omega,\ell}(E(a),z)$ is continuous on
  $\Omega_{\rm eq}\times\mathcal E_m$ for all $a$, $z$. -/
  have hcont : ∀ (a : A) (z : Z), Continuous fun i : P.Param × 𝓔 =>
      P.b (P.toParam.symm i.1) ℓ (i.2.val a) z := by
    intro a z
    have h2 : ∀ ω : P.Param, LipschitzWith
        (Real.toNNReal ((1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * (P.CS : ℝ)))
        (fun v => P.b (P.toParam.symm ω) ℓ v z) := by
      intro ω
      refine LipschitzWith.of_dist_le_mul fun v v' => ?_
      rw [Real.dist_eq]
      refine (abs_b_sub_le_init P (P.toParam.symm ω) ℓ v v' z).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg
    have h3 : Continuous (Function.uncurry fun (ω : P.Param) (v : V) =>
        P.b (P.toParam.symm ω) ℓ v z) :=
      (LipschitzWith.uncurry (fun v => P.lipschitzWith_b_param ℓ v z) h2).continuous
    exact h3.comp (continuous_fst.prodMk
      ((continuous_apply a).comp (continuous_subtypeVal.comp continuous_snd)))
  /-- Step 2. The product $\Omega_{\rm eq}\times\mathcal E_m$ is compact and nonempty; apply
  Lemma \ref{lem:no-erm-exists-compact}. -/
  obtain ⟨ihat, h⟩ := exists_isERM_of_continuous (ι := P.Param × 𝓔) g
    (fun i : P.Param × 𝓔 => lift obs (P.bObs (P.toParam.symm i.1) i.2.val ℓ)) S
    (fun i j => hcont _ _)
  exact ⟨(P.toParam.symm ihat.1, ihat.2), h⟩

end Picard

end NeuralOperator
