import LongTime.PicardGrid.Stability
import LongTime.Stat.Dyadic
import NeuralOperator.ToMathlib.BoundedLipschitzNet

/-!
# One-step generalization for Picard models on a grid: finite samples

`cor:picard-risk` of the draft (finite samples) for the Picard-type grid model, in the case of
a finite set of linear parts: with probability at least `1 - ζ` over `n` i.i.d. training
inputs, every model `Φ_{A,ρ}` with `A = (S_τ, 𝓑_τ)` in a finite set `𝓐` of pairs and `ρ` in a
class `𝓡` of reactions that are bounded by `M_f` and `L_f`-Lipschitz on an interval `I` that
contains the stage values satisfies `eq:picard-risk`,

`L[Φ, Π] ≤ 16 c₀ \hat L_n[Φ] +
  (c₀ / n) [B² (log (15 N_A / ζ) + (4 / 3) log 2) + 16 B Q (M_f + 3 L_f |I| log 5)]`,

where `B = 2 B₀`, `N_A = |𝓐|`, `Q = T e^{L_f T}` and `T = M τ`. The constants are exactly those
of the draft.

## Main statements

* `LongTime.exists_finset_picard_net`: the net of the model class. For every `r > 0` there is
  a finite set `N ⊆ 𝓐 × 𝓡` with
  `log |N| ≤ log (15 N_A) + (16 Q / r) (M_f / 3 + L_f |I| log 5)` such that every model
  `Φ_{A,ρ}` of the class is within `r / 4` of a model `Φ_{A,ρ'}`, `(A, ρ') ∈ N`, uniformly on
  the common set.
* `LongTime.cor_picard_risk` (`cor:picard-risk`; its conclusion is the display
  `eq:picard-risk`).
* `LongTime.cor_picard_risk_gridPair`: the same under the entrywise hypotheses `GridPair` on
  the pairs.
* `LongTime.cor_picard_risk_box`: the same on a box that is invariant by `lem:stage-box`,
  where the hypotheses on the stage values and on the outputs hold by that lemma.
* `LongTime.cor_picard_risk_sample`: the bound in the form of `eq:sample`,
  `L[Φ, Π] ≤ C (\hat L_n[Φ] + (1 + log (1 / ζ)) / n)`, with a constant that depends on `M` and
  `τ` through `T = M τ` only and does not depend on `K` and `n`.
* Tools: `picardStage_congr_of_eqOn_stages`, `picardMap_congr_of_eqOn_stages` (the model
  depends on the reaction only through its values at the stages), `measurable_picardStage`,
  `measurable_picardMap`, `measurable_picardMap_clamp`, `picardMap_clamp_eq` (measurability),
  `eq_sample_explicit_of_eqOn` (the one-step population bound of `eq:sample` for maps that
  agree with measurable maps on the common set).

## Encoding and deviations from the draft

* **Model class.** A linear part is a pair `p = (S, B)` of matrices (the draft's generator
  `A` enters the grid model through `S_τ` and `𝓑_τ` only), `𝓐` is a `Finset` of pairs, `𝓡` is
  a set of functions `ℝ → ℝ`, and `M`, `K` are fixed. The model `Φ_{A,ρ}` is
  `picardMap p.1 p.2 ρ M K`, and the class is indexed by `𝓐 × 𝓡`.
* **Finite set of linear parts only.** The second assertion of the corollary for a set of
  generators that is bounded in operator norm is not formalized, and neither is the term of
  `lem:picard-stability` with `‖A - \tilde A‖`. For a finite set, the form `eq:sample` of the
  bound is `cor_picard_risk_sample`.
* **Norm.** The risks are those of the library, in the maximum norm of grid functions. The
  normalized Euclidean norm, which the draft also allows, is not treated here.
* **Hypotheses on the pairs.** `‖S v‖ ≤ ‖v‖` and `‖B v‖ ≤ τ ‖v‖` for all `v`, with `τ ≥ 0`
  (they follow from the draft's `‖S_A(t)‖ ≤ 1`, and from `GridPair`).
* **Common set.** The draft's "common measurable set of full training probability" is a
  measurable set `V` with `P Vᶜ = 0`. On `V`, the stage values `u_i^{(k)}(x)` with `k < K` and
  `i < M` (the points at which the reactions are evaluated) lie in `I = [lo, hi]`, and the
  outputs of the models and of the target have norm at most `B₀`.
* **No measurability of the reactions.** As in the draft, nothing is assumed about a reaction
  outside `I`: it need not be measurable, and then the model map need not be measurable. No
  hypothesis is added for this. On `V` the model coincides with the model whose reaction is
  `ρ ∘ P`, `P` the projection of `ℝ` onto `I`, which is continuous. Since `P(V) = 1`, the
  population risk (a Bochner integral) of the model is the risk of this measurable map, and
  the empirical risks coincide on the event that all inputs lie in `V`. The target map is
  assumed measurable.
* **Hypotheses.** `n ≥ 1` is needed, and `lo ≤ hi` is assumed (on an empty interval the
  bounds `M_f`, `L_f` carry no information, `M_f` may be negative and the bound can fail).
  The draft's `B₀ > 0`, `ζ < 1`, "nonempty classes" and "interval of positive length" are not
  used and are not assumed: `B₀ ≥ 0` follows from `P(V) = 1`, `M_f ≥ 0` follows when `𝓡` is
  nonempty, and the statement is empty when `𝓐` or `𝓡` is empty.
* **Event.** As in `LongTime.thm_dyadic`: a measurable set `E` of samples
  `D : Fin n → ι → ℝ` with `1 - ζ ≤ P^n(E)` such that the bound holds for every `D ∈ E` and
  every model of the class. The model is quantified after the event, so it may depend on the
  sample.
* **Constants.** The nets have `log |N_k| ≤ A₀ + A₁ / r_k` with `A₀ = log (15 N_A)` and
  `A₁ = 16 Q (M_f / 3 + L_f |I| log 5)`. Then `A₀ + log (1 / ζ) = log (15 N_A / ζ)` and
  `3 B A₁ = 16 B Q (M_f + 3 L_f |I| log 5)`: the bound of `LongTime.eq_sample_explicit` is the
  display `eq:picard-risk` of the draft, with no loss.
-/

open MeasureTheory Set
open scoped Matrix NNReal

namespace LongTime

variable {ι : Type*} [Fintype ι]

/-! ### The model depends on the reaction through its values at the stages -/

/-- If two reactions agree on a set that contains the stage values `u_i^{(k)}(x)`, `k < K`,
`i < M`, of the first one, then the two stage arrays agree for `k ≤ K` and `i ≤ M`. -/
@[blueprint "claim:lt-picard-stage-congr-stages"
  (statement := /-- Let $\rho$ and $\widetilde\rho$ agree on a set $I\subseteq\mathbb R$, and
  let $u_0$ be an input such that the stages $u_i^{(k)}$ of the Picard-type model with the
  reaction $\rho$ take values in $I$ for all $k<K$ and $i<M$. Then the stages of the two
  models with the same pair $(S_\tau,\mathcal B_\tau)$ agree:
  $u_i^{(k)}=\widetilde u_i^{(k)}$ for $0\le k\le K$ and $0\le i\le M$. -/)]
theorem picardStage_congr_of_eqOn_stages {S B : Matrix ι ι ℝ} {ρ ρ' : ℝ → ℝ} {I : Set ℝ}
    (hρ : EqOn ρ ρ' I) (u₀ : ι → ℝ) {K M : ℕ}
    (hst : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ u₀ k i x ∈ I) {k i : ℕ} (hk : k ≤ K)
    (hi : i ≤ M) : picardStage S B ρ u₀ k i = picardStage S B ρ' u₀ k i := by
  /-- Induction on $k$ and $i$: the stage $(k+1,i+1)$ is computed from the stages $(k+1,i)$
  and $(k,i)$, and the reaction is evaluated at the values of the stage $(k,i)$, $k<K$,
  $i<M$, which lie in $I$. -/
  induction k generalizing i with
  | zero => exact picardStage_zero_congr S B ρ ρ' u₀ i
  | succ k ihk =>
    induction i with
    | zero => rw [picardStage_zero_right, picardStage_zero_right]
    | succ i ihi =>
      have hk' : k < K := hk
      have hi' : i < M := hi
      have h : (fun x => ρ (picardStage S B ρ u₀ k i x)) =
          fun x => ρ' (picardStage S B ρ' u₀ k i x) := by
        funext x
        rw [← ihk hk'.le hi'.le]
        exact hρ (hst k hk' i hi' x)
      rw [picardStage, picardStage, ihi hi'.le, h]

/-- If two reactions agree on a set that contains the stage values `u_i^{(k)}(x)`, `k < K`,
`i < M`, of the first one, then the two time maps agree at this input. -/
@[blueprint "claim:lt-picard-map-congr-stages"
  (statement := /-- Let $\rho$ and $\widetilde\rho$ agree on a set $I\subseteq\mathbb R$, and
  let $u_0$ be an input such that the stages $u_i^{(k)}$ of the Picard-type model with the
  reaction $\rho$ take values in $I$ for all $k<K$ and $i<M$. Then
  $\Phi_{\rho}(u_0)=\Phi_{\widetilde\rho}(u_0)$ for the two models with the same pair
  $(S_\tau,\mathcal B_\tau)$. -/)]
theorem picardMap_congr_of_eqOn_stages {S B : Matrix ι ι ℝ} {ρ ρ' : ℝ → ℝ} {I : Set ℝ}
    (hρ : EqOn ρ ρ' I) (u₀ : ι → ℝ) {K M : ℕ}
    (hst : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ u₀ k i x ∈ I) :
    picardMap S B ρ M K u₀ = picardMap S B ρ' M K u₀ :=
  picardStage_congr_of_eqOn_stages hρ u₀ hst le_rfl le_rfl

/-! ### Measurability of the model maps -/

/-- For a measurable reaction, every stage of the Picard-type grid model is a measurable
function of the input. -/
@[blueprint "claim:lt-picard-stage-measurable"
  (statement := /-- If $\rho\colon\mathbb R\to\mathbb R$ is Borel measurable, then for all
  $k,i\ge0$ the stage map $u_0\mapsto u_i^{(k)}$ of the Picard-type grid model is Borel
  measurable on the grid functions. -/)]
theorem measurable_picardStage (S B : Matrix ι ι ℝ) {ρ : ℝ → ℝ} (hρ : Measurable ρ) (k i : ℕ) :
    Measurable fun u₀ : ι → ℝ => picardStage S B ρ u₀ k i := by
  /-- Induction on $k$ and $i$: multiplication by a matrix is continuous, and
  $u\mapsto\rho(u(x))$ is measurable for every grid point $x$. -/
  have hmul : ∀ A : Matrix ι ι ℝ, Measurable fun v : ι → ℝ => A *ᵥ v := fun A =>
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  induction k generalizing i with
  | zero =>
    induction i with
    | zero =>
      simp only [picardStage_zero_right]
      exact measurable_id'
    | succ i ih =>
      simp only [picardStage]
      exact (hmul S).comp ih
  | succ k ihk =>
    induction i with
    | zero =>
      simp only [picardStage_zero_right]
      exact measurable_id'
    | succ i ih =>
      have h1 : Measurable fun u₀ : ι → ℝ => fun x => ρ (picardStage S B ρ u₀ k i x) :=
        measurable_pi_iff.2 fun x => hρ.comp ((measurable_pi_apply x).comp (ihk i))
      simp only [picardStage]
      exact ((hmul S).comp ih).add ((hmul B).comp h1)

/-- For a measurable reaction, the time map of the Picard-type grid model is measurable. -/
@[blueprint "claim:lt-picard-map-measurable"
  (statement := /-- If $\rho\colon\mathbb R\to\mathbb R$ is Borel measurable, then the time
  map $\Phi^{\rm P}_{h,M,K,\rho}$ of the Picard-type grid model is Borel measurable on the
  grid functions, for all $M,K\ge0$. -/)]
theorem measurable_picardMap (S B : Matrix ι ι ℝ) {ρ : ℝ → ℝ} (hρ : Measurable ρ) (M K : ℕ) :
    Measurable (picardMap S B ρ M K) :=
  measurable_picardStage S B hρ K M

/-- If the reaction is continuous on `[lo, hi]`, then the model whose reaction is composed with
the projection onto `[lo, hi]` is measurable, whatever the reaction is outside the
interval. -/
@[blueprint "claim:lt-picard-map-clamp-measurable"
  (statement := /-- Let $a\le b$, let $\rho\colon\mathbb R\to\mathbb R$ be continuous on
  $[a,b]$ (nothing is assumed outside the interval) and $P(c)=\max\{a,\min\{b,c\}\}$. Then
  the time map of the Picard-type grid model with the reaction $\rho\circ P$ is Borel
  measurable. -/)]
theorem measurable_picardMap_clamp (S B : Matrix ι ι ℝ) {ρ : ℝ → ℝ} {lo hi : ℝ}
    (hlohi : lo ≤ hi) (hρ : ContinuousOn ρ (Icc lo hi)) (M K : ℕ) :
    Measurable (picardMap S B (fun s => ρ (max lo (min hi s))) M K) := by
  /-- $P$ is continuous with values in $[a,b]$, so $\rho\circ P$ is continuous, hence
  measurable; apply \texttt{claim:lt-picard-map-measurable}. -/
  refine measurable_picardMap S B (Continuous.measurable ?_) M K
  exact hρ.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    fun s => ⟨le_max_left _ _, max_le hlohi (min_le_left _ _)⟩

/-- At an input whose stage values `u_i^{(k)}(x)`, `k < K`, `i < M`, lie in `[lo, hi]`, the
model does not change when its reaction is composed with the projection onto `[lo, hi]`. -/
@[blueprint "claim:lt-picard-map-clamp"
  (statement := /-- Let $P(c)=\max\{a,\min\{b,c\}\}$ and let $u_0$ be an input such that the
  stages $u_i^{(k)}$ of the Picard-type model with the reaction $\rho$ take values in
  $[a,b]$ for all $k<K$ and $i<M$. Then $\Phi_{\rho\circ P}(u_0)=\Phi_\rho(u_0)$. -/)]
theorem picardMap_clamp_eq {S B : Matrix ι ι ℝ} {ρ : ℝ → ℝ} {lo hi : ℝ} (u₀ : ι → ℝ)
    {K M : ℕ} (hst : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ u₀ k i x ∈ Icc lo hi) :
    picardMap S B (fun s => ρ (max lo (min hi s))) M K u₀ = picardMap S B ρ M K u₀ := by
  /-- $\rho\circ P=\rho$ on $[a,b]$; apply \texttt{claim:lt-picard-map-congr-stages}. -/
  refine (picardMap_congr_of_eqOn_stages (I := Icc lo hi) (fun s hs => ?_) u₀ hst).symm
  rw [min_eq_right hs.2, max_eq_right hs.1]

/-! ### The one-step population bound for maps that are measurable on the common set -/

section General

variable {U : Type*}

/-- The one-step population bound `eq_sample_explicit` for a family `Φ θ` of maps that need
not be measurable: it is enough that each `Φ θ` agrees on the common set `V` with a map `Ψ θ`
whose one-step error is measurable. The envelope and covering conditions are those of
`eq_sample_explicit`, on `V`. -/
@[blueprint "lem:lt-sample-explicit-eqon"
  (title := /-- The one-step population bound for maps measurable on the common set -/)
  (statement := /-- Let the model class be a family $\Phi_\theta$, $\theta\in M$, of maps
  that need not be measurable, with a fixed target $\Phi_\ast$, and let $V$ be a measurable
  set of full training probability. Suppose that there are maps $\Psi_\theta$ with
  $\Psi_\theta=\Phi_\theta$ on $V$ such that $e_1(\Psi_\theta;\cdot)$ is measurable for every
  $\theta\in M$. Suppose that the envelope and covering conditions of
  \texttt{lem:lt-sample-explicit} hold for the family $\Phi_\theta$ on $V$:
  $e_1(\Phi_\theta;u)\le B$ for $u\in V$, and for every $k\ge1$ there is a finite subset
  $M_k\subseteq M$ with $\log|M_k|\le A_0+A_1/r_k$, $r_k=B2^{-k}$, such that for every
  $\theta\in M$ some $\vartheta\in M_k$ satisfies
  $|e_1(\Phi_\theta;u)-e_1(\Phi_\vartheta;u)|\le r_k/4$ for $u\in V$. Let $n\ge1$ and
  $u_{0,i}\sim\Pi_{\mathrm{train}}$ be i.i.d. Then for $\zeta>0$, with probability at least
  $1-\zeta$, every $\Phi=\Phi_\theta$, $\theta\in M$, satisfies
  \[
   L[\Phi,\Pi_{\mathrm{train}}]\le16c_0\widehat L_n[\Phi]
   +\frac{c_0}{n}\left[
   B^2\left(A_0+\frac{4}{3}\log2+\log(1/\zeta)\right)+3BA_1\right].
  \]
  Here $L[\Phi_\theta,\Pi_{\mathrm{train}}]$ is the integral of $e_1(\Phi_\theta;\cdot)^2$,
  a function that is equal almost everywhere to the measurable function
  $e_1(\Psi_\theta;\cdot)^2$. -/)]
theorem eq_sample_explicit_of_eqOn [PseudoMetricSpace U] [MeasurableSpace U] {Θ : Type*}
    {n : ℕ} (hn : 0 < n) (P : Measure U) [IsProbabilityMeasure P] (Φstar : U → U)
    (Φ Ψ : Θ → U → U) {V : Set U} (hV : MeasurableSet V) (hPV : P Vᶜ = 0)
    {M : Set Θ} (hΨ : ∀ θ ∈ M, ∀ u ∈ V, Ψ θ u = Φ θ u)
    (hmeas : ∀ θ ∈ M, Measurable fun u => dist (Ψ θ u) (Φstar u)) {B : ℝ}
    (hbound : ∀ θ ∈ M, ∀ u ∈ V, dist (Φ θ u) (Φstar u) ≤ B)
    (net : ℕ → Finset Θ) (hsub : ∀ k, 1 ≤ k → ↑(net k) ⊆ M)
    (hnet : ∀ k, 1 ≤ k → ∀ θ ∈ M, ∃ ϑ ∈ net k, ∀ u ∈ V,
      |dist (Φ θ u) (Φstar u) - dist (Φ ϑ u) (Φstar u)| ≤ dyadicScale B k / 4)
    {A₀ A₁ : ℝ} (hcard : ∀ k, 1 ≤ k → Real.log (net k).card ≤ A₀ + A₁ / dyadicScale B k)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ A : Set (Fin n → U), MeasurableSet A ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => P).real A ∧
      ∀ S ∈ A, ∀ θ ∈ M,
        risk (Φ θ) Φstar P 1 ≤ 16 * c₀ * empRisk (Φ θ) Φstar S +
          c₀ / n * (B ^ 2 * (A₀ + 4 / 3 * Real.log 2 + Real.log (1 / ζ)) + 3 * B * A₁) := by
  /-- Step 1. Apply \texttt{lem:lt-sample-explicit} to the family $\Psi_\theta$: its
  hypotheses are conditions on $V$, where $\Psi_\theta=\Phi_\theta$. This gives an event $A$
  of probability at least $1-\zeta$ on which the bound holds for every $\Psi_\theta$. -/
  obtain ⟨A, hAm, hAP, hA⟩ := eq_sample_explicit hn P Φstar Ψ hV hPV hmeas
    (fun θ hθ u hu => by rw [hΨ θ hθ u hu]; exact hbound θ hθ u hu) net hsub
    (fun k hk θ hθ => by
      obtain ⟨ϑ, hϑ, h⟩ := hnet k hk θ hθ
      refine ⟨ϑ, hϑ, fun u hu => ?_⟩
      rw [hΨ θ hθ u hu, hΨ ϑ (hsub k hk hϑ) u hu]
      exact h u hu) hcard hζ
  /-- Step 2. Let $W$ be the event that every input lies in $V$. It is measurable and its
  complement, the union over $i$ of the events $\{u_{0,i}\notin V\}$ of probability
  $\Pi(V^c)=0$, is a null set. So $A\cap W$ is measurable and has the probability of $A$. -/
  set W : Set (Fin n → U) := ⋂ i, Function.eval i ⁻¹' V with hW
  have hWm : MeasurableSet W := MeasurableSet.iInter fun i => measurable_pi_apply i hV
  have hW0 : (Measure.pi fun _ : Fin n => P) Wᶜ = 0 := by
    rw [hW, compl_iInter]
    refine measure_iUnion_null fun i => ?_
    rw [← preimage_compl, (measurePreserving_eval (fun _ : Fin n => P) i).measure_preimage
      hV.compl.nullMeasurableSet]
    exact hPV
  refine ⟨A ∩ W, hAm.inter hWm, ?_, fun S hS θ hθ => ?_⟩
  · rwa [measureReal_def, measure_inter_conull hW0, ← measureReal_def]
  · /-- Step 3. On $A\cap W$: $L[\Phi_\theta,\Pi]=L[\Psi_\theta,\Pi]$ because
    $\Phi_\theta=\Psi_\theta$ almost everywhere, and
    $\widehat L_n[\Phi_\theta]=\widehat L_n[\Psi_\theta]$ because every input lies in $V$. -/
    have haeV : ∀ᵐ u ∂P, u ∈ V := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hPV] with u hu
      exact not_notMem.1 hu
    have h1 : risk (Φ θ) Φstar P 1 = risk (Ψ θ) Φstar P 1 := by
      rw [risk, risk]
      refine integral_congr_ae ?_
      filter_upwards [haeV] with u hu
      simp only [rolloutError, Function.iterate_one, hΨ θ hθ u hu]
    have h2 : empRisk (Φ θ) Φstar S = empRisk (Ψ θ) Φstar S := by
      rw [empRisk, empRisk]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [rolloutError, Function.iterate_one, hΨ θ hθ (S i) (mem_iInter.1 hS.2 i)]
    rw [h1, h2]
    exact hA S hS.1 θ hθ

end General

/-! ### The net of the model class -/

/-- **The net of the class of Picard models with a finite set of linear parts.** Let `𝓐` be a
finite set of pairs `(S, B)` with `‖S v‖ ≤ ‖v‖` and `‖B v‖ ≤ τ ‖v‖`, and `𝓡` a set of reactions
that are bounded by `Mf` and `Lf`-Lipschitz on `[lo, hi]`, such that the stage values of all
models of the class lie in `[lo, hi]` for the inputs of a set `V`. Then for every `r > 0`
there is a finite set `N ⊆ 𝓐 × 𝓡` of models with
`log |N| ≤ log (15 |𝓐|) + (16 Q / r) (Mf / 3 + Lf (hi - lo) log 5)`, `Q = M τ e^{Lf M τ}`, such
that every model `(p, ρ)` of the class is within `r / 4` of a model `(p, ρ') ∈ N`, uniformly
on `V`. -/
@[blueprint "lem:lt-picard-cover"
  (title := /-- The net of the class of Picard models on a grid -/)
  (statement := /-- Let $\tau\ge0$ and let $\mathcal A_{\rm mod}$ be a finite set of pairs
  $A=(S_\tau,\mathcal B_\tau)$ with $\|S_\tau v\|_\infty\le\|v\|_\infty$ and
  $\|\mathcal B_\tau v\|_\infty\le\tau\|v\|_\infty$ for all grid functions $v$. Let $a\le b$,
  $M_f\ge0$, and let $\mathcal R$ be a set of reactions with $|\rho(s)|\le M_f$ for
  $s\in I=[a,b]$ and $\operatorname{Lip}_{I}(\rho)\le L_f$. Let $V$ be a set of inputs such
  that for every $u_0\in V$ and every model of the class the stage values $u_i^{(k)}(x)$,
  $k<K$, $i<M$, lie in $I$. Put $T=M\tau$, $Q=Te^{L_fT}$ and $N_A=|\mathcal A_{\rm mod}|$.
  Then for every $r>0$ there is a finite set $N\subseteq\mathcal A_{\rm mod}\times\mathcal R$
  with
  \[
   \log|N|\le\log(15N_A)+\frac{16Q}{r}\Big(\frac{M_f}{3}+L_f(b-a)\log5\Big)
  \]
  (with $\log0=0$ if a class is empty) such that for every $A\in\mathcal A_{\rm mod}$ and
  $\rho\in\mathcal R$ there is $\rho'$ with $(A,\rho')\in N$ and
  \[
   \|\Phi_{A,\rho}(u_0)-\Phi_{A,\rho'}(u_0)\|_\infty\le\frac r4
   \qquad\text{for all }u_0\in V .
  \]
  This is the $r_k/4$-net in the proof of \texttt{cor:picard-risk}, with $\xi=r/(4Q)$. -/)]
theorem exists_finset_picard_net (𝓐 : Finset (Matrix ι ι ℝ × Matrix ι ι ℝ))
    {𝓡 : Set (ℝ → ℝ)} {V : Set (ι → ℝ)} {M K : ℕ} {τ lo hi Mf r : ℝ} {Lf : ℝ≥0}
    (hτ : 0 ≤ τ) (hlohi : lo ≤ hi) (hMf : 0 ≤ Mf) (hr : 0 < r)
    (hS : ∀ p ∈ 𝓐, ∀ v : ι → ℝ, ‖p.1 *ᵥ v‖ ≤ ‖v‖)
    (hB : ∀ p ∈ 𝓐, ∀ v : ι → ℝ, ‖p.2 *ᵥ v‖ ≤ τ * ‖v‖)
    (hbound : ∀ ρ ∈ 𝓡, ∀ s ∈ Icc lo hi, |ρ s| ≤ Mf)
    (hlip : ∀ ρ ∈ 𝓡, LipschitzOnWith Lf ρ (Icc lo hi))
    (hstage : ∀ p ∈ 𝓐, ∀ ρ ∈ 𝓡, ∀ u₀ ∈ V, ∀ k < K, ∀ i < M, ∀ x,
      picardStage p.1 p.2 ρ u₀ k i x ∈ Icc lo hi) :
    ∃ N : Finset ((Matrix ι ι ℝ × Matrix ι ι ℝ) × (ℝ → ℝ)),
      (↑N : Set ((Matrix ι ι ℝ × Matrix ι ι ℝ) × (ℝ → ℝ))) ⊆
        (↑𝓐 : Set (Matrix ι ι ℝ × Matrix ι ι ℝ)) ×ˢ 𝓡 ∧
      Real.log N.card ≤ Real.log (15 * 𝓐.card) +
        16 * (M * τ * Real.exp (Lf * (M * τ))) / r *
          (Mf / 3 + Lf * (hi - lo) * Real.log 5) ∧
      ∀ p ∈ 𝓐, ∀ ρ ∈ 𝓡, ∃ ρ' : ℝ → ℝ, (p, ρ') ∈ N ∧ ∀ u₀ ∈ V,
        ‖picardMap p.1 p.2 ρ M K u₀ - picardMap p.1 p.2 ρ' M K u₀‖ ≤ r / 4 := by
  /-- Step 1. By \texttt{lem:tm-bounded-lipschitz-net-scale} there are $\varepsilon\ge0$ with
  $Q\varepsilon\le r/4$ and a finite set $N_{\mathcal R}\subseteq\mathcal R$ with
  $\log|N_{\mathcal R}|\le\log15+(16Q/r)(M_f/3+L_f(b-a)\log5)$ such that every
  $\rho\in\mathcal R$ is within $\varepsilon$ of some $\rho'\in N_{\mathcal R}$ on $I$ (for
  $Q>0$, $\varepsilon=\xi=r/(4Q)$). Take $N=\mathcal A_{\rm mod}\times N_{\mathcal R}$. -/
  have hQ : 0 ≤ M * τ * Real.exp (Lf * (M * τ)) := by positivity
  obtain ⟨ε, hε0, hQε, N, hN𝓡, hNcard, hNnet⟩ :=
    BoundedLipschitzNet.exists_finset_net_of_scale hlohi hMf hr hQ hbound hlip
  refine ⟨𝓐 ×ˢ N, fun θ hθ => ?_, ?_, fun p hp ρ hρ => ?_⟩
  · rw [Finset.mem_coe, Finset.mem_product] at hθ
    exact ⟨hθ.1, hN𝓡 hθ.2⟩
  · /-- Step 2. $|N|=N_A|N_{\mathcal R}|$, so
    $\log|N|=\log N_A+\log|N_{\mathcal R}|$ and $\log N_A+\log15=\log(15N_A)$: the union over
    the $N_A$ linear parts adds $\log N_A$. If one of the two sets is empty, $\log|N|=0$ and
    the right-hand side is nonnegative. -/
    have hX : 0 ≤ 16 * (M * τ * Real.exp (Lf * (M * τ))) / r *
        (Mf / 3 + Lf * (hi - lo) * Real.log 5) := by
      have h1 : 0 ≤ hi - lo := sub_nonneg.2 hlohi
      have h2 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
      positivity
    have h15 : 0 ≤ Real.log (15 * 𝓐.card) := by
      exact_mod_cast Real.log_natCast_nonneg (15 * 𝓐.card)
    rw [Finset.card_product, Nat.cast_mul]
    rcases Nat.eq_zero_or_pos 𝓐.card with hA0 | hApos
    · rw [hA0, Nat.cast_zero, zero_mul, mul_zero, Real.log_zero, zero_add]
      exact hX
    rcases Nat.eq_zero_or_pos N.card with hN0 | hNpos
    · rw [hN0, Nat.cast_zero, mul_zero, Real.log_zero]
      exact add_nonneg h15 hX
    have hA' : (0 : ℝ) < 𝓐.card := by exact_mod_cast hApos
    have hN' : (0 : ℝ) < N.card := by exact_mod_cast hNpos
    rw [Real.log_mul hA'.ne' hN'.ne', Real.log_mul (by norm_num) hA'.ne']
    linarith
  · /-- Step 3. For $(A,\rho)$ choose $\rho'\in N_{\mathcal R}$ within $\varepsilon$ of
    $\rho$ on $I$. The two models have the same linear part and both have their stage values
    in $I$ on $V$, so \texttt{claim:lt-picard-stability-reaction} gives
    $\|\Phi_{A,\rho}(u_0)-\Phi_{A,\rho'}(u_0)\|_\infty\le Q\varepsilon\le r/4$ for
    $u_0\in V$. -/
    obtain ⟨ρ', hρ'N, hρ'⟩ := hNnet ρ hρ
    refine ⟨ρ', Finset.mem_product.2 ⟨hp, hρ'N⟩, fun u₀ hu₀ => ?_⟩
    exact (picardMap_sub_le_of_reaction (hS p hp) (hB p hp) hτ hε0 (hlip ρ hρ) hρ' u₀
      (hstage p hp ρ hρ u₀ hu₀) (hstage p hp ρ' (hN𝓡 hρ'N) u₀ hu₀)).trans hQε

/-! ### The finite-sample corollary -/

/-- `cor:picard-risk` of the draft (finite samples), for the Picard-type grid model in the
maximum norm and a finite set `𝓐` of linear parts.

Let `𝓐` be a finite set of pairs `(S, B)` with `‖S v‖ ≤ ‖v‖` and `‖B v‖ ≤ τ ‖v‖` (`τ ≥ 0`), and
`𝓡` a set of reactions that are bounded by `Mf` and `Lf`-Lipschitz on `[lo, hi]`. Let `V` be a
measurable set of probability one on which the stage values of all models of the class lie
in `[lo, hi]` and the outputs of the models and of the measurable target `Φstar` have norm at
most `B₀`. For `n ≥ 1` i.i.d. inputs and `ζ > 0` there is a measurable event of samples of
probability at least `1 - ζ` on which every model `Φ = picardMap p.1 p.2 ρ M K`, `p ∈ 𝓐`,
`ρ ∈ 𝓡`, satisfies `eq:picard-risk`:
`L[Φ, P] ≤ 16 c₀ \hat L_n[Φ] +
  (c₀ / n) [B² (log (15 |𝓐| / ζ) + (4 / 3) log 2) + 16 B Q (Mf + 3 Lf (hi - lo) log 5)]`
with `B = 2 B₀` and `Q = M τ e^{Lf M τ}`. The reactions need not be measurable. -/
@[blueprint "cor:picard-risk"
  (title := /-- Finite samples -/)
  (statement := /-- Let $u_{0,i}\sim\Pi_{\rm train}$ be i.i.d., $B=2B_0$ and $0<\zeta<1$.
  If $N_A=|\mathcal A_{\rm mod}|<\infty$, then with probability at least $1-\zeta$, every
  $\Phi=\Phi_{A,\rho}$ in the class satisfies
  \[
   L[\Phi,\Pi_{\mathrm{train}}]\le16c_0\widehat L_n[\Phi]
   +\frac{c_0}{n}\left[
   B^2\left(\log(15N_A/\zeta)+\frac{4}{3}\log2\right)
   +16BQ\left(M_f+3L_f|I_{\rm int}|\log5\right)\right].
  \]

  \emph{Formalization.} The model $\Phi_{A,\rho}$ is the Picard-type grid model
  (\texttt{def:fno-picard}) with the linear part $A=(S_\tau,\mathcal B_\tau)$, with $M$
  internal steps and $K$ Picard iterations, in the maximum norm. Fix $M,K\ge0$, $\tau\ge0$,
  a finite set $\mathcal A_{\rm mod}$ of pairs with
  $\|S_\tau v\|_\infty\le\|v\|_\infty$ and
  $\|\mathcal B_\tau v\|_\infty\le\tau\|v\|_\infty$ for all grid functions $v$, an interval
  $I_{\rm int}=[a,b]$ with $a\le b$, and a set $\mathcal R$ of reactions
  $\rho\colon\mathbb R\to\mathbb R$ with $|\rho(s)|\le M_f$ for $s\in I_{\rm int}$ and
  $\operatorname{Lip}_{I_{\rm int}}(\rho)\le L_f$; nothing is assumed about $\rho$ outside
  $I_{\rm int}$, and $\rho$ need not be measurable. Let $\Pi_{\rm train}$ be a probability
  measure on the grid functions, $\Phi_\ast$ a measurable target map, and $V$ a measurable
  set with $\Pi_{\rm train}(V)=1$ such that for all $u_0\in V$, $A\in\mathcal A_{\rm mod}$
  and $\rho\in\mathcal R$: the stage values $u_i^{(k)}(x)$ with $k<K$ and $i<M$ lie in
  $I_{\rm int}$, $\|\Phi_{A,\rho}(u_0)\|_\infty\le B_0$ and
  $\|\Phi_\ast(u_0)\|_\infty\le B_0$. Let $n\ge1$ and $\zeta>0$. Then there is a measurable
  set $E$ of samples $(u_{0,1},\dots,u_{0,n})$ with
  $\Pi_{\rm train}^{\otimes n}(E)\ge1-\zeta$ such that for every sample in $E$ and all
  $A\in\mathcal A_{\rm mod}$, $\rho\in\mathcal R$ the displayed bound holds for
  $\Phi=\Phi_{A,\rho}$, with $B=2B_0$, $N_A=|\mathcal A_{\rm mod}|$,
  $|I_{\rm int}|=b-a$, $Q=Te^{L_fT}$ and $T=M\tau$. The event depends on the inputs only;
  the model is quantified after the event and may depend on the sample. The hypotheses
  $B_0>0$, $\zeta<1$, $a<b$ and that the classes are nonempty are not needed. -/)]
theorem cor_picard_risk {n : ℕ} (hn : 0 < n) (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (Φstar : (ι → ℝ) → (ι → ℝ)) (hΦstar : Measurable Φstar)
    {V : Set (ι → ℝ)} (hV : MeasurableSet V) (hPV : P Vᶜ = 0)
    (𝓐 : Finset (Matrix ι ι ℝ × Matrix ι ι ℝ)) (𝓡 : Set (ℝ → ℝ))
    {M K : ℕ} {τ lo hi Mf B₀ : ℝ} {Lf : ℝ≥0} (hτ : 0 ≤ τ) (hlohi : lo ≤ hi)
    (hS : ∀ p ∈ 𝓐, ∀ v : ι → ℝ, ‖p.1 *ᵥ v‖ ≤ ‖v‖)
    (hB : ∀ p ∈ 𝓐, ∀ v : ι → ℝ, ‖p.2 *ᵥ v‖ ≤ τ * ‖v‖)
    (hbound : ∀ ρ ∈ 𝓡, ∀ s ∈ Icc lo hi, |ρ s| ≤ Mf)
    (hlip : ∀ ρ ∈ 𝓡, LipschitzOnWith Lf ρ (Icc lo hi))
    (hstage : ∀ p ∈ 𝓐, ∀ ρ ∈ 𝓡, ∀ u₀ ∈ V, ∀ k < K, ∀ i < M, ∀ x,
      picardStage p.1 p.2 ρ u₀ k i x ∈ Icc lo hi)
    (hout : ∀ p ∈ 𝓐, ∀ ρ ∈ 𝓡, ∀ u₀ ∈ V, ‖picardMap p.1 p.2 ρ M K u₀‖ ≤ B₀)
    (hstar : ∀ u₀ ∈ V, ‖Φstar u₀‖ ≤ B₀) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ E : Set (Fin n → ι → ℝ), MeasurableSet E ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => P).real E ∧
      ∀ D ∈ E, ∀ p ∈ 𝓐, ∀ ρ ∈ 𝓡,
        risk (picardMap p.1 p.2 ρ M K) Φstar P 1 ≤
          16 * c₀ * empRisk (picardMap p.1 p.2 ρ M K) Φstar D +
            c₀ / n * ((2 * B₀) ^ 2 * (Real.log (15 * 𝓐.card / ζ) + 4 / 3 * Real.log 2) +
              16 * (2 * B₀) * (M * τ * Real.exp (Lf * (M * τ))) *
                (Mf + 3 * Lf * (hi - lo) * Real.log 5)) := by
  /-- Step 0. If $\mathcal R$ or $\mathcal A_{\rm mod}$ is empty there is nothing to prove:
  take the whole sample space. Let both be nonempty. -/
  have htriv : (1 : ℝ) - ζ ≤ (Measure.pi fun _ : Fin n => P).real univ := by
    rw [probReal_univ]
    linarith
  rcases 𝓡.eq_empty_or_nonempty with rfl | ⟨ρ₀, hρ₀⟩
  · exact ⟨univ, MeasurableSet.univ, htriv, fun D _ p _ ρ hρ => absurd hρ (notMem_empty ρ)⟩
  rcases 𝓐.eq_empty_or_nonempty with rfl | h𝓐
  · exact ⟨univ, MeasurableSet.univ, htriv, fun D _ p hp => absurd hp (Finset.notMem_empty p)⟩
  /-- Step 1. $M_f\ge|\rho_0(a)|\ge0$ for some $\rho_0\in\mathcal R$. The common set $V$ has
  probability one, so it contains a point $v_0$, and $B_0\ge\|\Phi_\ast(v_0)\|\ge0$. On $V$,
  $e_1(\Phi_{A,\rho};u)\le\|\Phi_{A,\rho}(u)\|+\|\Phi_\ast(u)\|\le2B_0=B$. -/
  have hMf : 0 ≤ Mf := (abs_nonneg _).trans (hbound ρ₀ hρ₀ lo (left_mem_Icc.2 hlohi))
  have hVne : V.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, compl_empty, measure_univ] at hPV
    exact one_ne_zero hPV
  obtain ⟨v₀, hv₀⟩ := hVne
  have hB₀ : 0 ≤ B₀ := (norm_nonneg _).trans (hstar v₀ hv₀)
  have hdist : ∀ p ∈ 𝓐, ∀ ρ ∈ 𝓡, ∀ u ∈ V,
      dist (picardMap p.1 p.2 ρ M K u) (Φstar u) ≤ 2 * B₀ := fun p hp ρ hρ u hu => by
    have h1 := dist_le_norm_add_norm (picardMap p.1 p.2 ρ M K u) (Φstar u)
    have h2 := hout p hp ρ hρ u hu
    have h3 := hstar u hu
    linarith
  rcases hB₀.eq_or_lt with rfl | hB₀pos
  · /-- Step 2. If $B_0=0$, then $e_1(\Phi_{A,\rho};\cdot)=0$ on $V$, hence almost
    everywhere, so $L[\Phi_{A,\rho},\Pi_{\rm train}]=0$, and the right-hand side is
    $16c_0\widehat L_n[\Phi_{A,\rho}]\ge0$: the bound holds for every sample. -/
    refine ⟨univ, MeasurableSet.univ, htriv, fun D _ p hp ρ hρ => ?_⟩
    have haeV : ∀ᵐ u ∂P, u ∈ V := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hPV] with u hu
      exact not_notMem.1 hu
    have h0 : risk (picardMap p.1 p.2 ρ M K) Φstar P 1 = 0 := by
      rw [risk]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [haeV] with u hu
      have h1 : dist (picardMap p.1 p.2 ρ M K u) (Φstar u) = 0 :=
        le_antisymm (by simpa using hdist p hp ρ hρ u hu) dist_nonneg
      simp [rolloutError, h1]
    have h1 : 0 ≤ empRisk (picardMap p.1 p.2 ρ M K) Φstar D := by
      rw [empRisk]
      positivity
    have h2 := c₀_pos
    rw [h0]
    simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    positivity
  /-- Step 3. Let $B_0>0$ and $r_k=B2^{-k}>0$. By \texttt{lem:lt-picard-cover} with $r=r_k$
  there are finite sets $N_k\subseteq\mathcal A_{\rm mod}\times\mathcal R$ with
  $\log|N_k|\le A_0+A_1/r_k$, where $A_0=\log(15N_A)$ and
  $A_1=16Q(M_f/3+L_f|I_{\rm int}|\log5)$, such that every model of the class is within
  $r_k/4$ of a model of $N_k$ on $V$. -/
  set Q : ℝ := M * τ * Real.exp (Lf * (M * τ)) with hQ
  have hr : ∀ k : ℕ, 0 < dyadicScale (2 * B₀) k := fun k => by
    rw [dyadicScale]
    positivity
  choose net hnetsub hnetcard hnetcov using fun k : ℕ =>
    exists_finset_picard_net 𝓐 hτ hlohi hMf (hr k) hS hB hbound hlip hstage
  /-- Step 4. Apply \texttt{lem:lt-sample-explicit-eqon} to the family
  $\Phi_{A,\rho}$, $(A,\rho)\in\mathcal A_{\rm mod}\times\mathcal R$, with the envelope $B$
  and the nets $N_k$. The measurable versions are the models $\Psi_{A,\rho}$ with the
  reaction $\rho\circ P$, $P$ the projection onto $I_{\rm int}$: they are measurable
  (\texttt{claim:lt-picard-map-clamp-measurable}, since $\rho$ is continuous on
  $I_{\rm int}$) and agree with $\Phi_{A,\rho}$ on $V$
  (\texttt{claim:lt-picard-map-clamp}). The target cancels in the covering condition:
  $|e_1(\Phi;u)-e_1(\Phi';u)|\le\|\Phi(u)-\Phi'(u)\|_\infty\le r_k/4$. -/
  obtain ⟨A, hAm, hAP, hA⟩ := eq_sample_explicit_of_eqOn hn P Φstar
    (fun θ : (Matrix ι ι ℝ × Matrix ι ι ℝ) × (ℝ → ℝ) => picardMap θ.1.1 θ.1.2 θ.2 M K)
    (fun θ => picardMap θ.1.1 θ.1.2 (fun s => θ.2 (max lo (min hi s))) M K) hV hPV
    (M := (↑𝓐 : Set (Matrix ι ι ℝ × Matrix ι ι ℝ)) ×ˢ 𝓡) (B := 2 * B₀)
    (fun θ hθ u hu => picardMap_clamp_eq u (hstage θ.1 hθ.1 θ.2 hθ.2 u hu))
    (fun θ hθ => (measurable_picardMap_clamp θ.1.1 θ.1.2 hlohi
      (hlip θ.2 hθ.2).continuousOn M K).dist hΦstar)
    (fun θ hθ u hu => hdist θ.1 hθ.1 θ.2 hθ.2 u hu) net (fun k _ => hnetsub k)
    (fun k _ θ hθ => by
      obtain ⟨ρ', hρ'N, hρ'⟩ := hnetcov k θ.1 hθ.1 θ.2 hθ.2
      refine ⟨(θ.1, ρ'), hρ'N, fun u hu => ?_⟩
      refine (abs_dist_sub_le _ _ _).trans ?_
      rw [dist_eq_norm]
      exact hρ' u hu)
    (A₀ := Real.log (15 * 𝓐.card))
    (A₁ := 16 * Q * (Mf / 3 + Lf * (hi - lo) * Real.log 5))
    (fun k _ => (hnetcard k).trans (le_of_eq (by ring))) hζ
  /-- Step 5. On the event of Step 4 the bound of \texttt{lem:lt-sample-explicit} holds with
  these $B$, $A_0$, $A_1$. It is the displayed bound:
  $A_0+\log(1/\zeta)=\log(15N_A/\zeta)$ and
  $3BA_1=16BQ(M_f+3L_f|I_{\rm int}|\log5)$. -/
  refine ⟨A, hAm, hAP, fun D hD p hp ρ hρ => ?_⟩
  have hcard : (0 : ℝ) < 𝓐.card := by exact_mod_cast h𝓐.card_pos
  have hlog : Real.log (15 * 𝓐.card / ζ) = Real.log (15 * 𝓐.card) + Real.log (1 / ζ) := by
    rw [one_div, Real.log_inv, Real.log_div (by positivity) hζ.ne']
    ring
  refine (hA D hD (p, ρ) ⟨hp, hρ⟩).trans (le_of_eq ?_)
  rw [hlog]
  ring

/-- `cor:picard-risk` (finite samples) under the entrywise hypotheses `GridPair` on the pairs
of the finite set `𝓐`: nonnegative entries, `S 𝟏 = 𝟏` and `B 𝟏 = τ 𝟏`. -/
@[blueprint "lem:lt-picard-risk-grid-pair"
  (title := /-- Finite samples, under the entrywise hypotheses -/)
  (statement := /-- In the formalized form of \texttt{cor:picard-risk}, let every pair
  $(S_\tau,\mathcal B_\tau)\in\mathcal A_{\rm mod}$ satisfy \texttt{def:lt-grid-pair} with
  the step $\tau\ge0$ (and any comparison constant): $S_\tau,\mathcal B_\tau\ge0$ entrywise,
  $S_\tau\mathbf 1=\mathbf 1$ and $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$, in place of the
  two bounds in the maximum norm. Under the other hypotheses of \texttt{cor:picard-risk},
  there is a measurable set of samples of probability at least $1-\zeta$ on which every
  $\Phi=\Phi_{A,\rho}$, $A\in\mathcal A_{\rm mod}$, $\rho\in\mathcal R$, satisfies
  \[
   L[\Phi,\Pi_{\mathrm{train}}]\le16c_0\widehat L_n[\Phi]
   +\frac{c_0}{n}\left[
   B^2\left(\log(15N_A/\zeta)+\frac{4}{3}\log2\right)
   +16BQ\left(M_f+3L_f|I_{\rm int}|\log5\right)\right].
  \]
  -/)]
theorem cor_picard_risk_gridPair {n : ℕ} (hn : 0 < n) (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] (Φstar : (ι → ℝ) → (ι → ℝ)) (hΦstar : Measurable Φstar)
    {V : Set (ι → ℝ)} (hV : MeasurableSet V) (hPV : P Vᶜ = 0)
    (𝓐 : Finset (Matrix ι ι ℝ × Matrix ι ι ℝ)) (𝓡 : Set (ℝ → ℝ))
    {M K : ℕ} {τ lo hi Mf B₀ : ℝ} {Lf : ℝ≥0} (hτ : 0 ≤ τ) (hlohi : lo ≤ hi)
    (hpair : ∀ p ∈ 𝓐, ∃ γ : ℝ, GridPair p.1 p.2 τ γ)
    (hbound : ∀ ρ ∈ 𝓡, ∀ s ∈ Icc lo hi, |ρ s| ≤ Mf)
    (hlip : ∀ ρ ∈ 𝓡, LipschitzOnWith Lf ρ (Icc lo hi))
    (hstage : ∀ p ∈ 𝓐, ∀ ρ ∈ 𝓡, ∀ u₀ ∈ V, ∀ k < K, ∀ i < M, ∀ x,
      picardStage p.1 p.2 ρ u₀ k i x ∈ Icc lo hi)
    (hout : ∀ p ∈ 𝓐, ∀ ρ ∈ 𝓡, ∀ u₀ ∈ V, ‖picardMap p.1 p.2 ρ M K u₀‖ ≤ B₀)
    (hstar : ∀ u₀ ∈ V, ‖Φstar u₀‖ ≤ B₀) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ E : Set (Fin n → ι → ℝ), MeasurableSet E ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => P).real E ∧
      ∀ D ∈ E, ∀ p ∈ 𝓐, ∀ ρ ∈ 𝓡,
        risk (picardMap p.1 p.2 ρ M K) Φstar P 1 ≤
          16 * c₀ * empRisk (picardMap p.1 p.2 ρ M K) Φstar D +
            c₀ / n * ((2 * B₀) ^ 2 * (Real.log (15 * 𝓐.card / ζ) + 4 / 3 * Real.log 2) +
              16 * (2 * B₀) * (M * τ * Real.exp (Lf * (M * τ))) *
                (Mf + 3 * Lf * (hi - lo) * Real.log 5)) :=
  cor_picard_risk hn P Φstar hΦstar hV hPV 𝓐 𝓡 hτ hlohi
    (fun p hp v => ((hpair p hp).choose_spec.norm_mulVec_le v).1)
    (fun p hp v => ((hpair p hp).choose_spec.norm_mulVec_le v).2)
    hbound hlip hstage hout hstar hζ

/-- `cor:picard-risk` (finite samples) on a box that is invariant by `lem:stage-box`: if the
pairs of `𝓐` satisfy `GridPair` and the matrix test `2 M Lf B ≤ S`, the reactions of `𝓡` point
inward at the endpoints of `[a, b]`, and the training law is carried by the box
`{a 𝟏 ≤ u ≤ b 𝟏}`, then the hypotheses on the stage values and on the outputs of the models
hold by that lemma, and the bound holds with `B₀ ≥ max {|a|, |b|}`. -/
@[blueprint "lem:lt-picard-risk-box"
  (title := /-- Finite samples, on an invariant box -/)
  (statement := /-- Let $a\le b$, $\tau\ge0$, and let $\mathcal A_{\rm mod}$ be a finite
  set of pairs $(S_\tau,\mathcal B_\tau)$ that satisfy \texttt{def:lt-grid-pair} with the
  step $\tau$ and the matrix test $2ML_f\mathcal B_\tau\le S_\tau$ entrywise. Let
  $\mathcal R$ be a set of reactions with $\rho(a)\ge0\ge\rho(b)$, $|\rho(s)|\le M_f$ for
  $s\in[a,b]$ and $\operatorname{Lip}_{[a,b]}(\rho)\le L_f$. Let $\Pi_{\rm train}$ be a
  probability measure on the grid functions with
  $\Pi_{\rm train}\{a\mathbf 1\le u_0\le b\mathbf 1\}=1$, and let $\Phi_\ast$ be a
  measurable target map with $\|\Phi_\ast(u_0)\|_\infty\le B_0$ on this box, where
  $B_0\ge\max\{|a|,|b|\}$. Let $n\ge1$ and $\zeta>0$. Then there is a measurable set of
  samples of probability at least $1-\zeta$ on which every $\Phi=\Phi_{A,\rho}$,
  $A\in\mathcal A_{\rm mod}$, $\rho\in\mathcal R$, satisfies
  \[
   L[\Phi,\Pi_{\mathrm{train}}]\le16c_0\widehat L_n[\Phi]
   +\frac{c_0}{n}\left[
   B^2\left(\log(15N_A/\zeta)+\frac{4}{3}\log2\right)
   +16BQ\left(M_f+3L_f(b-a)\log5\right)\right],
  \]
  with $B=2B_0$, $N_A=|\mathcal A_{\rm mod}|$, $Q=Te^{L_fT}$ and $T=M\tau$. No hypothesis
  on the stage values or on the outputs of the models is needed: by \texttt{lem:stage-box}
  all stages of an input in the box lie in the box. -/)]
theorem cor_picard_risk_box {n : ℕ} (hn : 0 < n) (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] (Φstar : (ι → ℝ) → (ι → ℝ)) (hΦstar : Measurable Φstar)
    (𝓐 : Finset (Matrix ι ι ℝ × Matrix ι ι ℝ)) (𝓡 : Set (ℝ → ℝ))
    {M K : ℕ} {τ a b Mf B₀ : ℝ} {Lf : ℝ≥0} (hτ : 0 ≤ τ) (hab : a ≤ b)
    (hPbox : P (Icc (fun _ : ι => a) (fun _ => b))ᶜ = 0)
    (hpair : ∀ p ∈ 𝓐, ∃ γ : ℝ, GridPair p.1 p.2 τ γ)
    (hdom : ∀ p ∈ 𝓐, ∀ x y, 2 * (M : ℝ) * Lf * p.2 x y ≤ p.1 x y)
    (hρa : ∀ ρ ∈ 𝓡, 0 ≤ ρ a) (hρb : ∀ ρ ∈ 𝓡, ρ b ≤ 0)
    (hbound : ∀ ρ ∈ 𝓡, ∀ s ∈ Icc a b, |ρ s| ≤ Mf)
    (hlip : ∀ ρ ∈ 𝓡, LipschitzOnWith Lf ρ (Icc a b))
    (haB₀ : |a| ≤ B₀) (hbB₀ : |b| ≤ B₀)
    (hstar : ∀ u₀ ∈ Icc (fun _ : ι => a) (fun _ => b), ‖Φstar u₀‖ ≤ B₀)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ E : Set (Fin n → ι → ℝ), MeasurableSet E ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => P).real E ∧
      ∀ D ∈ E, ∀ p ∈ 𝓐, ∀ ρ ∈ 𝓡,
        risk (picardMap p.1 p.2 ρ M K) Φstar P 1 ≤
          16 * c₀ * empRisk (picardMap p.1 p.2 ρ M K) Φstar D +
            c₀ / n * ((2 * B₀) ^ 2 * (Real.log (15 * 𝓐.card / ζ) + 4 / 3 * Real.log 2) +
              16 * (2 * B₀) * (M * τ * Real.exp (Lf * (M * τ))) *
                (Mf + 3 * Lf * (b - a) * Real.log 5)) := by
  /-- Step 1. By \texttt{lem:stage-box}, for every model of the class all stages
  $u_i^{(k)}$, $i\le M$, of an input in the box lie in the box. -/
  have hbox : ∀ p ∈ 𝓐, ∀ ρ ∈ 𝓡, ∀ u₀ ∈ Icc (fun _ : ι => a) (fun _ => b), ∀ (k : ℕ) {i : ℕ},
      i ≤ M → picardStage p.1 p.2 ρ u₀ k i ∈ Icc (fun _ : ι => a) (fun _ => b) :=
    fun p hp ρ hρ u₀ hu₀ k i hi => by
      obtain ⟨γ, h⟩ := hpair p hp
      exact lem_stage_box h.S_nonneg h.B_nonneg h.S_one h.B_one hab (hρa ρ hρ) (hρb ρ hρ)
        (hlip ρ hρ) (hdom p hp) hu₀ k hi
  have hB₀ : 0 ≤ B₀ := (abs_nonneg a).trans haB₀
  /-- Step 2. Apply \texttt{lem:lt-picard-risk-grid-pair} with the box as the common set and
  $I_{\rm int}=[a,b]$: the box is closed, hence measurable; the stage values lie in $[a,b]$
  by Step 1; and the output $u_M^{(K)}$ lies in the box, so its maximum norm is at most
  $\max\{|a|,|b|\}\le B_0$. -/
  refine cor_picard_risk_gridPair hn P Φstar hΦstar measurableSet_Icc hPbox 𝓐 𝓡 hτ hab hpair
    hbound hlip (fun p hp ρ hρ u₀ hu₀ k _ i hi x => ?_) (fun p hp ρ hρ u₀ hu₀ => ?_) hstar hζ
  · have hmem := hbox p hp ρ hρ u₀ hu₀ k hi.le
    exact ⟨hmem.1 x, hmem.2 x⟩
  · have hmem := hbox p hp ρ hρ u₀ hu₀ K (le_refl M)
    refine (pi_norm_le_iff_of_nonneg hB₀).2 fun x => ?_
    rw [Real.norm_eq_abs]
    exact (abs_le_max_abs_abs (hmem.1 x) (hmem.2 x)).trans (max_le haB₀ hbB₀)

/-- `cor:picard-risk` in the form of `eq:sample`, for a finite set `𝓐` of linear parts: under
the hypotheses of `cor_picard_risk` and for `0 < ζ ≤ 1`, with probability at least `1 - ζ`
every model of the class satisfies
`L[Φ, P] ≤ C (\hat L_n[Φ] + (1 + log (1 / ζ)) / n)` with
`C = sampleConst (2 B₀) (log (15 |𝓐|)) (16 Q (Mf / 3 + Lf (hi - lo) log 5))` and
`Q = M τ e^{Lf M τ}`. The constant depends on `M` and `τ` through `M τ` only and does not
depend on `K` and `n`. -/
@[blueprint "lem:lt-picard-risk-sample"
  (title := /-- Finite samples, in the form of the one-step population bound -/)
  (statement := /-- Under the hypotheses of \texttt{cor:picard-risk} (formalized form, with
  a finite set $\mathcal A_{\rm mod}$) and for $0<\zeta\le1$, with probability at least
  $1-\zeta$ every $\Phi=\Phi_{A,\rho}$ of the class satisfies
  $L[\Phi,\Pi_{\mathrm{train}}]\le\varepsilon_n^2$ with
  \[
   \varepsilon_n^2=C\left(\widehat L_n[\Phi]+\frac{1+\log(1/\zeta)}{n}\right),\qquad
   C=c_0\max\left\{16,\ B^2,\ B^2\left(A_0+\tfrac43\log2\right)+3BA_1\right\},
  \]
  where $B=2B_0$, $A_0=\log(15N_A)$, $A_1=16Q(M_f/3+L_f|I_{\rm int}|\log5)$,
  $Q=Te^{L_fT}$ and $T=M\tau$. In particular any fit in the class satisfies
  \texttt{eq:good} with \texttt{eq:sample}, whatever its dependence on the sample, and for
  fixed $T$, interval and common bounds the constant $C$ is independent of $K$, $M$ and
  $n$. This is the second assertion of \texttt{cor:picard-risk} for a finite set
  $\mathcal A_{\rm mod}$. -/)]
theorem cor_picard_risk_sample {n : ℕ} (hn : 0 < n) (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] (Φstar : (ι → ℝ) → (ι → ℝ)) (hΦstar : Measurable Φstar)
    {V : Set (ι → ℝ)} (hV : MeasurableSet V) (hPV : P Vᶜ = 0)
    (𝓐 : Finset (Matrix ι ι ℝ × Matrix ι ι ℝ)) (𝓡 : Set (ℝ → ℝ))
    {M K : ℕ} {τ lo hi Mf B₀ : ℝ} {Lf : ℝ≥0} (hτ : 0 ≤ τ) (hlohi : lo ≤ hi)
    (hS : ∀ p ∈ 𝓐, ∀ v : ι → ℝ, ‖p.1 *ᵥ v‖ ≤ ‖v‖)
    (hB : ∀ p ∈ 𝓐, ∀ v : ι → ℝ, ‖p.2 *ᵥ v‖ ≤ τ * ‖v‖)
    (hbound : ∀ ρ ∈ 𝓡, ∀ s ∈ Icc lo hi, |ρ s| ≤ Mf)
    (hlip : ∀ ρ ∈ 𝓡, LipschitzOnWith Lf ρ (Icc lo hi))
    (hstage : ∀ p ∈ 𝓐, ∀ ρ ∈ 𝓡, ∀ u₀ ∈ V, ∀ k < K, ∀ i < M, ∀ x,
      picardStage p.1 p.2 ρ u₀ k i x ∈ Icc lo hi)
    (hout : ∀ p ∈ 𝓐, ∀ ρ ∈ 𝓡, ∀ u₀ ∈ V, ‖picardMap p.1 p.2 ρ M K u₀‖ ≤ B₀)
    (hstar : ∀ u₀ ∈ V, ‖Φstar u₀‖ ≤ B₀) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    ∃ E : Set (Fin n → ι → ℝ), MeasurableSet E ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => P).real E ∧
      ∀ D ∈ E, ∀ p ∈ 𝓐, ∀ ρ ∈ 𝓡,
        risk (picardMap p.1 p.2 ρ M K) Φstar P 1 ≤
          sampleConst (2 * B₀) (Real.log (15 * 𝓐.card))
              (16 * (M * τ * Real.exp (Lf * (M * τ))) *
                (Mf / 3 + Lf * (hi - lo) * Real.log 5)) *
            (empRisk (picardMap p.1 p.2 ρ M K) Φstar D + (1 + Real.log (1 / ζ)) / n) := by
  /-- Step 1. Take the event of \texttt{cor:picard-risk}. On it, the displayed bound of that
  corollary holds; written with $A_0=\log(15N_A)$ and
  $A_1=16Q(M_f/3+L_f|I_{\rm int}|\log5)$ it is
  $16c_0\widehat L_n+\frac{c_0}{n}[B^2(A_0+\frac43\log2+\log(1/\zeta))+3BA_1]$. -/
  obtain ⟨E, hEm, hEP, hE⟩ := cor_picard_risk hn P Φstar hΦstar hV hPV 𝓐 𝓡 hτ hlohi hS hB
    hbound hlip hstage hout hstar hζ
  refine ⟨E, hEm, hEP, fun D hD p hp ρ hρ => (hE D hD p hp ρ hρ).trans ?_⟩
  have hcard : (0 : ℝ) < 𝓐.card := by exact_mod_cast Finset.card_pos.2 ⟨p, hp⟩
  have hlog : Real.log (15 * 𝓐.card / ζ) = Real.log (15 * 𝓐.card) + Real.log (1 / ζ) := by
    rw [one_div, Real.log_inv, Real.log_div (by positivity) hζ.ne']
    ring
  /-- Step 2. By \texttt{lem:lt-sample-const} this is at most
  $C(\widehat L_n+(1+\log(1/\zeta))/n)$, since $\widehat L_n\ge0$ and $\zeta\le1$. -/
  have hL : 0 ≤ empRisk (picardMap p.1 p.2 ρ M K) Φstar D := by
    rw [empRisk]
    positivity
  refine le_trans (le_of_eq ?_) (sample_bound_le hn hζ hζ1 hL)
  rw [hlog]
  ring

/-! ### Non-vacuity

The hypotheses of `cor_picard_risk_box` can be satisfied, by a class with infinitely many
reactions. Take no diffusion, `S = 1` and `B = τ • 1` with `2 M L_f τ ≤ 1`, and the class of
all reactions `ρ` with `ρ(-1) ≥ 0 ≥ ρ(1)` that are `L_f`-Lipschitz on `[-1, 1]` (they are
bounded by `2 L_f` there; outside the interval they are arbitrary). For a training law
carried by the box `{-𝟏 ≤ u ≤ 𝟏}` and the identity as the target map (`B₀ = 1`), the bound
reads
`L[Φ_ρ, P] ≤ 16 c₀ \hat L_n[Φ_ρ] +
  (c₀ / n) [4 (log (15 / ζ) + (4 / 3) log 2) + 64 Q L_f (1 + 3 log 5)]`, `Q = M τ e^{L_f M τ}`. -/

example [DecidableEq ι] {n : ℕ} (hn : 0 < n) (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (hP : P (Icc (fun _ : ι => (-1 : ℝ)) (fun _ => 1))ᶜ = 0) {τ : ℝ} (hτ : 0 ≤ τ) {M K : ℕ}
    {Lf : ℝ≥0} (hML : 2 * (M : ℝ) * Lf * τ ≤ 1) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ E : Set (Fin n → ι → ℝ), MeasurableSet E ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => P).real E ∧
      ∀ D ∈ E, ∀ ρ : ℝ → ℝ, 0 ≤ ρ (-1) → ρ 1 ≤ 0 → LipschitzOnWith Lf ρ (Icc (-1) 1) →
        risk (picardMap 1 (τ • (1 : Matrix ι ι ℝ)) ρ M K) id P 1 ≤
          16 * c₀ * empRisk (picardMap 1 (τ • (1 : Matrix ι ι ℝ)) ρ M K) id D +
            c₀ / n * (4 * (Real.log (15 / ζ) + 4 / 3 * Real.log 2) +
              64 * (M * τ * Real.exp (Lf * (M * τ))) * (Lf + 3 * Lf * Real.log 5)) := by
  have hpair : GridPair (1 : Matrix ι ι ℝ) (τ • (1 : Matrix ι ι ℝ)) τ τ :=
    { S_nonneg := fun i j => by rw [Matrix.one_apply]; split_ifs <;> norm_num
      B_nonneg := fun i j => by
        rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp [hτ]
      S_one := by simp
      B_one := by
        ext i
        simp [Matrix.smul_mulVec]
      B_le := fun i j => by simp }
  obtain ⟨E, hEm, hEP, hE⟩ := cor_picard_risk_box (M := M) (K := K) (Mf := 2 * Lf) (B₀ := 1)
    (Lf := Lf) hn P id measurable_id {((1 : Matrix ι ι ℝ), τ • (1 : Matrix ι ι ℝ))}
    {ρ | 0 ≤ ρ (-1) ∧ ρ 1 ≤ 0 ∧ LipschitzOnWith Lf ρ (Icc (-1) 1)} hτ
    (by norm_num : (-1 : ℝ) ≤ 1) hP
    (fun p hp => by
      rw [Finset.mem_singleton.1 hp]
      exact ⟨τ, hpair⟩)
    (fun p hp x y => by
      rw [Finset.mem_singleton.1 hp]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs
      · simpa using hML
      · simp)
    (fun ρ hρ => hρ.1) (fun ρ hρ => hρ.2.1)
    (fun ρ hρ s hs => by
      have h1 := hρ.2.2.dist_le_mul s hs 1 (right_mem_Icc.2 (by norm_num))
      have h2 := hρ.2.2.dist_le_mul s hs (-1) (left_mem_Icc.2 (by norm_num))
      rw [Real.dist_eq, Real.dist_eq] at h1 h2
      have h3 : |s - 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      have h4 : |s - -1| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      have h5 := mul_le_mul_of_nonneg_left h3 Lf.coe_nonneg
      have h6 := mul_le_mul_of_nonneg_left h4 Lf.coe_nonneg
      have h7 := abs_le.1 h1
      have h8 := abs_le.1 h2
      rw [abs_le]
      constructor <;> linarith [hρ.1, hρ.2.1])
    (fun ρ hρ => hρ.2.2) (by norm_num) (by norm_num)
    (fun u₀ hu₀ => by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => ?_
      rw [id, Real.norm_eq_abs, abs_le]
      exact ⟨hu₀.1 x, hu₀.2 x⟩) hζ
  refine ⟨E, hEm, hEP, fun D hD ρ hρa hρb hρ => ?_⟩
  have h := hE D hD _ (Finset.mem_singleton_self _) ρ ⟨hρa, hρb, hρ⟩
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at h
  refine h.trans (le_of_eq ?_)
  ring

end LongTime
