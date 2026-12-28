import LongTime.Stat.FiniteHorizon
import LongTime.Stat.Transfer
import NeuralOperator.ToMathlib.BallContraction

/-!
# Uniform consistency over time

Statement of `thm:uniform` of the draft (with its display `eq:uniform`, the displays
`eq:fixed-horizon` and `eq:tail` of its proof and the passage from the one-step bound
`eq:good` to the convergence of the training risk in probability), with proofs.

## Encoding and deviations from the draft

* **State space.** `U` is a separable pseudometric space with its Borel σ-algebra
  (`[PseudoMetricSpace U] [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]`),
  bounded through `StatAssumption` (`dist u v ≤ D`). Neither completeness nor a linear
  structure is used. The training law `Ptrain` is a finite measure and the test law `Ptest`
  a probability measure (the tail inequality uses that the `L²(Ptest)` norm of a constant is
  the constant). With these hypotheses all integrands of `risk` and of
  `AttractionAssumption.attraction` are bounded and measurable: no Bochner integral in this
  file takes a junk value.
* **Deterministic core.** `uniform_of_tendsto_risk` is the theorem for a sequence of fixed
  maps `Φhat n` with a common global Lipschitz bound `L`, the assumptions `ass:stat` and
  `ass:attraction` with common `u_*`, `R`, `\hat δ`, the inclusions of supports and
  `L[\hat Φ_n, Π_train] → 0`: for every `ε > 0`, eventually in `n`, `L_J[\hat Φ_n, Π_test] ≤ ε`
  for all `J` simultaneously. Its three steps are the steps of the draft's proof:
  `tendsto_sqrt_risk_of_support_subset` (fixed horizons; it uses neither `ass:attraction`
  nor the inclusions for `j ≥ J`), `mem_support_of_attraction` and
  `tendsto_rolloutError_one_of_mem_support` (the fixed point lies in the training support
  and the one-step error there tends to `0`), and `eq_tail` (all later times).
* **Transfer.** The draft divides the one-step errors by the larger of one and the common
  Lipschitz bound before it applies `prop:transfer`. This is not needed:
  `tendsto_sqrt_integral_sq_of_support_subset` holds for every common Lipschitz bound and
  without a sign condition.
* **`eq:tail`.** The draft bounds `sup_{J ≥ N} √(L_J)` by an expression that contains
  `sup_{J ≥ N} s_J`; `eq_tail` is the inequality for each `J ≥ N` with `s_J` in place of the
  supremum, which is stronger and has no supremum of real numbers. Its proof is pointwise
  (`dist_iterate_le_of_lipschitzOnWith_closedBall`): outside the event `G_N` of the draft
  the bound `diam(U₀)` is at most `(diam(U₀) / R) ‖\hat u_N - u_*‖`, so Markov's inequality
  is not used.
* **Random fits.** `Φhat : ℕ → Ω → U → U` on a probability space `(Ω, μ)` of training
  outcomes. Joint measurability (`ass:stat`) is
  `Measurable fun p : Ω × U => Φhat n p.1 p.2`; `ass:stat` is assumed for every outcome,
  `ass:attraction` and the common Lipschitz bound (which may depend on the outcome) for
  almost every outcome. `measurable_risk_of_measurable_uncurry` is the draft's remark that
  joint measurability and iteration make each `L_J` measurable. The draft also constructs
  measurable versions of the Lipschitz constants; they are not needed, because the
  Lipschitz bounds are used only outcome by outcome.
* **Fixed horizons.** `tendstoInMeasure_risk_of_support_subset` and `eq_fixed_horizon` are
  Step 1 of the draft for random fits: `max_{J ≤ N} L_J → 0` in probability for each fixed
  `N` (`eq:fixed-horizon`), written with the events `{∃ J ≤ N, ε < L_J}`. They use neither
  `ass:attraction` nor the inclusions of supports for `j ≥ N`, and the test law may be any
  finite measure.
* **Hypothesis on the training risk.** The proof of the draft uses `eq:good`, `ε_n → 0` in
  probability and `ζ_n → 0` only through "`L[\hat Φ_n, Π_train] → 0` in probability". This is
  the hypothesis of `thm_uniform`, `eq_uniform` and `eq_fixed_horizon`
  (`MeasureTheory.TendstoInMeasure`); `tendstoInMeasure_risk_of_good` derives it from
  `eq:good`, and `thm_uniform_of_good` is the theorem with the hypotheses of the draft.
  There `ε_n ≥ 0` is a measurable function of the outcome, as in the draft (almost
  everywhere measurable suffices); this makes the event of `eq:good` measurable up to a
  null set, which is needed (for a non-measurable event a lower bound of its outer
  probability gives no upper bound for the probability of its complement).
* **Conclusion.** `thm_uniform` states the convergence in probability through the events
  `{∃ J, ε < L_J}`, which involve no supremum. `eq_uniform` is the literal `eq:uniform`:
  the real-valued `⨆ J, L_J` tends to `0` in probability. The supremum is the mathematical
  one because `L_J ≤ D²` (`bddAbove_range_risk`).
* **Subsequences.** As in the draft, convergence in probability is obtained from the
  deterministic core through the subsequence criterion
  (`MeasureTheory.exists_seq_tendstoInMeasure_atTop_iff`): every subsequence has a further
  subsequence along which the training risk tends to `0` almost surely.
-/

open MeasureTheory Filter Topology Metric Function
open scoped ENNReal NNReal

namespace LongTime

variable {U : Type*}

/-! ### The one-step error as a Lipschitz function -/

section Lipschitz

variable [PseudoMetricSpace U]

/-- The one-step error `u ↦ e_1(Φ; u)` is Lipschitz with the sum of the Lipschitz bounds of
the two maps. -/
@[blueprint "lem:lt-one-step-lipschitz"
  (title := /-- The one-step error is Lipschitz -/)
  (statement := /-- Let $\Phi$ be $L$-Lipschitz and $\Phi_\ast$ be $K$-Lipschitz on $U_0$.
  Then $u\mapsto e_1(\Phi;u)=\|\Phi(u)-\Phi_\ast(u)\|_X$ is $(L+K)$-Lipschitz. -/)]
theorem lipschitzWith_rolloutError_one {Φ Φstar : U → U} {L K : ℝ≥0}
    (hΦ : LipschitzWith L Φ) (hstar : LipschitzWith K Φstar) :
    LipschitzWith (L + K) (rolloutError Φ Φstar 1) := by
  /-- By the triangle inequality,
  $|e_1(\Phi;u)-e_1(\Phi;v)|\le\|\Phi(u)-\Phi(v)\|+\|\Phi_\ast(u)-\Phi_\ast(v)\|
  \le(L+K)\|u-v\|$. -/
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  have h1 : dist (dist (Φ u) (Φstar u)) (dist (Φ v) (Φstar v)) ≤
      dist (Φ u) (Φ v) + dist (Φstar u) (Φstar v) := dist_dist_dist_le _ _ _ _
  calc dist (rolloutError Φ Φstar 1 u) (rolloutError Φ Φstar 1 v)
      ≤ dist (Φ u) (Φ v) + dist (Φstar u) (Φstar v) := h1
    _ ≤ L * dist u v + K * dist u v := add_le_add (hΦ.dist_le_mul u v) (hstar.dist_le_mul u v)
    _ = ((L + K : ℝ≥0) : ℝ) * dist u v := by push_cast; ring

/-- Pointwise form of the tail estimate: if the model is `δhat`-Lipschitz on the closed ball
of radius `R` about `ustar` and moves the centre by at most `(1 - δhat) R`, then, whether or
not the prediction at step `N` lies in the ball, the distance of every later prediction to
`ustar` is at most `(1 + D / R)` times the distance at step `N` plus
`e_1(\hat Φ; u_*) / (1 - δhat)`. -/
@[blueprint "lem:lt-uniform-pointwise"
  (title := /-- Later predictions from the prediction at one step -/)
  (statement := /-- Let $U_0$ have diameter at most $D$, let $R>0$,
  $\widehat\delta\in[0,1)$, $\operatorname{Lip}_{\overline B_R(u_\ast)}(\widehat\Phi)
  \le\widehat\delta$ and $b=\|\widehat\Phi(u_\ast)-u_\ast\|_X\le(1-\widehat\delta)R$. Then for
  all $u_0\in U_0$ and all integers $N,k\ge0$,
  \[
   \|\widehat u_{N+k}-u_\ast\|_X
   \le\left(1+\frac DR\right)\|\widehat u_N-u_\ast\|_X+\frac{b}{1-\widehat\delta},
   \qquad\widehat u_j=\widehat\Phi^j(u_0).
  \]
  No entry into the ball is assumed. -/)]
theorem dist_iterate_le_of_lipschitzOnWith_closedBall {Φhat : U → U} {D R : ℝ} {δhat : ℝ≥0}
    {ustar : U} (hD : ∀ u v : U, dist u v ≤ D) (hR : 0 < R) (hδ : δhat < 1)
    (hlip : LipschitzOnWith δhat Φhat (closedBall ustar R))
    (hb : dist (Φhat ustar) ustar ≤ (1 - δhat) * R) (N k : ℕ) (u : U) :
    dist (Φhat^[k + N] u) ustar ≤
      (1 + D / R) * dist (Φhat^[N] u) ustar + dist (Φhat ustar) ustar / (1 - δhat) := by
  have hδ' : (δhat : ℝ) < 1 := by exact_mod_cast hδ
  have h1δ : (0 : ℝ) < 1 - δhat := sub_pos.2 hδ'
  have hD0 : 0 ≤ D := by simpa using hD ustar ustar
  have hDR : 0 ≤ D / R := div_nonneg hD0 hR.le
  have hb0 : 0 ≤ dist (Φhat ustar) ustar / (1 - δhat) := div_nonneg dist_nonneg h1δ.le
  have hd0 : 0 ≤ dist (Φhat^[N] u) ustar := dist_nonneg
  by_cases hmem : Φhat^[N] u ∈ closedBall ustar R
  · /-- Case $\widehat u_N\in\overline B_R(u_\ast)$. The ball is invariant and
    $\|\widehat\Phi(w)-u_\ast\|\le\widehat\delta\|w-u_\ast\|+b$ on it; iteration
    (\texttt{lem:tm-ball-iterate}) gives
    $\|\widehat u_{N+k}-u_\ast\|\le\widehat\delta^k\|\widehat u_N-u_\ast\|
    +b/(1-\widehat\delta)$. -/
    have h1 := hlip.dist_iterate_le hb hmem k
    rw [← Function.iterate_add_apply] at h1
    have hpow : (δhat : ℝ) ^ k ≤ 1 := pow_le_one₀ δhat.coe_nonneg hδ'.le
    have hsum : ∑ i ∈ Finset.range k, (δhat : ℝ) ^ i ≤ 1 / (1 - δhat) := by
      rw [le_div_iff₀ h1δ, mul_comm, mul_neg_geom_sum]
      linarith [pow_nonneg δhat.coe_nonneg k]
    have h2 : (δhat : ℝ) ^ k * dist (Φhat^[N] u) ustar ≤ dist (Φhat^[N] u) ustar :=
      mul_le_of_le_one_left hd0 hpow
    have h3 : dist (Φhat ustar) ustar * ∑ i ∈ Finset.range k, (δhat : ℝ) ^ i ≤
        dist (Φhat ustar) ustar / (1 - δhat) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hsum dist_nonneg
    have h4 : 0 ≤ D / R * dist (Φhat^[N] u) ustar := mul_nonneg hDR hd0
    linarith
  · /-- Case $\widehat u_N\notin\overline B_R(u_\ast)$. Then
    $\|\widehat u_N-u_\ast\|>R$, so
    $\|\widehat u_{N+k}-u_\ast\|\le D\le(D/R)\|\widehat u_N-u_\ast\|$. -/
    have hgt : R < dist (Φhat^[N] u) ustar := by simpa [mem_closedBall, not_le] using hmem
    have h1 : dist (Φhat^[k + N] u) ustar ≤ D := hD _ _
    have h2 : D = D / R * R := by field_simp
    have h3 : D / R * R ≤ D / R * dist (Φhat^[N] u) ustar :=
      mul_le_mul_of_nonneg_left hgt.le hDR
    linarith

end Lipschitz

variable [PseudoMetricSpace U] [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]

/-! ### Auxiliary lemmas: integrability and boundedness -/

/-- The distance of the true states to a fixed point belongs to `L²` of every finite
measure on a bounded state space. -/
@[blueprint "claim:lt-true-distance-l2"
  (title := /-- The distance of the true states to a point is square integrable -/)
  (statement := /-- Let $U_0$ have diameter at most $D$, let $\Phi_\ast:U_0\to U_0$ be Borel
  measurable and $\Pi$ a finite measure on $U_0$. For every point $u_\ast$ and every $j\ge0$,
  $u_0\mapsto\|\Phi_\ast^j(u_0)-u_\ast\|_X$ belongs to $L^2(\Pi)$. -/)]
theorem memLp_dist_iterate_true {Φstar : U → U} {D : ℝ} {P : Measure U} [IsFiniteMeasure P]
    (hD : ∀ u v : U, dist u v ≤ D) (hstar : Measurable Φstar) (ustar : U) (j : ℕ) :
    MemLp (fun u => dist (Φstar^[j] u) ustar) 2 P := by
  /-- The function is measurable and bounded by $D$. -/
  refine MemLp.of_bound ((hstar.iterate j).dist measurable_const).aestronglyMeasurable D
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  exact hD _ _

/-- Under `StatAssumption` every risk against a probability law is at most `D ^ 2`. -/
@[blueprint "claim:lt-risk-le-sq"
  (title := /-- Risks are bounded by the squared diameter -/)
  (statement := /-- Let \texttt{ass:stat} hold with $\operatorname{diam}(U_0)\le D$ and let
  $\Pi$ be a probability law on $U_0$. Then $0\le L_J[\widehat\Phi,\Pi]\le D^2$ for every
  $J\ge0$. -/)]
theorem risk_le_sq_of_statAssumption {Φstar Φhat : U → U} {D : ℝ} {P : Measure U}
    [IsProbabilityMeasure P] (hstat : StatAssumption Φstar Φhat D) (J : ℕ) :
    0 ≤ risk Φhat Φstar P J ∧ risk Φhat Φstar P J ≤ D ^ 2 := by
  /-- The integrand $e_J^2$ is measurable with values in $[0,D^2]$. -/
  refine ⟨integral_nonneg fun _ => sq_nonneg _, ?_⟩
  have h := integral_mono (integrable_sq_rolloutError (P := P) hstat J)
    (integrable_const (D ^ 2)) fun u => pow_le_pow_left₀ dist_nonneg (hstat.dist_le _ _) 2
  simpa [risk] using h

/-- Under `StatAssumption` the risks `L_J`, `J ≥ 0`, against a probability law are bounded
above, so that their real supremum is the mathematical one. -/
@[blueprint "claim:lt-risk-bdd"
  (title := /-- The risks at all horizons are bounded -/)
  (statement := /-- Let \texttt{ass:stat} hold and let $\Pi$ be a probability law on $U_0$.
  Then $\{L_J[\widehat\Phi,\Pi]:J\ge0\}$ is bounded above (by $D^2$), so that
  $\sup_{J\ge0}L_J[\widehat\Phi,\Pi]$ is a real number. -/)]
theorem bddAbove_range_risk {Φstar Φhat : U → U} {D : ℝ} {P : Measure U}
    [IsProbabilityMeasure P] (hstat : StatAssumption Φstar Φhat D) :
    BddAbove (Set.range fun J => risk Φhat Φstar P J) := by
  /-- \texttt{claim:lt-risk-le-sq}. -/
  refine ⟨D ^ 2, ?_⟩
  rintro _ ⟨J, rfl⟩
  exact (risk_le_sq_of_statAssumption hstat J).2

/-! ### Step 1: fixed horizons -/

/-- Step 1 of the proof of `thm:uniform` for a sequence of fixed maps: if the training risk
tends to `0` and the laws of the true states before step `J` have their supports in the
training support, then the test risk at horizon `J` tends to `0`. -/
@[blueprint "lem:lt-uniform-fixed-horizon"
  (title := /-- Consistency at a fixed horizon -/)
  (statement := /-- Let $\widehat\Phi_n$, $n\ge0$, be maps satisfying \texttt{ass:stat} with
  one bound $D$ of $\operatorname{diam}(U_0)$ and
  $\operatorname{Lip}_{U_0}(\widehat\Phi_n)\le L$ for all $n$, let $\Pi_{\mathrm{train}}$
  and $\Pi_{\mathrm{test}}$ be finite measures, $\Pi_j=(\Phi_\ast^j)_\#\Pi_{\mathrm{test}}$,
  and let $J\ge0$. If
  $\operatorname{supp}\Pi_j\subseteq\operatorname{supp}\Pi_{\mathrm{train}}$ for $j<J$ and
  $L[\widehat\Phi_n,\Pi_{\mathrm{train}}]\to0$, then
  $\sqrt{L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]}\to0$ as $n\to\infty$. -/)]
theorem tendsto_sqrt_risk_of_support_subset {Φstar : U → U} {Φhat : ℕ → U → U} {D : ℝ}
    {Ptrain Ptest : Measure U} [IsFiniteMeasure Ptrain] [IsFiniteMeasure Ptest] {L : ℝ≥0}
    (hstat : ∀ n, StatAssumption Φstar (Φhat n) D) (hlip : ∀ n, LipschitzWith L (Φhat n))
    {J : ℕ} (hsupp : ∀ j < J, (Ptest.map Φstar^[j]).support ⊆ Ptrain.support)
    (htrain : Tendsto (fun n => risk (Φhat n) Φstar Ptrain 1) atTop (𝓝 0)) :
    Tendsto (fun n => Real.sqrt (risk (Φhat n) Φstar Ptest J)) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := (hstat 0).lipschitz_true
  have hD := (hstat 0).dist_le
  /-- Step 1. The functions $h_n=e_1(\widehat\Phi_n;\cdot)$ have the common Lipschitz bound
  $L+\operatorname{Lip}_{U_0}(\Phi_\ast)$ (\texttt{lem:lt-one-step-lipschitz}) and
  $\|h_n\|_{L^2(\Pi_{\mathrm{train}})}=\sqrt{L[\widehat\Phi_n,\Pi_{\mathrm{train}}]}\to0$.
  By \texttt{lem:lt-transfer-forward},
  $\sqrt{L[\widehat\Phi_n,\Pi_j]}=\|h_n\|_{L^2(\Pi_j)}\to0$ for each $j<J$. -/
  have hP : Tendsto (fun n => Real.sqrt (∫ w, rolloutError (Φhat n) Φstar 1 w ^ 2 ∂Ptrain))
      atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp htrain
    rwa [Real.sqrt_zero] at h
  have hj : ∀ j < J, Tendsto
      (fun n => Real.sqrt (risk (Φhat n) Φstar (Ptest.map Φstar^[j]) 1)) atTop (𝓝 0) :=
    fun j hjJ => tendsto_sqrt_integral_sq_of_support_subset hD (hsupp j hjJ)
      (fun n => lipschitzWith_rolloutError_one (hlip n) hK) hP
  /-- Step 2. By \texttt{eq:risk-propagation},
  $\sqrt{L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]}
  \le\sum_{j<J}L^{J-1-j}\sqrt{L[\widehat\Phi_n,\Pi_j]}$, a finite sum of sequences that tend
  to zero. -/
  have hsum : Tendsto (fun n => ∑ j ∈ Finset.range J,
      (L : ℝ) ^ (J - 1 - j) * Real.sqrt (risk (Φhat n) Φstar (Ptest.map Φstar^[j]) 1))
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.range J) fun j hj' =>
      (hj j (Finset.mem_range.1 hj')).const_mul ((L : ℝ) ^ (J - 1 - j))
    simpa using h
  exact squeeze_zero (fun n => Real.sqrt_nonneg _)
    (fun n => eq_risk_propagation (hstat n) (hlip n) J) hsum

/-! ### Step 2: the error at the fixed point -/

/-- The one-step errors of a sequence of maps with a common Lipschitz bound tend to `0` at
every point of the support of the training law, as soon as the training risk tends to
`0`. -/
@[blueprint "lem:lt-uniform-pointwise-support"
  (title := /-- One-step errors on the training support -/)
  (statement := /-- Let $U_0$ be a bounded separable metric space, $\Pi$ a finite Borel
  measure on $U_0$, $\Phi_\ast$ Lipschitz and
  $\operatorname{Lip}_{U_0}(\widehat\Phi_n)\le L$ for all $n$. If $L[\widehat\Phi_n,\Pi]\to0$,
  then $e_1(\widehat\Phi_n;u)\to0$ for every $u\in\operatorname{supp}\Pi$. -/)]
theorem tendsto_rolloutError_one_of_mem_support {Φstar : U → U} {Φhat : ℕ → U → U} {D : ℝ}
    {P : Measure U} [IsFiniteMeasure P] {L K : ℝ≥0} (hD : ∀ u v : U, dist u v ≤ D)
    (hstar : LipschitzWith K Φstar) (hlip : ∀ n, LipschitzWith L (Φhat n))
    (htrain : Tendsto (fun n => risk (Φhat n) Φstar P 1) atTop (𝓝 0)) {u : U}
    (hu : u ∈ P.support) :
    Tendsto (fun n => rolloutError (Φhat n) Φstar 1 u) atTop (𝓝 0) := by
  /-- Step 1. The support of the point mass $\delta_u$ lies in
  $\operatorname{supp}\Pi$: if every ball about $v$ has positive $\delta_u$-measure, then
  every ball about $v$ contains $u$, is a neighbourhood of $u$ and has positive
  $\Pi$-measure. -/
  have hsupp : (Measure.dirac u).support ⊆ P.support := by
    intro v hv
    rw [Measure.mem_support_iff_forall] at hv ⊢
    intro V hV
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
    have h1 : 0 < Measure.dirac u (ball v r) := hv _ (ball_mem_nhds v hr)
    have h2 : u ∈ ball v r := by
      by_contra hnot
      rw [Measure.dirac_apply' u measurableSet_ball, Set.indicator_of_notMem hnot] at h1
      exact lt_irrefl _ h1
    have h3 : 0 < P (ball v r) :=
      (Measure.mem_support_iff_forall u).1 hu _ (isOpen_ball.mem_nhds h2)
    exact h3.trans_le (measure_mono hrV)
  /-- Step 2. Apply \texttt{lem:lt-transfer-forward} to $h_n=e_1(\widehat\Phi_n;\cdot)$
  (\texttt{lem:lt-one-step-lipschitz}) with the point mass at $u$ in place of $\Pi'$:
  $\|h_n\|_{L^2(\delta_u)}=h_n(u)\to0$. -/
  have hLip : ∀ n, LipschitzWith (L + K) (rolloutError (Φhat n) Φstar 1) := fun n =>
    lipschitzWith_rolloutError_one (hlip n) hstar
  have hP : Tendsto (fun n => Real.sqrt (∫ w, rolloutError (Φhat n) Φstar 1 w ^ 2 ∂P))
      atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp htrain
    rwa [Real.sqrt_zero] at h
  have h := tendsto_sqrt_integral_sq_of_support_subset hD hsupp hLip hP
  have hval : ∀ n, Real.sqrt (∫ w, rolloutError (Φhat n) Φstar 1 w ^ 2 ∂Measure.dirac u) =
      rolloutError (Φhat n) Φstar 1 u := by
    intro n
    rw [integral_dirac' _ _ ((hLip n).continuous.measurable.pow_const 2).stronglyMeasurable]
    exact Real.sqrt_sq dist_nonneg
  simpa only [hval] using h

/-- Step 2 of the proof of `thm:uniform`: the fixed point `u_*` belongs to the support of
the training law. -/
@[blueprint "lem:lt-uniform-fixed-support"
  (title := /-- The fixed point lies in the training support -/)
  (statement := /-- Let \texttt{ass:stat} and the first part of \texttt{ass:attraction} hold
  ($\mathbb E_{u_0\sim\Pi_{\mathrm{test}}}\|u_j-u_\ast\|_X^2\to0$ for a probability law
  $\Pi_{\mathrm{test}}$), and let $\Pi_j=(\Phi_\ast^j)_\#\Pi_{\mathrm{test}}$. If
  $\operatorname{supp}\Pi_j\subseteq\operatorname{supp}\Pi_{\mathrm{train}}$ for each
  $j\ge0$, then $u_\ast\in\operatorname{supp}\Pi_{\mathrm{train}}$. -/)]
theorem mem_support_of_attraction {Φstar Φhat : U → U} {D : ℝ} {Ptrain Ptest : Measure U}
    [IsProbabilityMeasure Ptest] {ustar : U} {R : ℝ} {δhat : ℝ≥0}
    (hstat : StatAssumption Φstar Φhat D)
    (hatt : AttractionAssumption Φstar Φhat Ptest ustar R δhat)
    (hsupp : ∀ j : ℕ, (Ptest.map Φstar^[j]).support ⊆ Ptrain.support) :
    ustar ∈ Ptrain.support := by
  have hstar : Measurable Φstar := hstat.measurable_target
  /-- Step 1. Suppose $u_\ast\notin\operatorname{supp}\Pi_{\mathrm{train}}$ and choose $r>0$
  with $\Pi_{\mathrm{train}}(B_r(u_\ast))=0$. -/
  by_contra hnot
  obtain ⟨V, hV, hPV⟩ := Measure.notMem_support_iff_exists.1 hnot
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  have hball : Ptrain (ball ustar r) = 0 := measure_mono_null hrV hPV
  /-- Step 2. Then $\Pi_j(B_r(u_\ast))=0$ for every $j$: otherwise the ball meets
  $\operatorname{supp}\Pi_j\subseteq\operatorname{supp}\Pi_{\mathrm{train}}$ (the complement
  of the support is a null set in a separable metric space), and an open set that meets
  the training support has positive training probability. -/
  have hzero : ∀ j : ℕ, Ptest.map Φstar^[j] (ball ustar r) = 0 := by
    intro j
    by_contra hne
    obtain ⟨w, hw, hws⟩ := Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.2 hne)
    have h1 : 0 < Ptrain (ball ustar r) :=
      (Measure.mem_support_iff_forall w).1 (hsupp j hws) _ (isOpen_ball.mem_nhds hw)
    exact h1.ne' hball
  /-- Step 3. Hence $\|u_j-u_\ast\|\ge r$ for $\Pi_{\mathrm{test}}$-almost every $u_0$ and
  $\mathbb E\|u_j-u_\ast\|^2\ge r^2$ for every $j$, which contradicts the mean-square
  attraction. -/
  have hge : ∀ j : ℕ, r ^ 2 ≤ ∫ u, dist (Φstar^[j] u) ustar ^ 2 ∂Ptest := by
    intro j
    have h0 : Ptest (Φstar^[j] ⁻¹' ball ustar r) = 0 := by
      rw [← Measure.map_apply (hstar.iterate j) measurableSet_ball]
      exact hzero j
    have hae : ∀ᵐ u ∂Ptest, r ^ 2 ≤ dist (Φstar^[j] u) ustar ^ 2 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with u hu
      have h1 : r ≤ dist (Φstar^[j] u) ustar := by
        simpa [mem_ball, not_lt] using hu
      exact pow_le_pow_left₀ hr.le h1 2
    have h2 := integral_mono_ae (integrable_const (r ^ 2))
      (memLp_dist_iterate_true (P := Ptest) hstat.dist_le hstar ustar j).integrable_sq hae
    simpa using h2
  have h3 : r ^ 2 ≤ 0 := ge_of_tendsto' hatt.attraction hge
  have h4 : 0 < r ^ 2 := by positivity
  linarith

/-! ### Step 3: all later times -/

/-- The tail inequality `eq:tail` of the proof of `thm:uniform`, for one fixed map and for
each `J ≥ N`: the root of the risk at horizon `J` is controlled by the root of the risk at
horizon `N`, the root mean square distances `s_N`, `s_J` of the true states to `u_*` and the
one-step error at `u_*`. -/
@[blueprint "eq:tail"
  (title := /-- The tail inequality -/)
  (statement := /-- Let \texttt{ass:stat} and \texttt{ass:attraction} hold for a probability
  law $\Pi_{\mathrm{test}}$, and suppose
  $b_n=e_1(\widehat\Phi_n;u_\ast)\le(1-\widehat\delta)R$. Put
  $s_j=\|u_j-u_\ast\|_{L^2(\Pi_{\mathrm{test}};X)}$. Then for all integers $J\ge N\ge0$,
  \[
   \sqrt{L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]}
   \le\left(1+\frac{\operatorname{diam}(U_0)}{R}\right)
      \left(\sqrt{L_N[\widehat\Phi_n,\Pi_{\mathrm{test}}]}+s_N\right)
      +\frac{b_n}{1-\widehat\delta}+s_J .
  \]
  In Lean $\operatorname{diam}(U_0)$ is replaced by its bound $D$. Taking the supremum over
  $J\ge N$ gives the inequality of the draft. -/)]
theorem eq_tail {Φstar Φhat : U → U} {D : ℝ} {Ptest : Measure U} [IsProbabilityMeasure Ptest]
    {ustar : U} {R : ℝ} {δhat : ℝ≥0} (hstat : StatAssumption Φstar Φhat D)
    (hatt : AttractionAssumption Φstar Φhat Ptest ustar R δhat)
    (hb : dist (Φhat ustar) ustar ≤ (1 - δhat) * R) {N J : ℕ} (hNJ : N ≤ J) :
    Real.sqrt (risk Φhat Φstar Ptest J) ≤
      (1 + D / R) * (Real.sqrt (risk Φhat Φstar Ptest N) +
          Real.sqrt (∫ u, dist (Φstar^[N] u) ustar ^ 2 ∂Ptest)) +
        dist (Φhat ustar) ustar / (1 - δhat) +
        Real.sqrt (∫ u, dist (Φstar^[J] u) ustar ^ 2 ∂Ptest) := by
  have hstar : Measurable Φstar := hstat.measurable_target
  have hδ' : (δhat : ℝ) < 1 := by exact_mod_cast hatt.δhat_lt_one
  have h1δ : (0 : ℝ) < 1 - δhat := sub_pos.2 hδ'
  have hD0 : 0 ≤ D := by simpa using hstat.dist_le ustar ustar
  have hc0 : 0 ≤ 1 + D / R := by
    have h := div_nonneg hD0 hatt.R_pos.le
    linarith
  have hβ0 : 0 ≤ dist (Φhat ustar) ustar / (1 - δhat) := div_nonneg dist_nonneg h1δ.le
  obtain ⟨k, rfl⟩ : ∃ k, J = k + N := ⟨J - N, by omega⟩
  /-- Step 1. Pointwise bound. By \texttt{lem:lt-uniform-pointwise} and the triangle
  inequality, for every $u_0$,
  \[
   e_J(\widehat\Phi_n;u_0)\le\|\widehat u_J-u_\ast\|+\|u_J-u_\ast\|
   \le\left(1+\frac DR\right)\bigl(e_N(\widehat\Phi_n;u_0)+\|u_N-u_\ast\|\bigr)
   +\frac{b_n}{1-\widehat\delta}+\|u_J-u_\ast\| .
  \]
  This contains the two cases of the draft: on $G_N=\{\widehat u_N\in\overline B_R(u_\ast)\}$
  the contraction is used, and outside $G_N$ the bound $D$ of the diameter is at most
  $(D/R)\|\widehat u_N-u_\ast\|$. -/
  have hpt : ∀ u, rolloutError Φhat Φstar (k + N) u ≤
      (1 + D / R) * rolloutError Φhat Φstar N u + (1 + D / R) * dist (Φstar^[N] u) ustar +
        dist (Φhat ustar) ustar / (1 - δhat) * 1 + 1 * dist (Φstar^[k + N] u) ustar := by
    intro u
    have h1 := dist_iterate_le_of_lipschitzOnWith_closedBall hstat.dist_le hatt.R_pos
      hatt.δhat_lt_one hatt.lip_model hb N k u
    have h2 : dist (Φhat^[N] u) ustar ≤
        rolloutError Φhat Φstar N u + dist (Φstar^[N] u) ustar := dist_triangle _ _ _
    have h3 : rolloutError Φhat Φstar (k + N) u ≤
        dist (Φhat^[k + N] u) ustar + dist (Φstar^[k + N] u) ustar := dist_triangle_right _ _ _
    have h4 := mul_le_mul_of_nonneg_left h2 hc0
    linarith
  /-- Step 2. Take $L^2(\Pi_{\mathrm{test}})$ norms: monotonicity and the triangle
  inequality (\texttt{lem:tm-l2-sqrt-sum}); the norm of the constant
  $b_n/(1-\widehat\delta)$ is the constant because $\Pi_{\mathrm{test}}$ is a probability
  law. -/
  have hm0 : MemLp (rolloutError Φhat Φstar N) 2 Ptest := by
    simpa using memLp_rolloutError_iterate (P := Ptest) hstat N 0
  have hm1 : MemLp (fun u => dist (Φstar^[N] u) ustar) 2 Ptest :=
    memLp_dist_iterate_true hstat.dist_le hstar ustar N
  have hm2 : MemLp (fun _ : U => (1 : ℝ)) 2 Ptest := memLp_const 1
  have hm3 : MemLp (fun u => dist (Φstar^[k + N] u) ustar) 2 Ptest :=
    memLp_dist_iterate_true hstat.dist_le hstar ustar (k + N)
  have key := sqrt_integral_sq_le_sum_of_abs_le (μ := Ptest) (Finset.univ : Finset (Fin 4))
    (f := rolloutError Φhat Φstar (k + N))
    (g := ![rolloutError Φhat Φstar N, fun u => dist (Φstar^[N] u) ustar, fun _ => 1,
      fun u => dist (Φstar^[k + N] u) ustar])
    (c := ![1 + D / R, 1 + D / R, dist (Φhat ustar) ustar / (1 - δhat), 1])
    (by
      intro i _
      fin_cases i <;> simp [hc0, hβ0])
    (by
      intro i _
      fin_cases i
      · exact hm0
      · exact hm1
      · exact hm2
      · exact hm3)
    (ae_of_all _ fun u => by
      have h0 : 0 ≤ rolloutError Φhat Φstar N u := dist_nonneg
      have h0' : 0 ≤ rolloutError Φhat Φstar (k + N) u := dist_nonneg
      have h := hpt u
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, abs_dist, abs_one]
      rw [abs_of_nonneg h0, abs_of_nonneg h0']
      exact h)
  rw [Fin.sum_univ_four] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, one_pow, integral_const,
    probReal_univ, one_smul, Real.sqrt_one, mul_one, one_mul] at key
  rw [mul_add]
  exact key

/-! ### The deterministic core -/

/-- Deterministic core of `thm:uniform`: for a sequence of fixed maps with a common global
Lipschitz bound that satisfy `ass:stat` and `ass:attraction` with common constants, if the
laws of the true states have their supports in the training support and the training risk
tends to `0`, then the test risk tends to `0` uniformly in the horizon. -/
@[blueprint "lem:lt-uniform-deterministic"
  (title := /-- Uniform consistency for a sequence of fixed maps -/)
  (statement := /-- Let $\widehat\Phi_n$, $n\ge0$, be maps satisfying \texttt{ass:stat} with
  one bound $D$ of $\operatorname{diam}(U_0)$ and \texttt{ass:attraction} with the same
  $u_\ast,R,\widehat\delta$ for all $n$, where $\Pi_{\mathrm{test}}$ is a probability law and
  $\Pi_{\mathrm{train}}$ a finite measure. Suppose
  $\operatorname{Lip}_{U_0}(\widehat\Phi_n)\le L<\infty$ for all $n$ and
  $\operatorname{supp}\Pi_j\subseteq\operatorname{supp}\Pi_{\mathrm{train}}$ for each
  $j\ge0$, where $\Pi_j=(\Phi_\ast^j)_\#\Pi_{\mathrm{test}}$. If
  $L[\widehat\Phi_n,\Pi_{\mathrm{train}}]\to0$, then
  \[
   \sup_{J\ge0}L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]\longrightarrow0
   \qquad(n\to\infty):
  \]
  for every $\varepsilon>0$ there is $n_0$ such that
  $L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]\le\varepsilon$ for all $n\ge n_0$ and all
  $J\ge0$. -/)]
theorem uniform_of_tendsto_risk {Φstar : U → U} {Φhat : ℕ → U → U} {D : ℝ}
    {Ptrain Ptest : Measure U} [IsFiniteMeasure Ptrain] [IsProbabilityMeasure Ptest]
    {ustar : U} {R : ℝ} {δhat L : ℝ≥0}
    (hstat : ∀ n, StatAssumption Φstar (Φhat n) D)
    (hatt : ∀ n, AttractionAssumption Φstar (Φhat n) Ptest ustar R δhat)
    (hlip : ∀ n, LipschitzWith L (Φhat n))
    (hsupp : ∀ j : ℕ, (Ptest.map Φstar^[j]).support ⊆ Ptrain.support)
    (htrain : Tendsto (fun n => risk (Φhat n) Φstar Ptrain 1) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ J, risk (Φhat n) Φstar Ptest J ≤ ε := by
  intro ε hε
  obtain ⟨K, hK⟩ := (hstat 0).lipschitz_true
  have hD := (hstat 0).dist_le
  have hR := (hatt 0).R_pos
  have hδ' : (δhat : ℝ) < 1 := by exact_mod_cast (hatt 0).δhat_lt_one
  have h1δ : (0 : ℝ) < 1 - δhat := sub_pos.2 hδ'
  have hD0 : 0 ≤ D := by simpa using hD ustar ustar
  have hη0 : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hc1 : 1 ≤ 1 + D / R := by
    have h := div_nonneg hD0 hR.le
    linarith
  have hc0 : 0 < 1 + D / R := by linarith
  obtain ⟨θ, hθ0, hcθ⟩ : ∃ θ : ℝ, 0 < θ ∧ (1 + D / R) * θ = Real.sqrt ε / 4 :=
    ⟨Real.sqrt ε / (4 * (1 + D / R)), by positivity, by field_simp⟩
  have hθη : θ ≤ Real.sqrt ε / 4 := by
    rw [← hcθ]
    exact le_mul_of_one_le_left hθ0.le hc1
  /-- Step 0. Put $\eta=\sqrt\varepsilon$ and $\theta=\eta/(4(1+D/R))$, so that
  $(1+D/R)\theta=\eta/4$ and $\theta\le\eta/4$. Since
  $s_j=\|u_j-u_\ast\|_{L^2(\Pi_{\mathrm{test}};X)}\to0$ (\texttt{ass:attraction}), fix $N$
  with $s_j\le\theta$ for all $j\ge N$. -/
  have hs0 : Tendsto (fun j : ℕ => Real.sqrt (∫ u, dist (Φstar^[j] u) ustar ^ 2 ∂Ptest))
      atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp (hatt 0).attraction
    rwa [Real.sqrt_zero] at h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs0.eventually_le_const hθ0)
  /-- Step 1 (fixed horizons). By \texttt{lem:lt-uniform-fixed-horizon}, for all large $n$,
  $\sqrt{L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]}\le\theta$ for every $J\le N$. -/
  have hfix : ∀ᶠ n in atTop, ∀ J ∈ Finset.range (N + 1),
      Real.sqrt (risk (Φhat n) Φstar Ptest J) ≤ θ := by
    rw [eventually_all_finset]
    intro J _
    exact (tendsto_sqrt_risk_of_support_subset hstat hlip (fun j _ => hsupp j)
      htrain).eventually_le_const hθ0
  /-- Step 2 (the error at the fixed point). By \texttt{lem:lt-uniform-fixed-support},
  $u_\ast\in\operatorname{supp}\Pi_{\mathrm{train}}$, so
  $b_n=e_1(\widehat\Phi_n;u_\ast)\to0$ (\texttt{lem:lt-uniform-pointwise-support}). For all
  large $n$, $b_n\le(1-\widehat\delta)R$ and $b_n/(1-\widehat\delta)\le\eta/4$. -/
  have hmem : ustar ∈ Ptrain.support := mem_support_of_attraction (hstat 0) (hatt 0) hsupp
  have hb : Tendsto (fun n => dist (Φhat n ustar) ustar) atTop (𝓝 0) := by
    have h := tendsto_rolloutError_one_of_mem_support hD hK hlip htrain hmem
    have h1 : ∀ n, rolloutError (Φhat n) Φstar 1 ustar = dist (Φhat n ustar) ustar := by
      intro n
      change dist (Φhat n ustar) (Φstar ustar) = _
      rw [(hatt 0).fixed]
    simpa only [h1] using h
  have hbev : ∀ᶠ n in atTop,
      dist (Φhat n ustar) ustar ≤ (1 - δhat) * min R (Real.sqrt ε / 4) :=
    hb.eventually_le_const (mul_pos h1δ (lt_min hR (by positivity)))
  /-- Step 3 (all later times). For such $n$ and $J\ge N$, \texttt{eq:tail} gives
  $\sqrt{L_J}\le(1+D/R)(\theta+\theta)+\eta/4+\theta\le\eta$; for $J\le N$,
  $\sqrt{L_J}\le\theta\le\eta$. Hence $L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]\le\eta^2
  =\varepsilon$ for all $J$. -/
  filter_upwards [hfix, hbev] with n hn1 hn2 J
  have hb1 : dist (Φhat n ustar) ustar ≤ (1 - δhat) * R :=
    hn2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) h1δ.le)
  have hb2 : dist (Φhat n ustar) ustar / (1 - δhat) ≤ Real.sqrt ε / 4 := by
    rw [div_le_iff₀ h1δ, mul_comm]
    exact hn2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) h1δ.le)
  have hsqrt : Real.sqrt (risk (Φhat n) Φstar Ptest J) ≤ Real.sqrt ε := by
    rcases le_total J N with hJN | hNJ
    · have h1 := hn1 J (Finset.mem_range.2 (by omega))
      linarith
    · have h1 := eq_tail (hstat n) (hatt n) hb1 hNJ
      have h2 := hn1 N (Finset.mem_range.2 (by omega))
      have h3 := hN N le_rfl
      have h4 := hN J hNJ
      have h5 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hc0.le
      have h6 : (1 + D / R) * (θ + θ) = Real.sqrt ε / 2 := by
        rw [mul_add, hcθ]
        ring
      linarith
  exact (Real.sqrt_le_sqrt_iff hε.le).1 hsqrt

/-! ### Random fits: measurability -/

section Random

variable {Ω : Type*} [MeasurableSpace Ω]

omit [PseudoMetricSpace U] [SecondCountableTopology U] [BorelSpace U] in
/-- The iterates of a jointly measurable family of self-maps are jointly measurable. -/
@[blueprint "claim:lt-joint-iterate"
  (title := /-- Iterates of a jointly measurable family -/)
  (statement := /-- Let $(\Omega,\mathcal F)$ and $U_0$ be measurable spaces and let
  $\Phi:\Omega\times U_0\to U_0$ be measurable. Then for every $J\ge0$ the map
  $(\omega,u)\mapsto\Phi(\omega,\cdot)^J(u)$ is measurable on $\Omega\times U_0$. -/)]
theorem measurable_iterate_of_measurable_uncurry {Φ : Ω → U → U}
    (hΦ : Measurable fun p : Ω × U => Φ p.1 p.2) (J : ℕ) :
    Measurable fun p : Ω × U => (Φ p.1)^[J] p.2 := by
  /-- Induction on $J$: $\Phi(\omega,\cdot)^{J+1}(u)=\Phi(\omega,\Phi(\omega,\cdot)^J(u))$ is
  the composition of $\Phi$ with the measurable map
  $(\omega,u)\mapsto(\omega,\Phi(\omega,\cdot)^J(u))$. -/
  induction J with
  | zero => exact measurable_snd
  | succ J ih =>
    have h : (fun p : Ω × U => (Φ p.1)^[J + 1] p.2) = fun p => Φ p.1 ((Φ p.1)^[J] p.2) := by
      funext p
      exact Function.iterate_succ_apply' _ _ _
    rw [h]
    exact hΦ.comp (measurable_fst.prodMk ih)

/-- For a jointly measurable family of fitted maps, every risk `L_J` is a measurable function
of the training outcome. -/
@[blueprint "lem:lt-risk-measurable"
  (title := /-- Risks are measurable functions of the training outcome -/)
  (statement := /-- Let $U_0$ be a separable metric space with its Borel $\sigma$-algebra,
  $(\Omega,\mathcal F)$ a measurable space, $\widehat\Phi:\Omega\times U_0\to U_0$ jointly
  measurable, $\Phi_\ast:U_0\to U_0$ Borel measurable and $\Pi$ an s-finite measure on $U_0$.
  Then $\omega\mapsto L_J[\widehat\Phi(\omega,\cdot),\Pi]$ is measurable for every $J\ge0$
  (the risk is the Bochner integral of $e_J^2$). -/)]
theorem measurable_risk_of_measurable_uncurry {Φ : Ω → U → U} {Φstar : U → U}
    (hΦ : Measurable fun p : Ω × U => Φ p.1 p.2) (hstar : Measurable Φstar) (P : Measure U)
    [SFinite P] (J : ℕ) : Measurable fun ω => risk (Φ ω) Φstar P J := by
  /-- By \texttt{claim:lt-joint-iterate} the integrand
  $(\omega,u)\mapsto e_J(\widehat\Phi(\omega,\cdot);u)^2$ is jointly measurable; its integral
  in $u$ is a measurable function of $\omega$. -/
  have h1 : Measurable fun p : Ω × U => rolloutError (Φ p.1) Φstar J p.2 ^ 2 :=
    ((measurable_iterate_of_measurable_uncurry hΦ J).dist
      ((hstar.iterate J).comp measurable_snd)).pow_const 2
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

/-! ### Fixed horizons in probability (`eq:fixed-horizon`) -/

/-- Step 1 of the proof of `thm:uniform` for random fits: at each fixed horizon `J` the test
risk tends to `0` in probability. Neither `ass:attraction` nor the inclusions of supports
for `j ≥ J` are used, and the test law is a finite measure. -/
@[blueprint "lem:lt-fixed-horizon-probability"
  (title := /-- Consistency in probability at a fixed horizon -/)
  (statement := /-- Let $(\Omega,\mathcal F,\mathbb P)$ be the probability space of the
  training outcomes, let $\widehat\Phi_n:\Omega\times U_0\to U_0$ be jointly measurable for
  each $n$, let \texttt{ass:stat} hold for every outcome and let
  $\sup_n\operatorname{Lip}_{U_0}(\widehat\Phi_n)<\infty$ almost surely (the supremum may
  depend on the outcome). Let $\Pi_{\mathrm{train}},\Pi_{\mathrm{test}}$ be finite measures,
  $\Pi_j=(\Phi_\ast^j)_\#\Pi_{\mathrm{test}}$ and $J\ge0$, with
  $\operatorname{supp}\Pi_j\subseteq\operatorname{supp}\Pi_{\mathrm{train}}$ for $j<J$. If
  $L[\widehat\Phi_n,\Pi_{\mathrm{train}}]\to0$ in probability, then
  $L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]\to0$ in probability. -/)]
theorem tendstoInMeasure_risk_of_support_subset (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Φstar : U → U} {Φhat : ℕ → Ω → U → U} {D : ℝ} {Ptrain Ptest : Measure U}
    [IsFiniteMeasure Ptrain] [IsFiniteMeasure Ptest]
    (hmeas : ∀ n, Measurable fun p : Ω × U => Φhat n p.1 p.2)
    (hstat : ∀ n ω, StatAssumption Φstar (Φhat n ω) D)
    (hlip : ∀ᵐ ω ∂μ, ∃ L : ℝ≥0, ∀ n, LipschitzWith L (Φhat n ω))
    {J : ℕ} (hsupp : ∀ j < J, (Ptest.map Φstar^[j]).support ⊆ Ptrain.support)
    (htrain : TendstoInMeasure μ (fun n ω => risk (Φhat n ω) Φstar Ptrain 1) atTop 0) :
    TendstoInMeasure μ (fun n ω => risk (Φhat n ω) Φstar Ptest J) atTop 0 := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hstar : Measurable Φstar := (hstat 0 ω₀).measurable_target
  have hgm : ∀ n, AEStronglyMeasurable (fun ω => risk (Φhat n ω) Φstar Ptest J) μ := fun n =>
    (measurable_risk_of_measurable_uncurry (hmeas n) hstar Ptest J).aestronglyMeasurable
  /-- Every subsequence has a further subsequence along which the training risk tends to
  zero almost surely. For each such outcome with a finite common Lipschitz bound,
  \texttt{lem:lt-uniform-fixed-horizon} gives
  $L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]\to0$ along the subsequence. The subsequence
  criterion for convergence in probability gives the claim
  (\texttt{lem:lt-risk-measurable} for measurability). -/
  rw [exists_seq_tendstoInMeasure_atTop_iff hgm]
  intro ns hns
  obtain ⟨ns', hns', hae⟩ := (htrain.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns', hns', ?_⟩
  filter_upwards [hae, hlip] with ω h1 h3
  obtain ⟨L, hL⟩ := h3
  have h := (tendsto_sqrt_risk_of_support_subset (Φhat := fun i => Φhat (ns (ns' i)) ω)
    (Ptest := Ptest) (fun i => hstat _ ω) (fun i => hL _) hsupp h1).pow 2
  have h2 : ∀ i, Real.sqrt (risk (Φhat (ns (ns' i)) ω) Φstar Ptest J) ^ 2 =
      risk (Φhat (ns (ns' i)) ω) Φstar Ptest J := fun i =>
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  simpa only [h2, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    using h

/-- The display `eq:fixed-horizon` of the proof of `thm:uniform`: for each fixed `N`, the
largest test risk at the horizons `J ≤ N` tends to `0` in probability. -/
@[blueprint "eq:fixed-horizon"
  (title := /-- Fixed horizons -/)
  (statement := /-- Let $(\Omega,\mathcal F,\mathbb P)$ be the probability space of the
  training outcomes, let $\widehat\Phi_n:\Omega\times U_0\to U_0$ be jointly measurable for
  each $n$, let \texttt{ass:stat} hold for every outcome and let
  $\sup_n\operatorname{Lip}_{U_0}(\widehat\Phi_n)<\infty$ almost surely (the supremum may
  depend on the outcome). Let $\Pi_{\mathrm{train}},\Pi_{\mathrm{test}}$ be finite measures,
  $\Pi_j=(\Phi_\ast^j)_\#\Pi_{\mathrm{test}}$ and $N\ge0$, with
  $\operatorname{supp}\Pi_j\subseteq\operatorname{supp}\Pi_{\mathrm{train}}$ for $j<N$. If
  $L[\widehat\Phi_n,\Pi_{\mathrm{train}}]\to0$ in probability, then
  \[
   \max_{0\le J\le N}L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]\longrightarrow0
   \quad\text{in probability},
  \]
  that is, for every $\varepsilon>0$,
  $\mathbb P\{\exists J\le N:\ L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]>\varepsilon\}\to0$
  as $n\to\infty$. -/)]
theorem eq_fixed_horizon (μ : Measure Ω) [IsProbabilityMeasure μ] {Φstar : U → U}
    {Φhat : ℕ → Ω → U → U} {D : ℝ} {Ptrain Ptest : Measure U} [IsFiniteMeasure Ptrain]
    [IsFiniteMeasure Ptest] (hmeas : ∀ n, Measurable fun p : Ω × U => Φhat n p.1 p.2)
    (hstat : ∀ n ω, StatAssumption Φstar (Φhat n ω) D)
    (hlip : ∀ᵐ ω ∂μ, ∃ L : ℝ≥0, ∀ n, LipschitzWith L (Φhat n ω))
    {N : ℕ} (hsupp : ∀ j < N, (Ptest.map Φstar^[j]).support ⊆ Ptrain.support)
    (htrain : TendstoInMeasure μ (fun n ω => risk (Φhat n ω) Φstar Ptrain 1) atTop 0) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ∃ J ≤ N, ε < risk (Φhat n ω) Φstar Ptest J}) atTop
      (𝓝 0) := by
  intro ε hε
  /-- Step 1. For each $J\le N$,
  $\mathbb P\{L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]>\varepsilon\}\to0$ by
  \texttt{lem:lt-fixed-horizon-probability}. -/
  have hJ : ∀ J ∈ Finset.range (N + 1),
      Tendsto (fun n => μ {ω | ε < risk (Φhat n ω) Φstar Ptest J}) atTop (𝓝 0) := by
    intro J hJN
    have hJN' : J < N + 1 := Finset.mem_range.1 hJN
    have h := tendstoInMeasure_iff_dist.1 (tendstoInMeasure_risk_of_support_subset μ hmeas
      hstat hlip (J := J) (fun j hj => hsupp j (by omega)) htrain) ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, Real.dist_eq, sub_zero] at hω ⊢
    exact hω.le.trans (le_abs_self _)
  /-- Step 2. The event $\{\exists J\le N:\ L_J>\varepsilon\}$ is the union of these $N+1$
  events; its probability is at most the sum of their probabilities. -/
  have hsum := tendsto_finsetSum (Finset.range (N + 1)) hJ
  rw [Finset.sum_const_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => ?_
  calc μ {ω | ∃ J ≤ N, ε < risk (Φhat n ω) Φstar Ptest J}
      ≤ μ (⋃ J ∈ Finset.range (N + 1), {ω | ε < risk (Φhat n ω) Φstar Ptest J}) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨J, hJN, hJε⟩ := hω
        exact Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le hJN)) hJε
    _ ≤ ∑ J ∈ Finset.range (N + 1), μ {ω | ε < risk (Φhat n ω) Φstar Ptest J} :=
        measure_biUnion_finset_le _ _

/-! ### `thm:uniform` -/

/-- The display `eq:uniform` of `thm:uniform`, under the hypothesis that the training risk
tends to `0` in probability: the supremum over all horizons of the test risk tends to `0` in
probability. -/
@[blueprint "eq:uniform"
  (title := /-- Uniform consistency, as convergence of the supremum -/)
  (statement := /-- Let $(\Omega,\mathcal F,\mathbb P)$ be the probability space of the
  training outcomes and let $\widehat\Phi_n:\Omega\times U_0\to U_0$ be jointly measurable
  for each $n$. Let \texttt{ass:stat} hold for every outcome, and for almost every outcome
  let \texttt{ass:attraction} hold with the same $u_\ast,R,\widehat\delta$ for all $n$ and
  let $\sup_n\operatorname{Lip}_{U_0}(\widehat\Phi_n)<\infty$ (the supremum may depend on the
  outcome). Let $\Pi_{\mathrm{test}}$ be a probability law, $\Pi_{\mathrm{train}}$ a finite
  measure and $\Pi_j=(\Phi_\ast^j)_\#\Pi_{\mathrm{test}}$, with
  $\operatorname{supp}\Pi_j\subseteq\operatorname{supp}\Pi_{\mathrm{train}}$ for each
  $j\ge0$. If $L[\widehat\Phi_n,\Pi_{\mathrm{train}}]\to0$ in probability, then, as
  $n\to\infty$,
  \[
   \sup_{J\ge0}L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]\longrightarrow0
   \quad\text{in probability}.
  \]
  The supremum is a measurable real function of the outcome, at most $D^2$. -/)]
theorem eq_uniform (μ : Measure Ω) [IsProbabilityMeasure μ] {Φstar : U → U}
    {Φhat : ℕ → Ω → U → U} {D : ℝ} {Ptrain Ptest : Measure U} [IsFiniteMeasure Ptrain]
    [IsProbabilityMeasure Ptest] {ustar : U} {R : ℝ} {δhat : ℝ≥0}
    (hmeas : ∀ n, Measurable fun p : Ω × U => Φhat n p.1 p.2)
    (hstat : ∀ n ω, StatAssumption Φstar (Φhat n ω) D)
    (hatt : ∀ᵐ ω ∂μ, ∀ n, AttractionAssumption Φstar (Φhat n ω) Ptest ustar R δhat)
    (hlip : ∀ᵐ ω ∂μ, ∃ L : ℝ≥0, ∀ n, LipschitzWith L (Φhat n ω))
    (hsupp : ∀ j : ℕ, (Ptest.map Φstar^[j]).support ⊆ Ptrain.support)
    (htrain : TendstoInMeasure μ (fun n ω => risk (Φhat n ω) Φstar Ptrain 1) atTop 0) :
    TendstoInMeasure μ (fun n ω => ⨆ J, risk (Φhat n ω) Φstar Ptest J) atTop 0 := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hstar : Measurable Φstar := (hstat 0 ω₀).measurable_target
  /-- Step 1. Each $L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]$ is a measurable function of the
  outcome (\texttt{lem:lt-risk-measurable}), hence so is the countable supremum over $J$,
  which is finite (\texttt{claim:lt-risk-bdd}). -/
  have hgm : ∀ n, AEStronglyMeasurable (fun ω => ⨆ J, risk (Φhat n ω) Φstar Ptest J) μ :=
    fun n => (Measurable.iSup fun J =>
      measurable_risk_of_measurable_uncurry (hmeas n) hstar Ptest J).aestronglyMeasurable
  /-- Step 2. By the subsequence criterion for convergence in probability it suffices to
  find, in every subsequence, a further subsequence along which the supremum tends to zero
  almost surely. Since the training risk tends to zero in probability, every subsequence has
  a further subsequence along which it tends to zero almost surely. -/
  rw [exists_seq_tendstoInMeasure_atTop_iff hgm]
  intro ns hns
  obtain ⟨ns', hns', hae⟩ := (htrain.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns', hns', ?_⟩
  /-- Step 3. Fix an outcome in the intersection of this event with the events of
  \texttt{ass:attraction} and of the common Lipschitz bound. Along the subsequence the maps
  satisfy the hypotheses of \texttt{lem:lt-uniform-deterministic}, so for every
  $\varepsilon>0$ the supremum over $J$ is eventually at most $\varepsilon$; it is
  nonnegative. -/
  filter_upwards [hae, hatt, hlip] with ω h1 h2 h3
  obtain ⟨L, hL⟩ := h3
  have hcore := uniform_of_tendsto_risk (Φhat := fun i => Φhat (ns (ns' i)) ω)
    (fun i => hstat _ ω) (fun i => h2 _) (fun i => hL _) hsupp h1
  rw [Pi.zero_apply]
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le ?_,
    fun a ha => ?_⟩
  · exact (risk_le_sq_of_statAssumption (hstat _ ω) 0).1.trans
      (le_ciSup (bddAbove_range_risk (hstat _ ω)) 0)
  · filter_upwards [hcore (a / 2) (half_pos ha)] with i hi
    exact (ciSup_le hi).trans_lt (half_lt_self ha)

/-- `thm:uniform` of the draft (uniform consistency), under the hypothesis that the training
risk tends to `0` in probability: for every `ε > 0`, the probability that the test risk
exceeds `ε` at some horizon tends to `0`. -/
@[blueprint "thm:uniform"
  (title := /-- Uniform consistency -/)
  (statement := /-- We take all training outcomes on one probability space
  $(\Omega,\mathcal F,\mathbb P)$; $\widehat\Phi_n:\Omega\times U_0\to U_0$ is jointly
  measurable for each $n$ and \texttt{ass:stat} holds for every outcome. Let
  \texttt{ass:attraction} hold with the same $u_\ast,R,\widehat\delta$ for all $n$, and let
  $\sup_n\operatorname{Lip}_{U_0}(\widehat\Phi_n)<\infty$, both almost surely, with a
  possibly random supremum. Suppose $L[\widehat\Phi_n,\Pi_{\mathrm{train}}]\to0$ in
  probability (this holds if \texttt{eq:good} holds for every $n$ with
  $\varepsilon_n\to0$ in probability and $\zeta_n\to0$). If
  \[
   \operatorname{supp}\Pi_j\subseteq\operatorname{supp}\Pi_{\mathrm{train}}
   \quad\text{for each }j\ge0,
  \]
  then, as $n\to\infty$,
  \[
   \sup_{J\ge0}L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]\longrightarrow0
   \quad\text{in probability}:
  \]
  for every $\varepsilon>0$,
  $\mathbb P\{\exists J\ge0:\ L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]>\varepsilon\}\to0$.
  Here $\Pi_{\mathrm{test}}$ is a probability law and $\Pi_{\mathrm{train}}$ a finite
  measure. -/)]
theorem thm_uniform (μ : Measure Ω) [IsProbabilityMeasure μ] {Φstar : U → U}
    {Φhat : ℕ → Ω → U → U} {D : ℝ} {Ptrain Ptest : Measure U} [IsFiniteMeasure Ptrain]
    [IsProbabilityMeasure Ptest] {ustar : U} {R : ℝ} {δhat : ℝ≥0}
    (hmeas : ∀ n, Measurable fun p : Ω × U => Φhat n p.1 p.2)
    (hstat : ∀ n ω, StatAssumption Φstar (Φhat n ω) D)
    (hatt : ∀ᵐ ω ∂μ, ∀ n, AttractionAssumption Φstar (Φhat n ω) Ptest ustar R δhat)
    (hlip : ∀ᵐ ω ∂μ, ∃ L : ℝ≥0, ∀ n, LipschitzWith L (Φhat n ω))
    (hsupp : ∀ j : ℕ, (Ptest.map Φstar^[j]).support ⊆ Ptrain.support)
    (htrain : TendstoInMeasure μ (fun n ω => risk (Φhat n ω) Φstar Ptrain 1) atTop 0) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ∃ J, ε < risk (Φhat n ω) Φstar Ptest J}) atTop (𝓝 0) := by
  intro ε hε
  /-- Step 1. By \texttt{eq:uniform}, the real-valued supremum
  $S_n=\sup_{J\ge0}L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]$ tends to zero in probability:
  $\mathbb P\{S_n\ge\varepsilon\}\to0$. -/
  have h := tendstoInMeasure_iff_dist.1
    (eq_uniform μ hmeas hstat hatt hlip hsupp htrain) ε hε
  /-- Step 2. If $L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]>\varepsilon$ for some $J$, then
  $S_n\ge\varepsilon$, because the risks are bounded above (\texttt{claim:lt-risk-bdd}). -/
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  obtain ⟨J, hJ⟩ := hω
  have h1 := le_ciSup (bddAbove_range_risk (P := Ptest) (hstat n ω)) J
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, Real.dist_eq, sub_zero]
  exact (hJ.le.trans h1).trans (le_abs_self _)

/-! ### From the one-step bound `eq:good` -/

/-- The one-step bound `eq:good` with `ε_n → 0` in probability and `ζ_n → 0` implies that
the bounded quantity tends to `0` in probability. Stated for arbitrary nonnegative random
variables `r n` in place of the training risks. -/
@[blueprint "lem:lt-good-in-probability"
  (title := /-- From the one-step bound to convergence in probability -/)
  (statement := /-- Let $(\Omega,\mathcal F,\mathbb P)$ be a probability space and let
  $r_n,\varepsilon_n:\Omega\to[0,\infty)$ and $\zeta_n\in\mathbb R$ be such that the event
  $\{r_n\le\varepsilon_n^2\}$ is measurable up to a null set and
  \[
   \mathbb P\{r_n\le\varepsilon_n^2\}\ge1-\zeta_n\qquad(n\ge0).
  \]
  If $\varepsilon_n\to0$ in probability and $\zeta_n\to0$, then $r_n\to0$ in probability.
  With $r_n=L[\widehat\Phi_n,\Pi_{\mathrm{train}}]$ the display is \texttt{eq:good}. -/)]
theorem tendstoInMeasure_risk_of_good (μ : Measure Ω) [IsProbabilityMeasure μ]
    {r ε : ℕ → Ω → ℝ} {ζ : ℕ → ℝ} (hr : ∀ n ω, 0 ≤ r n ω) (hε0 : ∀ n ω, 0 ≤ ε n ω)
    (hgoodm : ∀ n, NullMeasurableSet {ω | r n ω ≤ ε n ω ^ 2} μ)
    (hgood : ∀ n, 1 - ζ n ≤ μ.real {ω | r n ω ≤ ε n ω ^ 2})
    (hε : TendstoInMeasure μ ε atTop 0) (hζ : Tendsto ζ atTop (𝓝 0)) :
    TendstoInMeasure μ r atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hε ⊢
  intro η hη
  /-- For $\eta>0$, the event $\{r_n\ge\eta\}$ is contained in the union of the complement
  of $\{r_n\le\varepsilon_n^2\}$ and of $\{\varepsilon_n\ge\sqrt\eta\}$. Hence
  $\mathbb P\{r_n\ge\eta\}\le\zeta_n+\mathbb P\{\varepsilon_n\ge\sqrt\eta\}\to0$. -/
  have h1 := hε (Real.sqrt η) (Real.sqrt_pos.2 hη)
  have h2 : Tendsto (fun n => ζ n + μ.real {ω | Real.sqrt η ≤ dist (ε n ω) ((0 : Ω → ℝ) ω)})
      atTop (𝓝 0) := by
    simpa using hζ.add h1
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) h2
  have hsub : {ω | η ≤ dist (r n ω) ((0 : Ω → ℝ) ω)} ⊆
      {ω | r n ω ≤ ε n ω ^ 2}ᶜ ∪ {ω | Real.sqrt η ≤ dist (ε n ω) ((0 : Ω → ℝ) ω)} := by
    intro ω hω
    by_cases hg : r n ω ≤ ε n ω ^ 2
    · right
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, Real.dist_eq, sub_zero] at hω ⊢
      rw [abs_of_nonneg (hr n ω)] at hω
      rw [abs_of_nonneg (hε0 n ω)]
      exact (Real.sqrt_le_left (hε0 n ω)).2 (hω.trans hg)
    · left
      exact hg
  calc μ.real {ω | η ≤ dist (r n ω) ((0 : Ω → ℝ) ω)}
      ≤ μ.real ({ω | r n ω ≤ ε n ω ^ 2}ᶜ ∪
          {ω | Real.sqrt η ≤ dist (ε n ω) ((0 : Ω → ℝ) ω)}) := measureReal_mono hsub
    _ ≤ μ.real {ω | r n ω ≤ ε n ω ^ 2}ᶜ +
          μ.real {ω | Real.sqrt η ≤ dist (ε n ω) ((0 : Ω → ℝ) ω)} := measureReal_union_le _ _
    _ ≤ ζ n + μ.real {ω | Real.sqrt η ≤ dist (ε n ω) ((0 : Ω → ℝ) ω)} := by
        rw [probReal_compl_eq_one_sub₀ (hgoodm n)]
        linarith [hgood n]

/-- `thm:uniform` with the hypotheses of the draft: the one-step bound `eq:good` for every
`n`, with `ε_n → 0` in probability and `ζ_n → 0`. Both forms of the conclusion. -/
@[blueprint "cor:lt-uniform-good"
  (title := /-- Uniform consistency from the one-step bound -/)
  (statement := /-- We take all training outcomes on one probability space
  $(\Omega,\mathcal F,\mathbb P)$; $\widehat\Phi_n:\Omega\times U_0\to U_0$ is jointly
  measurable for each $n$ and \texttt{ass:stat} holds for every outcome. Assume
  \texttt{eq:good} for every $n$,
  \[
   \mathbb P\{L[\widehat\Phi_n,\Pi_{\mathrm{train}}]\le\varepsilon_n^2\}\ge1-\zeta_n ,
  \]
  where $\varepsilon_n\ge0$ is measurable. Let \texttt{ass:attraction} hold with the same
  $u_\ast,R,\widehat\delta$ for all $n$. Suppose $\varepsilon_n\to0$ in probability,
  $\zeta_n\to0$, and $\sup_n\operatorname{Lip}_{U_0}(\widehat\Phi_n)<\infty$ almost surely,
  with a possibly random supremum. If
  $\operatorname{supp}\Pi_j\subseteq\operatorname{supp}\Pi_{\mathrm{train}}$ for each
  $j\ge0$, then, as $n\to\infty$,
  \[
   \sup_{J\ge0}L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]\longrightarrow0
   \quad\text{in probability},
  \]
  and for every $\eta>0$,
  $\mathbb P\{\exists J\ge0:\ L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]>\eta\}\to0$. -/)]
theorem thm_uniform_of_good (μ : Measure Ω) [IsProbabilityMeasure μ] {Φstar : U → U}
    {Φhat : ℕ → Ω → U → U} {D : ℝ} {Ptrain Ptest : Measure U} [IsFiniteMeasure Ptrain]
    [IsProbabilityMeasure Ptest] {ustar : U} {R : ℝ} {δhat : ℝ≥0} {ε : ℕ → Ω → ℝ} {ζ : ℕ → ℝ}
    (hmeas : ∀ n, Measurable fun p : Ω × U => Φhat n p.1 p.2)
    (hstat : ∀ n ω, StatAssumption Φstar (Φhat n ω) D)
    (hatt : ∀ᵐ ω ∂μ, ∀ n, AttractionAssumption Φstar (Φhat n ω) Ptest ustar R δhat)
    (hlip : ∀ᵐ ω ∂μ, ∃ L : ℝ≥0, ∀ n, LipschitzWith L (Φhat n ω))
    (hsupp : ∀ j : ℕ, (Ptest.map Φstar^[j]).support ⊆ Ptrain.support)
    (hεm : ∀ n, AEMeasurable (ε n) μ) (hε0 : ∀ n ω, 0 ≤ ε n ω)
    (hgood : ∀ n, 1 - ζ n ≤ μ.real {ω | risk (Φhat n ω) Φstar Ptrain 1 ≤ ε n ω ^ 2})
    (hε : TendstoInMeasure μ ε atTop 0) (hζ : Tendsto ζ atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n ω => ⨆ J, risk (Φhat n ω) Φstar Ptest J) atTop 0 ∧
      ∀ η > 0, Tendsto (fun n => μ {ω | ∃ J, η < risk (Φhat n ω) Φstar Ptest J}) atTop
        (𝓝 0) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hstar : Measurable Φstar := (hstat 0 ω₀).measurable_target
  /-- The training risk is a measurable function of the outcome
  (\texttt{lem:lt-risk-measurable}) and $\varepsilon_n$ is measurable, so the event of
  \texttt{eq:good} is measurable. By \texttt{lem:lt-good-in-probability},
  $L[\widehat\Phi_n,\Pi_{\mathrm{train}}]\to0$ in probability; apply \texttt{eq:uniform}
  and \texttt{thm:uniform}. -/
  have htrain : TendstoInMeasure μ (fun n ω => risk (Φhat n ω) Φstar Ptrain 1) atTop 0 :=
    tendstoInMeasure_risk_of_good μ (fun n ω => integral_nonneg fun _ => sq_nonneg _) hε0
      (fun n => nullMeasurableSet_le
        (measurable_risk_of_measurable_uncurry (hmeas n) hstar Ptrain 1).aemeasurable
        ((hεm n).pow_const 2)) hgood hε hζ
  exact ⟨eq_uniform μ hmeas hstat hatt hlip hsupp htrain,
    thm_uniform μ hmeas hstat hatt hlip hsupp htrain⟩

end Random

end LongTime
