import LongTime.Setting.Rollout
import LongTime.Stat.LocalBound
import NeuralOperator.ToMathlib.BallContraction

/-!
# Limiting test risk

Statements of `thm:late` (with its displays `eq:late` and `eq:mass`), of the second part of
the remark `rem:known` on a known equilibrium and of `cor:power` of the draft, with proofs.
`tendsto_risk_of_isFixedPt` is the analytic core of `eq:late` for a given fixed point of the
model in the ball; `exists_tendsto_risk` is the form of `eq:late` used downstream
(`L_J → d ^ 2` with `d ≤ D` and `d ≤ b / (1 - \hat δ)`).

## Encoding and deviations from the draft

* **One fixed map.** The draft speaks of a random fit `\hat Φ_n` and of conditions holding
  almost surely. `thm:late` and `cor:power` are deterministic statements about one Borel
  measurable map `Φhat`: there is no probability space of training outcomes here.
  "On the event `eq:good`" becomes the hypothesis `risk Φhat Φstar Ptrain 1 ≤ ε ^ 2`.
* **State space.** `U` is a complete separable metric space with its Borel σ-algebra
  (`[MetricSpace U] [CompleteSpace U] [SecondCountableTopology U] [MeasurableSpace U]
  [BorelSpace U]`); `StatAssumption Φstar Φhat D` gives the bound `D` of the diameter, a
  Lipschitz target map and a measurable model. With probability measures `Ptest`, `Ptrain`
  all integrands of `risk` and of `AttractionAssumption.attraction` are bounded and
  measurable, hence integrable: no Bochner integral in this file takes a junk value.
* **Fixed point.** `\hat u_{*,n}` is not chosen: the statements assert the existence of a
  point of the closed ball that is the unique fixed point of the model there and has the
  stated properties.
* **`eq:late`** is stated as in the draft, `√(L_J) → ‖\hat u_* - u_*‖`. The proof does not
  use the triangle inequality in `L²`: with `d = ‖\hat u_* - u_*‖` and `D` the bound of the
  diameter, `|e_J² - d²| ≤ 2 D (‖\hat u_J - \hat u_*‖ + ‖u_J - u_*‖)` pointwise, the first mean
  tends to `0` by dominated convergence and the second by Jensen's inequality and the
  mean-square attraction; then `L_J → d²` and the square root is continuous.
* **`eq:mass`.** `η_* = Lip(\hat Φ - Φ_*)` on the closed ball needs a linear structure; the
  draft uses it only through `b_n ≤ e_1(\hat Φ; w) + η_* ‖w - u_*‖` for `w` in the ball,
  which is the hypothesis here. The infimum over `0 < r ≤ R` is written as "for every such
  `r`". `eq_mass` only needs `Ptrain (B_r(u_*)) > 0` for the radius used; `thm_late` states
  it under `u_* ∈ supp Ptrain` as in the draft (`MeasureTheory.Measure.support`).
* **`rem:known`** (the part on `thm:late`) is `rem_known_late`: if `\hat Φ(u_*) = u_*`, then
  `L_J → 0`. Of the hypotheses of `thm_late` it uses `ass:stat` (the bound of the diameter
  and the measurability of both maps; the Lipschitz bound of the target map enters only
  through measurability), `ass:attraction` and the almost sure entry of the predictions into
  the ball. The bound `b_n ≤ (1 - \hat δ) R` holds automatically, the second part of
  `thm:late` (`eq:mass`: the support of the training law, `η_*`, the training risk and the
  training mass of balls) is not used ("without a local mass condition"; no training law
  appears in the statement), and the state space need not be complete, because the fixed
  point of the model in the ball is `u_*` itself. "For each fixed `n`" is the standing
  convention of this file (one fixed map).
* **`cor:power`.** `lim_J L_J ≤ c` is written `∃ ℓ, Tendsto (L_J) (𝓝 ℓ) ∧ ℓ ≤ c` (the limit
  exists by `eq:late`). Real powers are `Real.rpow`; for `ε = 0` the bound is `0`
  (`0 ^ x = 0` for `x ≠ 0`), which is the draft's limiting case `r ↓ 0`. The mass condition
  implies `u_* ∈ supp Ptrain`, so the support hypothesis is not repeated. The variant with
  an atom at `u_*` mentioned in the draft's proof is `cor_power_atom`.
-/

open MeasureTheory Filter Topology Metric Function
open scoped ENNReal NNReal

namespace LongTime

variable {U : Type*} [MetricSpace U] [CompleteSpace U] [SecondCountableTopology U]
  [MeasurableSpace U] [BorelSpace U]
  {Φstar Φhat : U → U} {ustar : U} {R D : ℝ} {δhat : ℝ≥0}

/-! ### Auxiliary lemmas: measurability, integrability, Jensen -/

omit [CompleteSpace U] [SecondCountableTopology U] in
/-- Under `StatAssumption` the target map is Borel measurable (it is Lipschitz). -/
theorem StatAssumption.measurable_true (hstat : StatAssumption Φstar Φhat D) :
    Measurable Φstar := by
  obtain ⟨K, hK⟩ := hstat.lipschitz_true
  exact hK.continuous.measurable

omit [MetricSpace U] [CompleteSpace U] [SecondCountableTopology U] [BorelSpace U] in
/-- Under `StatAssumption` the bound `D` of the diameter is nonnegative as soon as the state
space has a point. -/
theorem StatAssumption.D_nonneg [PseudoMetricSpace U] (hstat : StatAssumption Φstar Φhat D)
    (u : U) : 0 ≤ D := by
  simpa using hstat.dist_le u u

omit [CompleteSpace U] in
/-- Under `StatAssumption` the rollout error is a Borel measurable function of the input. -/
theorem measurable_rolloutError (hstat : StatAssumption Φstar Φhat D) (J : ℕ) :
    Measurable (rolloutError Φhat Φstar J) :=
  (hstat.measurable_model.iterate J).dist (hstat.measurable_true.iterate J)

omit [CompleteSpace U] in
/-- Under `StatAssumption` the squared rollout error is integrable with respect to every
finite measure: it is measurable and bounded by `D ^ 2`. -/
theorem integrable_rolloutError_sq {P : Measure U} [IsFiniteMeasure P]
    (hstat : StatAssumption Φstar Φhat D) (J : ℕ) :
    Integrable (fun u => rolloutError Φhat Φstar J u ^ 2) P := by
  refine Integrable.of_bound ((measurable_rolloutError hstat J).pow_const 2).aestronglyMeasurable
    (D ^ 2) (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ dist_nonneg (hstat.dist_le _ _) 2

omit [MetricSpace U] [CompleteSpace U] [SecondCountableTopology U] [BorelSpace U] in
/-- Jensen's inequality for the square under a probability measure:
`(∫ q) ^ 2 ≤ ∫ q ^ 2` (nonnegativity of the variance). -/
theorem sq_integral_le_integral_sq {P : Measure U} [IsProbabilityMeasure P] {q : U → ℝ}
    (hq : MemLp q 2 P) : (∫ u, q u ∂P) ^ 2 ≤ ∫ u, q u ^ 2 ∂P := by
  have h := ProbabilityTheory.variance_nonneg q P
  rw [ProbabilityTheory.variance_eq_sub hq] at h
  simpa using sub_nonneg.1 h

/-! ### `thm:late` -/

omit [CompleteSpace U] in
/-- Core of `eq:late`, for an arbitrary fixed point `uhat` of the model in the ball: the test
risk `L_J` converges to `dist uhat ustar ^ 2` and its root to `dist uhat ustar`. The state
space need not be complete (the fixed point is given). -/
@[blueprint "claim:lt-late-fixed-limit"
  (title := /-- Limiting test risk at a fixed point of the model -/)
  (statement := /-- Let \texttt{ass:stat} and \texttt{ass:attraction} hold and set
  $b_n=e_1(\widehat\Phi_n;u_\ast)$. Suppose $b_n\le(1-\widehat\delta)R$ and, for
  $\Pi_{\mathrm{test}}$-almost every $u_0$, some $j$ satisfies
  $\widehat\Phi_n^j(u_0)\in\overline B_R(u_\ast)$. If $\widehat u\in\overline B_R(u_\ast)$
  is a fixed point of $\widehat\Phi_n$, then
  \[
   \lim_{J\to\infty}L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]=\|\widehat u-u_\ast\|_X^2,
   \qquad
   \lim_{J\to\infty}\sqrt{L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]}
   =\|\widehat u-u_\ast\|_X .
  \]
  The state space need not be complete. -/)]
theorem tendsto_risk_of_isFixedPt {Ptest : Measure U} [IsProbabilityMeasure Ptest]
    (hstat : StatAssumption Φstar Φhat D)
    (hattr : AttractionAssumption Φstar Φhat Ptest ustar R δhat)
    (hb : dist (Φhat ustar) ustar ≤ (1 - δhat) * R)
    (hentry : ∀ᵐ u ∂Ptest, ∃ j : ℕ, Φhat^[j] u ∈ closedBall ustar R)
    {uhat : U} (hmem : uhat ∈ closedBall ustar R) (hfix : IsFixedPt Φhat uhat) :
    Tendsto (fun J => risk Φhat Φstar Ptest J) atTop (𝓝 (dist uhat ustar ^ 2)) ∧
    Tendsto (fun J => Real.sqrt (risk Φhat Φstar Ptest J)) atTop (𝓝 (dist uhat ustar)) := by
  have hK := hattr.δhat_lt_one
  have hlip := hattr.lip_model
  have hmΦhat : Measurable Φhat := hstat.measurable_model
  have hmΦstar : Measurable Φstar := hstat.measurable_true
  have hD : 0 ≤ D := hstat.D_nonneg ustar
  set d : ℝ := dist uhat ustar with hd
  have hd0 : 0 ≤ d := dist_nonneg
  have hdD : d ≤ D := hstat.dist_le _ _
  set p : ℕ → U → ℝ := fun J u => dist (Φhat^[J] u) uhat with hp
  set q : ℕ → U → ℝ := fun J u => dist (Φstar^[J] u) ustar with hq
  have hpm : ∀ J, Measurable (p J) := fun J => (hmΦhat.iterate J).dist measurable_const
  have hqm : ∀ J, Measurable (q J) := fun J => (hmΦstar.iterate J).dist measurable_const
  have hpD : ∀ J u, ‖p J u‖ ≤ D := fun J u => by
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    exact hstat.dist_le _ _
  have hqD : ∀ J u, ‖q J u‖ ≤ D := fun J u => by
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    exact hstat.dist_le _ _
  have hpi : ∀ J, Integrable (p J) Ptest := fun J =>
    Integrable.of_bound (hpm J).aestronglyMeasurable D (ae_of_all _ (hpD J))
  have hqi : ∀ J, Integrable (q J) Ptest := fun J =>
    Integrable.of_bound (hqm J).aestronglyMeasurable D (ae_of_all _ (hqD J))
  /-- Step 1. For almost every test input, the prediction enters the ball in finite time,
  stays there and converges to $\widehat u$ (\texttt{lem:tm-ball-rate}). All
  distances are bounded by $\operatorname{diam}(U_0)$; dominated convergence gives
  $\mathbb E\|\widehat u_J-\widehat u\|\to0$. -/
  have hp_ae : ∀ᵐ u ∂Ptest, Tendsto (fun J => p J u) atTop (𝓝 0) := by
    filter_upwards [hentry] with u hu
    obtain ⟨j, hj⟩ := hu
    rw [← tendsto_add_atTop_iff_nat j]
    have hgeo : Tendsto (fun k : ℕ => (δhat : ℝ) ^ k * (2 * R)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one δhat.coe_nonneg
        (by exact_mod_cast hK)).mul_const (2 * R)
      simpa using this
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hgeo
    simp only [hp]
    rw [Function.iterate_add_apply]
    exact (hlip.dist_iterate_fixedPoint_le hb hmem hfix hj k).2
  have hp_int : Tendsto (fun J => ∫ u, p J u ∂Ptest) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := Ptest) (F := p)
      (f := fun _ => (0 : ℝ)) (fun _ => D) (fun J => (hpm J).aestronglyMeasurable)
      (integrable_const D) (fun J => ae_of_all _ (hpD J)) hp_ae
    simpa using this
  /-- Step 2. The mean-square attraction of the true states and Jensen's inequality
  $\mathbb E\|u_J-u_\ast\|\le(\mathbb E\|u_J-u_\ast\|^2)^{1/2}$ (the test law is a
  probability measure) give $\mathbb E\|u_J-u_\ast\|\to0$. -/
  have hq_int : Tendsto (fun J => ∫ u, q J u ∂Ptest) atTop (𝓝 0) := by
    have hsq : Tendsto (fun J => Real.sqrt (∫ u, q J u ^ 2 ∂Ptest)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hattr.attraction
      rw [Real.sqrt_zero] at this
      exact this
    refine squeeze_zero (fun J => integral_nonneg fun u => dist_nonneg) (fun J => ?_) hsq
    refine Real.le_sqrt_of_sq_le ?_
    exact sq_integral_le_integral_sq
      (MemLp.of_bound (hqm J).aestronglyMeasurable D (ae_of_all _ (hqD J)))
  /-- Step 3. By the triangle inequality,
  $\big|e_J(\widehat\Phi_n;u_0)-\|\widehat u-u_\ast\|\big|
  \le\|\widehat u_J-\widehat u\|+\|u_J-u_\ast\|$, and both
  $e_J$ and $\|\widehat u-u_\ast\|$ are at most $\operatorname{diam}(U_0)$. Hence
  $\big|L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]-\|\widehat u-u_\ast\|^2\big|
  \le2\operatorname{diam}(U_0)\bigl(\mathbb E\|\widehat u_J-\widehat u\|
  +\mathbb E\|u_J-u_\ast\|\bigr)\to0$. -/
  have hpt : ∀ J u, |rolloutError Φhat Φstar J u ^ 2 - d ^ 2| ≤ 2 * D * (p J u + q J u) := by
    intro J u
    have hf0 : 0 ≤ rolloutError Φhat Φstar J u := dist_nonneg
    have hfD : rolloutError Φhat Φstar J u ≤ D := hstat.dist_le _ _
    have hp0 : 0 ≤ p J u := dist_nonneg
    have hq0 : 0 ≤ q J u := dist_nonneg
    have h1 : rolloutError Φhat Φstar J u ≤ p J u + d + q J u := by
      have := dist_triangle4 (Φhat^[J] u) uhat ustar (Φstar^[J] u)
      simp only [rolloutError, hp, hq, hd]
      rw [dist_comm (Φstar^[J] u) ustar]
      exact this
    have h2 : d ≤ p J u + rolloutError Φhat Φstar J u + q J u := by
      have := dist_triangle4 uhat (Φhat^[J] u) (Φstar^[J] u) ustar
      simp only [rolloutError, hp, hq, hd]
      rw [dist_comm (Φhat^[J] u) uhat]
      exact this
    have h3 : |rolloutError Φhat Φstar J u - d| ≤ p J u + q J u := by
      rw [abs_le]; constructor <;> linarith
    have h4 : |rolloutError Φhat Φstar J u + d| ≤ 2 * D := by
      rw [abs_of_nonneg (by linarith)]; linarith
    calc |rolloutError Φhat Φstar J u ^ 2 - d ^ 2|
        = |rolloutError Φhat Φstar J u + d| * |rolloutError Φhat Φstar J u - d| := by
          rw [← abs_mul]; congr 1; ring
      _ ≤ 2 * D * (p J u + q J u) := mul_le_mul h4 h3 (abs_nonneg _) (by linarith)
  have hrisk : ∀ J, |risk Φhat Φstar Ptest J - d ^ 2| ≤
      2 * D * (∫ u, p J u ∂Ptest + ∫ u, q J u ∂Ptest) := by
    intro J
    have hfi := integrable_rolloutError_sq (P := Ptest) hstat J
    have h1 : risk Φhat Φstar Ptest J - d ^ 2 =
        ∫ u, (rolloutError Φhat Φstar J u ^ 2 - d ^ 2) ∂Ptest := by
      rw [integral_sub hfi (integrable_const _), integral_const, probReal_univ, one_smul, risk]
    have h2 : ∫ u, 2 * D * (p J u + q J u) ∂Ptest =
        2 * D * (∫ u, p J u ∂Ptest + ∫ u, q J u ∂Ptest) := by
      rw [integral_const_mul, integral_add (hpi J) (hqi J)]
    rw [h1, ← h2]
    refine (abs_integral_le_integral_abs).trans (integral_mono ?_ ?_ (hpt J))
    · exact (hfi.sub (integrable_const _)).abs
    · exact ((hpi J).add (hqi J)).const_mul _
  have hlim : Tendsto (fun J => risk Φhat Φstar Ptest J) atTop (𝓝 (d ^ 2)) := by
    have hbound : Tendsto (fun J => 2 * D * (∫ u, p J u ∂Ptest + ∫ u, q J u ∂Ptest)) atTop
        (𝓝 0) := by
      have := (hp_int.add hq_int).const_mul (2 * D)
      simpa using this
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun J => dist_nonneg) (fun J => ?_) hbound
    rw [Real.dist_eq]
    exact hrisk J
  /-- Step 4. Take square roots:
  $\sqrt{L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]}\to\|\widehat u-u_\ast\|$. -/
  refine ⟨hlim, ?_⟩
  have := (Real.continuous_sqrt.tendsto (d ^ 2)).comp hlim
  rwa [Real.sqrt_sq hd0] at this

/-- First part of `thm:late` (`eq:late`): the model has a unique fixed point in the ball, the
root of the test risk converges to its distance from `u_*`, and the two bounds of `eq:limit`
hold for this limit. -/
@[blueprint "eq:late"
  (statement := /-- Let \texttt{ass:stat} and \texttt{ass:attraction} hold and set
  $b_n=e_1(\widehat\Phi_n;u_\ast)$. Suppose $b_n\le(1-\widehat\delta)R$ and, for
  $\Pi_{\mathrm{test}}$-almost every $u_0$, some $j$ satisfies
  $\widehat\Phi_n^j(u_0)\in\overline B_R(u_\ast)$. Then $\widehat\Phi_n$ has a unique fixed
  point $\widehat u_{\ast,n}$ in this ball and
  \[
   \lim_{J\to\infty}\sqrt{L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]}
   =\|\widehat u_{\ast,n}-u_\ast\|_X ,\qquad
   \frac{b_n}{1+\widehat\delta}\le\|\widehat u_{\ast,n}-u_\ast\|_X
   \le\frac{b_n}{1-\widehat\delta}.
  \]
  -/)]
theorem eq_late {Ptest : Measure U} [IsProbabilityMeasure Ptest]
    (hstat : StatAssumption Φstar Φhat D)
    (hattr : AttractionAssumption Φstar Φhat Ptest ustar R δhat)
    (hb : dist (Φhat ustar) ustar ≤ (1 - δhat) * R)
    (hentry : ∀ᵐ u ∂Ptest, ∃ j : ℕ, Φhat^[j] u ∈ closedBall ustar R) :
    ∃ uhat : U,
      (uhat ∈ closedBall ustar R ∧ IsFixedPt Φhat uhat ∧
        ∀ v ∈ closedBall ustar R, IsFixedPt Φhat v → v = uhat) ∧
      Tendsto (fun J => Real.sqrt (risk Φhat Φstar Ptest J)) atTop (𝓝 (dist uhat ustar)) ∧
      dist (Φhat ustar) ustar / (1 + δhat) ≤ dist uhat ustar ∧
      dist uhat ustar ≤ dist (Φhat ustar) ustar / (1 - δhat) := by
  /-- Step 1. The inequality $b_n\le(1-\widehat\delta)R$ makes $\overline B_R(u_\ast)$
  invariant under $\widehat\Phi_n$. Since the ball is complete and $\widehat\delta<1$, the
  contraction mapping theorem gives a unique fixed point $\widehat u_{\ast,n}$ in this ball
  (\texttt{lem:tm-ball-fixed-point}). The fixed-point identity gives
  $\big|b_n-\|\widehat u_{\ast,n}-u_\ast\|\big|\le\widehat\delta\|\widehat u_{\ast,n}-u_\ast\|$,
  hence the two bounds (\texttt{lem:tm-ball-fixed-lower}, \texttt{lem:tm-ball-fixed-upper});
  no contraction of the true map is used. -/
  have hK := hattr.δhat_lt_one
  have hlip := hattr.lip_model
  obtain ⟨uhat, ⟨hmem, hfix⟩, huniq⟩ := hlip.existsUnique_isFixedPt_mem_closedBall hK hb
  /-- Step 2. For this fixed point, \texttt{claim:lt-late-fixed-limit} gives
  $\sqrt{L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]}\to\|\widehat u_{\ast,n}-u_\ast\|$:
  almost every prediction enters the ball and converges to $\widehat u_{\ast,n}$, the true
  states converge to $u_\ast$ in mean square, and all distances are bounded by
  $\operatorname{diam}(U_0)$. -/
  exact ⟨uhat, ⟨hmem, hfix, fun v hv hfv => huniq v ⟨hv, hfv⟩⟩,
    (tendsto_risk_of_isFixedPt hstat hattr hb hentry hmem hfix).2,
    hlip.le_dist_fixedPoint hmem hfix, hlip.dist_fixedPoint_le hK hmem hfix⟩

omit [CompleteSpace U] in
/-- Second part of `thm:late` (`eq:mass`): the one-step error at `u_*` is controlled by the
one-step training risk and the training mass of a ball about `u_*`. -/
@[blueprint "eq:mass"
  (statement := /-- Let $b_n=e_1(\widehat\Phi_n;u_\ast)$. If
  $u_\ast\in\operatorname{supp}\Pi_{\mathrm{train}}$, set
  $\eta_\ast=\operatorname{Lip}_{\overline B_R(u_\ast)}(\widehat\Phi_n-\Phi_\ast)$. Then
  \[
   b_n\le\inf_{0<r\le R}
   \left\{\eta_\ast r+\sqrt{\frac{L[\widehat\Phi_n,\Pi_{\rm train}]}
   {\Pi_{\mathrm{train}}(B_r(u_\ast))}}\right\}.
  \]
  In Lean: for every $0<r\le R$ with $\Pi_{\mathrm{train}}(B_r(u_\ast))>0$ and every
  $\eta\ge0$ with $b_n\le e_1(\widehat\Phi_n;w)+\eta\|w-u_\ast\|_X$ on the ball. -/)]
theorem eq_mass {Ptrain : Measure U} [IsProbabilityMeasure Ptrain]
    (hstat : StatAssumption Φstar Φhat D) (hfix : Φstar ustar = ustar) {η : ℝ} (hη : 0 ≤ η)
    (hH : ∀ w ∈ closedBall ustar R,
      dist (Φhat ustar) ustar ≤ dist (Φhat w) (Φstar w) + η * dist w ustar)
    {r : ℝ} (hrR : r ≤ R) (hpos : 0 < Ptrain (ball ustar r)) :
    dist (Φhat ustar) ustar ≤
      η * r + Real.sqrt (risk Φhat Φstar Ptrain 1 / Ptrain.real (ball ustar r)) := by
  /-- Apply \texttt{lem:ball} to $h=e_1(\widehat\Phi_n;\cdot)$, which is measurable and
  bounded by $\operatorname{diam}(U_0)$, at the point $u_\ast$: $h(u_\ast)=b_n$ because
  $\Phi_\ast(u_\ast)=u_\ast$, and
  $\|h\|_{L^2(\Pi_{\rm train})}^2=L[\widehat\Phi_n,\Pi_{\rm train}]$. -/
  have hint := integrable_rolloutError_sq (P := Ptrain) hstat 1
  have hloc : ∀ w ∈ ball ustar r,
      rolloutError Φhat Φstar 1 ustar ≤ rolloutError Φhat Φstar 1 w + η * dist ustar w := by
    intro w hw
    have := hH w (closedBall_subset_closedBall hrR (ball_subset_closedBall hw))
    simp only [rolloutError, Function.iterate_one, hfix]
    rw [dist_comm ustar w]
    exact this
  have h1 := lem_ball (h := rolloutError Φhat Φstar 1) hint hη hloc hpos
  have h2 : rolloutError Φhat Φstar 1 ustar = dist (Φhat ustar) ustar := by
    simp only [rolloutError, Function.iterate_one, hfix]
  rw [h2, ← Real.sqrt_div (integral_nonneg fun w => sq_nonneg _)] at h1
  unfold risk
  exact h1

/-- `thm:late` of the draft (limiting test risk), for one fixed measurable map. -/
@[blueprint "thm:late"
  (statement := /-- Let \texttt{ass:attraction} hold and set
  $b_n=e_1(\widehat\Phi_n;u_\ast)$.
  Suppose $b_n\le(1-\widehat\delta)R$ and, for
  $\Pi_{\mathrm{test}}$-almost every $u_0$, some $j$ satisfies
  $\widehat\Phi_n^j(u_0)\in\overline B_R(u_\ast)$. Then $\widehat\Phi_n$ has a unique fixed
  point $\widehat u_{\ast,n}$ in this ball and
  \[
   \lim_{J\to\infty}\sqrt{L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]}
   =\|\widehat u_{\ast,n}-u_\ast\|_X .
  \]
  Both bounds
  $\frac{b_n}{1+\widehat\delta}\le\|\widehat u_{\ast,n}-u_\ast\|_X\le\frac{b_n}{1-\widehat\delta}$
  apply to this limit.
  If $u_\ast\in\operatorname{supp}\Pi_{\mathrm{train}}$, set
  $\eta_\ast=\operatorname{Lip}_{\overline B_R(u_\ast)}(\widehat\Phi_n-\Phi_\ast)$. Then
  \[
   b_n\le\inf_{0<r\le R}
   \left\{\eta_\ast r+\sqrt{\frac{L[\widehat\Phi_n,\Pi_{\rm train}]}
   {\Pi_{\mathrm{train}}(B_r(u_\ast))}}\right\}.
  \]
  -/)]
theorem thm_late {Ptest Ptrain : Measure U} [IsProbabilityMeasure Ptest]
    [IsProbabilityMeasure Ptrain] (hstat : StatAssumption Φstar Φhat D)
    (hattr : AttractionAssumption Φstar Φhat Ptest ustar R δhat)
    (hb : dist (Φhat ustar) ustar ≤ (1 - δhat) * R)
    (hentry : ∀ᵐ u ∂Ptest, ∃ j : ℕ, Φhat^[j] u ∈ closedBall ustar R) :
    (∃ uhat : U,
      (uhat ∈ closedBall ustar R ∧ IsFixedPt Φhat uhat ∧
        ∀ v ∈ closedBall ustar R, IsFixedPt Φhat v → v = uhat) ∧
      Tendsto (fun J => Real.sqrt (risk Φhat Φstar Ptest J)) atTop (𝓝 (dist uhat ustar)) ∧
      dist (Φhat ustar) ustar / (1 + δhat) ≤ dist uhat ustar ∧
      dist uhat ustar ≤ dist (Φhat ustar) ustar / (1 - δhat)) ∧
    (ustar ∈ Ptrain.support → ∀ η : ℝ, 0 ≤ η →
      (∀ w ∈ closedBall ustar R,
        dist (Φhat ustar) ustar ≤ dist (Φhat w) (Φstar w) + η * dist w ustar) →
      ∀ r : ℝ, 0 < r → r ≤ R →
        dist (Φhat ustar) ustar ≤
          η * r + Real.sqrt (risk Φhat Φstar Ptrain 1 / Ptrain.real (ball ustar r))) := by
  /-- The first part is \texttt{eq:late}. If $u_\ast$ is in the training support, every ball
  $B_r(u_\ast)$ has positive probability, and the second part is \texttt{eq:mass}. -/
  refine ⟨eq_late hstat hattr hb hentry, fun hsupp η hη hH r hr hrR => ?_⟩
  exact eq_mass hstat hattr.fixed hη hH hrR
    ((Measure.mem_support_iff_forall ustar).1 hsupp _ (ball_mem_nhds ustar hr))

omit [CompleteSpace U] in
/-- `rem:known` of the draft (a known equilibrium), second part: if the learned map fixes the
true fixed point `u_*`, then under the remaining hypotheses of `thm:late` (`ass:stat`,
`ass:attraction` and entry of almost every prediction into the ball) the test risk `L_J`
tends to zero. No training law, no local mass condition and no completeness of the state
space is used. -/
@[blueprint "rem:known-late"
  (title := /-- A known equilibrium: the limiting test risk -/)
  (statement := /-- If $u_\ast$ is known, we can restrict a class of time maps $\mathcal H$
  to $\{\Phi\in\mathcal H:\Phi(u_\ast)=u_\ast\}$. Then $e_1(\widehat\Phi;u_\ast)=0$. Under
  the remaining assumptions of \texttt{thm:late}, $L_J\to0$ for each fixed $n$, without a
  local mass condition.

  \emph{Formalization.} For one fixed measurable map $\widehat\Phi_n$ with
  $\widehat\Phi_n(u_\ast)=u_\ast$: let \texttt{ass:stat} and \texttt{ass:attraction} hold and
  suppose that for $\Pi_{\mathrm{test}}$-almost every $u_0$ some $j$ satisfies
  $\widehat\Phi_n^j(u_0)\in\overline B_R(u_\ast)$. Then $b_n=e_1(\widehat\Phi_n;u_\ast)=0$
  and
  \[
   \lim_{J\to\infty}L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]=0 .
  \]
  Compared with \texttt{thm:late}: the hypothesis $b_n\le(1-\widehat\delta)R$ holds
  automatically; the second part of that theorem (the bound of $b_n$ through the training
  risk and the training mass of balls about $u_\ast$) is not used, so no training law
  appears; the state space need not be complete, because the fixed point of
  $\widehat\Phi_n$ in the ball is $u_\ast$. -/)]
theorem rem_known_late {Ptest : Measure U} [IsProbabilityMeasure Ptest]
    (hstat : StatAssumption Φstar Φhat D)
    (hattr : AttractionAssumption Φstar Φhat Ptest ustar R δhat)
    (hentry : ∀ᵐ u ∂Ptest, ∃ j : ℕ, Φhat^[j] u ∈ closedBall ustar R)
    (hknown : Φhat ustar = ustar) :
    rolloutError Φhat Φstar 1 ustar = 0 ∧
    Tendsto (fun J => risk Φhat Φstar Ptest J) atTop (𝓝 0) := by
  /-- Step 1. Both maps fix $u_\ast$, so $b_n=e_1(\widehat\Phi_n;u_\ast)=0$; in particular
  $b_n\le(1-\widehat\delta)R$. -/
  have he : rolloutError Φhat Φstar 1 ustar = 0 := by
    simp [rolloutError, hknown, hattr.fixed]
  have hb : dist (Φhat ustar) ustar ≤ (1 - δhat) * R := by
    rw [hknown, dist_self]
    exact mul_nonneg (sub_nonneg.2 (by exact_mod_cast hattr.δhat_lt_one.le)) hattr.R_pos.le
  /-- Step 2. The point $u_\ast$ is a fixed point of $\widehat\Phi_n$ in the ball, so
  \texttt{claim:lt-late-fixed-limit} with $\widehat u=u_\ast$ gives
  $L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]\to\|u_\ast-u_\ast\|_X^2=0$. -/
  have h := (tendsto_risk_of_isFixedPt hstat hattr hb hentry
    (mem_closedBall_self hattr.R_pos.le) hknown).1
  rw [dist_self] at h
  exact ⟨he, by simpa using h⟩

/-- The form of `eq:late` used by `cor:power` and `thm:direct`: under the hypotheses of
`thm:late` the test risk `L_J` converges to `d ^ 2`, where the number `d ≥ 0` (the distance
of the fixed point of the model in the ball from `u_*`) satisfies `d ≤ D` and
`d ≤ b / (1 - \hat δ)`. -/
@[blueprint "claim:lt-late-limit"
  (statement := /-- Under the hypotheses of \texttt{eq:late}, with
  $d=\|\widehat u_{\ast,n}-u_\ast\|_X$,
  \[
   \lim_{J\to\infty}L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]=d^2,\qquad
   0\le d\le\min\left\{\operatorname{diam}(U_0),\frac{b_n}{1-\widehat\delta}\right\}.
  \]
  -/)]
theorem exists_tendsto_risk {Ptest : Measure U} [IsProbabilityMeasure Ptest]
    (hstat : StatAssumption Φstar Φhat D)
    (hattr : AttractionAssumption Φstar Φhat Ptest ustar R δhat)
    (hb : dist (Φhat ustar) ustar ≤ (1 - δhat) * R)
    (hentry : ∀ᵐ u ∂Ptest, ∃ j : ℕ, Φhat^[j] u ∈ closedBall ustar R) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ D ∧ d ≤ dist (Φhat ustar) ustar / (1 - δhat) ∧
      Tendsto (fun J => risk Φhat Φstar Ptest J) atTop (𝓝 (d ^ 2)) := by
  /-- Take $d=\|\widehat u_{\ast,n}-u_\ast\|$ from \texttt{eq:late}; it is at most
  $\operatorname{diam}(U_0)$, and $L_J=(\sqrt{L_J})^2\to d^2$ since $L_J\ge0$. -/
  obtain ⟨uhat, -, hT, -, hup⟩ := eq_late hstat hattr hb hentry
  refine ⟨dist uhat ustar, dist_nonneg, hstat.dist_le _ _, hup, (hT.pow 2).congr fun J => ?_⟩
  exact Real.sq_sqrt (integral_nonneg fun u => sq_nonneg _)

/-- `cor:power` of the draft (local training mass): under a power-law lower bound of the
training mass of balls about `u_*`, the limiting test risk is at most a power of the
one-step training risk. -/
@[blueprint "cor:power"
  (statement := /-- Under the assumptions of \texttt{thm:late}, suppose that for some
  $c_\Pi,\alpha>0$ and $0<R_0\le R$,
  \[
   \Pi_{\mathrm{train}}(B_r(u_\ast))\ge c_\Pi r^\alpha\quad(0<r\le R_0).
  \]
  On the event $L[\widehat\Phi_n,\Pi_{\mathrm{train}}]\le\varepsilon_n^2$, if
  $\varepsilon_n^{\frac{2}{\alpha+2}}\le R_0$, then
  \[
   \lim_{J\to\infty}L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]
   \le\frac{(\eta_\ast+c_\Pi^{-\frac{1}{2}})^2}{(1-\widehat\delta)^2}
   (\varepsilon_n^2)^{\frac{2}{\alpha+2}} .
  \]
  -/)]
theorem cor_power {Ptest Ptrain : Measure U} [IsProbabilityMeasure Ptest]
    [IsProbabilityMeasure Ptrain] (hstat : StatAssumption Φstar Φhat D)
    (hattr : AttractionAssumption Φstar Φhat Ptest ustar R δhat)
    (hb : dist (Φhat ustar) ustar ≤ (1 - δhat) * R)
    (hentry : ∀ᵐ u ∂Ptest, ∃ j : ℕ, Φhat^[j] u ∈ closedBall ustar R)
    {cP α R₀ η ε : ℝ} (hc : 0 < cP) (hα : 0 < α) (hR₀ : 0 < R₀) (hR₀R : R₀ ≤ R)
    (hmass : ∀ r : ℝ, 0 < r → r ≤ R₀ → cP * r ^ α ≤ Ptrain.real (ball ustar r))
    (hη : 0 ≤ η)
    (hH : ∀ w ∈ closedBall ustar R,
      dist (Φhat ustar) ustar ≤ dist (Φhat w) (Φstar w) + η * dist w ustar)
    (hε : 0 ≤ ε) (hgood : risk Φhat Φstar Ptrain 1 ≤ ε ^ 2)
    (hεR : ε ^ (2 / (α + 2)) ≤ R₀) :
    ∃ ℓ : ℝ, Tendsto (fun J => risk Φhat Φstar Ptest J) atTop (𝓝 ℓ) ∧
      ℓ ≤ (η + (Real.sqrt cP)⁻¹) ^ 2 / (1 - δhat) ^ 2 * (ε ^ 2) ^ (2 / (α + 2)) := by
  obtain ⟨d, hd0, -, hdb, hT⟩ := exists_tendsto_risk hstat hattr hb hentry
  refine ⟨d ^ 2, hT, ?_⟩
  have hδ : (0 : ℝ) < 1 - δhat := sub_pos.2 (by exact_mod_cast hattr.δhat_lt_one)
  set b : ℝ := dist (Φhat ustar) ustar with hbdef
  have hb0 : 0 ≤ b := dist_nonneg
  set ρ : ℝ := ε ^ (2 / (α + 2)) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hε _
  have hsc : 0 < Real.sqrt cP := Real.sqrt_pos.2 hc
  have key : b ≤ (η + (Real.sqrt cP)⁻¹) * ρ := by
    rcases hε.lt_or_eq with hpos | h0
    · /-- Step 1. If $\varepsilon_n>0$, use $r=\varepsilon_n^{\frac{2}{\alpha+2}}\le R_0$ in
      \texttt{eq:mass}, with $\Pi_{\rm train}(B_r(u_\ast))\ge c_\Pi r^\alpha$ and
      $\varepsilon_n^2=r^{\alpha+2}$:
      $b_n\le\eta_\ast r+c_\Pi^{-\frac12}\varepsilon_nr^{-\frac{\alpha}{2}}
      =(\eta_\ast+c_\Pi^{-\frac12})\varepsilon_n^{\frac{2}{\alpha+2}}$. -/
      have hρpos : 0 < ρ := Real.rpow_pos_of_pos hpos _
      have hcr : 0 < cP * ρ ^ α := mul_pos hc (Real.rpow_pos_of_pos hρpos _)
      have hm : cP * ρ ^ α ≤ Ptrain.real (ball ustar ρ) := hmass ρ hρpos hεR
      have hm0 : 0 < Ptrain.real (ball ustar ρ) := lt_of_lt_of_le hcr hm
      have hm' : 0 < Ptrain (ball ustar ρ) := (ENNReal.toReal_pos_iff.1 hm0).1
      have h1 := eq_mass hstat hattr.fixed hη hH (hεR.trans hR₀R) hm'
      have hε2 : ε ^ 2 = ρ ^ α * ρ ^ 2 := by
        rw [hρ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hε,
          ← Real.rpow_mul hε, ← Real.rpow_add hpos]
        congr 1
        have : α + 2 ≠ 0 := by positivity
        push_cast
        field_simp
      have h2 : risk Φhat Φstar Ptrain 1 / Ptrain.real (ball ustar ρ) ≤
          (ρ / Real.sqrt cP) ^ 2 :=
        calc risk Φhat Φstar Ptrain 1 / Ptrain.real (ball ustar ρ)
            ≤ ε ^ 2 / (cP * ρ ^ α) := div_le_div₀ (sq_nonneg _) hgood hcr hm
          _ = (ρ / Real.sqrt cP) ^ 2 := by
              rw [hε2, div_pow, Real.sq_sqrt hc.le]
              field_simp
      have h3 : Real.sqrt (risk Φhat Φstar Ptrain 1 / Ptrain.real (ball ustar ρ)) ≤
          ρ / Real.sqrt cP := by
        calc Real.sqrt (risk Φhat Φstar Ptrain 1 / Ptrain.real (ball ustar ρ))
            ≤ Real.sqrt ((ρ / Real.sqrt cP) ^ 2) := Real.sqrt_le_sqrt h2
          _ = ρ / Real.sqrt cP := Real.sqrt_sq (by positivity)
      calc b ≤ η * ρ + Real.sqrt (risk Φhat Φstar Ptrain 1 / Ptrain.real (ball ustar ρ)) := h1
        _ ≤ η * ρ + ρ / Real.sqrt cP := by linarith
        _ = (η + (Real.sqrt cP)⁻¹) * ρ := by ring
    · /-- Step 2. If $\varepsilon_n=0$, then $L[\widehat\Phi_n,\Pi_{\rm train}]=0$ and
      \texttt{eq:mass} gives $b_n\le\eta_\ast r$ for every $0<r\le R_0$; let $r\downarrow0$:
      $b_n=0$. -/
      have hρ' : ρ = 0 := by
        rw [hρ, ← h0, Real.zero_rpow (by positivity)]
      have hrisk : risk Φhat Φstar Ptrain 1 ≤ 0 := by simpa [← h0] using hgood
      have hsmall : ∀ r : ℝ, 0 < r → r ≤ R₀ → b ≤ η * r := by
        intro r hr hrR
        have hcr : 0 < cP * r ^ α := mul_pos hc (Real.rpow_pos_of_pos hr _)
        have hm : 0 < Ptrain.real (ball ustar r) := lt_of_lt_of_le hcr (hmass r hr hrR)
        have hm' : 0 < Ptrain (ball ustar r) := (ENNReal.toReal_pos_iff.1 hm).1
        have h1 := eq_mass hstat hattr.fixed hη hH (hrR.trans hR₀R) hm'
        have hz : Real.sqrt (risk Φhat Φstar Ptrain 1 / Ptrain.real (ball ustar r)) = 0 :=
          Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hrisk hm.le)
        linarith
      have hb_le : b ≤ 0 := by
        by_contra hcon
        rw [not_le] at hcon
        have hr : 0 < min R₀ (b / (2 * (η + 1))) := lt_min hR₀ (by positivity)
        have h1 := hsmall _ hr (min_le_left _ _)
        have h2 : η * min R₀ (b / (2 * (η + 1))) ≤ η * (b / (2 * (η + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hη
        have h3 : η * (b / (2 * (η + 1))) ≤ b / 2 := by
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      rw [hρ', mul_zero]
      exact hb_le
  /-- Step 3. By \texttt{eq:late} the limit of $L_J$ exists and equals
  $\|\widehat u_{\ast,n}-u_\ast\|^2\le(b_n/(1-\widehat\delta))^2$; square the bound of
  $b_n$ and use $(\varepsilon_n^2)^{\frac{2}{\alpha+2}}=(\varepsilon_n^{\frac{2}{\alpha+2}})^2$. -/
  have hpow : (ε ^ 2) ^ (2 / (α + 2)) = ρ ^ 2 := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hε, ← Real.rpow_mul hε,
      mul_comm]
  have hd' : d ≤ (η + (Real.sqrt cP)⁻¹) * ρ / (1 - δhat) :=
    hdb.trans (div_le_div_of_nonneg_right key hδ.le)
  calc d ^ 2 ≤ ((η + (Real.sqrt cP)⁻¹) * ρ / (1 - δhat)) ^ 2 := pow_le_pow_left₀ hd0 hd' 2
    _ = (η + (Real.sqrt cP)⁻¹) ^ 2 / (1 - δhat) ^ 2 * (ε ^ 2) ^ (2 / (α + 2)) := by
        rw [hpow, div_pow, mul_pow]; ring

/-- Variant of `cor:power` in the draft's proof: if the training law has an atom of mass
`p > 0` at `u_*`, the limiting test risk is at most `ε² / (p (1 - \hat δ)²)`. -/
@[blueprint "claim:lt-power-atom"
  (statement := /-- Under the assumptions of \texttt{thm:late}, if
  $\Pi_{\mathrm{train}}(\{u_\ast\})=p_\ast>0$, then
  $p_\ast b_n^2\le L[\widehat\Phi_n,\Pi_{\mathrm{train}}]$, so on the event
  $L[\widehat\Phi_n,\Pi_{\mathrm{train}}]\le\varepsilon_n^2$ the limiting risk
  $\lim_{J\to\infty}L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]$ is at most
  $\varepsilon_n^2/(p_\ast(1-\widehat\delta)^2)$. -/)]
theorem cor_power_atom {Ptest Ptrain : Measure U} [IsProbabilityMeasure Ptest]
    [IsProbabilityMeasure Ptrain] (hstat : StatAssumption Φstar Φhat D)
    (hattr : AttractionAssumption Φstar Φhat Ptest ustar R δhat)
    (hb : dist (Φhat ustar) ustar ≤ (1 - δhat) * R)
    (hentry : ∀ᵐ u ∂Ptest, ∃ j : ℕ, Φhat^[j] u ∈ closedBall ustar R)
    {p ε : ℝ} (hp : 0 < p) (hatom : p ≤ Ptrain.real {ustar})
    (hgood : risk Φhat Φstar Ptrain 1 ≤ ε ^ 2) :
    ∃ ℓ : ℝ, Tendsto (fun J => risk Φhat Φstar Ptest J) atTop (𝓝 ℓ) ∧
      ℓ ≤ ε ^ 2 / (p * (1 - δhat) ^ 2) := by
  obtain ⟨d, hd0, -, hdb, hT⟩ := exists_tendsto_risk hstat hattr hb hentry
  refine ⟨d ^ 2, hT, ?_⟩
  have hδ : (0 : ℝ) < 1 - δhat := sub_pos.2 (by exact_mod_cast hattr.δhat_lt_one)
  set b : ℝ := dist (Φhat ustar) ustar with hbdef
  /-- Step 1. Restricting the integral of $e_1(\widehat\Phi_n;\cdot)^2$ to the atom gives
  $p_\ast b_n^2\le L[\widehat\Phi_n,\Pi_{\mathrm{train}}]\le\varepsilon_n^2$. -/
  have h1 : p * b ^ 2 ≤ risk Φhat Φstar Ptrain 1 := by
    have hint := integrable_rolloutError_sq (P := Ptrain) hstat 1
    calc p * b ^ 2 ≤ Ptrain.real {ustar} * b ^ 2 :=
          mul_le_mul_of_nonneg_right hatom (sq_nonneg _)
      _ = ∫ u in {ustar}, rolloutError Φhat Φstar 1 u ^ 2 ∂Ptrain := by
          rw [integral_singleton, smul_eq_mul]
          simp only [rolloutError, Function.iterate_one, hattr.fixed, hbdef]
      _ ≤ risk Φhat Φstar Ptrain 1 :=
          setIntegral_le_integral hint (ae_of_all _ fun u => sq_nonneg _)
  /-- Step 2. By \texttt{eq:late} the limit of $L_J$ is
  $\|\widehat u_{\ast,n}-u_\ast\|^2\le b_n^2/(1-\widehat\delta)^2$. -/
  have h2 : b ^ 2 ≤ ε ^ 2 / p := by
    rw [le_div_iff₀ hp]
    linarith
  calc d ^ 2 ≤ (b / (1 - δhat)) ^ 2 := pow_le_pow_left₀ hd0 hdb 2
    _ = b ^ 2 / (1 - δhat) ^ 2 := div_pow _ _ _
    _ ≤ ε ^ 2 / p / (1 - δhat) ^ 2 := div_le_div_of_nonneg_right h2 (sq_nonneg _)
    _ = ε ^ 2 / (p * (1 - δhat) ^ 2) := by rw [div_div]

end LongTime
