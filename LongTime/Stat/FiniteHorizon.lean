import LongTime.Setting.Rollout
import LongTime.Setting.FiniteHorizon
import LongTime.Deterministic.Propagation
import LongTime.Stat.LocalBound
import NeuralOperator.ToMathlib.SqrtIntegralSq

/-!
# Risk at a finite horizon and entry from one-step data

Statements of `thm:finite-risk` (with its displays `eq:risk-propagation`, `eq:density` and
the intermediate `eq:risk-iterates` of its proof), of the Markov bound `eq:miss`, of
`prop:entry` with the remark that follows it, and of the paragraph of the draft on a
quantitative alternative to a density bound, with proofs.

## Encoding and deviations from the draft

* **One fixed map.** As in `LongTime/Stat/Late.lean`, the fitted map is one Borel measurable
  map `Φhat`, and "on the event `eq:good`" is the hypothesis
  `risk Φhat Φstar Ptrain 1 ≤ ε ^ 2` with `0 ≤ ε`. All statements are deterministic.
* **State space.** `U` is a separable pseudometric space with its Borel σ-algebra
  (`[PseudoMetricSpace U] [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]`);
  completeness is not used. `StatAssumption Φstar Φhat D` gives the bound `D` of the
  diameter, a Lipschitz (hence Borel) target map and a measurable model. With finite
  measures all integrands of `risk` are bounded and measurable, hence integrable: no Bochner
  integral in the statements takes a junk value. The laws are finite measures (the draft:
  probability laws); nothing more is used, except in `risk_le_of_ball_mass`, which is stated
  for a probability law as in the draft.
* **Push-forward laws.** `Π_j = (Φ_*^j)_# Π_test` is `Ptest.map Φstar^[j]` and
  `L[\hat Φ, Π_j]` is `risk Φhat Φstar (Ptest.map Φstar^[j]) 1`.
* **`J ≥ 1`, `J₀ ≥ 1`** are not needed (for `J = 0` both sides are `0`) and are dropped.
* **Lipschitz bounds.** `Lip_{U₀}(\hat Φ) ≤ L_global` is `LipschitzWith L Φhat` with
  `L : ℝ≥0`; `eq_risk_iterates` takes explicit Lipschitz bounds `K k` of the iterates
  `\hat Φ^k`, `k < J` (the draft: least constants).
* **Density condition.** `Π_j(B) ≤ C_j Π_train(B)` for every Borel set `B` is written
  literally, with `Cd j : ℝ≥0`.
* **Boundedness is used for integrability only.** `sqrt_risk_le_sum_of_memLp` is
  `eq:risk-iterates` for an arbitrary measure on a state space that need not be bounded,
  under the hypothesis that the one-step errors along the true states are square
  integrable.
* **`eq:miss`.** `Π_test(C) = 1` is `∀ᵐ u ∂Ptest, u ∈ C` (the class `C` need not be
  measurable; for a probability law and a measurable `C` the two are equivalent).
  `R_C(J₀ T) < R` is `trueRadius Φstar C ustar J₀ < ENNReal.ofReal R`, so the radius is
  finite and its real value is used in the bound. `measureReal_miss_le` is the Markov step
  alone, `Π_test{miss} ≤ L_{J₀} / (R - R_C(J₀ T))²`, without a density condition.
* **`prop:entry`.** `K` is `visitedSet Φstar C J₀` and `p(r)` is
  `infBallMass Ptrain K r : ℝ≥0∞`; its real value enters the bound. For `K = ∅` it is `⊤`
  with real value `0` and `ε / 0 = 0` in Lean; the statement is still true (then `J₀ = 0`
  or `C = ∅`, and every supremum over the class or sum over `j < J₀` is zero).
  `η = Lip_{U₀}(\hat Φ - Φ_*)` needs a linear structure; the draft uses it only through
  `e_1(\hat Φ; u) ≤ e_1(\hat Φ; w) + η ‖u - w‖` for `u ∈ K` and `w ∈ B_r(u)`, which is the
  hypothesis here. The hypothesis `r > 0` follows from `p(r) > 0` when `K` is nonempty and
  is not needed otherwise; it is dropped. The conclusion is the inequality `eq:entry`;
  `prop_entry_mem_closedBall` states it as the entry of both states into the ball (through
  `LongTime.eq_entry`, for `R ≥ 0`).
  `entry_of_one_step_le` is the deterministic core (a bound of the one-step error on `K`
  gives `eq:entry`) and `prop_entry_of_le_mass` the variant with an explicit lower bound
  `p` of the masses in place of the infimum.
* **The remark after `prop:entry`** (if the closure of `K` is compact and lies in the
  training support, then `p(r) > 0` for every `r > 0`) is `infBallMass_pos_of_isCompact`.
* **The quantitative alternative to a density bound** (a paragraph of the draft, without a
  label) is `risk_le_of_ball_mass`, for an arbitrary probability law `Q` in place of `Π_j`:
  `L[\hat Φ, Q] ≤ (η r + ε / √p)² + D² Q(Aᶜ)` with `A = {u | Π_train(B_r(u)) ≥ p}`. The
  draft's claim that `A` is a Borel set is `measurableSet_measureReal_ball_lt`; it is proved
  through the lower semicontinuity of `u ↦ P(B_r(u))` (`lowerSemicontinuous_measure_ball`),
  which holds for every measure on a pseudometric space. "`h_n = e_1(\hat Φ_n; ·)` is
  `η`-Lipschitz" is used, and assumed, only in the form
  `e_1(\hat Φ; u) ≤ e_1(\hat Φ; w) + η ‖u - w‖` for `w ∈ B_r(u)`.
-/

open MeasureTheory Filter Topology Metric Function
open scoped ENNReal NNReal

namespace LongTime

variable {U : Type*}

/-! ### Elementary facts about the definitions -/

section Basic

/-- Membership in the set of the true states visited before step `J₀`. -/
theorem mem_visitedSet {Φstar : U → U} {C : Set U} {J₀ : ℕ} {w : U} :
    w ∈ visitedSet Φstar C J₀ ↔ ∃ j < J₀, w ∈ Φstar^[j] '' C := by
  simp [visitedSet]

variable [PseudoMetricSpace U]

/-- The rollout error is nonnegative. -/
private theorem rolloutError_nonneg (Φ Φstar : U → U) (J : ℕ) (u : U) :
    0 ≤ rolloutError Φ Φstar J u :=
  dist_nonneg

/-- The least mass of balls is a lower bound of the mass of each ball. -/
theorem infBallMass_le [MeasurableSpace U] (P : Measure U) {K : Set U} (r : ℝ) {u : U}
    (hu : u ∈ K) : infBallMass P K r ≤ P (ball u r) :=
  iInf₂_le (f := fun w (_ : w ∈ K) => P (ball w r)) u hu

end Basic

variable [PseudoMetricSpace U] [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
  {Φstar Φhat : U → U} {D : ℝ}

/-! ### Measurability and integrability -/

omit [SecondCountableTopology U] in
/-- Under `StatAssumption` the target map is Borel measurable (it is Lipschitz). -/
theorem StatAssumption.measurable_target (hstat : StatAssumption Φstar Φhat D) :
    Measurable Φstar := by
  obtain ⟨K, hK⟩ := hstat.lipschitz_true
  exact hK.continuous.measurable

/-- Under `StatAssumption` the rollout error along the true states,
`u ↦ e_J(\hat Φ; Φ_*^j u)`, belongs to `L²` of every finite measure: it is measurable and
bounded by `D`. -/
theorem memLp_rolloutError_iterate {P : Measure U} [IsFiniteMeasure P]
    (hstat : StatAssumption Φstar Φhat D) (J j : ℕ) :
    MemLp (fun u => rolloutError Φhat Φstar J (Φstar^[j] u)) 2 P := by
  have hstar : Measurable Φstar := hstat.measurable_target
  have hm : Measurable (fun u => rolloutError Φhat Φstar J (Φstar^[j] u)) :=
    ((hstat.measurable_model.iterate J).dist (hstar.iterate J)).comp (hstar.iterate j)
  refine MemLp.of_bound hm.aestronglyMeasurable D (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rolloutError_nonneg _ _ _ _)]
  exact hstat.dist_le _ _

/-- Under `StatAssumption` the squared rollout error is integrable with respect to every
finite measure. -/
theorem integrable_sq_rolloutError {P : Measure U} [IsFiniteMeasure P]
    (hstat : StatAssumption Φstar Φhat D) (J : ℕ) :
    Integrable (fun u => rolloutError Φhat Φstar J u ^ 2) P := by
  simpa using (memLp_rolloutError_iterate (P := P) hstat J 0).integrable_sq

/-! ### `thm:finite-risk` -/

/-- `eq:risk-iterates` without boundedness of the state space: Minkowski's inequality in
`L²(P)` applied to the pointwise propagation bound, for an arbitrary measure `P`, under the
hypothesis that the one-step errors along the true states are square integrable. -/
@[blueprint "lem:lt-risk-iterates-l2"
  (title := /-- Propagation of risks for square integrable one-step errors -/)
  (statement := /-- Let $\Pi$ be a measure on a separable metric space $U_0$ with its Borel
  $\sigma$-algebra, let $\Phi_\ast,\widehat\Phi:U_0\to U_0$ be Borel measurable, and let
  $K_k$ be a Lipschitz bound of $\widehat\Phi^k$ for $k<J$. Put
  $\Pi_j=(\Phi_\ast^j)_\#\Pi$ and suppose
  $u_0\mapsto e_1(\widehat\Phi;\Phi_\ast^j(u_0))$ belongs to $L^2(\Pi)$ for $j<J$. Then
  \[
   \sqrt{L_J[\widehat\Phi,\Pi]}
   \le\sum_{j=0}^{J-1}K_{J-1-j}\sqrt{L[\widehat\Phi,\Pi_j]}.
  \]
  Neither boundedness of $U_0$ nor finiteness of $\Pi$ is assumed. -/)]
theorem sqrt_risk_le_sum_of_memLp {P : Measure U} (hstar : Measurable Φstar)
    (hhat : Measurable Φhat) {J : ℕ} {K : ℕ → ℝ≥0}
    (hK : ∀ k < J, LipschitzWith (K k) Φhat^[k])
    (hmem : ∀ j < J, MemLp (fun u => rolloutError Φhat Φstar 1 (Φstar^[j] u)) 2 P) :
    Real.sqrt (risk Φhat Φstar P J) ≤
      ∑ j ∈ Finset.range J,
        (K (J - 1 - j) : ℝ) * Real.sqrt (risk Φhat Φstar (P.map Φstar^[j]) 1) := by
  /-- Step 1. Since $u_j=\Phi_\ast^j(u_0)$ has law $\Pi_j$ when $u_0$ has law $\Pi$, the
  change of variables formula gives
  $L[\widehat\Phi,\Pi_j]=\int e_1(\widehat\Phi;\Phi_\ast^j(u_0))^2\,d\Pi(u_0)$. -/
  have hmap : ∀ j, risk Φhat Φstar (P.map Φstar^[j]) 1 =
      ∫ u, rolloutError Φhat Φstar 1 (Φstar^[j] u) ^ 2 ∂P := by
    intro j
    unfold risk
    exact integral_map (hstar.iterate j).aemeasurable
      (((hhat.iterate 1).dist (hstar.iterate 1)).pow_const 2).aestronglyMeasurable
  simp_rw [hmap]
  /-- Step 2. By \texttt{eq:propagation},
  $e_J(\widehat\Phi;u_0)\le\sum_{j<J}K_{J-1-j}\,e_1(\widehat\Phi;u_j)$ for every $u_0$.
  Monotonicity of the $L^2(\Pi)$ norm and the triangle inequality in $L^2(\Pi)$
  (\texttt{lem:tm-l2-sqrt-sum}) give the claim. -/
  unfold risk
  refine sqrt_integral_sq_le_sum_of_abs_le (Finset.range J)
    (c := fun j => (K (J - 1 - j) : ℝ))
    (g := fun j u => rolloutError Φhat Φstar 1 (Φstar^[j] u))
    (fun j _ => NNReal.coe_nonneg _) (fun j hj => hmem j (Finset.mem_range.1 hj))
    (ae_of_all _ fun u => ?_)
  simp only [abs_of_nonneg (rolloutError_nonneg _ _ _ _)]
  exact eq_propagation Φstar Φhat hK u

/-- `eq:risk-iterates` of the draft (in the proof of `thm:finite-risk`): the root of the risk
at horizon `J` is bounded by the roots of the one-step risks against the laws of the true
states, weighted by Lipschitz bounds of the iterates of the model. -/
@[blueprint "eq:risk-iterates"
  (statement := /-- Let \texttt{ass:stat} hold, let $\Pi_j=(\Phi_\ast^j)_\#\Pi_{\mathrm{test}}$
  and let $\widehat\Phi_n$ be Lipschitz. Then
  \[
   \sqrt{L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]}
   \le\sum_{j=0}^{J-1}\operatorname{Lip}_{U_0}(\widehat\Phi_n^{J-1-j})
              \sqrt{L[\widehat\Phi_n,\Pi_j]}.
  \]
  In Lean $\operatorname{Lip}_{U_0}(\widehat\Phi_n^{k})$ is replaced by any Lipschitz bound
  $K_k$ of $\widehat\Phi_n^k$, $k<J$. -/)]
theorem eq_risk_iterates {Ptest : Measure U} [IsFiniteMeasure Ptest]
    (hstat : StatAssumption Φstar Φhat D) {J : ℕ} {K : ℕ → ℝ≥0}
    (hK : ∀ k < J, LipschitzWith (K k) Φhat^[k]) :
    Real.sqrt (risk Φhat Φstar Ptest J) ≤
      ∑ j ∈ Finset.range J,
        (K (J - 1 - j) : ℝ) * Real.sqrt (risk Φhat Φstar (Ptest.map Φstar^[j]) 1) := by
  /-- Apply the triangle inequality in $L^2(\Pi_{\mathrm{test}})$ to
  \texttt{eq:propagation}; $u_j$ has law $\Pi_j$. The one-step errors are measurable and
  bounded by $\operatorname{diam}(U_0)$, hence square integrable
  (\texttt{lem:lt-risk-iterates-l2}). -/
  exact sqrt_risk_le_sum_of_memLp hstat.measurable_target hstat.measurable_model hK
    fun j _ => memLp_rolloutError_iterate hstat 1 j

/-- First display of `thm:finite-risk` (`eq:risk-propagation`). -/
@[blueprint "eq:risk-propagation"
  (statement := /-- Let \texttt{ass:stat} hold and
  $\Pi_j=(\Phi_\ast^j)_\#\Pi_{\mathrm{test}}$. If
  $\operatorname{Lip}_{U_0}(\widehat\Phi_n)\le L_{\rm global}<\infty$, then for $J\ge1$,
  \[
   \sqrt{L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]}
   \le\sum_{j=0}^{J-1}L_{\rm global}^{J-1-j}
         \sqrt{L[\widehat\Phi_n,\Pi_j]}.
  \]
  We use $0^0=1$; for $J=0$ both sides are zero. -/)]
theorem eq_risk_propagation {Ptest : Measure U} [IsFiniteMeasure Ptest]
    (hstat : StatAssumption Φstar Φhat D) {L : ℝ≥0} (hL : LipschitzWith L Φhat) (J : ℕ) :
    Real.sqrt (risk Φhat Φstar Ptest J) ≤
      ∑ j ∈ Finset.range J,
        (L : ℝ) ^ (J - 1 - j) * Real.sqrt (risk Φhat Φstar (Ptest.map Φstar^[j]) 1) := by
  /-- Use $\operatorname{Lip}_{U_0}(\widehat\Phi_n^k)\le L_{\rm global}^k$ in
  \texttt{eq:risk-iterates}. -/
  have h := eq_risk_iterates (Ptest := Ptest) hstat (J := J) (K := fun k => L ^ k)
    (fun k _ => hL.iterate k)
  simpa only [NNReal.coe_pow] using h

/-- A risk against a law dominated by a multiple of another law: if `Q(B) ≤ c P(B)` for
every Borel set `B`, then `L_J[\hat Φ, Q] ≤ c L_J[\hat Φ, P]`. -/
@[blueprint "lem:lt-risk-density"
  (title := /-- Risks under a density bound -/)
  (statement := /-- Let \texttt{ass:stat} hold, let $\Pi$ be a finite measure and $\Pi'$ a
  measure on $U_0$ with $\Pi'(B)\le c\,\Pi(B)$ for every Borel set $B$, where $c<\infty$.
  Then $L_J[\widehat\Phi_n,\Pi']\le c\,L_J[\widehat\Phi_n,\Pi]$ for every $J\ge0$. -/)]
theorem risk_le_of_measure_le {Q P : Measure U} [IsFiniteMeasure P]
    (hstat : StatAssumption Φstar Φhat D) {c : ℝ≥0}
    (hc : ∀ B, MeasurableSet B → Q B ≤ c * P B) (J : ℕ) :
    risk Φhat Φstar Q J ≤ c * risk Φhat Φstar P J := by
  /-- The hypothesis says $\Pi'\le c\,\Pi$ as measures. The integrand $e_J^2$ is nonnegative
  and integrable with respect to $c\,\Pi$, so
  $\int e_J^2\,d\Pi'\le\int e_J^2\,d(c\,\Pi)=c\int e_J^2\,d\Pi$. -/
  have hle : Q ≤ (c : ℝ≥0∞) • P := by
    rw [Measure.le_iff]
    intro B hB
    simpa using hc B hB
  have hint : Integrable (fun u => rolloutError Φhat Φstar J u ^ 2) ((c : ℝ≥0∞) • P) :=
    (integrable_sq_rolloutError (P := P) hstat J).smul_measure ENNReal.coe_ne_top
  have h := integral_mono_measure hle (ae_of_all _ fun u => sq_nonneg _) hint
  rw [integral_smul_measure] at h
  simpa [risk] using h

/-- Second display of `thm:finite-risk` (`eq:density`): under the density condition and on
the event `eq:good`. -/
@[blueprint "eq:density"
  (statement := /-- Let \texttt{ass:stat} hold,
  $\Pi_j=(\Phi_\ast^j)_\#\Pi_{\mathrm{test}}$ and
  $\operatorname{Lip}_{U_0}(\widehat\Phi_n)\le L_{\rm global}<\infty$. If
  $\Pi_j(B)\le C_j\Pi_{\mathrm{train}}(B)$ for every Borel set $B$ and $0\le j<J$, with
  $C_j<\infty$, then on the event
  $L[\widehat\Phi_n,\Pi_{\mathrm{train}}]\le\varepsilon_n^2$,
  \[
   \sqrt{L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]}
   \le\varepsilon_n\sum_{j=0}^{J-1}L_{\rm global}^{J-1-j}\sqrt{C_j}.
  \]
  -/)]
theorem eq_density {Ptest Ptrain : Measure U} [IsFiniteMeasure Ptest] [IsFiniteMeasure Ptrain]
    (hstat : StatAssumption Φstar Φhat D) {L : ℝ≥0} (hL : LipschitzWith L Φhat) {J : ℕ}
    {Cd : ℕ → ℝ≥0}
    (hCd : ∀ j < J, ∀ B, MeasurableSet B → Ptest.map Φstar^[j] B ≤ Cd j * Ptrain B)
    {ε : ℝ} (hε : 0 ≤ ε) (hgood : risk Φhat Φstar Ptrain 1 ≤ ε ^ 2) :
    Real.sqrt (risk Φhat Φstar Ptest J) ≤
      ε * ∑ j ∈ Finset.range J, (L : ℝ) ^ (J - 1 - j) * Real.sqrt (Cd j) := by
  /-- Step 1. If $\Pi_j\le C_j\Pi_{\mathrm{train}}$, then
  $L[\widehat\Phi_n,\Pi_j]\le C_jL[\widehat\Phi_n,\Pi_{\mathrm{train}}]\le C_j\varepsilon_n^2$
  (\texttt{lem:lt-risk-density}), hence
  $\sqrt{L[\widehat\Phi_n,\Pi_j]}\le\varepsilon_n\sqrt{C_j}$. -/
  have hj : ∀ j < J, Real.sqrt (risk Φhat Φstar (Ptest.map Φstar^[j]) 1) ≤
      ε * Real.sqrt (Cd j) := by
    intro j hjJ
    have h1 := risk_le_of_measure_le (P := Ptrain) hstat (hCd j hjJ) 1
    have h2 : risk Φhat Φstar (Ptest.map Φstar^[j]) 1 ≤ ε ^ 2 * Cd j :=
      h1.trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hgood (NNReal.coe_nonneg _))
    calc Real.sqrt (risk Φhat Φstar (Ptest.map Φstar^[j]) 1)
        ≤ Real.sqrt (ε ^ 2 * Cd j) := Real.sqrt_le_sqrt h2
      _ = ε * Real.sqrt (Cd j) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε]
  /-- Step 2. Insert this bound into \texttt{eq:risk-propagation}. -/
  calc Real.sqrt (risk Φhat Φstar Ptest J)
      ≤ ∑ j ∈ Finset.range J,
          (L : ℝ) ^ (J - 1 - j) * Real.sqrt (risk Φhat Φstar (Ptest.map Φstar^[j]) 1) :=
        eq_risk_propagation hstat hL J
    _ ≤ ∑ j ∈ Finset.range J, (L : ℝ) ^ (J - 1 - j) * (ε * Real.sqrt (Cd j)) :=
        Finset.sum_le_sum fun j hjJ =>
          mul_le_mul_of_nonneg_left (hj j (Finset.mem_range.1 hjJ)) (by positivity)
    _ = ε * ∑ j ∈ Finset.range J, (L : ℝ) ^ (J - 1 - j) * Real.sqrt (Cd j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

/-- `thm:finite-risk` of the draft (finite horizons), for one fixed measurable map: both
displays. -/
@[blueprint "thm:finite-risk"
  (statement := /-- Let \texttt{ass:stat} hold and
  $\Pi_j=(\Phi_\ast^j)_\#\Pi_{\mathrm{test}}$. If
  $\operatorname{Lip}_{U_0}(\widehat\Phi_n)\le L_{\rm global}<\infty$, then for $J\ge1$,
  \[
   \sqrt{L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]}
   \le\sum_{j=0}^{J-1}L_{\rm global}^{J-1-j}
         \sqrt{L[\widehat\Phi_n,\Pi_j]}.
  \]
  If $\Pi_j(B)\le C_j\Pi_{\mathrm{train}}(B)$ for every Borel set $B$
  and $0\le j<J$, with $C_j<\infty$, then on the event
  $L[\widehat\Phi_n,\Pi_{\mathrm{train}}]\le\varepsilon_n^2$,
  \[
   \sqrt{L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]}
   \le\varepsilon_n\sum_{j=0}^{J-1}L_{\rm global}^{J-1-j}\sqrt{C_j}.
  \]
  In Lean $J\ge0$ is arbitrary and the laws are finite measures. -/)]
theorem thm_finite_risk {Ptest Ptrain : Measure U} [IsFiniteMeasure Ptest]
    [IsFiniteMeasure Ptrain] (hstat : StatAssumption Φstar Φhat D) {L : ℝ≥0}
    (hL : LipschitzWith L Φhat) (J : ℕ) :
    Real.sqrt (risk Φhat Φstar Ptest J) ≤
      ∑ j ∈ Finset.range J,
        (L : ℝ) ^ (J - 1 - j) * Real.sqrt (risk Φhat Φstar (Ptest.map Φstar^[j]) 1) ∧
    ∀ (Cd : ℕ → ℝ≥0) (ε : ℝ),
      (∀ j < J, ∀ B, MeasurableSet B → Ptest.map Φstar^[j] B ≤ Cd j * Ptrain B) →
      0 ≤ ε → risk Φhat Φstar Ptrain 1 ≤ ε ^ 2 →
      Real.sqrt (risk Φhat Φstar Ptest J) ≤
        ε * ∑ j ∈ Finset.range J, (L : ℝ) ^ (J - 1 - j) * Real.sqrt (Cd j) := by
  /-- The two displays are \texttt{eq:risk-propagation} and \texttt{eq:density}. -/
  exact ⟨eq_risk_propagation hstat hL J,
    fun _ _ hCd hε hgood => eq_density hstat hL hCd hε hgood⟩

/-! ### `eq:miss`: the fraction of predictions outside the ball -/

/-- Markov's inequality for the predictions that miss the ball: if almost every test input
lies in the class `C` and the true radius at step `J₀` is less than `R`, then the test
probability that the prediction at step `J₀` is outside the closed ball of radius `R` about
`u_*` is at most `L_{J₀} / (R - R_C(J₀ T))²`. No density condition is used. -/
@[blueprint "lem:lt-miss-markov"
  (title := /-- The fraction of predictions outside the ball, from the risk -/)
  (statement := /-- Let \texttt{ass:stat} hold, $\Pi_{\mathrm{test}}(\mathcal C)=1$ and
  $R_{\mathcal C}(J_0T)<R$. Then
  \[
   \Pi_{\mathrm{test}}\{u_0:\widehat\Phi_n^{J_0}(u_0)\notin\overline B_R(u_\ast)\}
   \le\frac{L_{J_0}[\widehat\Phi_n,\Pi_{\mathrm{test}}]}{(R-R_{\mathcal C}(J_0T))^2}.
  \]
  -/)]
theorem measureReal_miss_le {Ptest : Measure U} [IsFiniteMeasure Ptest]
    (hstat : StatAssumption Φstar Φhat D) {J₀ : ℕ} {C : Set U} (hC : ∀ᵐ u ∂Ptest, u ∈ C)
    {ustar : U} {R : ℝ} (hR : trueRadius Φstar C ustar J₀ < ENNReal.ofReal R) :
    Ptest.real {u | Φhat^[J₀] u ∉ closedBall ustar R} ≤
      risk Φhat Φstar Ptest J₀ / (R - (trueRadius Φstar C ustar J₀).toReal) ^ 2 := by
  have hfin : trueRadius Φstar C ustar J₀ ≠ ⊤ := (lt_top_of_lt hR).ne
  set ρ : ℝ := (trueRadius Φstar C ustar J₀).toReal with hρ
  have hρR : ρ < R := by
    have h1 : ENNReal.ofReal ρ < ENNReal.ofReal R := by rwa [hρ, ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).1 h1
  have ha : 0 < R - ρ := sub_pos.2 hρR
  /-- Step 1. For $u_0\in\mathcal C$ the true state satisfies
  $\|u_{J_0}-u_\ast\|\le R_{\mathcal C}(J_0T)$. If the prediction is outside the ball, then
  $R<\|\widehat u_{J_0}-u_\ast\|\le e_{J_0}(\widehat\Phi_n;u_0)+R_{\mathcal C}(J_0T)$, so
  $e_{J_0}(\widehat\Phi_n;u_0)>R-R_{\mathcal C}(J_0T)>0$. -/
  have htrue : ∀ u ∈ C, dist (Φstar^[J₀] u) ustar ≤ ρ := by
    intro u hu
    have h1 : edist (Φstar^[J₀] u) ustar ≤ trueRadius Φstar C ustar J₀ :=
      le_iSup₂ (f := fun w (_ : w ∈ C) => edist (Φstar^[J₀] w) ustar) u hu
    rw [dist_edist]
    exact ENNReal.toReal_mono hfin h1
  have hsub : ∀ᵐ u ∂Ptest, u ∈ {u | Φhat^[J₀] u ∉ closedBall ustar R} →
      u ∈ {u | (R - ρ) ^ 2 ≤ rolloutError Φhat Φstar J₀ u ^ 2} := by
    filter_upwards [hC] with u hu hmiss
    simp only [mem_closedBall, not_le] at hmiss ⊢
    have h1 := htrue u hu
    have h2 : dist (Φhat^[J₀] u) ustar ≤
        rolloutError Φhat Φstar J₀ u + dist (Φstar^[J₀] u) ustar := dist_triangle _ _ _
    exact pow_le_pow_left₀ ha.le (by linarith) 2
  have hmeas : Ptest.real {u | Φhat^[J₀] u ∉ closedBall ustar R} ≤
      Ptest.real {u | (R - ρ) ^ 2 ≤ rolloutError Φhat Φstar J₀ u ^ 2} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  /-- Step 2. Markov's inequality for $e_{J_0}^2$ under $\Pi_{\mathrm{test}}$:
  $(R-R_{\mathcal C}(J_0T))^2\,\Pi_{\mathrm{test}}\{e_{J_0}\ge R-R_{\mathcal C}(J_0T)\}
  \le L_{J_0}[\widehat\Phi_n,\Pi_{\mathrm{test}}]$. -/
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := Ptest)
    (ae_of_all _ fun u => sq_nonneg (rolloutError Φhat Φstar J₀ u))
    (integrable_sq_rolloutError hstat J₀) ((R - ρ) ^ 2)
  rw [le_div_iff₀ (pow_pos ha 2)]
  calc Ptest.real {u | Φhat^[J₀] u ∉ closedBall ustar R} * (R - ρ) ^ 2
      ≤ Ptest.real {u | (R - ρ) ^ 2 ≤ rolloutError Φhat Φstar J₀ u ^ 2} * (R - ρ) ^ 2 :=
        mul_le_mul_of_nonneg_right hmeas (sq_nonneg _)
    _ = (R - ρ) ^ 2 * Ptest.real {u | (R - ρ) ^ 2 ≤ rolloutError Φhat Φstar J₀ u ^ 2} :=
        mul_comm _ _
    _ ≤ risk Φhat Φstar Ptest J₀ := hmarkov

/-- `eq:miss` of the draft: under the conditions of `eq:density`, Markov's inequality bounds
the test probability that the prediction at step `J₀` misses the closed ball of radius `R`
about `u_*`, when the true radius at step `J₀` is less than `R`. -/
@[blueprint "eq:miss"
  (statement := /-- Let $J_0\ge1$, $\Pi_{\mathrm{test}}(\mathcal C)=1$ and
  $R_{\mathcal C}(J_0T)<R$. A prediction outside the ball has error greater than
  $R-R_{\mathcal C}(J_0T)$. Under the conditions of \texttt{eq:density},
  \[
   \Pi_{\mathrm{test}}\{u_0:\widehat\Phi_n^{J_0}(u_0)\notin\overline B_R(u_\ast)\}
   \le\frac{\varepsilon_n^2
   \left(\sum_{j=0}^{J_0-1}L_{\rm global}^{J_0-1-j}\sqrt{C_j}\right)^2}
   {(R-R_{\mathcal C}(J_0T))^2}.
  \]
  In Lean $J_0\ge0$ is arbitrary and $\Pi_{\mathrm{test}}(\mathcal C)=1$ means that
  $\Pi_{\mathrm{test}}$-almost every input lies in $\mathcal C$. -/)]
theorem eq_miss {Ptest Ptrain : Measure U} [IsFiniteMeasure Ptest] [IsFiniteMeasure Ptrain]
    (hstat : StatAssumption Φstar Φhat D) {L : ℝ≥0} (hL : LipschitzWith L Φhat) {J₀ : ℕ}
    {Cd : ℕ → ℝ≥0}
    (hCd : ∀ j < J₀, ∀ B, MeasurableSet B → Ptest.map Φstar^[j] B ≤ Cd j * Ptrain B)
    {ε : ℝ} (hε : 0 ≤ ε) (hgood : risk Φhat Φstar Ptrain 1 ≤ ε ^ 2)
    {C : Set U} (hC : ∀ᵐ u ∂Ptest, u ∈ C) {ustar : U} {R : ℝ}
    (hR : trueRadius Φstar C ustar J₀ < ENNReal.ofReal R) :
    Ptest.real {u | Φhat^[J₀] u ∉ closedBall ustar R} ≤
      ε ^ 2 * (∑ j ∈ Finset.range J₀, (L : ℝ) ^ (J₀ - 1 - j) * Real.sqrt (Cd j)) ^ 2 /
        (R - (trueRadius Φstar C ustar J₀).toReal) ^ 2 := by
  /-- Step 1. By Markov's inequality (\texttt{lem:lt-miss-markov}) the probability is at most
  $L_{J_0}[\widehat\Phi_n,\Pi_{\mathrm{test}}]/(R-R_{\mathcal C}(J_0T))^2$. -/
  have h1 := measureReal_miss_le hstat hC hR
  /-- Step 2. By \texttt{eq:density},
  $L_{J_0}[\widehat\Phi_n,\Pi_{\mathrm{test}}]\le\varepsilon_n^2
  \bigl(\sum_{j<J_0}L_{\rm global}^{J_0-1-j}\sqrt{C_j}\bigr)^2$. -/
  have hrisk : risk Φhat Φstar Ptest J₀ ≤
      ε ^ 2 * (∑ j ∈ Finset.range J₀, (L : ℝ) ^ (J₀ - 1 - j) * Real.sqrt (Cd j)) ^ 2 := by
    have h2 := eq_density hstat hL hCd hε hgood
    have h0 : 0 ≤ risk Φhat Φstar Ptest J₀ := integral_nonneg fun u => sq_nonneg _
    calc risk Φhat Φstar Ptest J₀ = Real.sqrt (risk Φhat Φstar Ptest J₀) ^ 2 :=
          (Real.sq_sqrt h0).symm
      _ ≤ (ε * ∑ j ∈ Finset.range J₀, (L : ℝ) ^ (J₀ - 1 - j) * Real.sqrt (Cd j)) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      _ = _ := mul_pow _ _ _
  exact h1.trans (div_le_div_of_nonneg_right hrisk (sq_nonneg _))

/-! ### `prop:entry`: uniform entry -/

omit [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U] in
/-- Deterministic core of `prop:entry`: a bound `c` of the one-step error on the set `K` of
the true states visited before step `J₀` turns the condition
`R_C(J₀ T) + c ∑_{j < J₀} L^j ≤ R` into `eq:entry`. -/
@[blueprint "lem:lt-entry-one-step"
  (title := /-- Entry from a uniform bound of the one-step error -/)
  (statement := /-- Let $\operatorname{Lip}_{U_0}(\widehat\Phi)\le L_{\rm global}<\infty$,
  $\mathcal K=\bigcup_{j<J_0}\Phi_\ast^j(\mathcal C)$ and suppose
  $e_1(\widehat\Phi;w)\le c$ for every $w\in\mathcal K$. If
  \[
   R_{\mathcal C}(J_0T)+c\sum_{j=0}^{J_0-1}L_{\rm global}^{j}\le R ,
  \]
  then $R_{\mathcal C}(J_0T)+E_{J_0}[\widehat\Phi,\mathcal C]\le R$, which is
  \texttt{eq:entry}. -/)]
theorem entry_of_one_step_le (Φstar Φhat : U → U) (C : Set U) (ustar : U) {R : ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L Φhat) (J₀ : ℕ) {c : ℝ}
    (hc : ∀ w ∈ visitedSet Φstar C J₀, rolloutError Φhat Φstar 1 w ≤ c)
    (h : trueRadius Φstar C ustar J₀ +
        ENNReal.ofReal (c * ∑ j ∈ Finset.range J₀, (L : ℝ) ^ j) ≤ ENNReal.ofReal R) :
    trueRadius Φstar C ustar J₀ + supRolloutError Φhat Φstar C J₀ ≤ ENNReal.ofReal R := by
  /-- Step 1. For $j<J_0$ the set $\Phi_\ast^j(\mathcal C)$ lies in $\mathcal K$, so
  $E_1[\widehat\Phi,\Phi_\ast^j(\mathcal C)]\le c$. -/
  have hsup : ∀ j < J₀, supRolloutError Φhat Φstar (Φstar^[j] '' C) 1 ≤ ENNReal.ofReal c := by
    intro j hj
    refine iSup₂_le fun w hw => ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hc w (mem_visitedSet.2 ⟨j, hj, hw⟩))
  /-- Step 2. Hence
  $\sum_{j<J_0}L_{\rm global}^{J_0-1-j}E_1[\widehat\Phi,\Phi_\ast^j(\mathcal C)]
  \le c\sum_{j<J_0}L_{\rm global}^{J_0-1-j}=c\sum_{j<J_0}L_{\rm global}^{j}$, and
  \texttt{eq:entry-propagated} applies. -/
  have hsum : ∑ j ∈ Finset.range J₀,
      (L : ℝ≥0∞) ^ (J₀ - 1 - j) * supRolloutError Φhat Φstar (Φstar^[j] '' C) 1 ≤
      ENNReal.ofReal (c * ∑ j ∈ Finset.range J₀, (L : ℝ) ^ j) :=
    calc ∑ j ∈ Finset.range J₀,
          (L : ℝ≥0∞) ^ (J₀ - 1 - j) * supRolloutError Φhat Φstar (Φstar^[j] '' C) 1
        ≤ ∑ j ∈ Finset.range J₀, (L : ℝ≥0∞) ^ (J₀ - 1 - j) * ENNReal.ofReal c :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul_right (hsup j (Finset.mem_range.1 hj)) _
      _ = ∑ j ∈ Finset.range J₀, (L : ℝ≥0∞) ^ j * ENNReal.ofReal c :=
          Finset.sum_range_reflect (fun j => (L : ℝ≥0∞) ^ j * ENNReal.ofReal c) J₀
      _ = ENNReal.ofReal (c * ∑ j ∈ Finset.range J₀, (L : ℝ) ^ j) := by
          rw [ENNReal.ofReal_mul' (Finset.sum_nonneg fun j _ => by positivity),
            ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, mul_comm]
  exact eq_entry_propagated Φstar Φhat C ustar hL J₀ ((add_le_add_right hsum _).trans h)

/-- The one-step error at a point `u` is controlled by the one-step training risk and a
lower bound `p` of the training mass of the ball `B_r(u)`: `lem:ball` on the event
`eq:good`. -/
@[blueprint "lem:lt-one-step-mass"
  (title := /-- One-step error from the training risk and the mass of a ball -/)
  (statement := /-- Let \texttt{ass:stat} hold and
  $L[\widehat\Phi_n,\Pi_{\mathrm{train}}]\le\varepsilon_n^2$. If
  $e_1(\widehat\Phi_n;u)\le e_1(\widehat\Phi_n;w)+\eta\|u-w\|_X$ for all $w\in B_r(u)$,
  where $\eta\ge0$, and $\Pi_{\mathrm{train}}(B_r(u))\ge p>0$, then
  \[
   e_1(\widehat\Phi_n;u)\le\eta r+\frac{\varepsilon_n}{\sqrt p}.
  \]
  -/)]
theorem one_step_le_of_le_mass {Ptrain : Measure U} [IsFiniteMeasure Ptrain]
    (hstat : StatAssumption Φstar Φhat D) {η ε r p : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hgood : risk Φhat Φstar Ptrain 1 ≤ ε ^ 2) {u : U}
    (hH : ∀ w ∈ ball u r,
      dist (Φhat u) (Φstar u) ≤ dist (Φhat w) (Φstar w) + η * dist u w)
    (hp : 0 < p) (hmass : p ≤ Ptrain.real (ball u r)) :
    rolloutError Φhat Φstar 1 u ≤ η * r + ε / Real.sqrt p := by
  /-- Apply \texttt{lem:ball} to $h=e_1(\widehat\Phi_n;\cdot)$, which is measurable and
  bounded by $\operatorname{diam}(U_0)$; then
  $\|h\|_{L^2(\Pi_{\rm train})}=\sqrt{L[\widehat\Phi_n,\Pi_{\rm train}]}\le\varepsilon_n$
  and $\sqrt{\Pi_{\mathrm{train}}(B_r(u))}\ge\sqrt p$. -/
  have hm0 : 0 < Ptrain.real (ball u r) := lt_of_lt_of_le hp hmass
  have hpos : 0 < Ptrain (ball u r) := (ENNReal.toReal_pos_iff.1 hm0).1
  have h1 := lem_ball (h := rolloutError Φhat Φstar 1) (integrable_sq_rolloutError hstat 1) hη
    (fun w hw => by simpa [rolloutError] using hH w hw) hpos
  have h2 : Real.sqrt (∫ w, rolloutError Φhat Φstar 1 w ^ 2 ∂Ptrain) ≤ ε :=
    calc Real.sqrt (∫ w, rolloutError Φhat Φstar 1 w ^ 2 ∂Ptrain)
        ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hgood
      _ = ε := Real.sqrt_sq hε
  have h3 : Real.sqrt (∫ w, rolloutError Φhat Φstar 1 w ^ 2 ∂Ptrain) /
      Real.sqrt (Ptrain.real (ball u r)) ≤ ε / Real.sqrt p :=
    div_le_div₀ hε h2 (Real.sqrt_pos.2 hp) (Real.sqrt_le_sqrt hmass)
  linarith

/-- Variant of `prop:entry` with an explicit lower bound `p > 0` of the training masses of the
balls `B_r(u)`, `u ∈ K`, in place of the infimum `p(r)`. -/
@[blueprint "lem:lt-entry-mass"
  (title := /-- Uniform entry with an explicit lower bound of the masses -/)
  (statement := /-- Let \texttt{ass:stat} hold,
  $\operatorname{Lip}_{U_0}(\widehat\Phi_n)\le L_{\rm global}<\infty$ and
  $\mathcal K=\bigcup_{j<J_0}\Phi_\ast^j(\mathcal C)$. Let $\eta\ge0$, $r$ and $p>0$ satisfy
  $e_1(\widehat\Phi_n;u)\le e_1(\widehat\Phi_n;w)+\eta\|u-w\|_X$ and
  $\Pi_{\mathrm{train}}(B_r(u))\ge p$ for $u\in\mathcal K$, $w\in B_r(u)$. On the event
  $L[\widehat\Phi_n,\Pi_{\mathrm{train}}]\le\varepsilon_n^2$, \texttt{eq:entry} holds if
  \[
   R_{\mathcal C}(J_0T)+\left(\eta r+\frac{\varepsilon_n}{\sqrt{p}}\right)
   \sum_{j=0}^{J_0-1}L_{\rm global}^{j}\le R .
  \]
  -/)]
theorem prop_entry_of_le_mass {Ptrain : Measure U} [IsFiniteMeasure Ptrain]
    (hstat : StatAssumption Φstar Φhat D) {L : ℝ≥0} (hL : LipschitzWith L Φhat) (C : Set U)
    (ustar : U) {R : ℝ} (J₀ : ℕ) {η ε r p : ℝ} (hη : 0 ≤ η)
    (hH : ∀ u ∈ visitedSet Φstar C J₀, ∀ w ∈ ball u r,
      dist (Φhat u) (Φstar u) ≤ dist (Φhat w) (Φstar w) + η * dist u w)
    (hε : 0 ≤ ε) (hgood : risk Φhat Φstar Ptrain 1 ≤ ε ^ 2) (hp : 0 < p)
    (hmass : ∀ u ∈ visitedSet Φstar C J₀, p ≤ Ptrain.real (ball u r))
    (h : trueRadius Φstar C ustar J₀ +
        ENNReal.ofReal ((η * r + ε / Real.sqrt p) * ∑ j ∈ Finset.range J₀, (L : ℝ) ^ j) ≤
      ENNReal.ofReal R) :
    trueRadius Φstar C ustar J₀ + supRolloutError Φhat Φstar C J₀ ≤ ENNReal.ofReal R := by
  /-- By \texttt{lem:lt-one-step-mass}, $e_1(\widehat\Phi_n;u)\le\eta r+\varepsilon_n/\sqrt p$
  for $u\in\mathcal K$; apply \texttt{lem:lt-entry-one-step}. -/
  exact entry_of_one_step_le Φstar Φhat C ustar hL J₀
    (fun w hw => one_step_le_of_le_mass hstat hη hε hgood (hH w hw) hp (hmass w hw)) h

/-- `prop:entry` of the draft (uniform entry), for one fixed measurable map: on the event
`eq:good`, the condition `eq:entry-data` on the one-step training risk and on the least
training mass `p(r)` of the balls about the true states visited before step `J₀` implies
`eq:entry`. -/
@[blueprint "prop:entry"
  (statement := /-- Let $J_0\ge1$,
  $\operatorname{Lip}_{U_0}(\widehat\Phi_n)\le L_{\rm global}<\infty$ and define
  \[
   \mathcal K=\bigcup_{j=0}^{J_0-1}\Phi_\ast^j(\mathcal C),\quad
   p(r)=\inf_{u\in\mathcal K}\Pi_{\mathrm{train}}(B_r(u)),\quad
   \eta=\operatorname{Lip}_{U_0}(\widehat\Phi_n-\Phi_\ast).
  \]
  On the event $L[\widehat\Phi_n,\Pi_{\mathrm{train}}]\le\varepsilon_n^2$, condition
  \texttt{eq:entry} holds for $\widehat\Phi_n$ if for some $r>0$ with $p(r)>0$,
  \[
   R_{\mathcal C}(J_0T)+
   \left(\eta r+\frac{\varepsilon_n}{\sqrt{p(r)}}\right)
   \sum_{j=0}^{J_0-1}L_{\rm global}^{j}\le R .
  \]
  In Lean the state space is a metric space and $\eta\ge0$ is any number with
  $e_1(\widehat\Phi_n;u)\le e_1(\widehat\Phi_n;w)+\eta\|u-w\|_X$ for $u\in\mathcal K$ and
  $w\in B_r(u)$ (no linear structure is needed); $J_0\ge0$ is arbitrary. -/)]
theorem prop_entry {Ptrain : Measure U} [IsFiniteMeasure Ptrain]
    (hstat : StatAssumption Φstar Φhat D) {L : ℝ≥0} (hL : LipschitzWith L Φhat) (C : Set U)
    (ustar : U) {R : ℝ} (J₀ : ℕ) {η ε r : ℝ} (hη : 0 ≤ η)
    (hH : ∀ u ∈ visitedSet Φstar C J₀, ∀ w ∈ ball u r,
      dist (Φhat u) (Φstar u) ≤ dist (Φhat w) (Φstar w) + η * dist u w)
    (hε : 0 ≤ ε) (hgood : risk Φhat Φstar Ptrain 1 ≤ ε ^ 2)
    (hp : 0 < infBallMass Ptrain (visitedSet Φstar C J₀) r)
    (h : trueRadius Φstar C ustar J₀ +
        ENNReal.ofReal
          ((η * r + ε / Real.sqrt (infBallMass Ptrain (visitedSet Φstar C J₀) r).toReal) *
            ∑ j ∈ Finset.range J₀, (L : ℝ) ^ j) ≤
      ENNReal.ofReal R) :
    trueRadius Φstar C ustar J₀ + supRolloutError Φhat Φstar C J₀ ≤ ENNReal.ofReal R := by
  /-- Step 1. For $u\in\mathcal K$ the function $h=e_1(\widehat\Phi_n;\cdot)$ satisfies
  $h(u)\le h(w)+\eta r$ for $w\in B_r(u)$, and
  $0<p(r)\le\Pi_{\mathrm{train}}(B_r(u))<\infty$. Averaging over this ball as in
  \texttt{lem:ball} (\texttt{lem:lt-one-step-mass}) gives
  $\sup_{\mathcal K}h\le\eta r+\varepsilon_n/\sqrt{p(r)}$. -/
  have hK : ∀ w ∈ visitedSet Φstar C J₀, rolloutError Φhat Φstar 1 w ≤
      η * r + ε / Real.sqrt (infBallMass Ptrain (visitedSet Φstar C J₀) r).toReal := by
    intro w hw
    have hle := infBallMass_le Ptrain r hw
    have hfin : infBallMass Ptrain (visitedSet Φstar C J₀) r ≠ ⊤ :=
      (lt_of_le_of_lt hle (measure_lt_top _ _)).ne
    exact one_step_le_of_le_mass hstat hη hε hgood (hH w hw)
      (ENNReal.toReal_pos hp.ne' hfin) (ENNReal.toReal_mono (measure_ne_top _ _) hle)
  /-- Step 2. Use \texttt{eq:entry-propagated} (\texttt{lem:lt-entry-one-step}). -/
  exact entry_of_one_step_le Φstar Φhat C ustar hL J₀ hK h

/-- `prop:entry` with its conclusion unfolded: under the hypotheses of `prop_entry` and for
`R ≥ 0`, the true and the predicted states of every input of the class lie in the closed ball
of radius `R` about `u_*` at step `J₀` (the entry part of `ass:local`). -/
@[blueprint "lem:lt-entry-ball"
  (title := /-- Uniform entry: both states lie in the ball -/)
  (statement := /-- Under the hypotheses of \texttt{prop:entry}, with $R\ge0$, for every
  $u_0\in\mathcal C$ both $\Phi_\ast^{J_0}(u_0)$ and $\widehat\Phi_n^{J_0}(u_0)$ lie in
  $\overline B_R(u_\ast)$. -/)]
theorem prop_entry_mem_closedBall {Ptrain : Measure U} [IsFiniteMeasure Ptrain]
    (hstat : StatAssumption Φstar Φhat D) {L : ℝ≥0} (hL : LipschitzWith L Φhat) (C : Set U)
    (ustar : U) {R : ℝ} (hR : 0 ≤ R) (J₀ : ℕ) {η ε r : ℝ} (hη : 0 ≤ η)
    (hH : ∀ u ∈ visitedSet Φstar C J₀, ∀ w ∈ ball u r,
      dist (Φhat u) (Φstar u) ≤ dist (Φhat w) (Φstar w) + η * dist u w)
    (hε : 0 ≤ ε) (hgood : risk Φhat Φstar Ptrain 1 ≤ ε ^ 2)
    (hp : 0 < infBallMass Ptrain (visitedSet Φstar C J₀) r)
    (h : trueRadius Φstar C ustar J₀ +
        ENNReal.ofReal
          ((η * r + ε / Real.sqrt (infBallMass Ptrain (visitedSet Φstar C J₀) r).toReal) *
            ∑ j ∈ Finset.range J₀, (L : ℝ) ^ j) ≤
      ENNReal.ofReal R) :
    (∀ u ∈ C, Φstar^[J₀] u ∈ closedBall ustar R) ∧
      (∀ u ∈ C, Φhat^[J₀] u ∈ closedBall ustar R) := by
  /-- \texttt{prop:entry} gives \texttt{eq:entry}, and \texttt{eq:entry} gives the entry of
  both states by the triangle inequality. -/
  exact eq_entry Φstar Φhat C ustar hR J₀
    (prop_entry hstat hL C ustar J₀ hη hH hε hgood hp h)

omit [SecondCountableTopology U] [BorelSpace U] in
/-- The remark after `prop:entry`: if the closure of `K` is compact and lies in the support
of the training law, then the least mass `p(r)` of the balls of radius `r > 0` about the
points of `K` is positive. -/
@[blueprint "lem:lt-ball-mass-compact"
  (title := /-- Positive least mass on a compact subset of the support -/)
  (statement := /-- Let $\Pi$ be a measure on $U_0$, and let $\mathcal K\subseteq U_0$ have
  compact closure $\overline{\mathcal K}\subseteq\operatorname{supp}\Pi$. Then
  $p(r)=\inf_{u\in\mathcal K}\Pi(B_r(u))>0$ for every $r>0$. -/)]
theorem infBallMass_pos_of_isCompact {P : Measure U} {K : Set U}
    (hK : IsCompact (closure K)) (hsupp : closure K ⊆ P.support) {r : ℝ} (hr : 0 < r) :
    0 < infBallMass P K r := by
  /-- Step 1. A finite $r/2$-net in $\overline{\mathcal K}$ suffices: there are finitely
  many points $x\in\overline{\mathcal K}$ whose balls $B_{r/2}(x)$ cover
  $\overline{\mathcal K}$. -/
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun x => ball x (r / 2))
    (fun x _ => ball_mem_nhds x (half_pos hr))
  /-- Step 2. Each net point lies in the support, so its ball has positive mass, and the
  least mass $m$ of these finitely many balls is positive. -/
  have hpos : ∀ x ∈ t, 0 < P (ball x (r / 2)) := fun x hx =>
    (Measure.mem_support_iff_forall x).1 (hsupp (htK x hx)) _ (ball_mem_nhds x (half_pos hr))
  have hm : 0 < t.inf fun x => P (ball x (r / 2)) :=
    (Finset.lt_inf_iff ENNReal.zero_lt_top).2 hpos
  /-- Step 3. Each $B_r(u)$, $u\in\mathcal K$, contains the $r/2$-ball about a net point,
  so $\Pi(B_r(u))\ge m$. -/
  refine lt_of_lt_of_le hm (le_iInf₂ fun u hu => ?_)
  obtain ⟨x, hx, hux⟩ := Set.mem_iUnion₂.1 (hcover (subset_closure hu))
  refine (Finset.inf_le hx).trans (measure_mono fun y hy => ?_)
  have h1 : dist y x < r / 2 := mem_ball.1 hy
  have h2 : dist u x < r / 2 := mem_ball.1 hux
  rw [mem_ball]
  calc dist y u ≤ dist y x + dist x u := dist_triangle _ _ _
    _ < r := by rw [dist_comm x u]; linarith

/-! ### A quantitative alternative to a density bound -/

omit [SecondCountableTopology U] [BorelSpace U] in
/-- The mass of the open ball `B_r(u)` is a lower semicontinuous function of its centre `u`,
for every measure on a pseudometric space. -/
@[blueprint "lem:lt-ball-mass-lsc"
  (title := /-- Lower semicontinuity of the mass of a ball in its centre -/)
  (statement := /-- Let $\Pi$ be a measure on a metric space $U_0$ and $r\in\mathbb R$. The
  function $u\mapsto\Pi(B_r(u))\in[0,\infty]$ is lower semicontinuous. -/)]
theorem lowerSemicontinuous_measure_ball (P : Measure U) (r : ℝ) :
    LowerSemicontinuous fun u => P (ball u r) := by
  intro u c hc
  /-- Step 1. The ball $B_r(u)$ is the increasing union of the balls $B_{r-1/(n+1)}(u)$, so
  by continuity from below $c<\Pi(B_r(u))$ gives $c<\Pi(B_{r-\delta}(u))$ for some
  $\delta=1/(n+1)>0$. -/
  have hmono : Monotone fun n : ℕ => ball u (r - 1 / ((n : ℝ) + 1)) := by
    intro m n hmn
    refine ball_subset_ball ?_
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
    linarith
  have hunion : (⋃ n : ℕ, ball u (r - 1 / ((n : ℝ) + 1))) = ball u r := by
    ext w
    simp only [Set.mem_iUnion, mem_ball]
    constructor
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hw
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hw)
      exact ⟨n, by linarith⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hunion] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hc)).exists
  have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  /-- Step 2. If $\|u'-u\|<\delta$, then $B_{r-\delta}(u)\subseteq B_r(u')$, hence
  $c<\Pi(B_r(u'))$. -/
  filter_upwards [ball_mem_nhds u hδ] with u' hu'
  refine lt_of_lt_of_le hn (measure_mono fun w hw => ?_)
  have h1 : dist w u < r - 1 / ((n : ℝ) + 1) := mem_ball.1 hw
  have h2 : dist u' u < 1 / ((n : ℝ) + 1) := mem_ball.1 hu'
  rw [mem_ball]
  calc dist w u' ≤ dist w u + dist u u' := dist_triangle _ _ _
    _ < r := by rw [dist_comm u u']; linarith

omit [SecondCountableTopology U] [BorelSpace U] in
/-- The set of the centres `u` whose ball `B_r(u)` has mass less than `p` is Borel (the
complement of the draft's set `A = {u | P(B_r(u)) ≥ p}`). -/
@[blueprint "lem:lt-ball-mass-measurable"
  (title := /-- Measurability of the set of centres with little mass nearby -/)
  (statement := /-- Let $\Pi$ be a finite Borel measure on a metric space $U_0$ and
  $r,p\in\mathbb R$. The set $A=\{u\in U_0:\Pi(B_r(u))\ge p\}$ and its complement
  $\{u:\Pi(B_r(u))<p\}$ are Borel sets. -/)]
theorem measurableSet_measureReal_ball_lt [OpensMeasurableSpace U] (P : Measure U) (r p : ℝ) :
    MeasurableSet {u | P.real (ball u r) < p} := by
  /-- By \texttt{lem:lt-ball-mass-lsc} the function $u\mapsto\Pi(B_r(u))$ is lower
  semicontinuous, hence Borel measurable. -/
  have hm : Measurable fun u => P.real (ball u r) :=
    (lowerSemicontinuous_measure_ball P r).measurable.ennreal_toReal
  exact measurableSet_lt hm measurable_const

/-- The quantitative alternative of the draft to a density bound: on the event `eq:good`, the
one-step risk against any probability law `Q` is controlled by the `Q`-mass of the states
with little training mass nearby. -/
@[blueprint "lem:lt-risk-mass"
  (title := /-- A quantitative alternative to a density bound -/)
  (statement := /-- Let \texttt{ass:stat} hold. For $r,p>0$, put
  $A=\{u\in U_0:\Pi_{\mathrm{train}}(B_r(u))\ge p\}$; this set is Borel. If
  $h_n=e_1(\widehat\Phi_n;\cdot)$ is $\eta$-Lipschitz, then on the event
  $L[\widehat\Phi_n,\Pi_{\mathrm{train}}]\le\varepsilon_n^2$, for every probability law
  $\Pi'$ on $U_0$ (in particular for $\Pi'=\Pi_j$),
  \[
   L[\widehat\Phi_n,\Pi']\le\left(\eta r+\frac{\varepsilon_n}{\sqrt{p}}\right)^2
   +\operatorname{diam}(U_0)^2\,\Pi'(A^c).
  \]
  In Lean the hypothesis on $h_n$ is $h_n(u)\le h_n(w)+\eta\|u-w\|_X$ for
  $w\in B_r(u)$, and $r>0$ is not needed. -/)]
theorem risk_le_of_ball_mass {Ptrain Q : Measure U} [IsFiniteMeasure Ptrain]
    [IsProbabilityMeasure Q] (hstat : StatAssumption Φstar Φhat D) {η ε r p : ℝ} (hη : 0 ≤ η)
    (hε : 0 ≤ ε) (hgood : risk Φhat Φstar Ptrain 1 ≤ ε ^ 2)
    (hH : ∀ u, ∀ w ∈ ball u r,
      dist (Φhat u) (Φstar u) ≤ dist (Φhat w) (Φstar w) + η * dist u w)
    (hp : 0 < p) :
    risk Φhat Φstar Q 1 ≤
      (η * r + ε / Real.sqrt p) ^ 2 + D ^ 2 * Q.real {u | Ptrain.real (ball u r) < p} := by
  have hA : MeasurableSet {u | Ptrain.real (ball u r) < p} :=
    measurableSet_measureReal_ball_lt Ptrain r p
  set Ac : Set U := {u | Ptrain.real (ball u r) < p}
  have hint := integrable_sq_rolloutError (P := Q) hstat 1
  /-- Step 1. On $A$, \texttt{lem:ball} (\texttt{lem:lt-one-step-mass}) gives
  $h_n\le\eta r+\varepsilon_n/\sqrt p$; integrate the square over $A$ and use
  $\Pi'(A)\le1$. -/
  have h1 : ∫ u in Acᶜ, rolloutError Φhat Φstar 1 u ^ 2 ∂Q ≤
      (η * r + ε / Real.sqrt p) ^ 2 * Q.real Acᶜ := by
    calc ∫ u in Acᶜ, rolloutError Φhat Φstar 1 u ^ 2 ∂Q
        ≤ ∫ _ in Acᶜ, (η * r + ε / Real.sqrt p) ^ 2 ∂Q := by
          refine setIntegral_mono_on hint.integrableOn (integrableOn_const (measure_ne_top _ _))
            hA.compl fun u hu => ?_
          have hu' : p ≤ Ptrain.real (ball u r) := not_lt.1 hu
          exact pow_le_pow_left₀ (rolloutError_nonneg _ _ _ _)
            (one_step_le_of_le_mass hstat hη hε hgood (hH u) hp hu') 2
      _ = (η * r + ε / Real.sqrt p) ^ 2 * Q.real Acᶜ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h1' : (η * r + ε / Real.sqrt p) ^ 2 * Q.real Acᶜ ≤ (η * r + ε / Real.sqrt p) ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) measureReal_le_one
  /-- Step 2. Elsewhere $h_n\le\operatorname{diam}(U_0)$; integrate the square over
  $A^c$. -/
  have h2 : ∫ u in Ac, rolloutError Φhat Φstar 1 u ^ 2 ∂Q ≤ D ^ 2 * Q.real Ac := by
    calc ∫ u in Ac, rolloutError Φhat Φstar 1 u ^ 2 ∂Q
        ≤ ∫ _ in Ac, D ^ 2 ∂Q := by
          refine setIntegral_mono_on hint.integrableOn (integrableOn_const (measure_ne_top _ _))
            hA fun u _ => ?_
          exact pow_le_pow_left₀ (rolloutError_nonneg _ _ _ _) (hstat.dist_le _ _) 2
      _ = D ^ 2 * Q.real Ac := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  /-- Step 3. Add the two parts: $A$ is a Borel set
  (\texttt{lem:lt-ball-mass-measurable}). -/
  have h3 := integral_add_compl hA hint
  unfold risk
  linarith

end LongTime
