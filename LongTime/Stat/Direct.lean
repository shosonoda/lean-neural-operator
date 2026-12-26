import LongTime.Setting.Rollout
import LongTime.Stat.LocalBound
import LongTime.Stat.Late
import NeuralOperator.ToMathlib.BernoulliTail

/-!
# Direct bound from the empirical risk

Statements and proofs of `eq:local-count`, `thm:direct` and `eq:direct-one` of the draft.

## Encoding and deviations from the draft

* **Sample space.** The `n` i.i.d. training inputs are a point `S : Fin n → U` of the product
  space with the product measure `Measure.pi fun _ => Ptrain`. Observations are exact, so
  the empirical risk `empRisk Φhat Φstar S` is a function of the sample and of the map.
* **"With probability at least `1 - ζ`, every fit ..."** is stated as: there is a measurable
  event `A` of the sample space with `1 - ζ ≤ P(A)` such that for every sample `S ∈ A` and
  every map `Φhat` satisfying the listed conditions the bound holds. The event is fixed
  before the map, so it cannot depend on the fit; the map is a deterministic function and
  may depend on the sample in any way (measurably or not).
* **"The conditions of `thm:late`"** are listed: `StatAssumption Φstar Φhat D` (measurable
  self-map; the bound `D` of the diameter and the Lipschitz target are properties of the
  setting), `AttractionAssumption Φstar Φhat Ptest ustar R δhat` (mean-square attraction of
  the true states under the test law and the local Lipschitz bound of the fit),
  `b_n ≤ (1 - \hat δ) R`, and entry of almost every test trajectory into the ball.
* **Constant.** `C_loc` is the explicit constant `Cloc δhat Lstar cP α D R₀` of the draft's
  proof, with `Lstar` an explicit Lipschitz bound of the target map on the ball and `D` an
  explicit bound of `diam(U₀)`.
* **`n ≥ 1`** is a hypothesis of `thm_direct` and `eq_direct_one` (the draft divides by
  `n`; in Lean `x / 0 = 0` would make the bound false for `n = 0`).
* **Limit.** `lim_J L_J ≤ c` is written `∃ ℓ, Tendsto (L_J) (𝓝 ℓ) ∧ ℓ ≤ c`.
* **`eq:local-count`** is stated with the event made explicit in the same way. Its proof
  uses the lower tail bound of `NeuralOperator/ToMathlib/BernoulliTail.lean`, which allows
  non-identical laws; the i.i.d. statement of the draft is kept here. The event is the
  complement of the countable union over `k` of `{s_k ≤ R₀, N_{s_k} < μ_k / 2}` with
  `s_k = (2^k s^α)^{1 / α}`; for `n = 0` it is the whole space (the bound is `0 ≤ N_r`).
* **`eq:direct-one`.** "At fixed confidence" is made explicit: for `α = 1` the constant is
  `Cloc δhat Lstar cP 1 D R₀ * max 1 (log (2 / ζ) ^ 2)`, which does not depend on `n`.

The event of `thm_direct` depends only on `n`, `ζ`, `u_*`, `c_Π`, `α` and `R₀` (it is the
event of `eq_local_count`); the statement fixes all parameters before the event, as the
draft does.
-/

open MeasureTheory Filter Topology Metric Function
open scoped ENNReal NNReal

namespace LongTime

variable {U : Type*}

/-! ### The count of training inputs in a ball -/

section Count

variable [PseudoMetricSpace U]

/-- The count `N_r` as a sum of indicators of the events `{S | S i ∈ B_r(u_*)}`. -/
theorem ballCount_eq_sum_indicator {n : ℕ} (S : Fin n → U) (ustar : U) (r : ℝ) :
    (ballCount S ustar r : ℝ) =
      ∑ i, ((fun S : Fin n → U => S i) ⁻¹' ball ustar r).indicator (fun _ => (1 : ℝ)) S := by
  classical
  rw [ballCount, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Set.indicator_apply]

/-- The count `N_r` is nondecreasing in the radius. -/
theorem ballCount_mono {n : ℕ} (S : Fin n → U) (ustar : U) {r r' : ℝ} (h : r ≤ r') :
    ballCount S ustar r ≤ ballCount S ustar r' := by
  classical
  unfold ballCount
  exact Finset.card_le_card
    (Finset.monotone_filter_right _ fun i _ hi => ball_subset_ball h hi)

variable [MeasurableSpace U] [OpensMeasurableSpace U]

/-- The count `N_r` is a measurable function of the sample. -/
theorem measurable_ballCount (n : ℕ) (ustar : U) (r : ℝ) :
    Measurable fun S : Fin n → U => (ballCount S ustar r : ℝ) := by
  simp only [ballCount_eq_sum_indicator]
  exact ProbabilityTheory.iIndepFun.measurable_count (X := fun i (S : Fin n → U) => S i)
    (B := fun _ => ball ustar r) (fun i => measurable_pi_apply i) (fun _ => measurableSet_ball)
    Finset.univ

/-- Lower tail of the count at one radius: for `n` i.i.d. inputs with law `Ptrain` and
`μ = n Ptrain(B_r(u_*))`, `P {N_r < μ / 2} ≤ exp (-μ / 8)`. -/
@[blueprint "claim:lt-count-tail"
  (statement := /-- For $n$ i.i.d.\ inputs with law $\Pi_{\rm train}$ and $r\in\mathbb R$,
  the count $N_r$ is a sum of $n$ independent indicators with mean
  $\mu=n\Pi_{\mathrm{train}}(B_r(u_\ast))$, and
  \[
   \mathbb P\left\{N_r<\frac{\mu}{2}\right\}\le e^{-\frac{\mu}{8}} .
  \]
  -/)]
theorem measureReal_ballCount_lt_le (n : ℕ) (Ptrain : Measure U) [IsProbabilityMeasure Ptrain]
    (ustar : U) (r : ℝ) :
    (Measure.pi fun _ : Fin n => Ptrain).real
        {S | (ballCount S ustar r : ℝ) < n * Ptrain.real (ball ustar r) / 2} ≤
      Real.exp (-(n * Ptrain.real (ball ustar r)) / 8) := by
  /-- The coordinates of the product measure are independent, and each has law
  $\Pi_{\rm train}$; apply \texttt{lem:tm-bernoulli-lower-tail} to the events
  $\{u_{0,i}\in B_r(u_\ast)\}$. -/
  have hX : ProbabilityTheory.iIndepFun (fun i (S : Fin n → U) => S i)
      (Measure.pi fun _ : Fin n => Ptrain) :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hp : ∀ i : Fin n, (Measure.pi fun _ : Fin n => Ptrain).real
      ((fun S : Fin n → U => S i) ⁻¹' ball ustar r) = Ptrain.real (ball ustar r) := fun i =>
    (measurePreserving_eval (fun _ : Fin n => Ptrain) i).measureReal_preimage
      measurableSet_ball.nullMeasurableSet
  have h := ProbabilityTheory.iIndepFun.measureReal_count_lt_half_le hX
    (B := fun _ => ball ustar r) (fun i => measurable_pi_apply i) (fun _ => measurableSet_ball)
    Finset.univ
  simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simpa only [ballCount_eq_sum_indicator] using h

end Count

/-! ### Counts at all relevant radii -/

/-- `eq:local-count` of the draft: with probability at least `1 - ζ`, the number of training
inputs in `B_r(u_*)` is at least `n c_Π r^α / 4` simultaneously for all radii
`s ≤ r ≤ R₀`, where `s = (8 log (2 / ζ) / (n c_Π))^{1 / α}`. -/
@[blueprint "eq:local-count"
  (statement := /-- Draw $n$ i.i.d.\ inputs from $\Pi_{\rm train}$ and suppose
  $\Pi_{\mathrm{train}}(B_r(u_\ast))\ge c_\Pi r^\alpha$ for $0<r\le R_0$. Let $0<\zeta<1$.
  Put $s=(8\log(2/\zeta)/(nc_\Pi))^{\frac{1}{\alpha}}$ and $s_k=2^{\frac{k}{\alpha}}s$ for
  $k\ge0$. For $s_k\le R_0$, the count $N_{s_k}$ is binomial with mean
  $\mu_k=n\Pi_{\mathrm{train}}(B_{s_k}(u_\ast))\ge nc_\Pi s_k^\alpha$. Hence
  \[
   \mathbb P\left\{N_{s_k}<\frac{\mu_k}{2}\right\}
   \le e^{\frac{\mu_k}{2}}\mathbb E e^{-N_{s_k}}
   \le e^{-(\frac{1}{2}-e^{-1})\mu_k}\le e^{-\frac{\mu_k}{8}}
   \le\left(\frac{\zeta}{2}\right)^{2^k}.
  \]
  Since $2^k\ge k+1$, a union bound gives a failure probability at most
  $\zeta/(2-\zeta)\le\zeta$.
  On the success event, for $s\le r\le R_0$, choose $s_k\le r<s_{k+1}$. Then
  \[
   N_r\ge N_{s_k}\ge\frac{nc_\Pi s_k^\alpha}{2}\ge\frac{nc_\Pi r^\alpha}{4} .
  \]
  The event only uses the inputs and fixed parameters. -/)]
theorem eq_local_count [PseudoMetricSpace U] [MeasurableSpace U] [OpensMeasurableSpace U]
    (n : ℕ) (Ptrain : Measure U) [IsProbabilityMeasure Ptrain] (ustar : U)
    {cP α R₀ ζ : ℝ} (hc : 0 < cP) (hα : 0 < α)
    (hmass : ∀ r : ℝ, 0 < r → r ≤ R₀ → cP * r ^ α ≤ Ptrain.real (ball ustar r))
    (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ A : Set (Fin n → U), MeasurableSet A ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => Ptrain).real A ∧
      ∀ S ∈ A, ∀ r : ℝ, (8 * Real.log (2 / ζ) / (n * cP)) ^ (1 / α) ≤ r → r ≤ R₀ →
        n * cP * r ^ α / 4 ≤ (ballCount S ustar r : ℝ) := by
  /-- Step 0. For $n=0$ the claim is trivial (the lower bound is $0$); let $n\ge1$. -/
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Set.univ, MeasurableSet.univ, ?_, fun S _ r _ _ => ?_⟩
    · rw [probReal_univ]; linarith
    · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set L : ℝ := Real.log (2 / ζ) with hL
  have hLpos : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hζ]; linarith)
  set a : ℝ := 8 * L / (n * cP) with ha
  have hapos : 0 < a := by positivity
  have hαinv : 0 < 1 / α := by positivity
  /-- Step 1. Put $s=(8\log(2/\zeta)/(nc_\Pi))^{1/\alpha}$ and
  $s_k=2^{k/\alpha}s=(2^k s^\alpha)^{1/\alpha}$. For
  $s_k\le R_0$ the count $N_{s_k}$ is a sum of $n$ independent indicators with mean
  $\mu_k=n\Pi_{\mathrm{train}}(B_{s_k}(u_\ast))\ge nc_\Pi s_k^\alpha=2^k\cdot8\log(2/\zeta)$. -/
  set ρ : ℕ → ℝ := fun k => ((2 : ℝ) ^ k * a) ^ (1 / α) with hρ
  have hρpos : ∀ k, 0 < ρ k := fun k => Real.rpow_pos_of_pos (by positivity) _
  have hρα : ∀ k, ρ k ^ α = 2 ^ k * a := fun k => by
    simp only [hρ]
    rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  set P : Measure (Fin n → U) := Measure.pi fun _ : Fin n => Ptrain with hP
  set Bad : ℕ → Set (Fin n → U) := fun k =>
    {S | ρ k ≤ R₀ ∧
      (ballCount S ustar (ρ k) : ℝ) < n * Ptrain.real (ball ustar (ρ k)) / 2} with hBad
  have hBadm : ∀ k, MeasurableSet (Bad k) := fun k =>
    (MeasurableSet.const _).inter
      (measurableSet_lt (measurable_ballCount n ustar (ρ k)) measurable_const)
  have hq0 : 0 ≤ ζ / 2 := by positivity
  have hq1 : ζ / 2 < 1 := by linarith
  /-- Step 2. By the lower tail bound \texttt{lem:tm-bernoulli-lower-tail}
  (\texttt{claim:lt-count-tail}),
  $\mathbb P\{N_{s_k}<\mu_k/2\}\le e^{-\mu_k/8}\le(\zeta/2)^{2^k}\le(\zeta/2)^{k+1}$, since
  $2^k\ge k+1$. -/
  have hBadP : ∀ k, P.real (Bad k) ≤ (ζ / 2) ^ (k + 1) := by
    intro k
    by_cases hk : ρ k ≤ R₀
    · have hmk := hmass (ρ k) (hρpos k) hk
      rw [hρα k] at hmk
      have hμ : 2 ^ k * (8 * L) ≤ n * Ptrain.real (ball ustar (ρ k)) := by
        calc (2 : ℝ) ^ k * (8 * L) = n * (cP * (2 ^ k * a)) := by rw [ha]; field_simp
          _ ≤ n * Ptrain.real (ball ustar (ρ k)) := by gcongr
      calc P.real (Bad k)
          ≤ P.real {S | (ballCount S ustar (ρ k) : ℝ) <
              n * Ptrain.real (ball ustar (ρ k)) / 2} :=
            measureReal_mono fun S hS => hS.2
        _ ≤ Real.exp (-(n * Ptrain.real (ball ustar (ρ k))) / 8) :=
            measureReal_ballCount_lt_le n Ptrain ustar (ρ k)
        _ ≤ Real.exp ((2 ^ k : ℕ) * (-L)) := by
            apply Real.exp_le_exp.2
            push_cast
            linarith
        _ = (ζ / 2) ^ (2 ^ k) := by
            rw [Real.exp_natCast_mul, hL, ← Real.log_inv, Real.exp_log (by positivity), inv_div]
        _ ≤ (ζ / 2) ^ (k + 1) :=
            pow_le_pow_of_le_one hq0 hq1.le (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    · have hempty : Bad k = ∅ := by
        ext S
        simp [hBad, hk]
      rw [hempty, measureReal_empty]
      positivity
  /-- Step 3. The event $A$ is the complement of the union over $k$ of the events
  $\{s_k\le R_0,\ N_{s_k}<\mu_k/2\}$. The union bound gives a
  failure probability at most $\sum_{k\ge0}(\zeta/2)^{k+1}=\zeta/(2-\zeta)\le\zeta$. -/
  have hunion : P.real (⋃ k, Bad k) ≤ ζ := by
    have hsum : HasSum (fun k : ℕ => (ζ / 2) ^ (k + 1)) (ζ / 2 * (1 - ζ / 2)⁻¹) := by
      have := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (ζ / 2)
      simpa only [pow_succ'] using this
    have h1 : P (⋃ k, Bad k) ≤ ENNReal.ofReal ζ := by
      calc P (⋃ k, Bad k) ≤ ∑' k, P (Bad k) := measure_iUnion_le _
        _ ≤ ∑' k : ℕ, ENNReal.ofReal ((ζ / 2) ^ (k + 1)) := by
            refine tsum_le_tsum fun k => ?_
            rw [← ENNReal.ofReal_toReal (measure_ne_top P (Bad k))]
            exact ENNReal.ofReal_le_ofReal (hBadP k)
        _ = ENNReal.ofReal (∑' k : ℕ, (ζ / 2) ^ (k + 1)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable).symm
        _ ≤ ENNReal.ofReal ζ := by
            apply ENNReal.ofReal_le_ofReal
            rw [hsum.tsum_eq, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
            nlinarith
    exact ENNReal.toReal_le_of_le_ofReal hζ.le h1
  refine ⟨(⋃ k, Bad k)ᶜ, (MeasurableSet.iUnion hBadm).compl, ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub (MeasurableSet.iUnion hBadm)]
    linarith
  /-- Step 4. On $A$, for $s\le r\le R_0$ choose $k$ with $s_k\le r<s_{k+1}$, that is
  $2^k\le r^\alpha/s^\alpha<2^{k+1}$ ($k=\lfloor\log_2\lfloor r^\alpha/s^\alpha\rfloor\rfloor$):
  $N_r\ge N_{s_k}\ge\mu_k/2\ge nc_\Pi s_k^\alpha/2=nc_\Pi s_{k+1}^\alpha/4\ge nc_\Pi r^\alpha/4$. -/
  intro S hS r hsr hrR
  have hS' : ∀ k, ρ k ≤ R₀ →
      n * Ptrain.real (ball ustar (ρ k)) / 2 ≤ (ballCount S ustar (ρ k) : ℝ) := by
    intro k hk
    by_contra hcon
    rw [not_le] at hcon
    exact hS (Set.mem_iUnion.2 ⟨k, hk, hcon⟩)
  have hs : 0 < a ^ (1 / α) := Real.rpow_pos_of_pos hapos _
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hra : a ≤ r ^ α := by
    calc a = (a ^ (1 / α)) ^ α := by
          rw [← Real.rpow_mul hapos.le, one_div, inv_mul_cancel₀ hα.ne', Real.rpow_one]
      _ ≤ r ^ α := Real.rpow_le_rpow hs.le hsr hα.le
  set x : ℝ := r ^ α / a with hx
  have hx1 : 1 ≤ x := by
    rw [hx, le_div_iff₀ hapos]
    linarith
  set m : ℕ := ⌊x⌋₊ with hm
  have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hx1)
  set k : ℕ := Nat.log 2 m with hk
  have hk1 : (2 : ℝ) ^ k ≤ x := by
    have h1 : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
    have h2 : (m : ℝ) ≤ x := Nat.floor_le (by positivity)
    have h3 : ((2 ^ k : ℕ) : ℝ) ≤ m := by exact_mod_cast h1
    push_cast at h3
    linarith
  have hk2 : x < (2 : ℝ) ^ (k + 1) := by
    have h1 : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have h2 : x < m + 1 := Nat.lt_floor_add_one x
    have h3 : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  have h2ka : 2 ^ k * a ≤ r ^ α := by
    rw [hx, le_div_iff₀ hapos] at hk1
    exact hk1
  have hra2 : r ^ α < 2 ^ (k + 1) * a := by
    rw [hx, div_lt_iff₀ hapos] at hk2
    exact hk2
  have hρr : ρ k ≤ r := by
    calc ρ k = ((2 : ℝ) ^ k * a) ^ (1 / α) := rfl
      _ ≤ (r ^ α) ^ (1 / α) := Real.rpow_le_rpow (by positivity) h2ka hαinv.le
      _ = r := by rw [← Real.rpow_mul hr.le, one_div, mul_inv_cancel₀ hα.ne', Real.rpow_one]
  have hρR : ρ k ≤ R₀ := hρr.trans hrR
  have hmk := hmass (ρ k) (hρpos k) hρR
  rw [hρα k] at hmk
  have hcount := hS' k hρR
  have hmono : (ballCount S ustar (ρ k) : ℝ) ≤ ballCount S ustar r := by
    exact_mod_cast ballCount_mono S ustar hρr
  have h1 : n * cP * r ^ α / 4 ≤ n * (cP * (2 ^ k * a)) / 2 := by
    have : n * cP * r ^ α ≤ n * cP * (2 ^ (k + 1) * a) := by gcongr
    rw [pow_succ] at this
    linarith
  have h2 : n * (cP * (2 ^ k * a)) / 2 ≤ n * Ptrain.real (ball ustar (ρ k)) / 2 := by gcongr
  linarith

section Direct

variable [MetricSpace U] [CompleteSpace U] [SecondCountableTopology U] [MeasurableSpace U]
  [BorelSpace U]

/-- `thm:direct` of the draft (direct bound from the empirical risk).

Fix the target map, the laws, `u_*`, `R`, `\hat δ`, `c_Π`, `α`, `R₀`, a bound `D` of the
diameter and a Lipschitz bound `Lstar` of the target map on the ball. Under the mass
condition, for `0 < ζ < 1` there is a measurable event of samples of probability at least
`1 - ζ` on which every map `Φhat` satisfying the conditions of `thm:late` has a limiting
test risk bounded by
`C_loc max {\hat L_n[\hat Φ]^{2 / (α + 2)}, (log (2 / ζ) / n)^{2 / α}}`. -/
@[blueprint "thm:direct"
  (statement := /-- Fix $u_\ast,R,\widehat\delta,c_\Pi,\alpha,R_0$ before drawing $n$
  i.i.d.\ inputs from $\Pi_{\rm train}$. Suppose the mass condition
  $\Pi_{\mathrm{train}}(B_r(u_\ast))\ge c_\Pi r^\alpha$ $(0<r\le R_0)$, with $0<R_0\le R$,
  holds. For $0<\zeta<1$, with probability at least $1-\zeta$, every fit satisfying the
  conditions of \texttt{thm:late} obeys
  \[
  \begin{aligned}
   &\lim_{J\to\infty}L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]\\
   &\quad\le C_{\rm loc}\max\left\{
   \widehat L_n[\widehat\Phi_n]^{\frac{2}{\alpha+2}},
   \left(\frac{\log(2/\zeta)}{n}\right)^{\frac{2}{\alpha}}
   \right\}.
  \end{aligned}
  \]
  Here $C_{\rm loc}$ depends only on the fixed parameters,
  $\operatorname{diam}(U_0)$ and the Lipschitz constant of $\Phi_\ast$ on the ball:
  \[
   C_{\rm loc}=\max\left\{\frac{\bar\eta+2c_\Pi^{-\frac{1}{2}}}{1-\widehat\delta},
   \frac{\operatorname{diam}(U_0)}{R_0}\right\}^{2}
   \max\left\{1,\left(\frac{8}{c_\Pi}\right)^{\frac{2}{\alpha}}\right\},\qquad
   \bar\eta=\widehat\delta+\operatorname{Lip}_{\overline B_R(u_\ast)}(\Phi_\ast).
  \]
  The event depends only on the inputs. -/)]
theorem thm_direct {n : ℕ} (hn : 0 < n) (Ptrain Ptest : Measure U)
    [IsProbabilityMeasure Ptrain] [IsProbabilityMeasure Ptest] (Φstar : U → U) (ustar : U)
    {R R₀ cP α D : ℝ} {δhat Lstar : ℝ≥0}
    (hR₀ : 0 < R₀) (hR₀R : R₀ ≤ R) (hc : 0 < cP) (hα : 0 < α)
    (hmass : ∀ r : ℝ, 0 < r → r ≤ R₀ → cP * r ^ α ≤ Ptrain.real (ball ustar r))
    (hLstar : LipschitzOnWith Lstar Φstar (closedBall ustar R))
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ A : Set (Fin n → U), MeasurableSet A ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => Ptrain).real A ∧
      ∀ S ∈ A, ∀ Φhat : U → U,
        StatAssumption Φstar Φhat D →
        AttractionAssumption Φstar Φhat Ptest ustar R δhat →
        dist (Φhat ustar) ustar ≤ (1 - δhat) * R →
        (∀ᵐ u ∂Ptest, ∃ j : ℕ, Φhat^[j] u ∈ closedBall ustar R) →
        ∃ ℓ : ℝ, Tendsto (fun J => risk Φhat Φstar Ptest J) atTop (𝓝 ℓ) ∧
          ℓ ≤ Cloc δhat Lstar cP α D R₀ *
            max (empRisk Φhat Φstar S ^ (2 / (α + 2))) ((Real.log (2 / ζ) / n) ^ (2 / α)) := by
  /-- Step 0. Take the event $A$ of \texttt{eq:local-count}; it only uses the inputs and the
  fixed parameters. Fix a sample in $A$ and a fit satisfying the stated conditions. Set
  $b_n=e_1(\widehat\Phi_n;u_\ast)$ and
  $\bar\eta=\widehat\delta+\operatorname{Lip}_{\overline B_R(u_\ast)}(\Phi_\ast)$. By
  \texttt{eq:late} (\texttt{claim:lt-late-limit}), the limit exists and equals
  $d^2=\|\widehat u_{\ast,n}-u_\ast\|^2$, with $d\le b_n/(1-\widehat\delta)$ and
  $d\le\operatorname{diam}(U_0)$; it suffices to bound $b_n$. -/
  obtain ⟨A, hAm, hAP, hA⟩ := eq_local_count n Ptrain ustar hc hα hmass hζ hζ1
  refine ⟨A, hAm, hAP, fun S hS Φhat hstat hattr hb hentry => ?_⟩
  obtain ⟨d, hd0, hdD, hdb, hT⟩ := exists_tendsto_risk hstat hattr hb hentry
  refine ⟨d ^ 2, hT, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hδ : (0 : ℝ) < 1 - δhat := sub_pos.2 (by exact_mod_cast hattr.δhat_lt_one)
  have hD : 0 ≤ D := hstat.D_nonneg ustar
  have hsc : 0 < Real.sqrt cP := Real.sqrt_pos.2 hc
  set Lhat : ℝ := empRisk Φhat Φstar S with hLhat
  have hLhat0 : 0 ≤ Lhat := by
    rw [hLhat, empRisk]
    positivity
  set Lg : ℝ := Real.log (2 / ζ) with hLgdef
  have hLg : 0 < Lg := Real.log_pos (by rw [lt_div_iff₀ hζ]; linarith)
  set s : ℝ := (8 * Lg / (n * cP)) ^ (1 / α) with hs
  have hspos : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  set r : ℝ := max s (Lhat ^ (1 / (α + 2))) with hr
  have hrpos : 0 < r := lt_max_of_lt_left hspos
  set η : ℝ := (δhat : ℝ) + Lstar with hη
  have hη0 : 0 ≤ η := by positivity
  set M : ℝ := max ((δhat + Lstar + 2 / Real.sqrt cP) / (1 - δhat)) (D / R₀) with hM
  have hdMr : d ≤ M * r := by
    rcases le_or_gt r R₀ with hrR | hrR
    · /-- Step 1. \texttt{eq:empirical-ball} (with \texttt{claim:lt-eta-bar}): for $0<r\le R$
      with $N_r>0$, $b_n\le\bar\eta r+\sqrt{n\widehat L_n[\widehat\Phi_n]/N_r}$. -/
      /-- Step 2. \texttt{eq:local-count}: on $A$, $N_r\ge nc_\Pi r^\alpha/4$ for
      $s\le r\le R_0$, $s=(8\log(2/\zeta)/(nc_\Pi))^{1/\alpha}$. -/
      /-- Step 3. Take $r=\max\{s,\widehat L_n[\widehat\Phi_n]^{\frac{1}{\alpha+2}}\}$. If
      $r\le R_0$, then $b_n\le(\bar\eta+2c_\Pi^{-\frac12})r$, since
      $\widehat L_n[\widehat\Phi_n]\le r^{\alpha+2}$; hence
      $d\le\frac{\bar\eta+2c_\Pi^{-1/2}}{1-\widehat\delta}\,r$. -/
      have hcount := hA S hS r (le_max_left _ _) hrR
      have hNpos : (0 : ℝ) < ballCount S ustar r :=
        lt_of_lt_of_le (div_pos (mul_pos (mul_pos hn' hc) (Real.rpow_pos_of_pos hrpos _))
          (by norm_num)) hcount
      have hloc : ∀ w ∈ ball ustar r,
          dist (Φhat ustar) (Φstar ustar) ≤ dist (Φhat w) (Φstar w) + η * dist w ustar :=
        fun w hw => one_step_error_le_of_lipschitzOnWith hattr.lip_model hLstar
          (closedBall_subset_closedBall (hrR.trans hR₀R) (ball_subset_closedBall hw))
      have h1 := eq_empirical_ball Φstar Φhat S ustar hη0 hloc (by exact_mod_cast hNpos)
      rw [hattr.fixed] at h1
      have hLr : Lhat ≤ r ^ (α + 2) := by
        calc Lhat = (Lhat ^ (1 / (α + 2))) ^ (α + 2) := by
              rw [← Real.rpow_mul hLhat0, one_div, inv_mul_cancel₀ (by positivity),
                Real.rpow_one]
          _ ≤ r ^ (α + 2) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hLhat0 _) (le_max_right _ _) (by positivity)
      have hrpow : r ^ (α + 2) = r ^ α * r ^ 2 := by
        rw [Real.rpow_add hrpos, Real.rpow_two]
      have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hrpos _
      have h2 : n * Lhat / ballCount S ustar r ≤ (2 * r / Real.sqrt cP) ^ 2 := by
        calc n * Lhat / ballCount S ustar r
            ≤ n * r ^ (α + 2) / (n * cP * r ^ α / 4) :=
              div_le_div₀ (mul_nonneg hn'.le (Real.rpow_nonneg hrpos.le _))
                (mul_le_mul_of_nonneg_left hLr hn'.le) (by positivity) hcount
          _ = (2 * r / Real.sqrt cP) ^ 2 := by
              rw [hrpow, div_pow, Real.sq_sqrt hc.le]
              field_simp
              ring
      have h3 : Real.sqrt (n * Lhat / ballCount S ustar r) ≤ 2 * r / Real.sqrt cP :=
        (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by positivity))
      have hbn : dist (Φhat ustar) ustar ≤ (η + 2 / Real.sqrt cP) * r := by
        calc dist (Φhat ustar) ustar
            ≤ η * r + Real.sqrt (n * Lhat / ballCount S ustar r) := h1
          _ ≤ η * r + 2 * r / Real.sqrt cP := by linarith
          _ = (η + 2 / Real.sqrt cP) * r := by ring
      calc d ≤ dist (Φhat ustar) ustar / (1 - δhat) := hdb
        _ ≤ (η + 2 / Real.sqrt cP) * r / (1 - δhat) := div_le_div_of_nonneg_right hbn hδ.le
        _ = (η + 2 / Real.sqrt cP) / (1 - δhat) * r := by ring
        _ ≤ M * r := mul_le_mul_of_nonneg_right (le_max_left _ _) hrpos.le
    · /-- Step 3'. If $r>R_0$, the distance $d=\|\widehat u_{\ast,n}-u_\ast\|$ is at most
      $\operatorname{diam}(U_0)\le\operatorname{diam}(U_0)\,r/R_0$. -/
      calc d ≤ D := hdD
        _ = D / R₀ * R₀ := by field_simp
        _ ≤ D / R₀ * r := mul_le_mul_of_nonneg_left hrR.le (by positivity)
        _ ≤ M * r := mul_le_mul_of_nonneg_right (le_max_right _ _) hrpos.le
  /-- Step 4. Square and use
  $r^2=\max\{s^2,\widehat L_n[\widehat\Phi_n]^{\frac{2}{\alpha+2}}\}$ and
  $s^2=(8/c_\Pi)^{\frac{2}{\alpha}}(\log(2/\zeta)/n)^{\frac{2}{\alpha}}$. -/
  have hs2 : s ^ 2 = (8 / cP) ^ (2 / α) * (Lg / n) ^ (2 / α) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    · field_simp
    · push_cast
      ring
  have hL2 : (Lhat ^ (1 / (α + 2))) ^ 2 = Lhat ^ (2 / (α + 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLhat0]
    congr 1
    push_cast
    ring
  have hr2 : r ^ 2 ≤ max 1 ((8 / cP) ^ (2 / α)) *
      max (Lhat ^ (2 / (α + 2))) ((Lg / n) ^ (2 / α)) := by
    have hB0 : 0 ≤ (Lg / n) ^ (2 / α) := by positivity
    have hC0 : 0 ≤ Lhat ^ (2 / (α + 2)) := Real.rpow_nonneg hLhat0 _
    have hmax0 : 0 ≤ max 1 ((8 / cP) ^ (2 / α)) := le_max_of_le_left zero_le_one
    rcases max_cases s (Lhat ^ (1 / (α + 2))) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [hr, h, hs2]
      exact mul_le_mul (le_max_right _ _) (le_max_right _ _) hB0 hmax0
    · rw [hr, h, hL2]
      calc Lhat ^ (2 / (α + 2)) = 1 * Lhat ^ (2 / (α + 2)) := (one_mul _).symm
        _ ≤ max 1 ((8 / cP) ^ (2 / α)) * max (Lhat ^ (2 / (α + 2))) ((Lg / n) ^ (2 / α)) :=
            mul_le_mul (le_max_left _ _) (le_max_left _ _) hC0 hmax0
  calc d ^ 2 ≤ (M * r) ^ 2 := pow_le_pow_left₀ hd0 hdMr 2
    _ = M ^ 2 * r ^ 2 := mul_pow _ _ _
    _ ≤ M ^ 2 * (max 1 ((8 / cP) ^ (2 / α)) *
          max (Lhat ^ (2 / (α + 2))) ((Lg / n) ^ (2 / α))) :=
        mul_le_mul_of_nonneg_left hr2 (sq_nonneg _)
    _ = Cloc δhat Lstar cP α D R₀ *
          max (Lhat ^ (2 / (α + 2))) ((Lg / n) ^ (2 / α)) := by
        rw [Cloc, hM]
        ring

/-- `eq:direct-one` of the draft: for `α = 1` and a fixed confidence level the bound of
`thm:direct` reads `C max {\hat L_n^{2/3}, n^{-2}}` with a constant that does not depend
on `n`. -/
@[blueprint "eq:direct-one"
  (statement := /-- For $\alpha=1$, fix the parameters and confidence level as $n$ varies.
  Then \texttt{thm:direct} gives, with probability at least $1-\zeta$ and for every fit
  satisfying the conditions of \texttt{thm:late},
  \[
   \lim_{J\to\infty}L_J[\widehat\Phi_n,\Pi_{\mathrm{test}}]
   \le C\max\{\widehat L_n[\widehat\Phi_n]^{\frac{2}{3}},n^{-2}\},\qquad
   C=C_{\rm loc}\max\{1,\log(2/\zeta)^2\}.
  \]
  -/)]
theorem eq_direct_one {n : ℕ} (hn : 0 < n) (Ptrain Ptest : Measure U)
    [IsProbabilityMeasure Ptrain] [IsProbabilityMeasure Ptest] (Φstar : U → U) (ustar : U)
    {R R₀ cP D : ℝ} {δhat Lstar : ℝ≥0}
    (hR₀ : 0 < R₀) (hR₀R : R₀ ≤ R) (hc : 0 < cP)
    (hmass : ∀ r : ℝ, 0 < r → r ≤ R₀ → cP * r ≤ Ptrain.real (ball ustar r))
    (hLstar : LipschitzOnWith Lstar Φstar (closedBall ustar R))
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ A : Set (Fin n → U), MeasurableSet A ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => Ptrain).real A ∧
      ∀ S ∈ A, ∀ Φhat : U → U,
        StatAssumption Φstar Φhat D →
        AttractionAssumption Φstar Φhat Ptest ustar R δhat →
        dist (Φhat ustar) ustar ≤ (1 - δhat) * R →
        (∀ᵐ u ∂Ptest, ∃ j : ℕ, Φhat^[j] u ∈ closedBall ustar R) →
        ∃ ℓ : ℝ, Tendsto (fun J => risk Φhat Φstar Ptest J) atTop (𝓝 ℓ) ∧
          ℓ ≤ Cloc δhat Lstar cP 1 D R₀ * max 1 (Real.log (2 / ζ) ^ 2) *
            max (empRisk Φhat Φstar S ^ (2 / 3 : ℝ)) (((n : ℝ) ^ 2)⁻¹) := by
  /-- Apply \texttt{thm:direct} with $\alpha=1$:
  $(\log(2/\zeta)/n)^2=\log(2/\zeta)^2n^{-2}$, so the maximum is at most
  $\max\{1,\log(2/\zeta)^2\}\max\{\widehat L_n[\widehat\Phi_n]^{2/3},n^{-2}\}$. -/
  have hmass' : ∀ r : ℝ, 0 < r → r ≤ R₀ →
      cP * r ^ (1 : ℝ) ≤ Ptrain.real (ball ustar r) := fun r hr hrR => by
    rw [Real.rpow_one]
    exact hmass r hr hrR
  obtain ⟨A, hAm, hAP, hA⟩ := thm_direct (D := D) (δhat := δhat) hn Ptrain Ptest Φstar ustar
    hR₀ hR₀R hc one_pos hmass' hLstar hζ hζ1
  refine ⟨A, hAm, hAP, fun S hS Φhat hstat hattr hb hentry => ?_⟩
  obtain ⟨ℓ, hT, hℓ⟩ := hA S hS Φhat hstat hattr hb hentry
  refine ⟨ℓ, hT, hℓ.trans ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hC : 0 ≤ Cloc δhat Lstar cP 1 D R₀ := by
    rw [Cloc]
    exact mul_nonneg (sq_nonneg _) (le_max_of_le_left zero_le_one)
  have hLhat0 : 0 ≤ empRisk Φhat Φstar S := by
    rw [empRisk]
    positivity
  have e1 : (2 : ℝ) / (1 + 2) = 2 / 3 := by norm_num
  have e2 : (Real.log (2 / ζ) / n) ^ ((2 : ℝ) / 1) =
      Real.log (2 / ζ) ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by
    rw [div_one, Real.rpow_two, div_pow, div_eq_mul_inv]
  rw [e1, e2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have ha0 : 0 ≤ empRisk Φhat Φstar S ^ (2 / 3 : ℝ) := Real.rpow_nonneg hLhat0 _
  have hc0 : 0 ≤ ((n : ℝ) ^ 2)⁻¹ := by positivity
  have hmax0 : 0 ≤ max 1 (Real.log (2 / ζ) ^ 2) := le_max_of_le_left zero_le_one
  refine max_le ?_ ?_
  · calc empRisk Φhat Φstar S ^ (2 / 3 : ℝ) = 1 * empRisk Φhat Φstar S ^ (2 / 3 : ℝ) :=
          (one_mul _).symm
      _ ≤ max 1 (Real.log (2 / ζ) ^ 2) *
            max (empRisk Φhat Φstar S ^ (2 / 3 : ℝ)) (((n : ℝ) ^ 2)⁻¹) :=
          mul_le_mul (le_max_left _ _) (le_max_left _ _) ha0 hmax0
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) hc0 hmax0

end Direct

end LongTime
