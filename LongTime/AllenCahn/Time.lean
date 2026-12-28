import LongTime.Setting.AllenCahnTime
import LongTime.AllenCahn.Main
import LongTime.Deterministic.Propagation

/-!
# The Allen–Cahn example: time outside the sampled interval

Statements and proofs of `prop:ac-time` of the draft (time outside the sampled interval) and
of the displays `eq:ac-d`, `eq:ac-radius`, `eq:ac-transient` and `eq:time` around it. The
definitions (`acEntryStep`, `acTimeBound`, `acScalarBound`, `acTimeConst`) are in
`LongTime/Setting/AllenCahnTime.lean`. Throughout, `I = [1/2, 3/2]`, `δ_I = e^{-3T/4}`,
`[a, b] = [1/2, 2]`, and `\hat Y_T` is the learned scalar map (`Yhat`).

## Contents

* **The scalar flow near the equilibrium.** `acFlow_sub_one_le`:
  `|Y_T(c) - 1| ≤ e^{-3T/4} |c - 1|` for `c ∈ I` and `T ≥ 0`. This compares each solution
  with `1`; it is not a contraction between pairs of solutions.
* **The bound `Q_J`.** `acTimeBound_antitone`, `acTimeBound_le`, `tendsto_acTimeBound`: for
  `Q_∞ ≤ 1/2` the bound is nonincreasing in the number of steps, it is at most
  `(1/2) δ_I^k + Q_∞`, and it tends to `Q_∞`.
* **The scalar argument.** For a map `\hat Y_T` with `|\hat Y_T - Y_T| ≤ D` on `I` and
  `D / (1 - δ_I) < 1/2`: `ac_time_step` (`|\hat Y_T(c) - 1| ≤ δ_I |c - 1| + D`),
  `ac_time_lt_half` (`\hat Y_T(I) ⊆ I`), `ac_time_iterate` (the orbit of a point of `I`),
  `ac_time_exists_gap` (the displacement `g > 0` on `[3/2, 2]`), `acEntryStep_le_of_gap`
  (`J_I ≤ ⌈1 / (2 g)⌉`), `ac_time_entry` (the entry step is finite, with this bound) and
  `ac_time_endpointRadius` (the predicted radius after an entry step).
* **`prop:ac-time`.** `prop_ac_time`: the proposition for an arbitrary bound `D` of
  `sup_I |\hat Y_T - Y_T|`. `OrderScalarMap.of_endpoints` builds its hypothesis on the model
  from the form used in the draft (order preservation, a continuous scalar restriction,
  `\hat Y_T(1/2) ≥ 1/2` and `\hat Y_T(2) ≤ 2`).
  `ac_grid_trueRadius_eq_endpointRadius`: the true radius of `C_σ` about `σ 𝟏` is the
  endpoint radius of the scalar flow.
* **The constants of the draft.** `acScalarBound_le`, `acScalarBound_nonneg`,
  `le_acScalarBound`, `acScalarBound_le_rpow` (`D_n ≤ (η_I + √6) ε_n^{2/3}` when
  `ε_n^{2/3} ≤ 1/2`), `two_lt_acTimeConst` (`C_T > 2`), `acScalarBound_div_le`
  (`Q_∞ ≤ C_T ε_n^{2/3}`).
* **The one-step risk in signed coordinates.** `semiconj_sign_smul_symm`, `risk_signed` and
  `integrable_rolloutError_signed`: the risk of `\hat Φ` under the law of `u₀` is the risk
  of `w ↦ σ \hat Φ(σ w)` under the law of `σ u₀`, and so is the integrability of the squared
  error.
* **The displays.** `eq_ac_d` (`eq:ac-d`); `eq_ac_radius` (`eq:ac-radius`: the proposition
  with `D_n` and `Q_∞ = D_n / (1 - δ_I)` on the event `L[\hat Φ, Π_train] ≤ ε_n²`);
  `ac_transient_of_le`, `ac_transient` and `eq_ac_transient` (`eq:ac-transient`, the last one
  for the Picard-type grid model, whose scalar map decreases on `(3/2, 2]` by
  `ACModelCondition.scalar_lt_self`); `eq_time` (`eq:time`) and `ac_time_eq_entry` (the
  entry condition `eq:entry` and joint entry at the steps of `eq:time`).
* **Entry and improvement.** `signedBox_iterate_mem_closedBall` and `ac_time_joint_entry`
  (joint entry from `max {R_{C_σ}(JT), Q_J} ≤ R`); `ac_time_limsup`
  (`limsup_J E_J[\hat Φ, C_σ] ≤ Q_∞`); `ac_time_eventually_lt` (an error above `Q_∞` exceeds
  every sufficiently late error, uniformly on `C_σ`) and `ac_transient_eventually_lt` (the
  same for an error above the third term of `eq:ac-transient`); `ac_time_limsup_risk` (for a
  probability measure with `Π_test(C_σ) = 1`, `limsup_J L_J[\hat Φ, Π_test] ≤ Q_∞²`).

## Encoding and deviations from the draft

* **The horizon.** `T > 0` is a hypothesis of the proposition: for `T = 0`, `δ_I = 1` and
  `Q_∞ = D_n / (1 - δ_I)` is a division by zero.
* **The bound `D_n`.** The proposition is proved for any number `D` with
  `|\hat Y_T(c) - Y_T(c)| ≤ D` on `I` and `D / (1 - δ_I) < 1/2` (`prop_ac_time`); the infimum
  `D_n` of the draft is one such number on the event `L[\hat Φ, Π_train] ≤ ε_n²`
  (`eq_ac_d`, `eq_ac_radius`). The Lipschitz bound `η_I` enters only through `eq:ac-d`.
* **The model.** "`w ↦ σ Φ_ρ(σ w)` preserves order on the box `[1/2, 2]` and has a
  continuous scalar restriction `\hat Y_T` there, `\hat Y_T(1/2) ≥ 1/2`" is the hypothesis
  `OrderScalarMap (signConj σ Φhat) Yhat (1/2) 2`, which also contains `\hat Y_T(2) ≤ 2`;
  the latter follows from `\hat Y_T(c) < c` on `(3/2, 2]` (`OrderScalarMap.of_endpoints`).
* **The true map** is any map with `ACGridFlow Φstar T (1/2) 2`, as in
  `LongTime/AllenCahn/Main.lean`.
* **The entry step.** `J_I < ∞` is the statement `∃ j, Yhat^[j] 2 ∈ I`; then
  `acEntryStep Yhat` is the least such `j`. The bound `J_I ≤ ⌈1 / (2 g)⌉` with
  `g = min_{[3/2, 2]} (c - \hat Y_T(c)) > 0`, which the draft gives in the proof, is the
  statement `ac_time_entry`.
* **Radii.** `\hat R_{C_σ}(J)` is `endpointRadius Yhat (1/2) 2 1 J` and `R_{C_σ}(J T)` is
  `endpointRadius (acFlow T) (1/2) 2 1 J`, the radii about `1` computed from the two
  endpoint orbits in the signed variable; the second is the true radius
  `trueRadius Φstar (signedBox ι σ (1/2) 2) (fun _ => σ) J`
  (`ac_grid_trueRadius_eq_endpointRadius`). `E_J[\hat Φ, C_σ]` is `supRolloutError`, with
  values in `ℝ≥0∞`.
* **The risk.** `L[\hat Φ, Π_train] = risk Φhat Φstar Ptrain 1` is a Bochner integral; the
  statements that use it assume that the squared one-step error is integrable, as
  `LongTime.thm_order_risk` does. The training law is a finite measure with the mass
  condition `eq:constant-law` on `I` with `p_lower = 1/6` for the law of `σ u₀`; for
  `eq_ac_transient` it is a law with `ACTrainingLaw` (the mixture of `cor:ac-data`).
* **`eq:ac-transient`.** The exponent `-3 (J - J_I) T / 4` is written with the difference of
  the real numbers `J` and `J_I`; the statement assumes `J_I ≤ J`. The condition
  `ε_n^{2/3} ≤ 1/2` of the draft is not a hypothesis: it follows from
  `C_T ε_n^{2/3} < 1/2`, because `C_T > 2` (`two_lt_acTimeConst`).
* **`eq:time`.** `eq_time` is the arithmetic statement, for natural numbers `J`, `J_I`
  and real numbers `0 ≤ Q_∞ < R < 1/2`: the two lower bounds on `J` give `J ≥ J_I`,
  `3 e^{-2JT} ≤ (R - Q_∞)/2`, `δ_I^{J - J_I}/2 ≤ (R - Q_∞)/2` and
  `3 e^{-2JT} + Q_J ≤ R`. `ac_time_eq_entry` combines it with the proposition.
-/

open MeasureTheory Filter Topology Metric Function Set
open scoped ENNReal NNReal Matrix

namespace LongTime

/-! ### The scalar flow near the equilibrium -/

/-- On `I = [1/2, 3/2]` the scalar Allen–Cahn flow moves every point towards `1` at the rate
`e^{-3T/4}`: `|Y_T(c) - 1| ≤ e^{-3T/4} |c - 1|`. -/
@[blueprint "claim:lt-ac-flow-sub-one"
  (title := /-- The scalar flow approaches the equilibrium on the sampled interval -/)
  (statement := /-- Let $I=[1/2,3/2]$, $T\ge0$ and $c\in I$. Then
  \[
   |Y_T(c)-1|\le e^{-\frac{3T}{4}}|c-1| .
  \]
  This estimate compares each solution to $1$, so it does not require contraction between
  all pairs of solutions in $I$. -/)]
theorem acFlow_sub_one_le {T c : ℝ} (hT : 0 ≤ T) (hc : c ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    |acFlow T c - 1| ≤ Real.exp (-(3 * T / 4)) * |c - 1| := by
  /-- Step 1. For $y(0)=c\in I$, $y(t)=Y_t(c)$ stays in $I$
  (\texttt{claim:lt-ac-flow-invariant}). -/
  have hmem : ∀ t : ℝ, 0 ≤ t → acFlow t c ∈ Icc (1 / 2 : ℝ) (3 / 2) := fun t ht =>
    acFlow_mapsTo_Icc (by norm_num) (by norm_num) (by norm_num) ht hc
  /-- Step 2. By \texttt{claim:lt-ac-flow-ode}, $(y-1)'=y-y^3=-y(y+1)(y-1)$, so
  $G(t)=e^{\frac{3t}{2}}(y(t)-1)^2$ has the derivative
  $G'(t)=e^{\frac{3t}{2}}(y-1)^2\big(\tfrac32-2y(y+1)\big)$ at every $t\ge0$. -/
  have hderiv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s : ℝ => Real.exp (3 * s / 2) * (acFlow s c - 1) ^ 2)
        (Real.exp (3 * t / 2) * (3 / 2) * (acFlow t c - 1) ^ 2 +
          Real.exp (3 * t / 2) * (2 * (acFlow t c - 1) * acReaction (acFlow t c))) t := by
    intro t ht
    have h0 : HasDerivAt (fun s : ℝ => 3 * s / 2) (3 / 2) t := by
      simpa using ((hasDerivAt_id t).const_mul (3 : ℝ)).div_const 2
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (3 * s / 2))
        (Real.exp (3 * t / 2) * (3 / 2)) t := (Real.hasDerivAt_exp _).comp t h0
    have h2 : HasDerivAt (fun s : ℝ => (acFlow s c - 1) ^ 2)
        (2 * (acFlow t c - 1) * acReaction (acFlow t c)) t := by
      simpa using ((hasDerivAt_acFlow_time ht c).sub_const 1).fun_pow 2
    exact h1.mul h2
  /-- Step 3. Since $y\ge1/2$, $y(y+1)\ge3/4$ and $G'\le0$: the function $G$ is nonincreasing
  on $[0,T]$. -/
  have hanti : AntitoneOn (fun s : ℝ => Real.exp (3 * s / 2) * (acFlow s c - 1) ^ 2)
      (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht => (hderiv t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hderiv t ht.1.le).deriv]
    have hy := hmem t ht.1.le
    have hy1 : (3 : ℝ) / 2 ≤ 2 * acFlow t c * (acFlow t c + 1) := by nlinarith [hy.1]
    have heq : Real.exp (3 * t / 2) * (3 / 2) * (acFlow t c - 1) ^ 2 +
          Real.exp (3 * t / 2) * (2 * (acFlow t c - 1) * acReaction (acFlow t c)) =
        Real.exp (3 * t / 2) *
          ((acFlow t c - 1) ^ 2 * (3 / 2 - 2 * acFlow t c * (acFlow t c + 1))) := by
      unfold acReaction
      ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))
  /-- Step 4. $G(T)\le G(0)$ reads $e^{\frac{3T}{2}}(Y_T(c)-1)^2\le(c-1)^2$. Take square
  roots. -/
  have h0T := hanti (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simp only [mul_zero, zero_div, Real.exp_zero, one_mul, acFlow_zero_time] at h0T
  have hδ : Real.exp (-(3 * T / 4)) ^ 2 * Real.exp (3 * T / 2) = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    norm_num
    ring
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
  rw [mul_pow, sq_abs]
  calc (acFlow T c - 1) ^ 2
      = Real.exp (-(3 * T / 4)) ^ 2 * (Real.exp (3 * T / 2) * (acFlow T c - 1) ^ 2) := by
        rw [← mul_assoc, hδ, one_mul]
    _ ≤ Real.exp (-(3 * T / 4)) ^ 2 * (c - 1) ^ 2 :=
        mul_le_mul_of_nonneg_left h0T (sq_nonneg _)

/-- `δ_I = e^{-3T/4} < 1` for `T > 0`. -/
@[blueprint "claim:lt-ac-time-factor"
  (statement := /-- For $T>0$, $\delta_I=e^{-\frac{3T}{4}}<1$. -/)]
theorem ac_time_factor_lt_one {T : ℝ} (hT : 0 < T) : Real.exp (-(3 * T / 4)) < 1 :=
  Real.exp_lt_one_iff.2 (by linarith)

/-! ### The bound `Q_J` -/

/-- For `Q_∞ ≤ 1/2` and `T ≥ 0` the bound `Q(k)` is nonincreasing in `k`. -/
@[blueprint "claim:lt-ac-time-bound-antitone"
  (statement := /-- Let $T\ge0$ and $Q_\infty\le1/2$. Then
  $k\mapsto Q(k)=\frac12\delta_I^{k}+Q_\infty(1-\delta_I^{k})$
  (\texttt{def:lt-ac-time-bound}) is nonincreasing. -/)]
theorem acTimeBound_antitone {T Qinf : ℝ} (hT : 0 ≤ T) (hQ : Qinf ≤ 1 / 2) :
    Antitone (acTimeBound T Qinf) := by
  /-- $Q(k)=Q_\infty+(\frac12-Q_\infty)\delta_I^{k}$ with $0<\delta_I\le1$ and
  $\frac12-Q_\infty\ge0$. -/
  intro k l hkl
  rw [acTimeBound_eq, acTimeBound_eq]
  have h1 : Real.exp (-(3 * T / 4)) ^ l ≤ Real.exp (-(3 * T / 4)) ^ k :=
    pow_le_pow_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith)) hkl
  linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hQ)]

/-- For `Q_∞ ≥ 0`, `Q(k) ≤ (1/2) δ_I^k + Q_∞`. -/
@[blueprint "claim:lt-ac-time-bound-le"
  (statement := /-- For $Q_\infty\ge0$ and every integer $k\ge0$,
  $Q(k)\le\frac12\delta_I^{k}+Q_\infty$ (\texttt{def:lt-ac-time-bound}). -/)]
theorem acTimeBound_le {T Qinf : ℝ} (hQ : 0 ≤ Qinf) (k : ℕ) :
    acTimeBound T Qinf k ≤ 1 / 2 * Real.exp (-(3 * T / 4)) ^ k + Qinf := by
  have h := mul_nonneg hQ (pow_nonneg (Real.exp_pos (-(3 * T / 4))).le k)
  rw [acTimeBound]
  linarith

/-- For `T > 0` the bound `Q(k)` tends to `Q_∞` as `k → ∞`. -/
@[blueprint "claim:lt-ac-time-bound-limit"
  (statement := /-- For $T>0$ and every real $Q_\infty$, $Q(k)\to Q_\infty$ as $k\to\infty$
  (\texttt{def:lt-ac-time-bound}), since $\delta_I<1$. -/)]
theorem tendsto_acTimeBound {T : ℝ} (hT : 0 < T) (Qinf : ℝ) :
    Tendsto (acTimeBound T Qinf) atTop (𝓝 Qinf) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-(3 * T / 4))).le
    (ac_time_factor_lt_one hT)
  have h2 := (h.const_mul (1 / 2 - Qinf)).const_add Qinf
  simp only [mul_zero, add_zero] at h2
  exact h2.congr fun k => (acTimeBound_eq T Qinf k).symm

/-! ### The scalar argument -/

section Scalar

variable {Yhat : ℝ → ℝ} {T Dn : ℝ}

/-- One step of the learned scalar map on `I`:
`|\hat Y_T(c) - 1| ≤ δ_I |c - 1| + D`. -/
@[blueprint "claim:lt-ac-time-step"
  (statement := /-- Let $T\ge0$ and suppose $|\widehat Y_T(c)-Y_T(c)|\le D$ for $c\in I$.
  Then, for $c\in I$,
  \[
   |\widehat Y_T(c)-1|\le\delta_I|c-1|+D .
  \]
  -/)]
theorem ac_time_step (hT : 0 ≤ T)
    (hD : ∀ c ∈ Icc (1 / 2 : ℝ) (3 / 2), |Yhat c - acFlow T c| ≤ Dn) {c : ℝ}
    (hc : c ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    |Yhat c - 1| ≤ Real.exp (-(3 * T / 4)) * |c - 1| + Dn := by
  /-- The triangle inequality through $Y_T(c)$ and \texttt{claim:lt-ac-flow-sub-one}. -/
  have h1 := acFlow_sub_one_le hT hc
  have h2 := hD c hc
  have h3 := abs_sub_le (Yhat c) (acFlow T c) 1
  linarith

/-- If `D / (1 - δ_I) < 1/2`, the learned scalar map sends `I` into its interior:
`|\hat Y_T(c) - 1| < 1/2` for `c ∈ I`. -/
@[blueprint "claim:lt-ac-time-invariant"
  (statement := /-- Let $T>0$, suppose $|\widehat Y_T(c)-Y_T(c)|\le D$ for $c\in I$ and
  $D/(1-\delta_I)<1/2$. Then, for $c\in I$,
  \[
   |\widehat Y_T(c)-1|\le\delta_I|c-1|+D<\frac12 .
  \]
  Thus $\widehat Y_T(I)\subset I$. In particular $\widehat Y_T(3/2)<3/2$. -/)]
theorem ac_time_lt_half (hT : 0 < T)
    (hD : ∀ c ∈ Icc (1 / 2 : ℝ) (3 / 2), |Yhat c - acFlow T c| ≤ Dn)
    (hQ : Dn / (1 - Real.exp (-(3 * T / 4))) < 1 / 2) {c : ℝ}
    (hc : c ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    |Yhat c - 1| < 1 / 2 := by
  /-- $|c-1|\le\frac12$ on $I$, and $D/(1-\delta_I)<\frac12$ is equivalent to
  $\frac12\delta_I+D<\frac12$ because $\delta_I<1$. -/
  have hδ0 : 0 < Real.exp (-(3 * T / 4)) := Real.exp_pos _
  have hδ1 := ac_time_factor_lt_one hT
  have h1 := ac_time_step hT.le hD hc
  have h2 : |c - 1| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith [hc.1, hc.2]
  rw [div_lt_iff₀ (by linarith)] at hQ
  nlinarith

/-- The orbit of a point of `I` under the learned scalar map stays in `I`, and its distance
to `1` after `k` steps is at most `Q(k)`. -/
@[blueprint "claim:lt-ac-time-iterate"
  (statement := /-- Let $T>0$, suppose $|\widehat Y_T(c)-Y_T(c)|\le D$ for $c\in I$ and
  $Q_\infty:=D/(1-\delta_I)<1/2$. Then, for $x\in I$ and every integer $k\ge0$,
  \[
   \widehat Y_T^{\,k}(x)\in I,\qquad
   |\widehat Y_T^{\,k}(x)-1|\le\frac{1}{2}\delta_I^{k}+Q_\infty(1-\delta_I^{k}) .
  \]
  -/)]
theorem ac_time_iterate (hT : 0 < T)
    (hD : ∀ c ∈ Icc (1 / 2 : ℝ) (3 / 2), |Yhat c - acFlow T c| ≤ Dn)
    (hQ : Dn / (1 - Real.exp (-(3 * T / 4))) < 1 / 2) {x : ℝ}
    (hx : x ∈ Icc (1 / 2 : ℝ) (3 / 2)) (k : ℕ) :
    Yhat^[k] x ∈ Icc (1 / 2 : ℝ) (3 / 2) ∧
      |Yhat^[k] x - 1| ≤ acTimeBound T (Dn / (1 - Real.exp (-(3 * T / 4)))) k := by
  have hδ0 : 0 < Real.exp (-(3 * T / 4)) := Real.exp_pos _
  have hδ1 := ac_time_factor_lt_one hT
  /-- Induction on $k$. For $k=0$, $|x-1|\le\frac12=Q(0)$. If the claim holds at $k$, then
  $\widehat Y_T^{\,k+1}(x)\in I$ by \texttt{claim:lt-ac-time-invariant}, and by
  \texttt{claim:lt-ac-time-step}
  $|\widehat Y_T^{\,k+1}(x)-1|\le\delta_IQ(k)+D=\delta_IQ(k)+Q_\infty(1-\delta_I)=Q(k+1)$. -/
  induction k with
  | zero =>
    refine ⟨hx, ?_⟩
    rw [acTimeBound_zero, Function.iterate_zero, id, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := ac_time_step hT.le hD ih.1
    have hlt := abs_lt.1 (ac_time_lt_half hT hD hQ ih.1)
    refine ⟨⟨by linarith [hlt.1], by linarith [hlt.2]⟩, ?_⟩
    rw [acTimeBound_succ, div_mul_cancel₀ _ (by linarith : 1 - Real.exp (-(3 * T / 4)) ≠ 0)]
    have := mul_le_mul_of_nonneg_left ih.2 hδ0.le
    linarith

/-- A continuous map with `\hat Y_T(c) < c` on `[3/2, 2]` has a positive least displacement
there. -/
@[blueprint "claim:lt-ac-time-gap"
  (statement := /-- Let $\widehat Y_T$ be continuous on $[3/2,2]$ with $\widehat Y_T(c)<c$
  for $3/2\le c\le2$. The strict displacement gives
  \[
   g:=\min_{\frac{3}{2}\le c\le2}(c-\widehat Y_T(c))>0
  \]
  by continuity: the minimum is attained. -/)]
theorem ac_time_exists_gap (hcont : ContinuousOn Yhat (Icc (3 / 2 : ℝ) 2))
    (hlt : ∀ c ∈ Icc (3 / 2 : ℝ) 2, Yhat c < c) :
    ∃ g : ℝ, 0 < g ∧ IsLeast ((fun c => c - Yhat c) '' Icc (3 / 2 : ℝ) 2) g := by
  obtain ⟨c₀, hc₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by norm_num : (3 / 2 : ℝ) ≤ 2)) (continuousOn_id.sub hcont)
  refine ⟨c₀ - Yhat c₀, sub_pos.2 (hlt c₀ hc₀), ⟨c₀, hc₀, rfl⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact hmin hc

/-- The explicit bound of the entry step: if the learned scalar map sends `[1/2, 2]` into
itself and moves every point of `(3/2, 2]` down by at least `g > 0`, the orbit of `2` enters
`I` after at most `⌈1 / (2 g)⌉` steps. -/
@[blueprint "claim:lt-ac-entry-step-gap"
  (title := /-- The entry step from a positive displacement -/)
  (statement := /-- Let $\widehat Y_T$ map $[1/2,2]$ into itself and let $g>0$ with
  $\widehat Y_T(c)\le c-g$ for $3/2<c\le2$. Then $\widehat Y_T^{\,j}(2)\in I$ for some
  $j\le\lceil1/(2g)\rceil$; in particular $J_I$ (\texttt{def:lt-ac-entry-step}) is the
  first such step and
  \[
   J_I\le\left\lceil\frac{1}{2g}\right\rceil .
  \]
  Neither continuity nor monotonicity of $\widehat Y_T$ is needed here. -/)]
theorem acEntryStep_le_of_gap {g : ℝ}
    (hmaps : MapsTo Yhat (Icc (1 / 2 : ℝ) 2) (Icc (1 / 2 : ℝ) 2)) (hg : 0 < g)
    (hgap : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, Yhat c ≤ c - g) :
    (∃ j, Yhat^[j] 2 ∈ Icc (1 / 2 : ℝ) (3 / 2)) ∧ acEntryStep Yhat ≤ ⌈1 / (2 * g)⌉₊ := by
  /-- Step 1. The orbit $x_j=\widehat Y_T^{\,j}(2)$ stays in $[1/2,2]$, so $x_j\notin I$
  means $x_j>3/2$. -/
  have horb : ∀ j : ℕ, Yhat^[j] 2 ∈ Icc (1 / 2 : ℝ) 2 := fun j =>
    hmaps.iterate j ⟨by norm_num, le_rfl⟩
  have key : ∃ j ≤ ⌈1 / (2 * g)⌉₊, Yhat^[j] 2 ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    by_contra hcon
    push Not at hcon
    have hgt : ∀ j ≤ ⌈1 / (2 * g)⌉₊, 3 / 2 < Yhat^[j] 2 := fun j hj =>
      not_le.1 fun h => hcon j hj ⟨(horb j).1, h⟩
    /-- Step 2. Put $N=\lceil1/(2g)\rceil$. If $x_j\notin I$ for all $j\le N$, the orbit
    decreases by at least $g$ at each of these steps: $x_j\le2-jg$ for $j\le N$. -/
    have hle : ∀ j : ℕ, j ≤ ⌈1 / (2 * g)⌉₊ → Yhat^[j] 2 ≤ 2 - j * g := by
      intro j
      induction j with
      | zero =>
        intro _
        simp
      | succ j ih =>
        intro hj
        have hj' : j ≤ ⌈1 / (2 * g)⌉₊ := Nat.le_of_succ_le hj
        rw [Function.iterate_succ_apply']
        have := hgap _ ⟨hgt j hj', (horb j).2⟩
        push_cast
        linarith [ih hj']
    /-- Step 3. Then $3/2<x_N\le2-Ng$, that is $N<1/(2g)$, which contradicts
    $N\ge1/(2g)$. -/
    have h1 := hgt _ le_rfl
    have h3 := hle _ le_rfl
    have h4 : 1 / (2 * g) ≤ (⌈1 / (2 * g)⌉₊ : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at h4
    linarith
  obtain ⟨j, hj, hmem⟩ := key
  exact ⟨⟨j, hmem⟩, (acEntryStep_le hmem).trans hj⟩

/-- Under the hypotheses of `prop:ac-time` on the learned scalar map, the entry step is
finite and at most `⌈1 / (2 g)⌉`, where `g > 0` is the least displacement on `[3/2, 2]`. -/
@[blueprint "claim:lt-ac-time-entry-step"
  (title := /-- The entry step is finite -/)
  (statement := /-- Let $T>0$. Let $\widehat Y_T$ map $[1/2,2]$ into itself and be
  continuous on $[3/2,2]$, with $\widehat Y_T(c)<c$ for $3/2<c\le2$,
  $|\widehat Y_T(c)-Y_T(c)|\le D$ for $c\in I$ and $D/(1-\delta_I)<1/2$. Then
  $g:=\min_{\frac{3}{2}\le c\le2}(c-\widehat Y_T(c))$ exists and is positive,
  $J_I=\min\{j\ge0:\widehat Y_T^{\,j}(2)\in I\}$ is finite and
  \[
   J_I\le\left\lceil\frac{1}{2g}\right\rceil .
  \]
  -/)]
theorem ac_time_entry (hT : 0 < T)
    (hmaps : MapsTo Yhat (Icc (1 / 2 : ℝ) 2) (Icc (1 / 2 : ℝ) 2))
    (hcont : ContinuousOn Yhat (Icc (3 / 2 : ℝ) 2))
    (hdown : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, Yhat c < c)
    (hD : ∀ c ∈ Icc (1 / 2 : ℝ) (3 / 2), |Yhat c - acFlow T c| ≤ Dn)
    (hQ : Dn / (1 - Real.exp (-(3 * T / 4))) < 1 / 2) :
    ∃ g : ℝ, 0 < g ∧ IsLeast ((fun c => c - Yhat c) '' Icc (3 / 2 : ℝ) 2) g ∧
      (∃ j, Yhat^[j] 2 ∈ Icc (1 / 2 : ℝ) (3 / 2)) ∧ acEntryStep Yhat ≤ ⌈1 / (2 * g)⌉₊ := by
  /-- Step 1. $\widehat Y_T(3/2)<3/2$ by \texttt{claim:lt-ac-time-invariant}, so
  $\widehat Y_T(c)<c$ on the whole of $[3/2,2]$. -/
  have h32 : Yhat (3 / 2) < 3 / 2 := by
    have h := abs_lt.1 (ac_time_lt_half hT hD hQ (c := 3 / 2) ⟨by norm_num, le_rfl⟩)
    linarith [h.2]
  have hlt : ∀ c ∈ Icc (3 / 2 : ℝ) 2, Yhat c < c := by
    intro c hc
    rcases hc.1.eq_or_lt with h | h
    · rw [← h]
      exact h32
    · exact hdown c ⟨h, hc.2⟩
  /-- Step 2. The strict displacement above $3/2$ gives $g>0$ by continuity
  (\texttt{claim:lt-ac-time-gap}), and $J_I\le\lceil1/(2g)\rceil$ by
  \texttt{claim:lt-ac-entry-step-gap}. -/
  obtain ⟨g, hg, hleast⟩ := ac_time_exists_gap hcont hlt
  have hgap : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, Yhat c ≤ c - g := by
    intro c hc
    have h : g ≤ c - Yhat c := hleast.2 ⟨c, ⟨hc.1.le, hc.2⟩, rfl⟩
    linarith
  obtain ⟨hex, hle⟩ := acEntryStep_le_of_gap hmaps hg hgap
  exact ⟨g, hg, hleast, hex, hle⟩

/-- The predicted radius after an entry step: if the orbit of `2` lies in `I` at step `j₀`,
then for `J ≥ j₀` both endpoint orbits are within `Q(J - j₀)` of `1`. -/
@[blueprint "claim:lt-ac-time-radius"
  (title := /-- The predicted radius after the upper endpoint has reached the sampled
  interval -/)
  (statement := /-- Let $T>0$, suppose $|\widehat Y_T(c)-Y_T(c)|\le D$ for $c\in I$ and
  $Q_\infty:=D/(1-\delta_I)<1/2$. If $\widehat Y_T^{\,j_0}(2)\in I$ and $J\ge j_0$, then
  \[
   \max_{c\in\{1/2,\,2\}}|\widehat Y_T^{\,J}(c)-1|
   \le\frac{1}{2}\delta_I^{J-j_0}+Q_\infty(1-\delta_I^{J-j_0}) .
  \]
  -/)]
theorem ac_time_endpointRadius (hT : 0 < T)
    (hD : ∀ c ∈ Icc (1 / 2 : ℝ) (3 / 2), |Yhat c - acFlow T c| ≤ Dn)
    (hQ : Dn / (1 - Real.exp (-(3 * T / 4))) < 1 / 2) {j₀ J : ℕ}
    (hj₀ : Yhat^[j₀] 2 ∈ Icc (1 / 2 : ℝ) (3 / 2)) (hJ : j₀ ≤ J) :
    endpointRadius Yhat (1 / 2) 2 1 J ≤
      acTimeBound T (Dn / (1 - Real.exp (-(3 * T / 4)))) (J - j₀) := by
  /-- At step $j_0$ both endpoint predictions belong to $I$: the orbit of $2$ by hypothesis,
  the orbit of $1/2\in I$ by \texttt{claim:lt-ac-time-iterate}. Iterating the bound for each
  endpoint from step $j_0$ (\texttt{claim:lt-ac-time-iterate} again) gives the estimate. -/
  have hsplit : ∀ x : ℝ, Yhat^[J] x = Yhat^[J - j₀] (Yhat^[j₀] x) := fun x => by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hJ]
  have hlo : Yhat^[j₀] (1 / 2) ∈ Icc (1 / 2 : ℝ) (3 / 2) :=
    (ac_time_iterate hT hD hQ ⟨le_rfl, by norm_num⟩ j₀).1
  rw [endpointRadius, hsplit, hsplit]
  exact max_le (ac_time_iterate hT hD hQ hlo _).2 (ac_time_iterate hT hD hQ hj₀ _).2

end Scalar

/-! ### `prop:ac-time` -/

section Grid

variable {ι : Type*} {Φ Φstar Φhat : (ι → ℝ) → (ι → ℝ)} {y Yhat : ℝ → ℝ} {a b T Dn σ : ℝ}

/-- The hypotheses of the order argument in the form used for `prop:ac-time`: a map that
preserves order on the box and sends constants to constants through a continuous scalar map
`y` with `y(a) ≥ a` and `y(b) ≤ b`. -/
@[blueprint "claim:lt-order-scalar-map-endpoints"
  (statement := /-- Let $\Phi$ preserve order on
  $\mathcal C=\{a\mathbf 1\le u\le b\mathbf 1\}$ (on a nonempty grid) with
  $\Phi(c\mathbf 1)=y(c)\mathbf 1$ for $c\in[a,b]$, where $y$ is continuous on $[a,b]$,
  $y(a)\ge a$ and $y(b)\le b$. Then $y$ is nondecreasing on $[a,b]$ and maps $[a,b]$ into
  itself: the pair $(\Phi,y)$ satisfies the hypotheses of the order argument
  (\texttt{def:lt-order-scalar-map}). For \texttt{prop:ac-time}, $[a,b]=[1/2,2]$,
  $\widehat Y_T(1/2)\ge1/2$ is assumed and $\widehat Y_T(2)<2$ is the displacement condition
  at $c=2$. -/)]
theorem OrderScalarMap.of_endpoints [Nonempty ι]
    (hmono : MonotoneOn Φ (Icc (fun _ => a) (fun _ => b)))
    (hconst : ∀ c ∈ Icc a b, Φ (fun _ => c) = fun _ => y c)
    (hcont : ContinuousOn y (Icc a b)) (ha : a ≤ y a) (hb : y b ≤ b) :
    OrderScalarMap Φ y a b := by
  /-- Order preservation on constants makes $y$ nondecreasing on $[a,b]$, so
  $a\le y(a)\le y(c)\le y(b)\le b$ for $c\in[a,b]$. -/
  have hymono : MonotoneOn y (Icc a b) := by
    intro c hc c' hc' hcc'
    have hle := hmono (a := fun _ => c) (b := fun _ => c') ⟨fun _ => hc.1, fun _ => hc.2⟩
      ⟨fun _ => hc'.1, fun _ => hc'.2⟩ (fun _ => hcc')
    rw [hconst c hc, hconst c' hc'] at hle
    exact hle (Classical.arbitrary ι)
  refine ⟨hmono, hconst, fun c hc => ?_, hcont⟩
  have hab : a ≤ b := hc.1.trans hc.2
  exact ⟨ha.trans (hymono (left_mem_Icc.2 hab) hc hc.1),
    (hymono hc (right_mem_Icc.2 hab) hc.2).trans hb⟩

/-- The true radius of `C_σ` about `σ 𝟏` at step `J` is the endpoint radius of the scalar
flow about `1`. -/
@[blueprint "claim:lt-ac-true-radius-endpoint"
  (statement := /-- Let $\sigma\in\{-1,1\}$, $0<a\le1\le b$, $T\ge0$, and let $\Phi_\ast$ act
  as the Allen--Cahn flow on $\{a\mathbf 1\le w\le b\mathbf 1\}$
  (\texttt{def:lt-ac-grid-flow}). For every integer $J\ge0$,
  \[
   R_{\mathcal C_\sigma}(JT)
   =\sup_{u_0\in\mathcal C_\sigma}\|\Phi_\ast^J(u_0)-\sigma\mathbf 1\|
   =\max_{c\in\{a,b\}}|Y_T^{\,J}(c)-1| .
  \]
  -/)]
theorem ac_grid_trueRadius_eq_endpointRadius [Fintype ι] [Nonempty ι] (hσ : σ = 1 ∨ σ = -1)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hT : 0 ≤ T) (hstar : ACGridFlow Φstar T a b)
    (J : ℕ) :
    trueRadius Φstar (signedBox ι σ a b) (fun _ => σ) J =
      ENNReal.ofReal (endpointRadius (acFlow T) a b 1 J) := by
  rw [(ac_grid_trueRadius hσ ha ha1 hb hT hstar J).1, (endpointRadius_acFlow ha ha1 hb hT J).1]

/-- `prop:ac-time` of the draft (time outside the sampled interval), for an arbitrary bound
`D` of `sup_{c ∈ I} |\hat Y_T(c) - Y_T(c)|`.

Let `σ = ±1`, `T > 0`, let the true map act as the Allen–Cahn flow at time `T` on the box
`{(1/2) 𝟏 ≤ w ≤ 2 𝟏}`, and let the prediction map in signed coordinates preserve order on
this box with a continuous scalar self-map `\hat Y_T` of `[1/2, 2]` such that
`\hat Y_T(c) < c` on `(3/2, 2]`. If `|\hat Y_T - Y_T| ≤ D` on `I = [1/2, 3/2]` and
`Q_∞ = D / (1 - e^{-3T/4}) < 1/2`, then

1. the orbit of `2` under `\hat Y_T` reaches `I` (`J_I < ∞`);
2. for `J ≥ J_I`, `\hat R_{C_σ}(J) ≤ Q_J = (1/2) δ_I^{J - J_I} + Q_∞ (1 - δ_I^{J - J_I})`;
3. for `J ≥ J_I`, `E_J[\hat Φ, C_σ] ≤ R_{C_σ}(J T) + Q_J`. -/
@[blueprint "prop:ac-time"
  (title := /-- Time outside the sampled interval -/)
  (statement := /-- Set $I=[1/2,3/2]$, $\delta_I=e^{-\frac{3T}{4}}$ and
  $Q_\infty=D_n/(1-\delta_I)$, where $D_n$ bounds
  $\sup_{c\in I}|\widehat Y_T(c)-Y_T(c)|$. If $Q_\infty<1/2$, then
  $J_I=\min\{j\ge0:\widehat Y_T^{\,j}(2)\in I\}$ is finite. For all $J\ge J_I$,
  \[
   \widehat R_{\mathcal C_\sigma}(J)
   \le Q_J:=\frac{1}{2}\delta_I^{J-J_I}+Q_\infty(1-\delta_I^{J-J_I}),\quad
   E_J[\Phi_\rho,\mathcal C_\sigma]\le R_{\mathcal C_\sigma}(JT)+Q_J .
  \]
  Here $\widehat R_{\mathcal C_\sigma}(J)$ is the predicted radius about $\sigma\mathbf 1$,
  computed in the signed variable.

  \emph{Formalization.} The grid is finite and nonempty, with the maximum norm;
  $\sigma\in\{-1,1\}$ and $T>0$ (for $T=0$ the number $Q_\infty$ is not defined). The true
  map $\Phi_\ast$ acts as the Allen--Cahn flow at time $T$ on
  $\{\frac12\mathbf 1\le w\le2\cdot\mathbf 1\}$ (\texttt{def:lt-ac-grid-flow}). The prediction
  map $\widehat\Phi$ is any map for which $w\mapsto\sigma\widehat\Phi(\sigma w)$ preserves
  order on this box and sends $c\mathbf 1$ to $\widehat Y_T(c)\mathbf 1$ for a continuous
  $\widehat Y_T:[1/2,2]\to[1/2,2]$ (\texttt{def:lt-order-scalar-map}; see
  \texttt{claim:lt-order-scalar-map-endpoints}), with $\widehat Y_T(c)<c$ for $3/2<c\le2$.
  $D_n$ is any real number with $|\widehat Y_T(c)-Y_T(c)|\le D_n$ for $c\in I$; no Lipschitz
  bound and no training law enter (for the infimum of the draft see \texttt{eq:ac-d} and
  \texttt{eq:ac-radius}). The first assertion is that $\widehat Y_T^{\,j}(2)\in I$ for some
  $j$; $J_I$ is then the least such $j$ (\texttt{def:lt-ac-entry-step}). The radii are
  $\widehat R_{\mathcal C_\sigma}(J)=\max_{c\in\{1/2,2\}}|\widehat Y_T^{\,J}(c)-1|$ and
  $R_{\mathcal C_\sigma}(JT)=\max_{c\in\{1/2,2\}}|Y_T^{\,J}(c)-1|$
  (\texttt{claim:lt-ac-true-radius-endpoint}), and the last inequality holds in
  $[0,\infty]$. -/)]
theorem prop_ac_time [Fintype ι] [Nonempty ι] (hσ : σ = 1 ∨ σ = -1) (hT : 0 < T)
    (hstar : ACGridFlow Φstar T (1 / 2) 2)
    (hhat : OrderScalarMap (signConj σ Φhat) Yhat (1 / 2) 2)
    (hdown : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, Yhat c < c)
    (hD : ∀ c ∈ Icc (1 / 2 : ℝ) (3 / 2), |Yhat c - acFlow T c| ≤ Dn)
    (hQ : Dn / (1 - Real.exp (-(3 * T / 4))) < 1 / 2) :
    (∃ j, Yhat^[j] 2 ∈ Icc (1 / 2 : ℝ) (3 / 2)) ∧
    ∀ J, acEntryStep Yhat ≤ J →
      endpointRadius Yhat (1 / 2) 2 1 J ≤
        acTimeBound T (Dn / (1 - Real.exp (-(3 * T / 4)))) (J - acEntryStep Yhat) ∧
      supRolloutError Φhat Φstar (signedBox ι σ (1 / 2) 2) J ≤
        ENNReal.ofReal (endpointRadius (acFlow T) (1 / 2) 2 1 J +
          acTimeBound T (Dn / (1 - Real.exp (-(3 * T / 4)))) (J - acEntryStep Yhat)) := by
  /-- Step 1. For $y(0)=c\in I$, $y(t)$ stays in $I$ and $(y-1)'=-y(y+1)(y-1)$ with
  $y(y+1)\ge3/4$. Thus $|Y_T(c)-1|\le\delta_I|c-1|$ (\texttt{claim:lt-ac-flow-sub-one}).
  Hence $|\widehat Y_T(c)-1|\le\delta_I|c-1|+D_n<1/2$ and $\widehat Y_T(I)\subset I$
  (\texttt{claim:lt-ac-time-invariant}). In particular $\widehat Y_T(3/2)<3/2$. -/
  /-- Step 2. The strict displacement above $3/2$ gives
  $g:=\min_{\frac{3}{2}\le c\le2}(c-\widehat Y_T(c))>0$ by continuity. Order keeps both
  endpoints in $[1/2,2]$, so $J_I\le\lceil1/(2g)\rceil$
  (\texttt{claim:lt-ac-time-entry-step}). -/
  have hcont : ContinuousOn Yhat (Icc (3 / 2 : ℝ) 2) :=
    hhat.continuousOn.mono (Icc_subset_Icc (by norm_num) le_rfl)
  obtain ⟨g, -, -, hex, -⟩ := ac_time_entry hT hhat.mapsTo hcont hdown hD hQ
  refine ⟨hex, fun J hJ => ?_⟩
  /-- Step 3. At step $J_I$ both endpoint predictions belong to $I$. Iterating the bound
  for each endpoint gives the first estimate (\texttt{claim:lt-ac-time-radius}). -/
  have hrad := ac_time_endpointRadius hT hD hQ (acEntryStep_mem hex) hJ
  refine ⟨hrad, ?_⟩
  /-- Step 4. The second estimate follows from \texttt{eq:rd-bracket} in signed
  coordinates, for the pairs $(\Phi_\ast^\sigma,Y_T)$ (\texttt{claim:lt-ac-true-order}) and
  $(\widehat\Phi^\sigma,\widehat Y_T)$:
  $E_J\le\widehat R_{\mathcal C_\sigma}(J)+R_{\mathcal C_\sigma}(JT)$. The sign change
  preserves the norm (\texttt{lem:lt-sup-rollout-error-signed}). -/
  have hst := hstar.orderScalarMap hσ (by norm_num) (by norm_num) (by norm_num) hT.le
  have hbr := (eq_rd_bracket hst hhat (by norm_num) 1 J).1
  have hR : 0 ≤ endpointRadius (acFlow T) (1 / 2) 2 1 J := le_max_of_le_left (abs_nonneg _)
  have hRhat : 0 ≤ endpointRadius Yhat (1 / 2) 2 1 J := le_max_of_le_left (abs_nonneg _)
  rw [supRolloutError_signedBox hσ]
  refine hbr.trans ?_
  rw [← ENNReal.ofReal_add hRhat hR]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Grid

/-! ### The constants `D_n` and `C_T` -/

/-- `D_n` is at most each term of the infimum that defines it. -/
@[blueprint "claim:lt-ac-scalar-bound-le"
  (statement := /-- For $\eta_I,\varepsilon_n\ge0$ and $0<r\le1/2$,
  $D_n\le\eta_Ir+\sqrt{6/r}\,\varepsilon_n$ (\texttt{def:lt-ac-scalar-bound}): the terms of
  the infimum are bounded below by $0$. -/)]
theorem acScalarBound_le {η ε r : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    acScalarBound η ε ≤ η * r + Real.sqrt (6 / r) * ε := by
  refine csInf_le ⟨0, ?_⟩ ⟨r, hr, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  exact add_nonneg (mul_nonneg hη hs.1.le) (mul_nonneg (Real.sqrt_nonneg _) hε)

/-- A lower bound of all terms of the infimum is a lower bound of `D_n`. -/
@[blueprint "claim:lt-ac-scalar-bound-ge"
  (statement := /-- If $x\le\eta_Ir+\sqrt{6/r}\,\varepsilon_n$ for every $0<r\le1/2$, then
  $x\le D_n$ (\texttt{def:lt-ac-scalar-bound}). -/)]
theorem le_acScalarBound {η ε x : ℝ}
    (h : ∀ r ∈ Ioc (0 : ℝ) (1 / 2), x ≤ η * r + Real.sqrt (6 / r) * ε) :
    x ≤ acScalarBound η ε := by
  refine le_csInf ((nonempty_Ioc.2 (by norm_num)).image _) ?_
  rintro _ ⟨r, hr, rfl⟩
  exact h r hr

/-- `D_n ≥ 0` for `η_I, ε_n ≥ 0`. -/
@[blueprint "claim:lt-ac-scalar-bound-nonneg"
  (statement := /-- For $\eta_I,\varepsilon_n\ge0$, $D_n\ge0$
  (\texttt{def:lt-ac-scalar-bound}). -/)]
theorem acScalarBound_nonneg {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε) : 0 ≤ acScalarBound η ε :=
  le_acScalarBound fun _ hr =>
    add_nonneg (mul_nonneg hη hr.1.le) (mul_nonneg (Real.sqrt_nonneg _) hε)

/-- The choice `r = ε_n^{2/3}` in `D_n`: if `ε_n^{2/3} ≤ 1/2`, then
`D_n ≤ (η_I + √6) ε_n^{2/3}`. -/
@[blueprint "claim:lt-ac-scalar-bound-rpow"
  (statement := /-- Let $\eta_I\ge0$ and $\varepsilon_n\ge0$. When
  $\varepsilon_n^{\frac{2}{3}}\le1/2$, taking $r=\varepsilon_n^{\frac{2}{3}}$ (a limit at
  zero) gives
  \[
   D_n\le(\eta_I+\sqrt6)\,\varepsilon_n^{\frac{2}{3}} .
  \]
  -/)]
theorem acScalarBound_le_rpow {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hε2 : ε ^ (2 / 3 : ℝ) ≤ 1 / 2) :
    acScalarBound η ε ≤ (η + Real.sqrt 6) * ε ^ (2 / 3 : ℝ) := by
  rcases hε.eq_or_lt with rfl | hpos
  · /-- Step 1. If $\varepsilon_n=0$, then $D_n\le\eta_Ir$ for every $0<r\le1/2$; let
    $r\downarrow0$. -/
    rw [Real.zero_rpow (by norm_num), mul_zero]
    refine le_of_forall_pos_le_add fun e he => ?_
    have hr : min (1 / 2) (e / (η + 1)) ∈ Ioc (0 : ℝ) (1 / 2) :=
      ⟨lt_min (by norm_num) (by positivity), min_le_left _ _⟩
    refine (acScalarBound_le hη le_rfl hr).trans ?_
    have h1 : η * min (1 / 2) (e / (η + 1)) ≤ η * (e / (η + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hη
    have h2 : η * (e / (η + 1)) ≤ e := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    simp only [mul_zero, add_zero, zero_add]
    linarith
  · /-- Step 2. If $\varepsilon_n>0$, put $s=\varepsilon_n^{\frac13}$ and $r=s^2\in(0,1/2]$:
    $\sqrt{6/r}\,\varepsilon_n=\sqrt6\,s^3/s=\sqrt6\,s^2$, so the term of the infimum at $r$
    is $(\eta_I+\sqrt6)s^2$. -/
    set s : ℝ := ε ^ (1 / 3 : ℝ) with hs
    have hs0 : 0 < s := Real.rpow_pos_of_pos hpos _
    have hs3 : s ^ 3 = ε := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hε]
      norm_num
    have hs2 : ε ^ (2 / 3 : ℝ) = s ^ 2 := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hε]
      norm_num
    rw [hs2] at hε2 ⊢
    refine (acScalarBound_le hη hε ⟨pow_pos hs0 2, hε2⟩).trans (le_of_eq ?_)
    have h6 : Real.sqrt 6 / s * ε = Real.sqrt 6 * s ^ 2 := by
      rw [← hs3]
      field_simp
    rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hs0.le, h6]
    ring

/-- `C_T > 2` for `η_I ≥ 0` and `T > 0`. -/
@[blueprint "claim:lt-ac-time-const-lower"
  (statement := /-- For $\eta_I\ge0$ and $T>0$,
  $C_T=(\eta_I+\sqrt6)/(1-\delta_I)>2$ (\texttt{def:lt-ac-time-const}), because
  $0<1-\delta_I<1$ and $\sqrt6>2$. In particular $C_Tx<1/2$ with $x\ge0$ implies
  $x<1/4$. -/)]
theorem two_lt_acTimeConst {η T : ℝ} (hη : 0 ≤ η) (hT : 0 < T) : 2 < acTimeConst η T := by
  have hδ0 : 0 < Real.exp (-(3 * T / 4)) := Real.exp_pos _
  have hδ1 := ac_time_factor_lt_one hT
  have h6 : (2 : ℝ) < Real.sqrt 6 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rw [acTimeConst, lt_div_iff₀ (by linarith)]
  linarith

/-- `Q_∞ = D_n / (1 - δ_I) ≤ C_T ε_n^{2/3}` when `ε_n^{2/3} ≤ 1/2`. -/
@[blueprint "claim:lt-ac-time-const-bound"
  (statement := /-- Let $\eta_I\ge0$, $\varepsilon_n\ge0$ and $T>0$. Set
  $\delta_I=e^{-\frac{3T}{4}}$ and $Q_\infty=D_n/(1-\delta_I)$. When
  $\varepsilon_n^{\frac{2}{3}}\le1/2$, taking $r=\varepsilon_n^{\frac{2}{3}}$ (a limit at
  zero) gives
  \[
   Q_\infty\le C_T\varepsilon_n^{\frac{2}{3}},\qquad
   C_T=\frac{\eta_I+\sqrt6}{1-\delta_I} .
  \]
  -/)]
theorem acScalarBound_div_le {η ε T : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε) (hT : 0 < T)
    (hε2 : ε ^ (2 / 3 : ℝ) ≤ 1 / 2) :
    acScalarBound η ε / (1 - Real.exp (-(3 * T / 4))) ≤
      acTimeConst η T * ε ^ (2 / 3 : ℝ) := by
  /-- Divide \texttt{claim:lt-ac-scalar-bound-rpow} by $1-\delta_I>0$. -/
  have hδ1 := ac_time_factor_lt_one hT
  rw [acTimeConst, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (acScalarBound_le_rpow hη hε hε2) (by linarith)

/-! ### The one-step risk in signed coordinates -/

section Signed

variable {ι : Type*} {σ : ℝ}

/-- The sign change also intertwines a map with the map in signed coordinates:
`σ Φ(u) = Φ^σ(σ u)`. -/
@[blueprint "claim:lt-sign-conj-symm"
  (statement := /-- For $\sigma\in\{-1,1\}$ and a map $\Phi$ of grid functions, the map in
  signed coordinates $\Phi^\sigma(w)=\sigma\Phi(\sigma w)$ (\texttt{def:lt-sign-conj})
  satisfies $\sigma\,\Phi(u)=\Phi^\sigma(\sigma u)$ for every $u$. -/)]
theorem semiconj_sign_smul_symm (hσ : σ = 1 ∨ σ = -1) (Φ : (ι → ℝ) → (ι → ℝ)) :
    Semiconj (fun u : ι → ℝ => σ • u) Φ (signConj σ Φ) := fun u => by
  change σ • Φ u = σ • Φ (σ • σ • u)
  rw [sign_smul_smul hσ]

/-- The risk of the maps in signed coordinates under the law of the signed input is the
risk of the maps under the law of the input. -/
@[blueprint "lem:lt-risk-signed"
  (statement := /-- Let $\sigma\in\{-1,1\}$ and $g(u)=\sigma u$. For maps $\Phi,\Phi_\ast$ of
  grid functions, a measure $\Pi$ on the grid functions and $J\ge0$,
  \[
   L_J[\Phi^\sigma,g_\#\Pi]=L_J[\Phi,\Pi],
  \]
  where the left-hand side is computed with the target map $\Phi_\ast^\sigma$: under
  $u_0\mapsto\sigma u_0$ the risk is unchanged for the transformed map. -/)]
theorem risk_signed [Fintype ι] (hσ : σ = 1 ∨ σ = -1) (Φ Φstar : (ι → ℝ) → (ι → ℝ))
    (P : Measure (ι → ℝ)) (J : ℕ) :
    risk (signConj σ Φ) (signConj σ Φstar) (P.map fun u : ι → ℝ => σ • u) J =
      risk Φ Φstar P J :=
  risk_map_of_semiconj (isometry_sign_smul hσ) (measurableEmbedding_sign_smul hσ)
    (semiconj_sign_smul_symm hσ Φ) (semiconj_sign_smul_symm hσ Φstar) P J

/-- The squared rollout error of the maps in signed coordinates is integrable under the law
of the signed input if and only if the squared rollout error of the maps is integrable
under the law of the input. -/
@[blueprint "lem:lt-risk-integrable-signed"
  (statement := /-- Let $\sigma\in\{-1,1\}$ and $g(u)=\sigma u$. For maps $\Phi,\Phi_\ast$ of
  grid functions, a measure $\Pi$ and $J\ge0$, the function $w\mapsto e_J(\Phi^\sigma;w)^2$
  (with the target map $\Phi_\ast^\sigma$) is $g_\#\Pi$-integrable if and only if
  $u\mapsto e_J(\Phi;u)^2$ is $\Pi$-integrable. -/)]
theorem integrable_rolloutError_signed [Fintype ι] (hσ : σ = 1 ∨ σ = -1)
    (Φ Φstar : (ι → ℝ) → (ι → ℝ)) (P : Measure (ι → ℝ)) (J : ℕ) :
    Integrable (fun w => rolloutError (signConj σ Φ) (signConj σ Φstar) J w ^ 2)
        (P.map fun u : ι → ℝ => σ • u) ↔
      Integrable (fun u => rolloutError Φ Φstar J u ^ 2) P := by
  rw [(measurableEmbedding_sign_smul hσ).integrable_map_iff]
  refine iff_of_eq (congrArg (fun f => Integrable f P) ?_)
  funext u
  simp only [Function.comp_apply]
  rw [← rolloutError_signed hσ]

end Signed

/-! ### `eq:ac-d`, `eq:ac-radius`, `eq:ac-transient` and `eq:time` -/

section Constants

variable {ι : Type*} {Φstar Φhat : (ι → ℝ) → (ι → ℝ)} {Yhat : ℝ → ℝ} {T Dn σ ε : ℝ}
  {η : ℝ≥0}

/-- `eq:ac-d` of the draft: on the event `L[\hat Φ, Π_train] ≤ ε_n²`, the distance of the
learned scalar map to the scalar flow on `I = [1/2, 3/2]` is at most
`D_n = inf_{0 < r ≤ 1/2} (η_I r + √(6/r) ε_n)`. -/
@[blueprint "eq:ac-d"
  (statement := /-- Assume $\operatorname{Lip}_I(\widehat Y_T-Y_T)\le\eta_I$ for
  $I=[1/2,3/2]$. Use \texttt{eq:constant-law} in the signed variable with
  $p_{\mathrm{lower}}=1/6$. On the event
  $L[\Phi_\rho,\Pi_{\mathrm{train}}]\le\varepsilon_n^2$, \texttt{eq:rd-scalar} gives
  \[
   \sup_{c\in I}|\widehat Y_T(c)-Y_T(c)|\le D_n:=
   \inf_{0<r\le\frac{1}{2}}\left(\eta_I r+\sqrt{\frac{6}{r}}\,\varepsilon_n\right).
  \]

  \emph{Formalization.} The grid is finite and nonempty, $\sigma\in\{-1,1\}$, the true map
  acts as the Allen--Cahn flow at time $T$ on $\{\frac12\mathbf 1\le w\le2\cdot\mathbf 1\}$
  (\texttt{def:lt-ac-grid-flow}), and
  $\sigma\widehat\Phi(\sigma c\mathbf 1)=\widehat Y_T(c)\mathbf 1$ for $c\in I$. The training
  law $\Pi_{\mathrm{train}}$ is a finite measure such that the law of $\sigma u_0$ satisfies
  the mass condition \texttt{eq:constant-law} on $I$ with $p_{\mathrm{lower}}=1/6$; the
  squared one-step error is assumed $\Pi_{\mathrm{train}}$-integrable (so that the risk is the
  expectation of the draft), $\varepsilon_n\ge0$ and
  $L[\widehat\Phi,\Pi_{\mathrm{train}}]\le\varepsilon_n^2$. The bound is stated for each
  $c\in I$. -/)]
theorem eq_ac_d [Fintype ι] [Nonempty ι] {Ptrain : Measure (ι → ℝ)} [IsFiniteMeasure Ptrain]
    (hσ : σ = 1 ∨ σ = -1) (hstar : ACGridFlow Φstar T (1 / 2) 2)
    (hΦhat : ∀ c ∈ Icc (1 / 2 : ℝ) (3 / 2), signConj σ Φhat (fun _ => c) = fun _ => Yhat c)
    (hmass : ConstantMass (Ptrain.map fun u : ι → ℝ => σ • u) (1 / 2) (3 / 2) (1 / 6))
    (hint : Integrable (fun u => rolloutError Φhat Φstar 1 u ^ 2) Ptrain)
    (hlip : LipschitzOnWith η (fun c => Yhat c - acFlow T c) (Icc (1 / 2) (3 / 2)))
    (hε : 0 ≤ ε) (hrisk : risk Φhat Φstar Ptrain 1 ≤ ε ^ 2) :
    ∀ c ∈ Icc (1 / 2 : ℝ) (3 / 2), |Yhat c - acFlow T c| ≤ acScalarBound η ε := by
  intro c hc
  have hI2 : Icc (1 / 2 : ℝ) (3 / 2) ⊆ Icc (1 / 2) 2 := Icc_subset_Icc le_rfl (by norm_num)
  /-- Step 1. In signed coordinates the true map sends $c\mathbf 1$ to $Y_T(c)\mathbf 1$ for
  $c\in I$ (\texttt{claim:lt-ac-true-odd}), the one-step risk of the transformed maps under
  the law of $\sigma u_0$ is $L[\widehat\Phi,\Pi_{\mathrm{train}}]\le\varepsilon_n^2$
  (\texttt{lem:lt-risk-signed}), and the squared one-step error is integrable
  (\texttt{lem:lt-risk-integrable-signed}). -/
  have hΦstar : ∀ c ∈ Icc (1 / 2 : ℝ) (3 / 2),
      signConj σ Φstar (fun _ => c) = fun _ => acFlow T c := by
    intro c hc
    rw [hstar.signConj_eqOn hσ ⟨fun _ => hc.1, fun _ => (hI2 hc).2⟩]
    exact hstar.map_const c (hI2 hc)
  have hint' := (integrable_rolloutError_signed hσ Φhat Φstar Ptrain 1).2 hint
  have hrisk' : risk (signConj σ Φhat) (signConj σ Φstar)
      (Ptrain.map fun u : ι → ℝ => σ • u) 1 ≤ ε ^ 2 := by
    rw [risk_signed hσ]
    exact hrisk
  /-- Step 2. For $0<r\le1/2\le|I|$, \texttt{eq:rd-scalar} with $p_{\mathrm{lower}}=1/6$
  gives $|\widehat Y_T(c)-Y_T(c)|\le\eta_Ir+\sqrt{6\ell/r}$ with
  $\ell\le\varepsilon_n^2$, and $\sqrt{6\varepsilon_n^2/r}=\sqrt{6/r}\,\varepsilon_n$. Take
  the infimum over $r$. -/
  refine le_acScalarBound fun r hr => ?_
  have hr0 : 0 < r := hr.1
  have h := eq_rd_scalar hΦhat hΦstar (by norm_num : (0 : ℝ) < 1 / 6) hmass hint' hlip hr0
    (by linarith [hr.2]) hc
  refine h.trans (add_le_add_right ?_ _)
  have h6 : 6 / r * ε ^ 2 * (1 / 6 * r) = ε ^ 2 := by field_simp
  calc Real.sqrt (risk (signConj σ Φhat) (signConj σ Φstar)
          (Ptrain.map fun u : ι → ℝ => σ • u) 1 / (1 / 6 * r))
      ≤ Real.sqrt (6 / r * ε ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [div_le_iff₀ (by positivity), h6]
        exact hrisk'
    _ = Real.sqrt (6 / r) * ε := by rw [Real.sqrt_mul' _ (sq_nonneg ε), Real.sqrt_sq hε]

/-- `eq:ac-radius` of the draft: `prop:ac-time` with the bound `D_n` of `eq:ac-d` and
`Q_∞ = D_n / (1 - δ_I)`, on the event `L[\hat Φ, Π_train] ≤ ε_n²`. -/
@[blueprint "eq:ac-radius"
  (title := /-- Time outside the sampled interval, with the bound from the one-step risk -/)
  (statement := /-- Set $\delta_I=e^{-\frac{3T}{4}}$ and $Q_\infty=D_n/(1-\delta_I)$ with
  $D_n$ of \texttt{eq:ac-d}. On the event
  $L[\Phi_\rho,\Pi_{\mathrm{train}}]\le\varepsilon_n^2$, if $Q_\infty<1/2$, then
  $J_I=\min\{j\ge0:\widehat Y_T^{\,j}(2)\in I\}$ is finite. For all $J\ge J_I$,
  \[
   \widehat R_{\mathcal C_\sigma}(J)
   \le Q_J:=\frac{1}{2}\delta_I^{J-J_I}+Q_\infty(1-\delta_I^{J-J_I}),\quad
   E_J[\Phi_\rho,\mathcal C_\sigma]\le R_{\mathcal C_\sigma}(JT)+Q_J .
  \]

  \emph{Formalization.} The hypotheses are those of \texttt{prop:ac-time} on the true map
  and on the prediction map ($\sigma\in\{-1,1\}$, $T>0$, order preservation in signed
  coordinates with a continuous scalar self-map $\widehat Y_T$ of $[1/2,2]$,
  $\widehat Y_T(c)<c$ for $3/2<c\le2$) and those of \texttt{eq:ac-d} on the training law
  (mass condition in the signed variable with $p_{\mathrm{lower}}=1/6$, integrable squared
  one-step error, $\varepsilon_n\ge0$,
  $L[\widehat\Phi,\Pi_{\mathrm{train}}]\le\varepsilon_n^2$) and on the Lipschitz bound
  ($\widehat Y_T-Y_T$ is $\eta_I$-Lipschitz on $I$). Here
  $R_{\mathcal C_\sigma}(JT)=\sup_{u_0\in\mathcal C_\sigma}\|\Phi_\ast^J(u_0)-\sigma\mathbf 1\|$
  is the true radius, and the last inequality holds in $[0,\infty]$. -/)]
theorem eq_ac_radius [Fintype ι] [Nonempty ι] {Ptrain : Measure (ι → ℝ)}
    [IsFiniteMeasure Ptrain] (hσ : σ = 1 ∨ σ = -1) (hT : 0 < T)
    (hstar : ACGridFlow Φstar T (1 / 2) 2)
    (hhat : OrderScalarMap (signConj σ Φhat) Yhat (1 / 2) 2)
    (hdown : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, Yhat c < c)
    (hmass : ConstantMass (Ptrain.map fun u : ι → ℝ => σ • u) (1 / 2) (3 / 2) (1 / 6))
    (hint : Integrable (fun u => rolloutError Φhat Φstar 1 u ^ 2) Ptrain)
    (hlip : LipschitzOnWith η (fun c => Yhat c - acFlow T c) (Icc (1 / 2) (3 / 2)))
    (hε : 0 ≤ ε) (hrisk : risk Φhat Φstar Ptrain 1 ≤ ε ^ 2)
    (hQ : acScalarBound η ε / (1 - Real.exp (-(3 * T / 4))) < 1 / 2) :
    (∃ j, Yhat^[j] 2 ∈ Icc (1 / 2 : ℝ) (3 / 2)) ∧
    ∀ J, acEntryStep Yhat ≤ J →
      endpointRadius Yhat (1 / 2) 2 1 J ≤
        acTimeBound T (acScalarBound η ε / (1 - Real.exp (-(3 * T / 4))))
          (J - acEntryStep Yhat) ∧
      supRolloutError Φhat Φstar (signedBox ι σ (1 / 2) 2) J ≤
        trueRadius Φstar (signedBox ι σ (1 / 2) 2) (fun _ => σ) J +
          ENNReal.ofReal (acTimeBound T (acScalarBound η ε / (1 - Real.exp (-(3 * T / 4))))
            (J - acEntryStep Yhat)) := by
  have hI2 : Icc (1 / 2 : ℝ) (3 / 2) ⊆ Icc (1 / 2) 2 := Icc_subset_Icc le_rfl (by norm_num)
  /-- Step 1. By \texttt{eq:ac-d}, $D_n$ bounds $|\widehat Y_T-Y_T|$ on $I$. Apply
  \texttt{prop:ac-time} with this bound. -/
  have hD := eq_ac_d hσ hstar (fun c hc => hhat.map_const c (hI2 hc)) hmass hint hlip hε hrisk
  obtain ⟨hex, h⟩ := prop_ac_time hσ hT hstar hhat hdown hD hQ
  refine ⟨hex, fun J hJ => ⟨(h J hJ).1, ?_⟩⟩
  /-- Step 2. The true radius of $\mathcal C_\sigma$ about $\sigma\mathbf 1$ is the endpoint
  radius of $Y_T$ (\texttt{claim:lt-ac-true-radius-endpoint}). -/
  have hR : 0 ≤ endpointRadius (acFlow T) (1 / 2) 2 1 J := le_max_of_le_left (abs_nonneg _)
  have hRhat : 0 ≤ endpointRadius Yhat (1 / 2) 2 1 J := le_max_of_le_left (abs_nonneg _)
  rw [ac_grid_trueRadius_eq_endpointRadius hσ (by norm_num) (by norm_num) (by norm_num) hT.le
    hstar J, ← ENNReal.ofReal_add hR (hRhat.trans (h J hJ).1)]
  exact (h J hJ).2

/-- The transient bound for an arbitrary bound `D` of `sup_I |\hat Y_T - Y_T|` and any
number `Q` with `D / (1 - δ_I) ≤ Q < 1/2`: for `J ≥ J_I`,
`E_J ≤ (3/2) e^{-2JT} + (1/2) e^{-3(J - J_I)T/4} + Q`. -/
@[blueprint "claim:lt-ac-transient-core"
  (title := /-- The transient bound from a bound of the scalar distance -/)
  (statement := /-- Under the hypotheses of \texttt{prop:ac-time} on $\sigma$, $T>0$, the
  true map and the prediction map, let $|\widehat Y_T(c)-Y_T(c)|\le D$ for $c\in I$ and
  $D/(1-\delta_I)\le Q<1/2$. Then $J_I<\infty$ and, for all $J\ge J_I$,
  \[
   E_J[\widehat\Phi,\mathcal C_\sigma]
   \le \frac{3}{2} e^{-2JT}+\frac{1}{2} e^{-\frac{3(J-J_I)T}{4}}+Q .
  \]
  The first term comes from the true flow. The second measures the remaining transient
  after the predictions reach $I$. -/)]
theorem ac_transient_of_le [Fintype ι] [Nonempty ι] {Q : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hT : 0 < T) (hstar : ACGridFlow Φstar T (1 / 2) 2)
    (hhat : OrderScalarMap (signConj σ Φhat) Yhat (1 / 2) 2)
    (hdown : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, Yhat c < c)
    (hD : ∀ c ∈ Icc (1 / 2 : ℝ) (3 / 2), |Yhat c - acFlow T c| ≤ Dn)
    (hQle : Dn / (1 - Real.exp (-(3 * T / 4))) ≤ Q) (hQ : Q < 1 / 2) :
    (∃ j, Yhat^[j] 2 ∈ Icc (1 / 2 : ℝ) (3 / 2)) ∧
    ∀ J : ℕ, acEntryStep Yhat ≤ J →
      supRolloutError Φhat Φstar (signedBox ι σ (1 / 2) 2) J ≤
        ENNReal.ofReal (3 / 2 * Real.exp (-2 * (J * T)) +
          1 / 2 * Real.exp (-(3 * ((J : ℝ) - acEntryStep Yhat) * T / 4)) + Q) := by
  /-- By \texttt{prop:ac-time}, $E_J\le R_{\mathcal C_\sigma}(JT)+Q_J$. With
  \texttt{eq:ac-entry}, $R_{\mathcal C_\sigma}(JT)\le\frac32e^{-2JT}$
  (\texttt{claim:lt-ac-endpoint-radius-half-two}), and
  $Q_J\le\frac12\delta_I^{J-J_I}+Q_\infty\le\frac12e^{-\frac{3(J-J_I)T}{4}}+Q$
  (\texttt{claim:lt-ac-time-bound-le}; $Q_\infty=D/(1-\delta_I)\ge0$). -/
  obtain ⟨hex, h⟩ := prop_ac_time hσ hT hstar hhat hdown hD (hQle.trans_lt hQ)
  refine ⟨hex, fun J hJ => (h J hJ).2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hDn0 : 0 ≤ Dn := (abs_nonneg _).trans (hD 1 ⟨by norm_num, by norm_num⟩)
  have hQ0 : 0 ≤ Dn / (1 - Real.exp (-(3 * T / 4))) :=
    div_nonneg hDn0 (by linarith [ac_time_factor_lt_one hT])
  have h1 := endpointRadius_acFlow_half_two hT.le J
  have h2 := acTimeBound_le (T := T) hQ0 (J - acEntryStep Yhat)
  have h3 : Real.exp (-(3 * T / 4)) ^ (J - acEntryStep Yhat) =
      Real.exp (-(3 * ((J : ℝ) - acEntryStep Yhat) * T / 4)) := by
    rw [← Real.exp_natCast_mul, Nat.cast_sub hJ]
    congr 1
    ring
  rw [h3] at h2
  linarith

/-- The transient bound `eq:ac-transient` for a prediction map that satisfies the hypotheses
of `prop:ac-time`, on the event `L[\hat Φ, Π_train] ≤ ε_n²`, with
`C_T = (η_I + √6) / (1 - δ_I)`. -/
@[blueprint "claim:lt-ac-transient"
  (title := /-- The transient bound for other prediction maps -/)
  (statement := /-- Let the hypotheses of \texttt{eq:ac-radius} hold except the one on
  $Q_\infty$: $\sigma\in\{-1,1\}$, $T>0$, the prediction map preserves order in signed
  coordinates on the box $[1/2,2]$ with a continuous scalar self-map $\widehat Y_T$,
  $\widehat Y_T(c)<c$ for $3/2<c\le2$, $\operatorname{Lip}_I(\widehat Y_T-Y_T)\le\eta_I$,
  the mass condition holds in the signed variable with $p_{\mathrm{lower}}=1/6$, and
  $L[\widehat\Phi,\Pi_{\mathrm{train}}]\le\varepsilon_n^2$. Put
  $C_T=(\eta_I+\sqrt6)/(1-e^{-\frac{3T}{4}})$. If $C_T\varepsilon_n^{\frac{2}{3}}<1/2$, then
  $J_I<\infty$ and, for all $J\ge J_I$,
  \[
   E_J[\widehat\Phi,\mathcal C_\sigma]
   \le \frac{3}{2} e^{-2JT}+\frac{1}{2} e^{-\frac{3(J-J_I)T}{4}}
   +C_T\varepsilon_n^{\frac{2}{3}}.
  \]
  The condition $\varepsilon_n^{\frac{2}{3}}\le1/2$ of the draft is not assumed: it follows
  from $C_T\varepsilon_n^{\frac{2}{3}}<1/2$, because $C_T>2$
  (\texttt{claim:lt-ac-time-const-lower}). -/)]
theorem ac_transient [Fintype ι] [Nonempty ι] {Ptrain : Measure (ι → ℝ)}
    [IsFiniteMeasure Ptrain] (hσ : σ = 1 ∨ σ = -1) (hT : 0 < T)
    (hstar : ACGridFlow Φstar T (1 / 2) 2)
    (hhat : OrderScalarMap (signConj σ Φhat) Yhat (1 / 2) 2)
    (hdown : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, Yhat c < c)
    (hmass : ConstantMass (Ptrain.map fun u : ι → ℝ => σ • u) (1 / 2) (3 / 2) (1 / 6))
    (hint : Integrable (fun u => rolloutError Φhat Φstar 1 u ^ 2) Ptrain)
    (hlip : LipschitzOnWith η (fun c => Yhat c - acFlow T c) (Icc (1 / 2) (3 / 2)))
    (hε : 0 ≤ ε) (hrisk : risk Φhat Φstar Ptrain 1 ≤ ε ^ 2)
    (hC : acTimeConst η T * ε ^ (2 / 3 : ℝ) < 1 / 2) :
    (∃ j, Yhat^[j] 2 ∈ Icc (1 / 2 : ℝ) (3 / 2)) ∧
    ∀ J : ℕ, acEntryStep Yhat ≤ J →
      supRolloutError Φhat Φstar (signedBox ι σ (1 / 2) 2) J ≤
        ENNReal.ofReal (3 / 2 * Real.exp (-2 * (J * T)) +
          1 / 2 * Real.exp (-(3 * ((J : ℝ) - acEntryStep Yhat) * T / 4)) +
          acTimeConst η T * ε ^ (2 / 3 : ℝ)) := by
  have hI2 : Icc (1 / 2 : ℝ) (3 / 2) ⊆ Icc (1 / 2) 2 := Icc_subset_Icc le_rfl (by norm_num)
  /-- Step 1. $C_T>2$, so $C_T\varepsilon_n^{\frac23}<\frac12$ gives
  $\varepsilon_n^{\frac23}\le\frac12$. -/
  have hε2 : ε ^ (2 / 3 : ℝ) ≤ 1 / 2 := by
    nlinarith [two_lt_acTimeConst η.coe_nonneg hT, Real.rpow_nonneg hε (2 / 3 : ℝ)]
  /-- Step 2. By \texttt{eq:ac-d}, $D_n$ bounds $|\widehat Y_T-Y_T|$ on $I$, and
  $Q_\infty=D_n/(1-\delta_I)\le C_T\varepsilon_n^{\frac23}<\frac12$
  (\texttt{claim:lt-ac-time-const-bound}). Conclude with
  \texttt{claim:lt-ac-transient-core}. -/
  have hD := eq_ac_d hσ hstar (fun c hc => hhat.map_const c (hI2 hc)) hmass hint hlip hε hrisk
  exact ac_transient_of_le hσ hT hstar hhat hdown hD
    (acScalarBound_div_le η.coe_nonneg hε hT hε2) hC

/-- Under the conditions of `thm:ac-zeros`, the learned scalar map moves down every point of
`[a, b]` at which the signed reaction is negative. -/
@[blueprint "claim:lt-ac-model-down"
  (statement := /-- Under the conditions of \texttt{thm:ac-zeros} on the model
  (\texttt{def:lt-ac-model-condition}) with $a\le b$ and a nonempty grid, \texttt{lem:rd-sign}
  gives $\widehat Y_T(c)<c$ for every $c\in[a,b]$ with $f(c)<0$. In particular the sign test
  $f(c)<0$ for $3/2<c\le2$ gives $\widehat Y_T(c)<c$ there. -/)]
theorem ACModelCondition.scalar_lt_self [Fintype ι] [Nonempty ι] {S B : Matrix ι ι ℝ}
    {τ : ℝ} {ρ : ℝ → ℝ} {L : ℝ≥0} {M K : ℕ} {a b : ℝ}
    (hmod : ACModelCondition S B τ ρ M K σ a b L) (hab : a ≤ b) {c : ℝ} (hc : c ∈ Icc a b)
    (hneg : signedReaction σ ρ c < 0) :
    scalarPicardMap τ (signedReaction σ ρ) M K c < c := by
  /-- By \texttt{claim:lt-box-order-sign}, $\widehat Y_T(c)-c$ and $f(c)$ have the same
  sign. -/
  have hs := (claim_box_order_sign hmod.S_nonneg hmod.B_nonneg hmod.S_one hmod.B_one hab
    hmod.sign_left hmod.sign_right hmod.lipschitz hmod.matrix_test K).2 hmod.τ_pos
    hmod.one_le_M hmod.one_le_K c hc
  rw [sign_neg hneg, sign_eq_neg_one_iff] at hs
  linarith

/-- `eq:ac-transient` of the draft, for the Picard-type grid model under the conditions of
`thm:ac-zeros` on `[1/2, 2]` and the sign condition of `cor:ac-data`: on the event
`L[Φ_ρ, Π_train] ≤ ε_n²`, if `C_T ε_n^{2/3} < 1/2` with
`C_T = (e^{1/2} + e^T + √6) / (1 - e^{-3T/4})`, the entry step `J_I` is finite and
`E_J[Φ_ρ, C_σ] ≤ (3/2) e^{-2JT} + (1/2) e^{-3(J - J_I)T/4} + C_T ε_n^{2/3}` for `J ≥ J_I`. -/
@[blueprint "eq:ac-transient"
  (title := /-- The time to reach the sampled interval -/)
  (statement := /-- Let $\widehat Y_T(c)\mathbf 1=\sigma\Phi_\rho(\sigma c\mathbf 1)$ and set
  $J_I=\min\{j\ge0:\widehat Y_T^{\,j}(2)\in I\}$, $\min\varnothing=\infty$. This is the first
  step when the upper endpoint reaches $I$. On the event
  $L[\Phi_\rho,\Pi_{\mathrm{train}}]\le\varepsilon_n^2$, put
  $C_T=(e^{\frac{1}{2}}+e^T+\sqrt6)/(1-e^{-\frac{3T}{4}})$. If
  $\varepsilon_n^{\frac{2}{3}}\le1/2$ and $C_T\varepsilon_n^{\frac{2}{3}}<1/2$, then
  $J_I<\infty$ and, for all $J\ge J_I$,
  \[
   E_J[\Phi_\rho,\mathcal C_\sigma]
   \le \frac{3}{2} e^{-2JT}+\frac{1}{2} e^{-\frac{3(J-J_I)T}{4}}
   +C_T\varepsilon_n^{\frac{2}{3}}.
  \]
  The first term comes from the true flow. The second measures the remaining transient after
  the predictions reach $I$.

  \emph{Formalization.} $\Phi_\rho$ is the Picard-type grid model with $T=M\tau$ that meets
  the conditions of \texttt{thm:ac-zeros} on $[a,b]=[1/2,2]$
  (\texttt{def:lt-ac-model-condition}) for the sign $\sigma\in\{-1,1\}$ and the sign
  condition $f(c)<0$ for $3/2<c\le2$; $\widehat Y_T$ is the scalar Picard map of $f$. The
  true map acts as the Allen--Cahn flow at time $T$ on
  $\{\frac12\mathbf 1\le w\le2\cdot\mathbf 1\}$ (\texttt{def:lt-ac-grid-flow}). The training
  law is a finite measure with \texttt{def:lt-ac-training-law} (the mixture of
  \texttt{cor:ac-data}); the squared one-step error is assumed integrable,
  $\varepsilon_n\ge0$ and $L[\Phi_\rho,\Pi_{\mathrm{train}}]\le\varepsilon_n^2$. The
  condition $\varepsilon_n^{\frac{2}{3}}\le1/2$ is not assumed: it follows from
  $C_T\varepsilon_n^{\frac{2}{3}}<1/2$, because $C_T>2$. The assertion $J_I<\infty$ is:
  $\widehat Y_T^{\,j}(2)\in I$ for some $j$. The bound holds in $[0,\infty]$. -/)]
theorem eq_ac_transient [Fintype ι] [Nonempty ι] {S B : Matrix ι ι ℝ} {τ : ℝ} {ρ : ℝ → ℝ}
    {L : ℝ≥0} {M K : ℕ} {Ptrain : Measure (ι → ℝ)} [IsFiniteMeasure Ptrain]
    (hσ : σ = 1 ∨ σ = -1) (hTM : T = M * τ)
    (hmod : ACModelCondition S B τ ρ M K σ (1 / 2) 2 L)
    (hneg : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, signedReaction σ ρ c < 0)
    (hstar : ACGridFlow Φstar T (1 / 2) 2) (hP : ACTrainingLaw Ptrain)
    (hint : Integrable (fun u => rolloutError (picardMap S B ρ M K) Φstar 1 u ^ 2) Ptrain)
    (hε : 0 ≤ ε) (hrisk : risk (picardMap S B ρ M K) Φstar Ptrain 1 ≤ ε ^ 2)
    (hC : acTimeConst (Real.exp (1 / 2) + Real.exp T) T * ε ^ (2 / 3 : ℝ) < 1 / 2) :
    (∃ j, (scalarPicardMap τ (signedReaction σ ρ) M K)^[j] 2 ∈ Icc (1 / 2 : ℝ) (3 / 2)) ∧
    ∀ J : ℕ, acEntryStep (scalarPicardMap τ (signedReaction σ ρ) M K) ≤ J →
      supRolloutError (picardMap S B ρ M K) Φstar (signedBox ι σ (1 / 2) 2) J ≤
        ENNReal.ofReal (3 / 2 * Real.exp (-2 * (J * T)) +
          1 / 2 * Real.exp (-(3 * ((J : ℝ) -
            acEntryStep (scalarPicardMap τ (signedReaction σ ρ) M K)) * T / 4)) +
          acTimeConst (Real.exp (1 / 2) + Real.exp T) T * ε ^ (2 / 3 : ℝ)) := by
  have hab : (1 / 2 : ℝ) ≤ 2 := by norm_num
  have hT : 0 < T := hmod.T_pos hTM
  /-- Step 1. For the discrete model with the sign test, the hypotheses of
  \texttt{prop:ac-time} follow from \texttt{thm:ac-zeros}, \texttt{lem:rd-sign} and the
  scalar bound: in signed coordinates the model preserves order on the box with the
  continuous scalar self-map $\widehat Y_T$ of $[1/2,2]$ (\texttt{claim:lt-ac-model-order}),
  $\widehat Y_T(c)<c$ for $3/2<c\le2$ (\texttt{claim:lt-ac-model-down}), and
  $\operatorname{Lip}_I(\widehat Y_T-Y_T)\le\eta_I=e^{\frac{1}{2}}+e^T$
  (\texttt{lem:lt-ac-diff-lip}). -/
  have hhat : OrderScalarMap (signConj σ (picardMap S B ρ M K))
      (scalarPicardMap τ (signedReaction σ ρ) M K) (1 / 2) 2 := by
    rw [signConj_picardMap hσ]
    exact hmod.orderScalarMap hab
  have hdown : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, scalarPicardMap τ (signedReaction σ ρ) M K c < c :=
    fun c hc => hmod.scalar_lt_self hab ⟨by linarith [hc.1], hc.2⟩ (hneg c hc)
  have hlip := (hmod.sub_acFlow_lipschitz hab hT.le).mono
    (Icc_subset_Icc le_rfl (by norm_num : (3 / 2 : ℝ) ≤ 2))
  /-- Step 2. In signed coordinates the mixture satisfies \texttt{eq:constant-law} on $I$
  with $p_{\mathrm{lower}}=1/6$ (\texttt{lem:lt-ac-constant-mass-signed}). Apply
  \texttt{claim:lt-ac-transient} with $\eta_I=e^{\frac{1}{2}}+e^T$. -/
  have hC' : acTimeConst (acLipConst T) T * ε ^ (2 / 3 : ℝ) < 1 / 2 := hC
  exact ac_transient (η := acLipConst T) hσ hT hstar hhat hdown (hP.constantMass_signed hσ)
    hint hlip hε hrisk hC'

/-- `eq:time` of the draft, as a statement about real numbers: if
`J ≥ max {(1/(2T)) log (6/(R - Q_∞)), J_I + (4/(3T)) log (1/(R - Q_∞))}` with
`0 ≤ Q_∞ < R < 1/2`, then `J ≥ J_I`, the terms `3 e^{-2JT}` and `δ_I^{J - J_I}/2` are each at
most `(R - Q_∞)/2`, and `3 e^{-2JT} + Q_J ≤ R`. -/
@[blueprint "eq:time"
  (title := /-- A time of entry -/)
  (statement := /-- For $Q_\infty<R<1/2$, the condition
  $2R_{\mathcal C_\sigma}(JT)+Q_J\le R$ implies \texttt{eq:entry}. It holds, for instance,
  if
  \[
   J\ge\max\left\{\frac{1}{2T}\log\frac{6}{R-Q_\infty},\
   J_I+\frac{4}{3T}\log\frac{1}{R-Q_\infty}\right\}.
  \]
  Indeed, $3e^{-2JT}$ and $\delta_I^{J-J_I}/2$ are then each at most $(R-Q_\infty)/2$.

  \emph{Formalization.} A statement about numbers: let $T>0$, $0\le Q_\infty<R<1/2$ and
  let $J,J_I\ge0$ be integers such that $J$ is at least each of the two numbers in the
  maximum. Then $J\ge J_I$, $3e^{-2JT}\le(R-Q_\infty)/2$,
  $\frac12\delta_I^{J-J_I}\le(R-Q_\infty)/2$ and
  $3e^{-2JT}+Q_J\le R$ with
  $Q_J=\frac{1}{2}\delta_I^{J-J_I}+Q_\infty(1-\delta_I^{J-J_I})$. Since
  $2R_{\mathcal C_\sigma}(JT)\le3e^{-2JT}$ for $[a,b]=[1/2,2]$, this gives
  $2R_{\mathcal C_\sigma}(JT)+Q_J\le R$; the consequence \texttt{eq:entry} is
  \texttt{claim:lt-ac-time-eq-entry}. -/)]
theorem eq_time {T Qinf R : ℝ} {J J₀ : ℕ} (hT : 0 < T) (hQ0 : 0 ≤ Qinf) (hQR : Qinf < R)
    (hR : R < 1 / 2)
    (h1 : 1 / (2 * T) * Real.log (6 / (R - Qinf)) ≤ J)
    (h2 : J₀ + 4 / (3 * T) * Real.log (1 / (R - Qinf)) ≤ J) :
    J₀ ≤ J ∧ 3 * Real.exp (-2 * (J * T)) ≤ (R - Qinf) / 2 ∧
      1 / 2 * Real.exp (-(3 * T / 4)) ^ (J - J₀) ≤ (R - Qinf) / 2 ∧
      3 * Real.exp (-2 * (J * T)) + acTimeBound T Qinf (J - J₀) ≤ R := by
  have hd : 0 < R - Qinf := sub_pos.2 hQR
  /-- Step 1. $0<R-Q_\infty<1$, so $\log\frac{1}{R-Q_\infty}>0$ and the second bound gives
  $J\ge J_I$. -/
  have hlog : 0 < Real.log (1 / (R - Qinf)) :=
    Real.log_pos (by rw [lt_div_iff₀ hd]; linarith)
  have hJ : J₀ ≤ J := by
    have h : (J₀ : ℝ) ≤ J := by
      have := mul_pos (by positivity : (0 : ℝ) < 4 / (3 * T)) hlog
      linarith
    exact_mod_cast h
  /-- Step 2. The first bound is $2JT\ge\log\frac{6}{R-Q_\infty}$, that is
  $e^{-2JT}\le(R-Q_\infty)/6$. -/
  have ha : Real.exp (-2 * (J * T)) ≤ (R - Qinf) / 6 := by
    have h : Real.log (6 / (R - Qinf)) ≤ 2 * (J * T) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at h1
      linarith
    calc Real.exp (-2 * (J * T)) ≤ Real.exp (-Real.log (6 / (R - Qinf))) :=
          Real.exp_le_exp.2 (by linarith)
      _ = (R - Qinf) / 6 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  /-- Step 3. The second bound is $\frac{3T}{4}(J-J_I)\ge\log\frac{1}{R-Q_\infty}$, that is
  $\delta_I^{J-J_I}\le R-Q_\infty$. -/
  have hb : Real.exp (-(3 * T / 4)) ^ (J - J₀) ≤ R - Qinf := by
    have h : Real.log (1 / (R - Qinf)) ≤ ((J : ℝ) - J₀) * (3 * T / 4) := by
      have h2' : 4 / (3 * T) * Real.log (1 / (R - Qinf)) ≤ (J : ℝ) - J₀ := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2'
      linarith
    rw [← Real.exp_natCast_mul, Nat.cast_sub hJ]
    calc Real.exp (((J : ℝ) - J₀) * -(3 * T / 4))
        ≤ Real.exp (-Real.log (1 / (R - Qinf))) := Real.exp_le_exp.2 (by linarith)
      _ = R - Qinf := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  /-- Step 4. $Q_J\le\frac12\delta_I^{J-J_I}+Q_\infty$ (\texttt{claim:lt-ac-time-bound-le}),
  so $3e^{-2JT}+Q_J\le\frac{R-Q_\infty}{2}+\frac{R-Q_\infty}{2}+Q_\infty=R$. -/
  refine ⟨hJ, by linarith, by linarith, ?_⟩
  have := acTimeBound_le (T := T) hQ0 (J - J₀)
  linarith

/-- The entry condition `eq:entry` at the steps of `eq:time`: under the hypotheses of
`prop:ac-time` with `Q_∞ = D / (1 - δ_I) < R < 1/2`, every `J` that satisfies `eq:time` is at
least `J_I`, `R_{C_σ}(J T) + E_J[\hat Φ, C_σ] ≤ R`, and the true and the predicted states of
all inputs of `C_σ` lie in the closed ball of radius `R` about `σ 𝟏` at step `J`. -/
@[blueprint "claim:lt-ac-time-eq-entry"
  (title := /-- Entry at the steps of the time bound -/)
  (statement := /-- Under the hypotheses of \texttt{prop:ac-time}, with
  $Q_\infty=D_n/(1-\delta_I)<R<1/2$, let the integer $J\ge0$ satisfy \texttt{eq:time}:
  \[
   J\ge\max\left\{\frac{1}{2T}\log\frac{6}{R-Q_\infty},\
   J_I+\frac{4}{3T}\log\frac{1}{R-Q_\infty}\right\}.
  \]
  Then $J\ge J_I$, the condition \texttt{eq:entry} holds at step $J$,
  \[
   R_{\mathcal C_\sigma}(JT)+E_J[\widehat\Phi,\mathcal C_\sigma]\le R ,
  \]
  and both states lie in $\overline B_R(\sigma\mathbf 1)$ at step $J$ for every
  $u_0\in\mathcal C_\sigma$ (joint entry). -/)]
theorem ac_time_eq_entry [Fintype ι] [Nonempty ι] {R : ℝ} {J : ℕ} (hσ : σ = 1 ∨ σ = -1)
    (hT : 0 < T) (hstar : ACGridFlow Φstar T (1 / 2) 2)
    (hhat : OrderScalarMap (signConj σ Φhat) Yhat (1 / 2) 2)
    (hdown : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, Yhat c < c)
    (hD : ∀ c ∈ Icc (1 / 2 : ℝ) (3 / 2), |Yhat c - acFlow T c| ≤ Dn)
    (hQR : Dn / (1 - Real.exp (-(3 * T / 4))) < R) (hR : R < 1 / 2)
    (h1 : 1 / (2 * T) * Real.log (6 / (R - Dn / (1 - Real.exp (-(3 * T / 4))))) ≤ J)
    (h2 : acEntryStep Yhat +
      4 / (3 * T) * Real.log (1 / (R - Dn / (1 - Real.exp (-(3 * T / 4))))) ≤ J) :
    acEntryStep Yhat ≤ J ∧
    trueRadius Φstar (signedBox ι σ (1 / 2) 2) (fun _ => σ) J +
        supRolloutError Φhat Φstar (signedBox ι σ (1 / 2) 2) J ≤ ENNReal.ofReal R ∧
    ∀ u ∈ signedBox ι σ (1 / 2) 2,
      Φstar^[J] u ∈ closedBall (fun _ => σ) R ∧ Φhat^[J] u ∈ closedBall (fun _ => σ) R := by
  have hDn0 : 0 ≤ Dn := (abs_nonneg _).trans (hD 1 ⟨by norm_num, by norm_num⟩)
  have hQ0 : 0 ≤ Dn / (1 - Real.exp (-(3 * T / 4))) :=
    div_nonneg hDn0 (by linarith [ac_time_factor_lt_one hT])
  /-- Step 1. By \texttt{eq:time}, $J\ge J_I$ and $3e^{-2JT}+Q_J\le R$. -/
  obtain ⟨hJ, -, -, hsum⟩ := eq_time hT hQ0 hQR hR h1 h2
  /-- Step 2. By \texttt{prop:ac-time}, $E_J\le R_{\mathcal C_\sigma}(JT)+Q_J$, and
  $R_{\mathcal C_\sigma}(JT)\le\frac32e^{-2JT}$
  (\texttt{claim:lt-ac-endpoint-radius-half-two}). Hence
  $R_{\mathcal C_\sigma}(JT)+E_J\le2R_{\mathcal C_\sigma}(JT)+Q_J\le3e^{-2JT}+Q_J\le R$. -/
  obtain ⟨-, h⟩ := prop_ac_time hσ hT hstar hhat hdown hD (hQR.trans hR)
  have hR1 := endpointRadius_acFlow_half_two hT.le J
  have hR0 : 0 ≤ endpointRadius (acFlow T) (1 / 2) 2 1 J := le_max_of_le_left (abs_nonneg _)
  have hRhat : 0 ≤ endpointRadius Yhat (1 / 2) 2 1 J := le_max_of_le_left (abs_nonneg _)
  have hentry : trueRadius Φstar (signedBox ι σ (1 / 2) 2) (fun _ => σ) J +
      supRolloutError Φhat Φstar (signedBox ι σ (1 / 2) 2) J ≤ ENNReal.ofReal R := by
    rw [ac_grid_trueRadius_eq_endpointRadius hσ (by norm_num) (by norm_num) (by norm_num)
      hT.le hstar J]
    refine (add_le_add_right (h J hJ).2 _).trans ?_
    rw [← ENNReal.ofReal_add hR0 (add_nonneg hR0 (hRhat.trans (h J hJ).1))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  /-- Step 3. \texttt{eq:entry} puts both states in the ball. -/
  have hball := eq_entry Φstar Φhat (signedBox ι σ (1 / 2) 2) (fun _ => σ)
    (hQ0.trans hQR.le) J hentry
  exact ⟨hJ, hentry, fun u hu => ⟨hball.1 u hu, hball.2 u hu⟩⟩

/-- If the endpoint radius about `1` of the scalar map of a map in signed coordinates is at
most `R` at step `J`, the `J`-th iterates from the class `C_σ` lie in the closed ball of
radius `R` about `σ 𝟏`. -/
@[blueprint "claim:lt-signed-box-entry"
  (statement := /-- Let $\sigma\in\{-1,1\}$ and let the map in signed coordinates
  $\Phi^\sigma(w)=\sigma\Phi(\sigma w)$ preserve order on
  $\{a\mathbf 1\le w\le b\mathbf 1\}$ with the scalar map $y$
  (\texttt{def:lt-order-scalar-map}). If $\max_{c\in\{a,b\}}|y^{J}(c)-1|\le R$, then
  $\Phi^J(u_0)\in\overline B_R(\sigma\mathbf 1)$ for every $u_0\in\mathcal C_\sigma$
  (\texttt{def:lt-signed-box}). -/)]
theorem signedBox_iterate_mem_closedBall [Fintype ι] [Nonempty ι]
    {Ψ : (ι → ℝ) → (ι → ℝ)} {y : ℝ → ℝ} {a b R : ℝ} {J : ℕ} (hσ : σ = 1 ∨ σ = -1)
    (hΨ : OrderScalarMap (signConj σ Ψ) y a b) (hR : endpointRadius y a b 1 J ≤ R)
    {u : ι → ℝ} (hu : u ∈ signedBox ι σ a b) :
    Ψ^[J] u ∈ closedBall (fun _ => σ) R := by
  /-- In signed coordinates, $\sigma\Phi^J(u_0)=(\Phi^\sigma)^J(\sigma u_0)$ with
  $\sigma u_0$ in the box, so its distance to $\mathbf 1$ is at most the endpoint radius
  (\texttt{claim:lt-order-dist}); the sign change is an isometry that maps $\sigma\mathbf 1$
  to $\mathbf 1$. -/
  have h1 := hΨ.dist_iterate_le (u := σ • u) hu 1 J
  have h2 : (signConj σ Ψ)^[J] (σ • u) = σ • Ψ^[J] u :=
    (((semiconj_sign_smul_symm hσ Ψ).iterate_right J).eq u).symm
  have h3 : (fun _ : ι => (1 : ℝ)) = σ • fun _ : ι => σ := by
    rw [← sign_smul_const_one σ, sign_smul_smul hσ]
  rw [h2, h3, (isometry_sign_smul hσ).dist_eq] at h1
  exact mem_closedBall.2 (h1.trans hR)

/-- Joint entry under the hypotheses of `prop:ac-time`: if `J ≥ J_I` and
`max {R_{C_σ}(JT), Q_J} ≤ R`, the true and the predicted states of every input of `C_σ` lie
in the closed ball of radius `R` about `σ 𝟏` at step `J`. -/
@[blueprint "claim:lt-ac-time-joint-entry"
  (title := /-- Joint entry from the two radii -/)
  (statement := /-- Under the hypotheses of \texttt{prop:ac-time}, let $J\ge J_I$ and let the
  real number $R$ satisfy
  \[
   \max\{R_{\mathcal C_\sigma}(JT),Q_J\}\le R .
  \]
  Then both states lie in $\overline B_R(\sigma\mathbf 1)$ at step $J$ for every
  $u_0\in\mathcal C_\sigma$ (joint entry). In the draft this is stated for
  $Q_\infty<R<1/2$; the implication does not use these bounds on $R$. -/)]
theorem ac_time_joint_entry [Fintype ι] [Nonempty ι] {R : ℝ} {J : ℕ} (hσ : σ = 1 ∨ σ = -1)
    (hT : 0 < T) (hstar : ACGridFlow Φstar T (1 / 2) 2)
    (hhat : OrderScalarMap (signConj σ Φhat) Yhat (1 / 2) 2)
    (hdown : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, Yhat c < c)
    (hD : ∀ c ∈ Icc (1 / 2 : ℝ) (3 / 2), |Yhat c - acFlow T c| ≤ Dn)
    (hQ : Dn / (1 - Real.exp (-(3 * T / 4))) < 1 / 2) (hJ : acEntryStep Yhat ≤ J)
    (hmax : max (endpointRadius (acFlow T) (1 / 2) 2 1 J)
      (acTimeBound T (Dn / (1 - Real.exp (-(3 * T / 4)))) (J - acEntryStep Yhat)) ≤ R) :
    ∀ u ∈ signedBox ι σ (1 / 2) 2,
      Φstar^[J] u ∈ closedBall (fun _ => σ) R ∧ Φhat^[J] u ∈ closedBall (fun _ => σ) R := by
  /-- The true radius is the endpoint radius of $Y_T$, and the predicted radius is at most
  $Q_J$ by \texttt{prop:ac-time}; apply \texttt{claim:lt-signed-box-entry} to both maps. -/
  obtain ⟨-, h⟩ := prop_ac_time hσ hT hstar hhat hdown hD hQ
  have hst := hstar.orderScalarMap hσ (by norm_num) (by norm_num) (by norm_num) hT.le
  exact fun u hu =>
    ⟨signedBox_iterate_mem_closedBall hσ hst ((le_max_left _ _).trans hmax) hu,
      signedBox_iterate_mem_closedBall hσ hhat
        ((h J hJ).1.trans ((le_max_right _ _).trans hmax)) hu⟩

/-- Under the hypotheses of `prop:ac-time`, the upper limit of the worst-case errors is at
most `Q_∞ = D / (1 - δ_I)`. -/
@[blueprint "claim:lt-ac-time-limsup"
  (title := /-- The limiting error after the transient -/)
  (statement := /-- Under the hypotheses of \texttt{prop:ac-time}, with
  $Q_\infty=D_n/(1-\delta_I)$,
  \[
   \limsup_{J\to\infty}E_J[\widehat\Phi,\mathcal C_\sigma]\le Q_\infty ,
  \]
  because $R_{\mathcal C_\sigma}(JT)\to0$ and $Q_J\to Q_\infty$ as $J\to\infty$. -/)]
theorem ac_time_limsup [Fintype ι] [Nonempty ι] (hσ : σ = 1 ∨ σ = -1) (hT : 0 < T)
    (hstar : ACGridFlow Φstar T (1 / 2) 2)
    (hhat : OrderScalarMap (signConj σ Φhat) Yhat (1 / 2) 2)
    (hdown : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, Yhat c < c)
    (hD : ∀ c ∈ Icc (1 / 2 : ℝ) (3 / 2), |Yhat c - acFlow T c| ≤ Dn)
    (hQ : Dn / (1 - Real.exp (-(3 * T / 4))) < 1 / 2) :
    Filter.limsup (fun J => supRolloutError Φhat Φstar (signedBox ι σ (1 / 2) 2) J) atTop ≤
      ENNReal.ofReal (Dn / (1 - Real.exp (-(3 * T / 4)))) := by
  obtain ⟨-, h⟩ := prop_ac_time hσ hT hstar hhat hdown hD hQ
  /-- Step 1. $R_{\mathcal C_\sigma}(JT)\to0$: the only fixed point of $Y_T$ in $[1/2,2]$ is
  $1$ (\texttt{claim:lt-radius-unique}, \texttt{claim:lt-ac-true-fixed}). And
  $Q_J=Q(J-J_I)\to Q_\infty$ (\texttt{claim:lt-ac-time-bound-limit}). -/
  have hst := hstar.orderScalarMap hσ (by norm_num) (by norm_num) (by norm_num) hT.le
  have h1 : Tendsto (endpointRadius (acFlow T) (1 / 2) 2 1) atTop (𝓝 0) :=
    hst.tendsto_endpointRadius_of_unique (by norm_num) (acFlow_fixed_unique (by norm_num) hT)
  have h2 : Tendsto (fun J => acTimeBound T (Dn / (1 - Real.exp (-(3 * T / 4))))
      (J - acEntryStep Yhat)) atTop (𝓝 (Dn / (1 - Real.exp (-(3 * T / 4))))) :=
    (tendsto_acTimeBound hT _).comp (tendsto_sub_atTop_nat _)
  have h3 := ENNReal.tendsto_ofReal (h1.add h2)
  rw [zero_add] at h3
  /-- Step 2. For $J\ge J_I$, $E_J\le R_{\mathcal C_\sigma}(JT)+Q_J$ by
  \texttt{prop:ac-time}; pass to the upper limit. -/
  refine le_of_le_of_eq (Filter.limsup_le_limsup ?_) h3.limsup_eq
  filter_upwards [eventually_ge_atTop (acEntryStep Yhat)] with J hJ using (h J hJ).2

/-- Under the hypotheses of `prop:ac-time`, every number above `Q_∞` exceeds the errors of
all inputs of `C_σ` at every sufficiently late step. In particular an error above `Q_∞`
exceeds every sufficiently late error. -/
@[blueprint "claim:lt-ac-time-late-error"
  (title := /-- An error above the limit exceeds every sufficiently late error -/)
  (statement := /-- Under the hypotheses of \texttt{prop:ac-time}, with
  $Q_\infty=D_n/(1-\delta_I)$, let $e>Q_\infty$. Then there is a step $J_e$ such that
  $e_J(\widehat\Phi;u_0)<e$ for all $J\ge J_e$ and all $u_0\in\mathcal C_\sigma$. With
  $e=e_{J_1}(\widehat\Phi;u_0)$: for any input in the class, an error above $Q_\infty$
  exceeds every sufficiently late error. -/)]
theorem ac_time_eventually_lt [Fintype ι] [Nonempty ι] {e : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hT : 0 < T) (hstar : ACGridFlow Φstar T (1 / 2) 2)
    (hhat : OrderScalarMap (signConj σ Φhat) Yhat (1 / 2) 2)
    (hdown : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, Yhat c < c)
    (hD : ∀ c ∈ Icc (1 / 2 : ℝ) (3 / 2), |Yhat c - acFlow T c| ≤ Dn)
    (hQ : Dn / (1 - Real.exp (-(3 * T / 4))) < 1 / 2)
    (he : Dn / (1 - Real.exp (-(3 * T / 4))) < e) :
    ∀ᶠ J in atTop, ∀ u ∈ signedBox ι σ (1 / 2) 2, rolloutError Φhat Φstar J u < e := by
  have hDn0 : 0 ≤ Dn := (abs_nonneg _).trans (hD 1 ⟨by norm_num, by norm_num⟩)
  have hQ0 : 0 ≤ Dn / (1 - Real.exp (-(3 * T / 4))) :=
    div_nonneg hDn0 (by linarith [ac_time_factor_lt_one hT])
  /-- By \texttt{claim:lt-ac-time-limsup},
  $\limsup_J E_J[\widehat\Phi,\mathcal C_\sigma]\le Q_\infty<e$, so
  $E_J[\widehat\Phi,\mathcal C_\sigma]<e$ for all large $J$. -/
  have hlim := ac_time_limsup hσ hT hstar hhat hdown hD hQ
  have hlt : Filter.limsup (fun J => supRolloutError Φhat Φstar (signedBox ι σ (1 / 2) 2) J)
      atTop < ENNReal.ofReal e :=
    hlim.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hQ0.trans_lt he)).2 he)
  filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with J hJ u hu
  have h1 : edist (Φhat^[J] u) (Φstar^[J] u) ≤
      supRolloutError Φhat Φstar (signedBox ι σ (1 / 2) 2) J :=
    le_iSup₂ (f := fun w (_ : w ∈ signedBox ι σ (1 / 2) 2) =>
      edist (Φhat^[J] w) (Φstar^[J] w)) u hu
  have h2 := h1.trans_lt hJ
  rw [edist_dist] at h2
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).1 h2

/-- Under the hypotheses of `ac_transient`, every number above the third term
`C_T ε_n^{2/3}` of `eq:ac-transient` exceeds the errors of all inputs of `C_σ` at every
sufficiently late step. -/
@[blueprint "claim:lt-ac-transient-late-error"
  (title := /-- An error above the third term exceeds every sufficiently late error -/)
  (statement := /-- Under the hypotheses of \texttt{claim:lt-ac-transient}, let
  $e>C_T\varepsilon_n^{\frac{2}{3}}$. Then there is a step $J_e$ such that
  $e_J(\widehat\Phi;u_0)<e$ for all $J\ge J_e$ and all $u_0\in\mathcal C_\sigma$. With
  $e=e_{J_1}(\widehat\Phi;u_0)$: every earlier error above the third term of
  \texttt{eq:ac-transient} exceeds all sufficiently late errors for the same input. -/)]
theorem ac_transient_eventually_lt [Fintype ι] [Nonempty ι] {Ptrain : Measure (ι → ℝ)}
    [IsFiniteMeasure Ptrain] {e : ℝ} (hσ : σ = 1 ∨ σ = -1) (hT : 0 < T)
    (hstar : ACGridFlow Φstar T (1 / 2) 2)
    (hhat : OrderScalarMap (signConj σ Φhat) Yhat (1 / 2) 2)
    (hdown : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, Yhat c < c)
    (hmass : ConstantMass (Ptrain.map fun u : ι → ℝ => σ • u) (1 / 2) (3 / 2) (1 / 6))
    (hint : Integrable (fun u => rolloutError Φhat Φstar 1 u ^ 2) Ptrain)
    (hlip : LipschitzOnWith η (fun c => Yhat c - acFlow T c) (Icc (1 / 2) (3 / 2)))
    (hε : 0 ≤ ε) (hrisk : risk Φhat Φstar Ptrain 1 ≤ ε ^ 2)
    (hC : acTimeConst η T * ε ^ (2 / 3 : ℝ) < 1 / 2)
    (he : acTimeConst η T * ε ^ (2 / 3 : ℝ) < e) :
    ∀ᶠ J in atTop, ∀ u ∈ signedBox ι σ (1 / 2) 2, rolloutError Φhat Φstar J u < e := by
  have hI2 : Icc (1 / 2 : ℝ) (3 / 2) ⊆ Icc (1 / 2) 2 := Icc_subset_Icc le_rfl (by norm_num)
  /-- As in \texttt{claim:lt-ac-transient}, $D_n$ bounds $|\widehat Y_T-Y_T|$ on $I$ and
  $Q_\infty=D_n/(1-\delta_I)\le C_T\varepsilon_n^{\frac23}<\min\{\frac12,e\}$; apply
  \texttt{claim:lt-ac-time-late-error}. -/
  have hε2 : ε ^ (2 / 3 : ℝ) ≤ 1 / 2 := by
    nlinarith [two_lt_acTimeConst η.coe_nonneg hT, Real.rpow_nonneg hε (2 / 3 : ℝ)]
  have hD := eq_ac_d hσ hstar (fun c hc => hhat.map_const c (hI2 hc)) hmass hint hlip hε hrisk
  have hQle := acScalarBound_div_le η.coe_nonneg hε hT hε2
  exact ac_time_eventually_lt hσ hT hstar hhat hdown hD (hQle.trans_lt hC) (hQle.trans_lt he)

/-- Under the hypotheses of `prop:ac-time`, for a test law with `Π_test(C_σ) = 1`: the mean
squared rollout error is at most `(R_{C_σ}(JT) + Q_J)²` for `J ≥ J_I`, and its upper limit is
at most `Q_∞²`. -/
@[blueprint "claim:lt-ac-time-limsup-risk"
  (title := /-- The limiting mean squared error on the class -/)
  (statement := /-- Under the hypotheses of \texttt{prop:ac-time}, with
  $Q_\infty=D_n/(1-\delta_I)$, let $\Pi_{\mathrm{test}}$ be a probability measure with
  $\Pi_{\mathrm{test}}(\mathcal C_\sigma)=1$. Then, for all $J\ge J_I$,
  \[
   L_J[\widehat\Phi,\Pi_{\mathrm{test}}]\le\bigl(R_{\mathcal C_\sigma}(JT)+Q_J\bigr)^2 ,
   \qquad\text{and}\qquad
   \limsup_{J\to\infty}L_J[\widehat\Phi,\Pi_{\mathrm{test}}]\le Q_\infty^2 .
  \]
  The first bound shows that the sequence is bounded, so the upper limit is the usual one.
  The risk is a Bochner integral; no integrability is assumed, because a risk that is zero
  by convention satisfies the bounds as well. -/)]
theorem ac_time_limsup_risk [Fintype ι] [Nonempty ι] {Ptest : Measure (ι → ℝ)}
    [IsProbabilityMeasure Ptest] (hσ : σ = 1 ∨ σ = -1)
    (hT : 0 < T) (hstar : ACGridFlow Φstar T (1 / 2) 2)
    (hhat : OrderScalarMap (signConj σ Φhat) Yhat (1 / 2) 2)
    (hdown : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, Yhat c < c)
    (hD : ∀ c ∈ Icc (1 / 2 : ℝ) (3 / 2), |Yhat c - acFlow T c| ≤ Dn)
    (hQ : Dn / (1 - Real.exp (-(3 * T / 4))) < 1 / 2)
    (htest : Ptest (signedBox ι σ (1 / 2) 2) = 1) :
    (∀ J, acEntryStep Yhat ≤ J → risk Φhat Φstar Ptest J ≤
      (endpointRadius (acFlow T) (1 / 2) 2 1 J +
        acTimeBound T (Dn / (1 - Real.exp (-(3 * T / 4)))) (J - acEntryStep Yhat)) ^ 2) ∧
    Filter.limsup (fun J => risk Φhat Φstar Ptest J) atTop ≤
      (Dn / (1 - Real.exp (-(3 * T / 4)))) ^ 2 := by
  obtain ⟨-, h⟩ := prop_ac_time hσ hT hstar hhat hdown hD hQ
  /-- Step 1. The class $\mathcal C_\sigma$ is closed, hence measurable, so
  $\Pi_{\mathrm{test}}$-almost every input belongs to it. -/
  have hmeas : MeasurableSet (signedBox ι σ (1 / 2) 2) :=
    measurableSet_Icc.preimage (measurable_const_smul σ)
  have hae : ∀ᵐ u ∂Ptest, u ∈ signedBox ι σ (1 / 2) 2 :=
    (prob_compl_eq_zero_iff hmeas).2 htest
  /-- Step 2. For $J\ge J_I$ and $u_0\in\mathcal C_\sigma$,
  $e_J(\widehat\Phi;u_0)\le E_J[\widehat\Phi,\mathcal C_\sigma]\le
  R_{\mathcal C_\sigma}(JT)+Q_J$ by \texttt{prop:ac-time}; integrate the squares against the
  probability measure $\Pi_{\mathrm{test}}$. -/
  have hbound : ∀ J, acEntryStep Yhat ≤ J → risk Φhat Φstar Ptest J ≤
      (endpointRadius (acFlow T) (1 / 2) 2 1 J +
        acTimeBound T (Dn / (1 - Real.exp (-(3 * T / 4)))) (J - acEntryStep Yhat)) ^ 2 := by
    intro J hJ
    have hR0 : 0 ≤ endpointRadius (acFlow T) (1 / 2) 2 1 J := le_max_of_le_left (abs_nonneg _)
    have hRhat : 0 ≤ endpointRadius Yhat (1 / 2) 2 1 J := le_max_of_le_left (abs_nonneg _)
    have hB0 := add_nonneg hR0 (hRhat.trans (h J hJ).1)
    have hpt : ∀ᵐ u ∂Ptest, rolloutError Φhat Φstar J u ^ 2 ≤
        (endpointRadius (acFlow T) (1 / 2) 2 1 J +
          acTimeBound T (Dn / (1 - Real.exp (-(3 * T / 4)))) (J - acEntryStep Yhat)) ^ 2 := by
      filter_upwards [hae] with u hu
      have h1 : edist (Φhat^[J] u) (Φstar^[J] u) ≤
          supRolloutError Φhat Φstar (signedBox ι σ (1 / 2) 2) J :=
        le_iSup₂ (f := fun w (_ : w ∈ signedBox ι σ (1 / 2) 2) =>
          edist (Φhat^[J] w) (Φstar^[J] w)) u hu
      have h2 := h1.trans (h J hJ).2
      rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hB0] at h2
      exact pow_le_pow_left₀ dist_nonneg h2 2
    calc risk Φhat Φstar Ptest J
        ≤ ∫ _, (endpointRadius (acFlow T) (1 / 2) 2 1 J +
          acTimeBound T (Dn / (1 - Real.exp (-(3 * T / 4)))) (J - acEntryStep Yhat)) ^ 2
            ∂Ptest :=
          integral_mono_of_nonneg (ae_of_all _ fun u => sq_nonneg _) (integrable_const _) hpt
      _ = _ := by simp
  refine ⟨hbound, ?_⟩
  /-- Step 3. $R_{\mathcal C_\sigma}(JT)\to0$ and $Q_J\to Q_\infty$, so the bound tends to
  $Q_\infty^2$; the risks are nonnegative, so the upper limit is at most this limit. -/
  have hst := hstar.orderScalarMap hσ (by norm_num) (by norm_num) (by norm_num) hT.le
  have h1 : Tendsto (endpointRadius (acFlow T) (1 / 2) 2 1) atTop (𝓝 0) :=
    hst.tendsto_endpointRadius_of_unique (by norm_num) (acFlow_fixed_unique (by norm_num) hT)
  have h2 : Tendsto (fun J => acTimeBound T (Dn / (1 - Real.exp (-(3 * T / 4))))
      (J - acEntryStep Yhat)) atTop (𝓝 (Dn / (1 - Real.exp (-(3 * T / 4))))) :=
    (tendsto_acTimeBound hT _).comp (tendsto_sub_atTop_nat _)
  have h3 := (h1.add h2).pow 2
  rw [zero_add] at h3
  have hlow : IsBoundedUnder (· ≥ ·) atTop fun J => risk Φhat Φstar Ptest J :=
    isBoundedUnder_of ⟨0, fun J => integral_nonneg fun u => sq_nonneg _⟩
  refine le_of_le_of_eq (Filter.limsup_le_limsup ?_ hlow.isCoboundedUnder_le
    h3.isBoundedUnder_le) h3.limsup_eq
  filter_upwards [eventually_ge_atTop (acEntryStep Yhat)] with J hJ using hbound J hJ

end Constants

end LongTime
