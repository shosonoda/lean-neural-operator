import LongTime.Setting.Rollout

/-!
# Local bounds: from a mean square to a value at a point

Statements of `lem:ball` and `eq:empirical-ball` of the draft, and of the elementary
inequality that produces their hypothesis from two local Lipschitz bounds, with proofs.

## Encoding and deviations from the draft

* `lem:ball`. The draft takes a probability law `Π` and a Borel function `h ≥ 0`, and writes
  `‖h‖_{L²(Π)}`, which may be infinite. Here `P` is a finite measure, `‖h‖_{L²(P)}` is
  `Real.sqrt (∫ h² ∂P)` and the hypothesis `Integrable (fun w => h w ^ 2) P` is added: the
  Bochner integral of a non-integrable function is `0`, and the inequality would be false
  with that value. Measurability of `h` is not assumed separately (for `h ≥ 0` it follows
  from the integrability of `h²` up to a null set). The ball has positive measure and the
  measure is finite, so the division is a true division. Balls are measurable because the
  σ-algebra contains the open sets (`[OpensMeasurableSpace U]`). The proof squares the
  pointwise bound `0 < h u - η r ≤ h w` on the ball before integrating, so it uses neither
  Cauchy–Schwarz nor the measurability of `h`, and not even `h ≥ 0` (the hypothesis `hh` is
  kept because it is in the draft's statement).
* `eq:empirical-ball`. The draft states it with `\bar η = \hat δ + Lip(Φ_*)` on the ball
  and, in the main text, with `η_* = Lip(\hat Φ - Φ_*)`. Both enter only through the
  inequality `e_1(\hat Φ; u_*) ≤ e_1(\hat Φ; w) + η ‖w - u_*‖` for `w` in the ball, which is
  the hypothesis here (no linear structure needed); `one_step_error_le_of_lipschitzOnWith`
  proves it for `\bar η`. The statement holds for every sample and every pair of maps: no
  measurability, no fixed-point hypothesis (`b_n` is written
  `dist (Φhat ustar) (Φstar ustar)`, which is `e_1(\hat Φ; u_*)`). The intermediate bound
  with the average over the inputs in the ball is not stated; the proof sums the squared
  pointwise bounds over the inputs in the ball, which replaces the Cauchy–Schwarz step.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace LongTime

variable {U : Type*} [PseudoMetricSpace U]

/-- `lem:ball` of the draft: a function that is locally almost `η`-Lipschitz at `u` is bounded
at `u` by `η r` plus its `L²` norm divided by the square root of the mass of the ball
`B_r(u)`. The draft's hypothesis `h ≥ 0` is not needed and is not assumed. -/
@[blueprint "lem:ball"
  (statement := /-- Let $\Pi$ be a probability law on $U_0$ and let
  $h:U_0\to[0,\infty)$ be Borel measurable. If $h(u)\le h(w)+\eta\|u-w\|_X$ for all
  $w\in B_r(u)$, where $\eta\ge0$ and $\Pi(B_r(u))>0$, then
  \[
   h(u)\le \eta r+\frac{\|h\|_{L^2(\Pi)}}{\sqrt{\Pi(B_r(u))}}.
  \]
  In Lean $\Pi$ is a finite measure, $h^2$ is assumed integrable, and $h$ is any real
  function (nonnegativity is not used). -/)]
theorem lem_ball [MeasurableSpace U] [OpensMeasurableSpace U] {P : Measure U}
    [IsFiniteMeasure P] {h : U → ℝ}
    (hint : Integrable (fun w => h w ^ 2) P) {u : U} {r η : ℝ} (hη : 0 ≤ η)
    (hloc : ∀ w ∈ ball u r, h u ≤ h w + η * dist u w) (hpos : 0 < P (ball u r)) :
    h u ≤ η * r + Real.sqrt (∫ w, h w ^ 2 ∂P) / Real.sqrt (P.real (ball u r)) := by
  have hB : MeasurableSet (ball u r) := measurableSet_ball
  have hm : 0 < P.real (ball u r) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  rcases le_or_gt (h u - η * r) 0 with hc | hc
  · /-- Step 0. If $h(u)\le\eta r$ there is nothing to prove; let $c=h(u)-\eta r>0$. -/
    have : 0 ≤ Real.sqrt (∫ w, h w ^ 2 ∂P) / Real.sqrt (P.real (ball u r)) := by positivity
    linarith
  /-- Step 1. On the ball, $h(u)\le h(w)+\eta r$, that is $0<c\le h(w)$, hence
  $c^2\le h(w)^2$. Integrate over the ball:
  $c^2\,\Pi(B_r(u))\le\int_{B_r(u)}h^2\,d\Pi$. (This is the conditional mean square of the
  draft's proof; squaring the pointwise bound first makes Cauchy--Schwarz unnecessary, and
  only the integrability of $h^2$ is used.) Then enlarge the domain of integration to the
  whole space. -/
  have hpt : ∀ w ∈ ball u r, (h u - η * r) ^ 2 ≤ h w ^ 2 := by
    intro w hw
    have h1 := hloc w hw
    have h2 : dist u w < r := by rw [dist_comm]; exact mem_ball.1 hw
    have h3 : η * dist u w ≤ η * r := mul_le_mul_of_nonneg_left h2.le hη
    exact pow_le_pow_left₀ hc.le (by linarith) 2
  have h1 : (h u - η * r) ^ 2 * P.real (ball u r) ≤ ∫ w, h w ^ 2 ∂P :=
    calc (h u - η * r) ^ 2 * P.real (ball u r)
        = ∫ _ in ball u r, (h u - η * r) ^ 2 ∂P := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ w in ball u r, h w ^ 2 ∂P :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn hB hpt
      _ ≤ ∫ w, h w ^ 2 ∂P := setIntegral_le_integral hint (ae_of_all _ fun w => sq_nonneg _)
  /-- Step 2. Take square roots: $c\le\|h\|_{L^2(\Pi)}/\sqrt{\Pi(B_r(u))}$. -/
  have h2 : h u - η * r ≤ Real.sqrt (∫ w, h w ^ 2 ∂P) / Real.sqrt (P.real (ball u r)) := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hm)]
    calc (h u - η * r) * Real.sqrt (P.real (ball u r))
        = Real.sqrt ((h u - η * r) ^ 2 * P.real (ball u r)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]
      _ ≤ Real.sqrt (∫ w, h w ^ 2 ∂P) := Real.sqrt_le_sqrt h1
  linarith

/-- The hypothesis of `eq:empirical-ball` and of `eq:mass` holds with
`\bar η = \hat δ + L_*` when the model is `\hat δ`-Lipschitz and the target map is
`L_*`-Lipschitz on the closed ball. -/
@[blueprint "claim:lt-eta-bar"
  (statement := /-- If $\operatorname{Lip}_{\overline B_R(u_\ast)}(\widehat\Phi)\le\widehat\delta$
  and $\operatorname{Lip}_{\overline B_R(u_\ast)}(\Phi_\ast)\le L_\ast$, then for
  $w\in\overline B_R(u_\ast)$ and $\bar\eta=\widehat\delta+L_\ast$,
  \[
   e_1(\widehat\Phi;u_\ast)\le e_1(\widehat\Phi;w)+\bar\eta\,\|w-u_\ast\|_X .
  \]
  -/)]
theorem one_step_error_le_of_lipschitzOnWith {Φstar Φhat : U → U} {ustar : U} {R : ℝ}
    {δhat Lstar : ℝ≥0} (hhat : LipschitzOnWith δhat Φhat (closedBall ustar R))
    (hstar : LipschitzOnWith Lstar Φstar (closedBall ustar R)) {w : U}
    (hw : w ∈ closedBall ustar R) :
    dist (Φhat ustar) (Φstar ustar) ≤
      dist (Φhat w) (Φstar w) + ((δhat : ℝ) + Lstar) * dist w ustar := by
  /-- Triangle inequality:
  $\|\widehat\Phi(u_\ast)-\Phi_\ast(u_\ast)\|
  \le\|\widehat\Phi(u_\ast)-\widehat\Phi(w)\|+\|\widehat\Phi(w)-\Phi_\ast(w)\|
  +\|\Phi_\ast(w)-\Phi_\ast(u_\ast)\|$; the first term is at most
  $\widehat\delta\|w-u_\ast\|$ and the last one at most $L_\ast\|w-u_\ast\|$ because
  $u_\ast$ and $w$ lie in the ball. -/
  have hR : 0 ≤ R := dist_nonneg.trans (mem_closedBall.1 hw)
  have hu : ustar ∈ closedBall ustar R := mem_closedBall_self hR
  have h1 : dist (Φhat ustar) (Φhat w) ≤ δhat * dist w ustar := by
    rw [dist_comm w ustar]
    exact hhat.dist_le_mul ustar hu w hw
  have h2 : dist (Φstar w) (Φstar ustar) ≤ Lstar * dist w ustar :=
    hstar.dist_le_mul w hw ustar hu
  calc dist (Φhat ustar) (Φstar ustar)
      ≤ dist (Φhat ustar) (Φhat w) + dist (Φhat w) (Φstar w) + dist (Φstar w) (Φstar ustar) :=
        dist_triangle4 _ _ _ _
    _ ≤ dist (Φhat w) (Φstar w) + ((δhat : ℝ) + Lstar) * dist w ustar := by linarith

/-- `eq:empirical-ball` of the draft: the one-step error at `u_*` is bounded through the
empirical risk and the number `N_r` of training inputs in the ball `B_r(u_*)`. Deterministic:
it holds for every sample. -/
@[blueprint "eq:empirical-ball"
  (statement := /-- Set $b_n=e_1(\widehat\Phi_n;u_\ast)$ and
  $\bar\eta=\widehat\delta+\operatorname{Lip}_{\overline B_R(u_\ast)}(\Phi_\ast)$.
  For $0<r\le R$, let $I_r=\{i:u_{0,i}\in B_r(u_\ast)\}$ and $N_r=|I_r|$.
  Each $i\in I_r$ satisfies $b_n\le\bar\eta r+e_1(\widehat\Phi_n;u_{0,i})$. If $N_r>0$,
  averaging gives
  \[
   b_n\le\bar\eta r+
   \left(\frac{1}{N_r}\sum_{i\in I_r}e_1(\widehat\Phi_n;u_{0,i})^2\right)^{\frac{1}{2}}
   \le\bar\eta r+\sqrt{\frac{n\widehat L_n[\widehat\Phi_n]}{N_r}}.
  \]
  This inequality holds for each sample and every fit satisfying the local Lipschitz
  bound. In Lean the hypothesis is
  $b_n\le e_1(\widehat\Phi_n;w)+\eta\|w-u_\ast\|_X$ for $w\in B_r(u_\ast)$, for any
  $\eta\ge0$. -/)]
theorem eq_empirical_ball {n : ℕ} (Φstar Φhat : U → U) (S : Fin n → U) (ustar : U) {r η : ℝ}
    (hη : 0 ≤ η)
    (hloc : ∀ w ∈ ball ustar r,
      dist (Φhat ustar) (Φstar ustar) ≤ dist (Φhat w) (Φstar w) + η * dist w ustar)
    (hN : 0 < ballCount S ustar r) :
    dist (Φhat ustar) (Φstar ustar) ≤
      η * r + Real.sqrt (n * empRisk Φhat Φstar S / ballCount S ustar r) := by
  classical
  set b : ℝ := dist (Φhat ustar) (Φstar ustar) with hb
  set I : Finset (Fin n) := Finset.univ.filter fun i => S i ∈ ball ustar r with hI
  have hcard : ballCount S ustar r = I.card := by
    simp only [ballCount, hI]
  have hNpos : (0 : ℝ) < I.card := by
    rw [← hcard]
    exact_mod_cast hN
  have hn : (n : ℝ) ≠ 0 := by
    have hIn : I.card ≤ n := by simpa using Finset.card_le_univ I
    have : 0 < n := lt_of_lt_of_le (by exact_mod_cast hNpos) hIn
    exact_mod_cast this.ne'
  rw [hcard]
  rcases le_or_gt (b - η * r) 0 with hc | hc
  · have : 0 ≤ Real.sqrt (n * empRisk Φhat Φstar S / I.card) := Real.sqrt_nonneg _
    linarith
  /-- Step 1. For $i$ with $u_{0,i}\in B_r(u_\ast)$:
  $b_n\le\eta r+e_1(\widehat\Phi_n;u_{0,i})$. If $c=b_n-\eta r\le0$ there is nothing to
  prove; otherwise $c^2\le e_1(\widehat\Phi_n;u_{0,i})^2$. -/
  have hpt : ∀ i ∈ I, (b - η * r) ^ 2 ≤ rolloutError Φhat Φstar 1 (S i) ^ 2 := by
    intro i hi
    have hi' : S i ∈ ball ustar r := (Finset.mem_filter.1 hi).2
    have h1 := hloc (S i) hi'
    have h3 : η * dist (S i) ustar ≤ η * r :=
      mul_le_mul_of_nonneg_left (mem_ball.1 hi').le hη
    have h4 : b - η * r ≤ rolloutError Φhat Φstar 1 (S i) := by
      simp only [rolloutError, Function.iterate_one]
      linarith
    exact pow_le_pow_left₀ hc.le h4 2
  /-- Step 2. Sum over the $N_r$ such inputs:
  $N_r\,c^2\le\sum_{i\in I_r}e_1(\widehat\Phi_n;u_{0,i})^2$. (Squaring before averaging
  replaces the Cauchy--Schwarz step of the draft.) -/
  have hsum : (I.card : ℝ) * (b - η * r) ^ 2 ≤ ∑ i ∈ I, rolloutError Φhat Φstar 1 (S i) ^ 2 := by
    have := Finset.sum_le_sum hpt
    simpa using this
  /-- Step 3. The sum over $I_r$ is at most the sum over all inputs, which is
  $n\widehat L_n[\widehat\Phi_n]$. Hence $c\le\sqrt{n\widehat L_n[\widehat\Phi_n]/N_r}$. -/
  have hall : ∑ i ∈ I, rolloutError Φhat Φstar 1 (S i) ^ 2 ≤ n * empRisk Φhat Φstar S := by
    have h1 : ∑ i ∈ I, rolloutError Φhat Φstar 1 (S i) ^ 2 ≤
        ∑ i, rolloutError Φhat Φstar 1 (S i) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have h2 : (n : ℝ) * empRisk Φhat Φstar S = ∑ i, rolloutError Φhat Φstar 1 (S i) ^ 2 := by
      rw [empRisk, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    rw [h2]
    exact h1
  have hle : b - η * r ≤ Real.sqrt (n * empRisk Φhat Φstar S / I.card) := by
    rw [← Real.sqrt_sq hc.le]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hNpos]
    linarith
  linarith

end LongTime
