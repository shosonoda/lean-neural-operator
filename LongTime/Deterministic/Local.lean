import LongTime.Setting.Rollout
import NeuralOperator.ToMathlib.BallContraction

/-!
# Error near a stable fixed point

Statements and proofs of `thm:local` (all its parts), of the first part of the remark
`rem:known` on a known equilibrium and of `prop:refined` of the draft; `thm_local` is
assembled from its parts.

## Structure

`thm:local` is split into parts, each usable on its own:

* `eq_local_pointwise`, `eq_local`: the bound `eq:local`, for one input and for the class;
* `localBound_antitone`: its right-hand side is nonincreasing in `J` and tends to the upper
  bound of `eq:limit`;
* `local_existsUnique_fixedPoint`: the fixed point `\hat u_*` of the model in the ball;
* `eq_uniform_limit`: the quantitative uniform convergence `eq:uniform-limit` of the errors
  to `‖\hat u_* - u_*‖`, and `local_tendstoUniformlyOn` its qualitative form;
* `eq_limit`: `lim_J E_J = ‖\hat u_* - u_*‖` and the two-sided bound `eq:limit`;
* `local_tendsto_zero_iff`: `E_J → 0` if and only if `\hat Φ(u_*) = u_*`;
* `thm_local`: the theorem as stated in the draft (conjunction of the parts).

`rem:known` (a known equilibrium) is `rem_known`: if `\hat Φ(u_*) = u_*`, then
`e_1(\hat Φ; u_*) = 0` and `E_J → 0` under the conditions of `ass:local` other than the last
one, which holds automatically. `rem_known_entry_needed` is an example for the last sentence
of the remark: without entry of the predicted states `E_J` need not tend to zero. The part
of the remark on `thm:late` is `LongTime.rem_known_late` (module `LongTime.Stat.Late`).

## Encoding and deviations from the draft

* Bounds on `E_J` are stated for each input (`rolloutError`, real-valued) and for the class
  (`supRolloutError`, `ℝ≥0∞`-valued). The limit of `E_J` is a limit in `ℝ≥0∞` towards
  `edist uhat ustar`; `E_J` is finite for `J ≥ J₀` but may be `⊤` before entry.
* `C.Nonempty` is a hypothesis of the statements about the limit of `E_J` only (the draft
  fixes a nonempty class); for an empty class `E_J = 0`.
* The parts about a fixed point are stated for an arbitrary fixed point `uhat` of the model
  in the ball (given as hypotheses), which avoids choosing it; existence and uniqueness is
  `local_existsUnique_fixedPoint`.
* `rem:known` takes the conditions of `ass:local` one by one (without the bound on
  `e_1(\hat Φ; u_*)`) and returns `LocalAssumption`. It is stated in a pseudometric space
  without completeness and without `C.Nonempty`: when `\hat Φ(u_*) = u_*`, the fixed point of
  the model in the ball is `u_*` and the limit follows from `eq:local` alone. The class of
  time maps of the remark does not appear: the statement is about one map with
  `\hat Φ(u_*) = u_*`.
* `prop:refined`: the draft's hypothesis `‖H(u) - H(u_*)‖ ≤ η ‖u - u_*‖` on the ball, with
  `H = \hat Φ - Φ_*`, needs a linear structure. It is used only through its consequence
  `e_1(\hat Φ; u) ≤ e_1(\hat Φ; u_*) + η ‖u - u_*‖` (triangle inequality), which is the
  hypothesis here. The statement is given for each input (`prop_refined_pointwise`, with the
  entry error and the true distance of that input) and for the class (`prop_refined`, as in
  the draft).
-/

open MeasureTheory Filter Topology Metric Function
open scoped ENNReal NNReal

namespace LongTime

variable {U : Type*}

/-! ### The bound `eq:local` and its monotonicity -/

section Bound

variable [PseudoMetricSpace U] {Φstar Φhat : U → U} {C : Set U} {ustar : U} {R : ℝ}
  {J₀ : ℕ} {δstar δhat : ℝ≥0}

/-- Under `ass:local` the target map moves its fixed point `u_*` by `0 ≤ (1 - δstar) * R`:
the displacement hypothesis of the lemmas on contractions of a ball, for the target map. -/
theorem LocalAssumption.true_error_le
    (h : LocalAssumption Φstar Φhat C ustar R J₀ δstar δhat) :
    dist (Φstar ustar) ustar ≤ (1 - δstar) * R := by
  rw [h.fixed, dist_self]
  exact mul_nonneg (sub_nonneg.2 (by exact_mod_cast h.δstar_lt_one.le)) h.R_pos.le

/-- Under `ass:local` the true states approach `u_*` at the rate `δstar ^ k` once they are in
the ball. -/
@[blueprint "claim:lt-local-true-rate"
  (statement := /-- Under \texttt{ass:local}, for $z\in\overline B_R(u_\ast)$ and $k\ge0$,
  $\|\Phi_\ast^k(z)-u_\ast\|_X\le\delta_\ast^k\|z-u_\ast\|_X$. -/)]
theorem LocalAssumption.dist_true_iterate_le
    (h : LocalAssumption Φstar Φhat C ustar R J₀ δstar δhat) {z : U}
    (hz : z ∈ closedBall ustar R) (k : ℕ) :
    dist (Φstar^[k] z) ustar ≤ (δstar : ℝ) ^ k * dist z ustar := by
  /-- The affine recursion of \texttt{lem:tm-ball-iterate} for $\Phi_\ast$, whose
  displacement of the centre is $\|\Phi_\ast(u_\ast)-u_\ast\|=0$. -/
  have hk := h.lip_true.dist_iterate_le h.true_error_le hz k
  rwa [h.fixed, dist_self, zero_mul, add_zero] at hk

/-- The rate `2 R \hat δ^{J - J₀} + R δ_*^{J - J₀}` of `eq:uniform-limit` tends to zero. -/
theorem LocalAssumption.tendsto_rate
    (h : LocalAssumption Φstar Φhat C ustar R J₀ δstar δhat) :
    Tendsto (fun J : ℕ => 2 * R * (δhat : ℝ) ^ (J - J₀) + R * (δstar : ℝ) ^ (J - J₀)) atTop
      (𝓝 0) := by
  have hδs : (δstar : ℝ) < 1 := by exact_mod_cast h.δstar_lt_one
  have hδh : (δhat : ℝ) < 1 := by exact_mod_cast h.δhat_lt_one
  have t1 : Tendsto (fun k : ℕ => (δstar : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _) hδs
  have t2 : Tendsto (fun k : ℕ => (δhat : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _) hδh
  have t := ((t2.const_mul (2 * R)).add (t1.const_mul R)).comp (tendsto_sub_atTop_nat J₀)
  simpa only [mul_zero, add_zero, Function.comp_def] using t

/-- The bound `eq:local` of `thm:local` for one input of the class. -/
@[blueprint "eq:lt-local-pointwise"
  (statement := /-- Under \texttt{ass:local}, for every $J\ge J_0$ and $u_0\in\mathcal C$,
  with $b=e_1(\widehat\Phi;u_\ast)$,
  \[
   \|u_J-u_\ast\|_X\le R\delta_\ast^{J-J_0},\qquad
   \|\widehat u_J-u_\ast\|_X\le\left(R-\frac{b}{1-\widehat\delta}\right)
   \widehat\delta^{J-J_0}+\frac{b}{1-\widehat\delta},
  \]
  and hence
  \[
   e_J(\widehat\Phi;u_0)\le R\delta_\ast^{J-J_0}
   +\left(R-\frac{b}{1-\widehat\delta}\right)\widehat\delta^{J-J_0}
   +\frac{b}{1-\widehat\delta}.
  \]
  -/)]
theorem eq_local_pointwise (h : LocalAssumption Φstar Φhat C ustar R J₀ δstar δhat) {J : ℕ}
    (hJ : J₀ ≤ J) {u : U} (hu : u ∈ C) :
    dist (Φstar^[J] u) ustar ≤ R * (δstar : ℝ) ^ (J - J₀) ∧
    dist (Φhat^[J] u) ustar ≤
      (R - dist (Φhat ustar) ustar / (1 - δhat)) * (δhat : ℝ) ^ (J - J₀) +
        dist (Φhat ustar) ustar / (1 - δhat) ∧
    rolloutError Φhat Φstar J u ≤
      localBound R δstar δhat (dist (Φhat ustar) ustar) (J - J₀) := by
  /-- Step 1. Write $b=e_1(\widehat\Phi;u_\ast)$. For $u\in\overline B_R(u_\ast)$,
  $\|\Phi_\ast(u)-u_\ast\|\le\delta_\ast\|u-u_\ast\|$ and
  $\|\widehat\Phi(u)-u_\ast\|\le\widehat\delta\|u-u_\ast\|+b$. Both maps preserve the ball
  since $\widehat\delta R+b\le R$. -/
  /-- Step 2. Iterating from step $J_0$ with $k=J-J_0$:
  $\|u_J-u_\ast\|\le R\delta_\ast^k$ and
  $\|\widehat u_J-u_\ast\|\le R\widehat\delta^k+b\sum_{i<k}\widehat\delta^i
  =(R-\frac{b}{1-\widehat\delta})\widehat\delta^k+\frac{b}{1-\widehat\delta}$. -/
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hJ
  rw [Nat.add_sub_cancel_left]
  have htrue : dist (Φstar^[J₀ + k] u) ustar ≤ R * (δstar : ℝ) ^ k := by
    rw [Nat.add_comm J₀ k, Function.iterate_add_apply]
    calc dist (Φstar^[k] (Φstar^[J₀] u)) ustar
        ≤ (δstar : ℝ) ^ k * dist (Φstar^[J₀] u) ustar :=
          h.dist_true_iterate_le (h.entry_true u hu) k
      _ ≤ (δstar : ℝ) ^ k * R := by
          gcongr
          exact mem_closedBall.1 (h.entry_true u hu)
      _ = R * (δstar : ℝ) ^ k := mul_comm _ _
  have hmodel : dist (Φhat^[J₀ + k] u) ustar ≤
      (R - dist (Φhat ustar) ustar / (1 - δhat)) * (δhat : ℝ) ^ k +
        dist (Φhat ustar) ustar / (1 - δhat) := by
    rw [Nat.add_comm J₀ k, Function.iterate_add_apply]
    exact h.lip_model.dist_iterate_le_of_lt_one h.δhat_lt_one h.error_le
      (h.entry_model u hu) k
  /-- Step 3. Add the two bounds (triangle inequality through $u_\ast$). -/
  refine ⟨htrue, hmodel, ?_⟩
  have htri := dist_triangle_right (Φhat^[J₀ + k] u) (Φstar^[J₀ + k] u) ustar
  unfold rolloutError localBound
  linarith

/-- The bound `eq:local` of `thm:local` for the class of inputs. -/
@[blueprint "eq:local"
  (statement := /-- Under \texttt{ass:local}, for every $J\ge J_0$,
  \[
  \begin{aligned}
   E_J[\widehat\Phi,\mathcal C]
   &\le R\delta_\ast^{J-J_0}
   +\left(R-\frac{e_1(\widehat\Phi;u_\ast)}{1-\widehat\delta}\right)
   \widehat\delta^{J-J_0}
   +\frac{e_1(\widehat\Phi;u_\ast)}{1-\widehat\delta}.
  \end{aligned}
  \]
  -/)]
theorem eq_local (h : LocalAssumption Φstar Φhat C ustar R J₀ δstar δhat) {J : ℕ}
    (hJ : J₀ ≤ J) :
    supRolloutError Φhat Φstar C J ≤
      ENNReal.ofReal (localBound R δstar δhat (dist (Φhat ustar) ustar) (J - J₀)) := by
  /-- Take the supremum over $u_0\in\mathcal C$ in the bound for one input. -/
  refine iSup₂_le fun u hu => ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (eq_local_pointwise h hJ hu).2.2

/-- The right-hand side of `eq:local` is nonincreasing in `J` and tends to the upper bound
`b / (1 - \hat δ)` of `eq:limit`. -/
@[blueprint "claim:lt-local-bound-antitone"
  (statement := /-- Under \texttt{ass:local} the right-hand side of the bound of
  \texttt{thm:local} is nonincreasing in $J$, and it tends to
  $e_1(\widehat\Phi;u_\ast)/(1-\widehat\delta)$ as $J\to\infty$. -/)]
theorem localBound_antitone (h : LocalAssumption Φstar Φhat C ustar R J₀ δstar δhat) :
    Antitone (localBound R δstar δhat (dist (Φhat ustar) ustar)) ∧
    Tendsto (localBound R δstar δhat (dist (Φhat ustar) ustar)) atTop
      (𝓝 (dist (Φhat ustar) ustar / (1 - δhat))) := by
  /-- Since $R\ge0$ and $R-b/(1-\widehat\delta)\ge0$ (by $b\le(1-\widehat\delta)R$), both
  terms containing powers of $\delta_\ast,\widehat\delta\in[0,1)$ are nonincreasing in $k$
  and tend to zero. -/
  have hδs : (δstar : ℝ) < 1 := by exact_mod_cast h.δstar_lt_one
  have hδh : (δhat : ℝ) < 1 := by exact_mod_cast h.δhat_lt_one
  have h1 : (0 : ℝ) < 1 - δhat := sub_pos.2 hδh
  have hc : 0 ≤ R - dist (Φhat ustar) ustar / (1 - δhat) := by
    rw [sub_nonneg, div_le_iff₀ h1]
    linarith [h.error_le]
  refine ⟨fun m n hmn => ?_, ?_⟩
  · have e1 : (δstar : ℝ) ^ n ≤ (δstar : ℝ) ^ m :=
      pow_le_pow_of_le_one (NNReal.coe_nonneg _) hδs.le hmn
    have e2 : (δhat : ℝ) ^ n ≤ (δhat : ℝ) ^ m :=
      pow_le_pow_of_le_one (NNReal.coe_nonneg _) hδh.le hmn
    have e3 := mul_le_mul_of_nonneg_left e1 h.R_pos.le
    have e4 := mul_le_mul_of_nonneg_left e2 hc
    unfold localBound
    linarith
  · have t1 : Tendsto (fun k : ℕ => (δstar : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _) hδs
    have t2 : Tendsto (fun k : ℕ => (δhat : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _) hδh
    have key : Tendsto (localBound R δstar δhat (dist (Φhat ustar) ustar)) atTop
        (𝓝 (R * 0 + (R - dist (Φhat ustar) ustar / (1 - δhat)) * 0 +
          dist (Φhat ustar) ustar / (1 - δhat))) :=
      ((t1.const_mul R).add (t2.const_mul _)).add_const _
    simpa only [mul_zero, add_zero, zero_add] using key

end Bound

/-! ### The fixed point of the model and the limit of the errors -/

section FixedPoint

variable [MetricSpace U] [CompleteSpace U] {Φstar Φhat : U → U} {C : Set U} {ustar : U}
  {R : ℝ} {J₀ : ℕ} {δstar δhat : ℝ≥0}

/-- Under `ass:local` the model has exactly one fixed point in the closed ball of radius `R`
about `u_*`. -/
@[blueprint "claim:lt-local-fixed-point"
  (statement := /-- Under \texttt{ass:local}, in the ball $\overline B_R(u_\ast)$ the map
  $\widehat\Phi$ has a unique fixed point $\widehat u_\ast$. -/)]
theorem local_existsUnique_fixedPoint
    (h : LocalAssumption Φstar Φhat C ustar R J₀ δstar δhat) :
    ∃! uhat, uhat ∈ closedBall ustar R ∧ IsFixedPt Φhat uhat := by
  /-- The ball is complete because $U_0$ is closed in $X$ (in Lean: the state space is
  complete and the ball is closed), and $\widehat\Phi$ maps it into itself with Lipschitz
  constant $\widehat\delta<1$. The contraction mapping theorem gives a unique fixed point
  (\texttt{lem:tm-ball-fixed-point}). -/
  exact h.lip_model.existsUnique_isFixedPt_mem_closedBall h.δhat_lt_one h.error_le

omit [CompleteSpace U] in
/-- The uniform bound `eq:uniform-limit` of the draft: the errors converge to the distance
between the two fixed points at a geometric rate, uniformly on the class. -/
@[blueprint "eq:uniform-limit"
  (statement := /-- Under \texttt{ass:local}, let $\widehat u_\ast$ be the fixed point of
  $\widehat\Phi$ in $\overline B_R(u_\ast)$. For every $J\ge J_0$,
  \[
   \sup_{u_0\in\mathcal C}
   \big|e_J(\widehat\Phi;u_0)-\|\widehat u_\ast-u_\ast\|_X\big|
   \le 2R\widehat\delta^{J-J_0}+R\delta_\ast^{J-J_0}.
  \]
  -/)]
theorem eq_uniform_limit (h : LocalAssumption Φstar Φhat C ustar R J₀ δstar δhat) {uhat : U}
    (huhat : uhat ∈ closedBall ustar R) (hfix : IsFixedPt Φhat uhat) {J : ℕ} (hJ : J₀ ≤ J)
    {u : U} (hu : u ∈ C) :
    |rolloutError Φhat Φstar J u - dist uhat ustar| ≤
      2 * R * (δhat : ℝ) ^ (J - J₀) + R * (δstar : ℝ) ^ (J - J₀) := by
  /-- Step 1. With $k=J-J_0$,
  $\|\widehat u_J-\widehat u_\ast\|\le\widehat\delta^k\|\widehat u_{J_0}-\widehat u_\ast\|
  \le2R\widehat\delta^k$, because $\widehat u_{J_0}$ and $\widehat u_\ast$ lie in the ball
  (\texttt{lem:tm-ball-rate}). -/
  /-- Step 2. The reverse triangle inequality gives
  $\big|\|\widehat u_J-u_J\|-\|\widehat u_\ast-u_\ast\|\big|
  \le\|\widehat u_J-\widehat u_\ast\|+\|u_J-u_\ast\|\le2R\widehat\delta^k+R\delta_\ast^k$. -/
  have h2 := (eq_local_pointwise h hJ hu).1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hJ
  rw [Nat.add_sub_cancel_left] at h2 ⊢
  have h1 : dist (Φhat^[J₀ + k] u) uhat ≤ (δhat : ℝ) ^ k * (2 * R) := by
    rw [Nat.add_comm J₀ k, Function.iterate_add_apply]
    exact (h.lip_model.dist_iterate_fixedPoint_le h.error_le huhat hfix
      (h.entry_model u hu) k).2
  have h3 := dist_dist_dist_le (Φhat^[J₀ + k] u) (Φstar^[J₀ + k] u) uhat ustar
  rw [Real.dist_eq] at h3
  unfold rolloutError
  linarith

omit [CompleteSpace U] in
/-- Uniform convergence on the class of the errors `e_J(\hat Φ; u₀)` to the distance between
the two fixed points (qualitative form of `eq:uniform-limit`). -/
@[blueprint "claim:lt-local-uniform"
  (statement := /-- Under \texttt{ass:local}, the errors $e_J(\widehat\Phi;u_0)$ converge
  uniformly on $\mathcal C$ to $\|\widehat u_\ast-u_\ast\|_X$ as $J\to\infty$. -/)]
theorem local_tendstoUniformlyOn (h : LocalAssumption Φstar Φhat C ustar R J₀ δstar δhat)
    {uhat : U} (huhat : uhat ∈ closedBall ustar R) (hfix : IsFixedPt Φhat uhat) :
    TendstoUniformlyOn (fun J u => rolloutError Φhat Φstar J u) (fun _ => dist uhat ustar)
      atTop C := by
  /-- The right-hand side of \texttt{eq:uniform-limit} does not depend on the input and tends
  to zero. -/
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h.tendsto_rate.eventually (gt_mem_nhds hε), eventually_ge_atTop J₀]
    with J hJε hJ u hu
  rw [dist_comm, Real.dist_eq]
  exact (eq_uniform_limit h huhat hfix hJ hu).trans_lt hJε

omit [CompleteSpace U] in
/-- `eq:limit` of the draft: the worst-case error converges to the distance between the two
fixed points, which is comparable to the one-step error at the true fixed point. -/
@[blueprint "eq:limit"
  (statement := /-- Under \texttt{ass:local}, with $\widehat u_\ast$ the fixed point of
  $\widehat\Phi$ in the ball,
  \begin{gather*}
   \lim_{J\to\infty} E_J[\widehat\Phi,\mathcal C]
   =\|\widehat u_\ast-u_\ast\|_X,\\
   \frac{e_1(\widehat\Phi;u_\ast)}{1+\widehat\delta}
   \le\|\widehat u_\ast-u_\ast\|_X
   \le\frac{e_1(\widehat\Phi;u_\ast)}{1-\widehat\delta}.
  \end{gather*}
  -/)]
theorem eq_limit (h : LocalAssumption Φstar Φhat C ustar R J₀ δstar δhat) (hC : C.Nonempty)
    {uhat : U} (huhat : uhat ∈ closedBall ustar R) (hfix : IsFixedPt Φhat uhat) :
    Tendsto (fun J => supRolloutError Φhat Φstar C J) atTop (𝓝 (edist uhat ustar)) ∧
    dist (Φhat ustar) ustar / (1 + δhat) ≤ dist uhat ustar ∧
    dist uhat ustar ≤ dist (Φhat ustar) ustar / (1 - δhat) := by
  /-- Step 1. Since $\mathcal C$ is nonempty, \texttt{eq:uniform-limit} gives
  $\big|E_J[\widehat\Phi,\mathcal C]-\|\widehat u_\ast-u_\ast\|\big|
  \le2R\widehat\delta^{J-J_0}+R\delta_\ast^{J-J_0}\to0$. -/
  /-- Step 2. $\widehat\Phi(\widehat u_\ast)=\widehat u_\ast$ gives
  $\big|b-\|\widehat u_\ast-u_\ast\|\big|
  \le\|\widehat\Phi(u_\ast)-\widehat\Phi(\widehat u_\ast)\|
  \le\widehat\delta\|\widehat u_\ast-u_\ast\|$ with $b=e_1(\widehat\Phi;u_\ast)$; rearrange
  (\texttt{lem:tm-ball-fixed-upper}, \texttt{lem:tm-ball-fixed-lower}). -/
  refine ⟨?_, h.lip_model.le_dist_fixedPoint huhat hfix,
    h.lip_model.dist_fixedPoint_le h.δhat_lt_one huhat hfix⟩
  have hr0 := h.tendsto_rate
  have hlow : Tendsto (fun J : ℕ => ENNReal.ofReal (dist uhat ustar -
      (2 * R * (δhat : ℝ) ^ (J - J₀) + R * (δstar : ℝ) ^ (J - J₀)))) atTop
      (𝓝 (edist uhat ustar)) := by
    have t := (tendsto_const_nhds (x := dist uhat ustar)).sub hr0
    rw [sub_zero] at t
    rw [edist_dist]
    exact (ENNReal.continuous_ofReal.tendsto _).comp t
  have hupp : Tendsto (fun J : ℕ => ENNReal.ofReal (dist uhat ustar +
      (2 * R * (δhat : ℝ) ^ (J - J₀) + R * (δstar : ℝ) ^ (J - J₀)))) atTop
      (𝓝 (edist uhat ustar)) := by
    have t := (tendsto_const_nhds (x := dist uhat ustar)).add hr0
    rw [add_zero] at t
    rw [edist_dist]
    exact (ENNReal.continuous_ofReal.tendsto _).comp t
  obtain ⟨u₀, hu₀⟩ := hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [eventually_ge_atTop J₀] with J hJ
    have habs := abs_le.1 (eq_uniform_limit h huhat hfix hJ hu₀)
    calc ENNReal.ofReal (dist uhat ustar -
          (2 * R * (δhat : ℝ) ^ (J - J₀) + R * (δstar : ℝ) ^ (J - J₀)))
        ≤ ENNReal.ofReal (rolloutError Φhat Φstar J u₀) :=
          ENNReal.ofReal_le_ofReal (by linarith [habs.1])
      _ = edist (Φhat^[J] u₀) (Φstar^[J] u₀) := (edist_dist _ _).symm
      _ ≤ supRolloutError Φhat Φstar C J :=
          le_iSup₂ (f := fun w (_ : w ∈ C) => edist (Φhat^[J] w) (Φstar^[J] w)) u₀ hu₀
  · filter_upwards [eventually_ge_atTop J₀] with J hJ
    refine iSup₂_le fun u hu => ?_
    have habs := abs_le.1 (eq_uniform_limit h huhat hfix hJ hu)
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    change rolloutError Φhat Φstar J u ≤ _
    linarith [habs.2]

/-- Last sentence of `thm:local`: the worst-case error tends to zero if and only if the model
fixes the true fixed point. -/
@[blueprint "claim:lt-local-zero-iff"
  (statement := /-- Under \texttt{ass:local},
  $E_J[\widehat\Phi,\mathcal C]\to0$ if and only if $\widehat\Phi(u_\ast)=u_\ast$. -/)]
theorem local_tendsto_zero_iff (h : LocalAssumption Φstar Φhat C ustar R J₀ δstar δhat)
    (hC : C.Nonempty) :
    Tendsto (fun J => supRolloutError Φhat Φstar C J) atTop (𝓝 0) ↔ Φhat ustar = ustar := by
  /-- The limit is $\|\widehat u_\ast-u_\ast\|$, which by \texttt{eq:limit} vanishes exactly
  when $b=e_1(\widehat\Phi;u_\ast)=0$. -/
  obtain ⟨uhat, ⟨huhat, hfix⟩, -⟩ := local_existsUnique_fixedPoint h
  obtain ⟨hlim, -, hupp⟩ := eq_limit h hC huhat hfix
  constructor
  · intro h0
    have he : uhat = ustar := edist_eq_zero.1 (tendsto_nhds_unique hlim h0)
    rw [← he]
    exact hfix
  · intro hfx
    rw [hfx, dist_self, zero_div] at hupp
    have he : uhat = ustar := dist_le_zero.1 hupp
    rwa [he, edist_self] at hlim

/-- `thm:local` of the draft (error near a stable fixed point). Under `ass:local` and for a
nonempty class `C`:

1. the bound `eq:local` holds for every `J ≥ J₀`;
2. its right-hand side is nonincreasing in `J`;
3. the model has a unique fixed point `uhat` in the closed ball;
4. the errors converge to `dist uhat ustar` uniformly on `C`, with the rate
   `eq:uniform-limit`;
5. `E_J → dist uhat ustar`, and `b / (1 + \hat δ) ≤ dist uhat ustar ≤ b / (1 - \hat δ)`
   with `b = e_1(\hat Φ; u_*)`;
6. `E_J → 0` if and only if `\hat Φ(u_*) = u_*`. -/
@[blueprint "thm:local"
  (statement := /-- Under \texttt{ass:local}, for every $J\ge J_0$,
  \[
  \begin{aligned}
   E_J[\widehat\Phi,\mathcal C]
   &\le R\delta_\ast^{J-J_0}
   +\left(R-\frac{e_1(\widehat\Phi;u_\ast)}{1-\widehat\delta}\right)
   \widehat\delta^{J-J_0}\\
   &\quad +\frac{e_1(\widehat\Phi;u_\ast)}{1-\widehat\delta}.
  \end{aligned}
  \]
  The right-hand side is nonincreasing in $J$.
  In the ball, $\widehat\Phi$ has a unique fixed point $\widehat u_\ast$.
  The errors $e_J(\widehat\Phi;u_0)$ converge uniformly on $\mathcal C$
  to $\|\widehat u_\ast-u_\ast\|_X$. In particular,
  \begin{gather*}
   \lim_{J\to\infty} E_J[\widehat\Phi,\mathcal C]
   =\|\widehat u_\ast-u_\ast\|_X,\\
   \frac{e_1(\widehat\Phi;u_\ast)}{1+\widehat\delta}
   \le\|\widehat u_\ast-u_\ast\|_X
   \le\frac{e_1(\widehat\Phi;u_\ast)}{1-\widehat\delta}.
  \end{gather*}
  Thus $E_J[\widehat\Phi,\mathcal C]\to0$ if and only if $\widehat\Phi(u_\ast)=u_\ast$. -/)]
theorem thm_local (h : LocalAssumption Φstar Φhat C ustar R J₀ δstar δhat) (hC : C.Nonempty) :
    (∀ J, J₀ ≤ J → supRolloutError Φhat Φstar C J ≤
      ENNReal.ofReal (localBound R δstar δhat (dist (Φhat ustar) ustar) (J - J₀))) ∧
    Antitone (localBound R δstar δhat (dist (Φhat ustar) ustar)) ∧
    ∃ uhat : U,
      (uhat ∈ closedBall ustar R ∧ IsFixedPt Φhat uhat ∧
        ∀ v ∈ closedBall ustar R, IsFixedPt Φhat v → v = uhat) ∧
      (∀ J, J₀ ≤ J → ∀ u ∈ C, |rolloutError Φhat Φstar J u - dist uhat ustar| ≤
        2 * R * (δhat : ℝ) ^ (J - J₀) + R * (δstar : ℝ) ^ (J - J₀)) ∧
      TendstoUniformlyOn (fun J u => rolloutError Φhat Φstar J u) (fun _ => dist uhat ustar)
        atTop C ∧
      Tendsto (fun J => supRolloutError Φhat Φstar C J) atTop (𝓝 (edist uhat ustar)) ∧
      dist (Φhat ustar) ustar / (1 + δhat) ≤ dist uhat ustar ∧
      dist uhat ustar ≤ dist (Φhat ustar) ustar / (1 - δhat) ∧
      (Tendsto (fun J => supRolloutError Φhat Φstar C J) atTop (𝓝 0) ↔
        Φhat ustar = ustar) := by
  /-- Assemble the parts: \texttt{eq:local}, \texttt{claim:lt-local-bound-antitone},
  \texttt{claim:lt-local-fixed-point}, \texttt{eq:uniform-limit},
  \texttt{claim:lt-local-uniform}, \texttt{eq:limit} and
  \texttt{claim:lt-local-zero-iff}. -/
  obtain ⟨uhat, ⟨huhat, hfix⟩, huniq⟩ := local_existsUnique_fixedPoint h
  have hlim := eq_limit h hC huhat hfix
  exact ⟨fun J hJ => eq_local h hJ, (localBound_antitone h).1, uhat,
    ⟨huhat, hfix, fun v hv hfv => huniq v ⟨hv, hfv⟩⟩,
    fun J hJ u hu => eq_uniform_limit h huhat hfix hJ hu,
    local_tendstoUniformlyOn h huhat hfix, hlim.1, hlim.2.1, hlim.2.2,
    local_tendsto_zero_iff h hC⟩

end FixedPoint

/-! ### A known equilibrium (`rem:known`) -/

section Known

variable [PseudoMetricSpace U] {Φstar Φhat : U → U} {C : Set U} {ustar : U} {R : ℝ}
  {J₀ : ℕ} {δstar δhat : ℝ≥0}

/-- `rem:known` of the draft (a known equilibrium), first part: if the learned map fixes the
true fixed point `u_*`, then `e_1(\hat Φ; u_*) = 0`, the last condition of `ass:local` holds
automatically, and under the remaining conditions of `ass:local` the worst-case error
`E_J` tends to zero, with the rate `R δ_*^{J - J₀} + R \hat δ^{J - J₀}`. -/
@[blueprint "rem:known"
  (title := /-- A known equilibrium -/)
  (statement := /-- If $u_\ast$ is known, we can restrict a class of time maps $\mathcal H$
  to $\{\Phi\in\mathcal H:\Phi(u_\ast)=u_\ast\}$. Then $e_1(\widehat\Phi;u_\ast)=0$. Under
  the remaining assumptions of \texttt{thm:local}, $E_J\to0$.
  Under those of \texttt{thm:late}, $L_J\to0$ for each fixed $n$, without a local mass
  condition (this part is \texttt{rem:known-late}).
  Preserving $u_\ast$ alone does not ensure entry.

  \emph{Formalization.} Let $\widehat\Phi(u_\ast)=u_\ast$ and assume the conditions of
  \texttt{ass:local} other than the last one: $\Phi_\ast(u_\ast)=u_\ast$, $R>0$,
  $\delta_\ast,\widehat\delta\in[0,1)$, entry of both trajectories into
  $\overline B_R(u_\ast)$ at step $J_0$ and the two Lipschitz bounds on the ball. Then
  $e_1(\widehat\Phi;u_\ast)=0$, \texttt{ass:local} holds, and for every $J\ge J_0$
  \[
   E_J[\widehat\Phi,\mathcal C]\le R\delta_\ast^{J-J_0}+R\widehat\delta^{J-J_0},
  \]
  so that $E_J[\widehat\Phi,\mathcal C]\to0$. The state space is a pseudometric space;
  neither completeness nor $\mathcal C\ne\varnothing$ is used, because the fixed point of
  $\widehat\Phi$ in the ball is $u_\ast$ itself. For the last sentence of the remark see
  the example \texttt{claim:lt-known-entry-needed}: without entry of the predicted states
  the conclusion fails. -/)]
theorem rem_known (hR : 0 < R) (hδstar : δstar < 1) (hδhat : δhat < 1)
    (hfix : Φstar ustar = ustar)
    (hentry_true : ∀ u ∈ C, Φstar^[J₀] u ∈ closedBall ustar R)
    (hentry_model : ∀ u ∈ C, Φhat^[J₀] u ∈ closedBall ustar R)
    (hlip_true : LipschitzOnWith δstar Φstar (closedBall ustar R))
    (hlip_model : LipschitzOnWith δhat Φhat (closedBall ustar R))
    (hknown : Φhat ustar = ustar) :
    rolloutError Φhat Φstar 1 ustar = 0 ∧
    LocalAssumption Φstar Φhat C ustar R J₀ δstar δhat ∧
    (∀ J, J₀ ≤ J → supRolloutError Φhat Φstar C J ≤
      ENNReal.ofReal (R * (δstar : ℝ) ^ (J - J₀) + R * (δhat : ℝ) ^ (J - J₀))) ∧
    Tendsto (fun J => supRolloutError Φhat Φstar C J) atTop (𝓝 0) := by
  /-- Step 1. Both maps fix $u_\ast$, so
  $e_1(\widehat\Phi;u_\ast)=\|\widehat\Phi(u_\ast)-\Phi_\ast(u_\ast)\|_X=0$. In particular
  $e_1(\widehat\Phi;u_\ast)\le(1-\widehat\delta)R$, which is the last condition of
  \texttt{ass:local}. -/
  have hb : dist (Φhat ustar) ustar = 0 := by rw [hknown, dist_self]
  have he : rolloutError Φhat Φstar 1 ustar = 0 := by
    simp [rolloutError, hknown, hfix]
  have h : LocalAssumption Φstar Φhat C ustar R J₀ δstar δhat :=
    { R_pos := hR
      δstar_lt_one := hδstar
      δhat_lt_one := hδhat
      fixed := hfix
      entry_true := hentry_true
      entry_model := hentry_model
      lip_true := hlip_true
      lip_model := hlip_model
      error_le := by
        rw [hb]
        exact mul_nonneg (sub_nonneg.2 (by exact_mod_cast hδhat.le)) hR.le }
  /-- Step 2. With $e_1(\widehat\Phi;u_\ast)=0$ the bound \texttt{eq:local} reads
  $E_J[\widehat\Phi,\mathcal C]\le R\delta_\ast^{J-J_0}+R\widehat\delta^{J-J_0}$ for
  $J\ge J_0$. -/
  have hbound : ∀ J, J₀ ≤ J → supRolloutError Φhat Φstar C J ≤
      ENNReal.ofReal (R * (δstar : ℝ) ^ (J - J₀) + R * (δhat : ℝ) ^ (J - J₀)) := by
    intro J hJ
    have hloc := eq_local h hJ
    rwa [hb, localBound, zero_div, sub_zero, add_zero] at hloc
  /-- Step 3. The right-hand side tends to zero because $\delta_\ast,\widehat\delta<1$;
  squeeze. -/
  refine ⟨he, h, hbound, ?_⟩
  have hrate : Tendsto (fun J : ℕ =>
      ENNReal.ofReal (2 * R * (δhat : ℝ) ^ (J - J₀) + R * (δstar : ℝ) ^ (J - J₀))) atTop
      (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h.tendsto_rate
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop J₀] with J hJ
  refine (hbound J hJ).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : 0 ≤ R * (δhat : ℝ) ^ (J - J₀) :=
    mul_nonneg hR.le (pow_nonneg (NNReal.coe_nonneg _) _)
  linarith

/-- Last sentence of `rem:known`: preserving `u_*` alone does not ensure entry. On `ℝ` with
`u_* = 0`, `R = 1`, `J₀ = 1` and `δ_* = \hat δ = 0` there are a target map and a model that
satisfy every hypothesis of `rem_known` except the entry of the predicted states, and whose
worst-case error equals `2` at every step `J ≥ 1`. -/
@[blueprint "claim:lt-known-entry-needed"
  (title := /-- Preserving the equilibrium does not ensure entry -/)
  (statement := /-- Preserving $u_\ast$ alone does not ensure entry: in \texttt{rem:known}
  the entry of the predicted states into $\overline B_R(u_\ast)$ cannot be dropped.

  \emph{Formalization.} An example on $U_0=\mathbb R$ with $u_\ast=0$, $R=1$, $J_0=1$ and
  $\delta_\ast=\widehat\delta=0$: let $\Phi_\ast\equiv0$, let $\widehat\Phi(u)=0$ for
  $|u|\le1$ and $\widehat\Phi(u)=u$ otherwise, and $\mathcal C=\{2\}$. Both maps fix $u_\ast$,
  the true state enters the ball at step $1$, both maps are $0$-Lipschitz on the ball, the
  predicted state stays at $2$, and $E_J[\widehat\Phi,\mathcal C]=2$ for every $J\ge1$. -/)]
theorem rem_known_entry_needed :
    ∃ (Φstar Φhat : ℝ → ℝ) (C : Set ℝ),
      Φstar 0 = 0 ∧ Φhat 0 = 0 ∧
      (∀ u ∈ C, Φstar^[1] u ∈ closedBall (0 : ℝ) 1) ∧
      LipschitzOnWith 0 Φstar (closedBall 0 1) ∧
      LipschitzOnWith 0 Φhat (closedBall 0 1) ∧
      ∀ J : ℕ, 1 ≤ J → supRolloutError Φhat Φstar C J = 2 := by
  /-- Step 1. $\Phi_\ast$ is constant, and $\widehat\Phi$ vanishes on
  $\overline B_1(0)=[-1,1]$: both fix $0$ and are $0$-Lipschitz on the ball, and
  $\Phi_\ast(2)=0$ lies in the ball. -/
  refine ⟨fun _ => 0, fun u => if |u| ≤ 1 then 0 else u, {2}, rfl, by simp, ?_, ?_, ?_, ?_⟩
  · intro u _
    simp
  · exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith
  · intro x hx y hy
    have hx' : |x| ≤ 1 := by simpa [Real.dist_eq] using hx
    have hy' : |y| ≤ 1 := by simpa [Real.dist_eq] using hy
    simp [hx', hy']
  · /-- Step 2. Since $|2|>1$, $\widehat\Phi(2)=2$, so $\widehat\Phi^J(2)=2$, while
    $\Phi_\ast^J(2)=0$ for $J\ge1$. Hence $E_J[\widehat\Phi,\{2\}]=|2-0|=2$. -/
    intro J hJ
    obtain ⟨J, rfl⟩ : ∃ J' : ℕ, J = J' + 1 := ⟨J - 1, by omega⟩
    have h2 : (fun u : ℝ => if |u| ≤ 1 then 0 else u)^[J + 1] 2 = 2 :=
      Function.iterate_fixed (f := fun u : ℝ => if |u| ≤ 1 then 0 else u) (by norm_num) (J + 1)
    rw [supRolloutError, iSup_singleton, h2, Function.iterate_succ_apply', edist_dist,
      Real.dist_eq]
    norm_num

end Known

/-! ### Dependence on the error at entry (`prop:refined`) -/

section Refined

variable [PseudoMetricSpace U] {Φstar Φhat : U → U} {C : Set U} {ustar : U} {R : ℝ}
  {J₀ : ℕ} {δstar δhat : ℝ≥0}

/-- `prop:refined` of the draft for one input: the error after `k` further steps is bounded
by the error at entry, the true distance to `u_*` at entry and the one-step error at
`u_*`. -/
@[blueprint "prop:lt-refined-pointwise"
  (statement := /-- Under \texttt{ass:local}, choose $\eta\ge0$ such that
  $e_1(\widehat\Phi;u)\le e_1(\widehat\Phi;u_\ast)+\eta\|u-u_\ast\|_X$ for
  $u\in\overline B_R(u_\ast)$. Then for every $u_0\in\mathcal C$ and every integer $k\ge0$,
  \[
   e_{J_0+k}(\widehat\Phi;u_0)\le
   \widehat\delta^k e_{J_0}(\widehat\Phi;u_0)
   +\eta\,\|u_{J_0}-u_\ast\|_X\sum_{i=0}^{k-1}\widehat\delta^{k-1-i}\delta_\ast^i
   +\frac{1-\widehat\delta^k}{1-\widehat\delta}e_1(\widehat\Phi;u_\ast).
  \]
  -/)]
theorem prop_refined_pointwise (h : LocalAssumption Φstar Φhat C ustar R J₀ δstar δhat)
    {η : ℝ≥0}
    (hη : ∀ u ∈ closedBall ustar R,
      dist (Φhat u) (Φstar u) ≤ dist (Φhat ustar) ustar + η * dist u ustar)
    (k : ℕ) {u : U} (hu : u ∈ C) :
    rolloutError Φhat Φstar (J₀ + k) u ≤
      (δhat : ℝ) ^ k * rolloutError Φhat Φstar J₀ u +
        η * dist (Φstar^[J₀] u) ustar *
          ∑ i ∈ Finset.range k, (δhat : ℝ) ^ (k - 1 - i) * (δstar : ℝ) ^ i +
        (1 - (δhat : ℝ) ^ k) / (1 - δhat) * dist (Φhat ustar) ustar := by
  /-- Step 1. For $u_0\in\mathcal C$ and $j\ge J_0$ both states lie in the ball. Adding and
  subtracting $\widehat\Phi(u_j)$ gives
  $e_{j+1}(\widehat\Phi;u_0)\le\widehat\delta\,e_j(\widehat\Phi;u_0)+e_1(\widehat\Phi;u_j)
  \le\widehat\delta\,e_j(\widehat\Phi;u_0)+\eta\|u_{J_0}-u_\ast\|\delta_\ast^{j-J_0}
  +e_1(\widehat\Phi;u_\ast)$. -/
  /-- Step 2. Iterate $k$ times (induction on $k$), using
  $\sum_{i<k+1}\widehat\delta^{k-i}\delta_\ast^i
  =\widehat\delta\sum_{i<k}\widehat\delta^{k-1-i}\delta_\ast^i+\delta_\ast^k$ and the
  geometric series $\sum_{i<k}\widehat\delta^i=(1-\widehat\delta^k)/(1-\widehat\delta)$. -/
  have hδh : (δhat : ℝ) < 1 := by exact_mod_cast h.δhat_lt_one
  have h1 : (0 : ℝ) < 1 - δhat := sub_pos.2 hδh
  induction k with
  | zero => simp
  | succ k ih =>
    have hmem_true : Φstar^[J₀ + k] u ∈ closedBall ustar R := by
      rw [Nat.add_comm J₀ k, Function.iterate_add_apply]
      exact (h.lip_true.mapsTo_closedBall h.true_error_le).iterate k (h.entry_true u hu)
    have hmem_model : Φhat^[J₀ + k] u ∈ closedBall ustar R := by
      rw [Nat.add_comm J₀ k, Function.iterate_add_apply]
      exact (h.lip_model.mapsTo_closedBall h.error_le).iterate k (h.entry_model u hu)
    have hlip : dist (Φhat (Φhat^[J₀ + k] u)) (Φhat (Φstar^[J₀ + k] u)) ≤
        δhat * dist (Φhat^[J₀ + k] u) (Φstar^[J₀ + k] u) :=
      h.lip_model.dist_le_mul _ hmem_model _ hmem_true
    have hone := hη _ hmem_true
    have hdist : dist (Φstar^[J₀ + k] u) ustar ≤
        (δstar : ℝ) ^ k * dist (Φstar^[J₀] u) ustar := by
      rw [Nat.add_comm J₀ k, Function.iterate_add_apply]
      exact h.dist_true_iterate_le (h.entry_true u hu) k
    have hstep : rolloutError Φhat Φstar (J₀ + (k + 1)) u ≤
        δhat * rolloutError Φhat Φstar (J₀ + k) u + dist (Φhat ustar) ustar +
          η * ((δstar : ℝ) ^ k * dist (Φstar^[J₀] u) ustar) := by
      unfold rolloutError
      rw [← Nat.add_assoc, Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hmul : (η : ℝ) * dist (Φstar^[J₀ + k] u) ustar ≤
          η * ((δstar : ℝ) ^ k * dist (Φstar^[J₀] u) ustar) := by gcongr
      linarith [dist_triangle (Φhat (Φhat^[J₀ + k] u)) (Φhat (Φstar^[J₀ + k] u))
        (Φstar (Φstar^[J₀ + k] u))]
    have hsum : ∑ i ∈ Finset.range (k + 1), (δhat : ℝ) ^ (k + 1 - 1 - i) * (δstar : ℝ) ^ i =
        δhat * ∑ i ∈ Finset.range k, (δhat : ℝ) ^ (k - 1 - i) * (δstar : ℝ) ^ i +
          (δstar : ℝ) ^ k := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : k + 1 - 1 - i = (k - 1 - i) + 1 := by
          have := Finset.mem_range.1 hi
          omega
        rw [hi', pow_succ]
        ring
      · simp
    have hgeom : (1 - (δhat : ℝ) ^ (k + 1)) / (1 - δhat) =
        δhat * ((1 - (δhat : ℝ) ^ k) / (1 - δhat)) + 1 := by
      field_simp
      ring
    have hih := mul_le_mul_of_nonneg_left ih (NNReal.coe_nonneg δhat)
    rw [hsum, hgeom]
    calc rolloutError Φhat Φstar (J₀ + (k + 1)) u
        ≤ δhat * ((δhat : ℝ) ^ k * rolloutError Φhat Φstar J₀ u +
            η * dist (Φstar^[J₀] u) ustar *
              ∑ i ∈ Finset.range k, (δhat : ℝ) ^ (k - 1 - i) * (δstar : ℝ) ^ i +
            (1 - (δhat : ℝ) ^ k) / (1 - δhat) * dist (Φhat ustar) ustar) +
          dist (Φhat ustar) ustar + η * ((δstar : ℝ) ^ k * dist (Φstar^[J₀] u) ustar) := by
          linarith
      _ = _ := by ring

/-- `prop:refined` of the draft: dependence of the worst-case error on the error at entry. -/
@[blueprint "prop:refined"
  (statement := /-- Write $H=\widehat\Phi-\Phi_\ast$. Under \texttt{ass:local}, choose
  $\eta\ge0$ such that
  $\|H(u)-H(u_\ast)\|_X\le\eta\|u-u_\ast\|_X$ for $u\in\overline B_R(u_\ast)$.
  Then for every integer $k\ge0$,
  \[
   E_{J_0+k}[\widehat\Phi,\mathcal C]\le
   \widehat\delta^k E_{J_0}[\widehat\Phi,\mathcal C]
   +\eta R_{\mathcal C}(J_0T)\sum_{i=0}^{k-1}\widehat\delta^{k-1-i}\delta_\ast^i
   +\frac{1-\widehat\delta^k}{1-\widehat\delta}e_1(\widehat\Phi;u_\ast).
  \]
  In Lean the hypothesis on $H$ is replaced by its consequence
  $e_1(\widehat\Phi;u)\le e_1(\widehat\Phi;u_\ast)+\eta\|u-u_\ast\|_X$ on the ball, which
  needs no linear structure. -/)]
theorem prop_refined (h : LocalAssumption Φstar Φhat C ustar R J₀ δstar δhat) {η : ℝ≥0}
    (hη : ∀ u ∈ closedBall ustar R,
      dist (Φhat u) (Φstar u) ≤ dist (Φhat ustar) ustar + η * dist u ustar)
    (k : ℕ) :
    supRolloutError Φhat Φstar C (J₀ + k) ≤
      (δhat : ℝ≥0∞) ^ k * supRolloutError Φhat Φstar C J₀ +
        η * trueRadius Φstar C ustar J₀ *
          ∑ i ∈ Finset.range k, (δhat : ℝ≥0∞) ^ (k - 1 - i) * (δstar : ℝ≥0∞) ^ i +
        ENNReal.ofReal ((1 - (δhat : ℝ) ^ k) / (1 - δhat) * dist (Φhat ustar) ustar) := by
  /-- Take suprema over $u_0\in\mathcal C$ in the bound for one input:
  $e_{J_0}(\widehat\Phi;u_0)\le E_{J_0}[\widehat\Phi,\mathcal C]$ and
  $\|u_{J_0}-u_\ast\|\le R_{\mathcal C}(J_0T)$. -/
  refine iSup₂_le fun u hu => ?_
  have hreal := prop_refined_pointwise h hη k hu
  have hδh : (δhat : ℝ) < 1 := by exact_mod_cast h.δhat_lt_one
  have hc : 0 ≤ (1 - (δhat : ℝ) ^ k) / (1 - δhat) * dist (Φhat ustar) ustar :=
    mul_nonneg (div_nonneg (sub_nonneg.2 (pow_le_one₀ (NNReal.coe_nonneg _) hδh.le))
      (sub_pos.2 hδh).le) dist_nonneg
  have hnn : nnDist (Φhat^[J₀ + k] u) (Φstar^[J₀ + k] u) ≤
      δhat ^ k * nnDist (Φhat^[J₀] u) (Φstar^[J₀] u) +
        η * nnDist (Φstar^[J₀] u) ustar *
          ∑ i ∈ Finset.range k, δhat ^ (k - 1 - i) * δstar ^ i +
        ((1 - (δhat : ℝ) ^ k) / (1 - δhat) * dist (Φhat ustar) ustar).toNNReal := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ hc]
    exact hreal
  calc edist (Φhat^[J₀ + k] u) (Φstar^[J₀ + k] u)
      = (nnDist (Φhat^[J₀ + k] u) (Φstar^[J₀ + k] u) : ℝ≥0∞) := eDist_nnDist _ _
    _ ≤ ((δhat ^ k * nnDist (Φhat^[J₀] u) (Φstar^[J₀] u) +
          η * nnDist (Φstar^[J₀] u) ustar *
            ∑ i ∈ Finset.range k, δhat ^ (k - 1 - i) * δstar ^ i +
          ((1 - (δhat : ℝ) ^ k) / (1 - δhat) * dist (Φhat ustar) ustar).toNNReal : ℝ≥0) :
          ℝ≥0∞) := ENNReal.coe_le_coe.2 hnn
    _ = (δhat : ℝ≥0∞) ^ k * edist (Φhat^[J₀] u) (Φstar^[J₀] u) +
          η * edist (Φstar^[J₀] u) ustar *
            ∑ i ∈ Finset.range k, (δhat : ℝ≥0∞) ^ (k - 1 - i) * (δstar : ℝ≥0∞) ^ i +
          ENNReal.ofReal ((1 - (δhat : ℝ) ^ k) / (1 - δhat) * dist (Φhat ustar) ustar) := by
        simp only [ENNReal.ofReal]
        push_cast
        rfl
    _ ≤ _ := by
        gcongr
        · exact le_iSup₂ (f := fun w (_ : w ∈ C) => edist (Φhat^[J₀] w) (Φstar^[J₀] w)) u hu
        · exact le_iSup₂ (f := fun w (_ : w ∈ C) => edist (Φstar^[J₀] w) ustar) u hu

end Refined

end LongTime
