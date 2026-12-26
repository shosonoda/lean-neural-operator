import LongTime.Setting.Rollout

/-!
# Finite-time error propagation and entry into the neighbourhood

Statements of `prop:propagation` (with its two displays `eq:propagation`,
`eq:propagation-class`), `eq:finite`, `eq:entry` and `eq:entry-propagated` of the draft.

## Encoding and deviations from the draft

* The state space is a pseudometric space `U` and the maps are self-maps of `U`
  (see `LongTime/Setting/Rollout.lean`). Completeness is not used in this file.
* `Lip_{U₀}(\hat Φ^k)` (least Lipschitz constant of the `k`-th iterate) is replaced by an
  explicit bound: a sequence `K : ℕ → ℝ≥0` with `LipschitzWith (K k) Φhat^[k]` for `k < J`.
  The draft's statement is the case where `K k` is the least constant.
* The hypotheses `J ≥ 1` and `C ≠ ∅` of the draft are not needed (for `J = 0` both sides
  are `0`) and are dropped.
* The class versions are inequalities in `ℝ≥0∞` (`supRolloutError`, `trueRadius`). The
  product `0 * ⊤ = 0` of `ℝ≥0∞` is the draft's convention "omit terms with zero coefficient
  even if a supremum is infinite", and `0 ^ 0 = 1`.
* `eq:entry` needs `0 ≤ R` (the draft has `R > 0`): for `R < 0` the hypothesis can hold
  (`ENNReal.ofReal R = 0`) while the closed ball is empty.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace LongTime

variable {U : Type*} [PseudoMetricSpace U]

/-- Finite-time error propagation for one input (first display of `prop:propagation`). -/
@[blueprint "eq:propagation"
  (statement := /-- Let $\widehat\Phi:U_0\to U_0$ be Lipschitz. For $J\ge1$ and
  $u_0\in U_0$, with $u_j=\Phi_\ast^j(u_0)$,
  \[
   e_J(\widehat\Phi;u_0)
   \le \sum_{j=0}^{J-1}
   \operatorname{Lip}_{U_0}(\widehat\Phi^{J-1-j})\,e_1(\widehat\Phi;u_j).
  \]
  In Lean $\operatorname{Lip}_{U_0}(\widehat\Phi^{k})$ is replaced by any Lipschitz bound
  $K_k$ of $\widehat\Phi^k$, $k<J$. -/)]
theorem eq_propagation (Φstar Φhat : U → U) {J : ℕ} {K : ℕ → ℝ≥0}
    (hK : ∀ k < J, LipschitzWith (K k) Φhat^[k]) (u : U) :
    rolloutError Φhat Φstar J u ≤
      ∑ j ∈ Finset.range J, (K (J - 1 - j) : ℝ) * rolloutError Φhat Φstar 1 (Φstar^[j] u) := by
  /-- Step 1. Induction on $J$, for all inputs at once (this is the telescoping sum
  through $y_j=\widehat\Phi^{J-j}(u_j)$, $y_0=\widehat u_J$, $y_J=u_J$, with its first
  term split off). For $J=0$ both sides are zero. -/
  induction J generalizing u with
  | zero => simp [rolloutError]
  | succ J ih =>
    /-- Step 2. Insert $\widehat\Phi^{J}(\Phi_\ast(u_0))$:
    $\|\widehat\Phi^{J+1}(u_0)-\Phi_\ast^{J+1}(u_0)\|
    \le\|\widehat\Phi^{J}(\widehat\Phi(u_0))-\widehat\Phi^{J}(\Phi_\ast(u_0))\|
    +e_J(\widehat\Phi;u_1)$. -/
    have h1 : dist (Φhat^[J] (Φhat u)) (Φhat^[J] (Φstar u)) ≤
        (K J : ℝ) * dist (Φhat u) (Φstar u) := (hK J (Nat.lt_succ_self J)).dist_le_mul _ _
    have h2 := ih (fun k hk => hK k (Nat.lt_succ_of_lt hk)) (Φstar u)
    /-- Step 3. Bound the first term by the Lipschitz bound of $\widehat\Phi^{J}$ times
    $e_1(\widehat\Phi;u_0)=\|\widehat\Phi(u_0)-\Phi_\ast(u_0)\|$ and the second one by the
    induction hypothesis at the input $u_1=\Phi_\ast(u_0)$, whose true states are
    $u_{j+1}$. -/
    rw [Finset.sum_range_succ']
    have h3 : ∑ j ∈ Finset.range J,
        (K (J + 1 - 1 - (j + 1)) : ℝ) * rolloutError Φhat Φstar 1 (Φstar^[j + 1] u) =
        ∑ j ∈ Finset.range J,
          (K (J - 1 - j) : ℝ) * rolloutError Φhat Φstar 1 (Φstar^[j] (Φstar u)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show J + 1 - 1 - (j + 1) = J - 1 - j by omega, Function.iterate_succ_apply]
    rw [h3]
    simp only [rolloutError, Function.iterate_succ_apply, Function.iterate_zero, id_eq,
      Nat.add_sub_cancel, Nat.sub_zero] at h2 ⊢
    calc dist (Φhat^[J] (Φhat u)) (Φstar^[J] (Φstar u))
        ≤ dist (Φhat^[J] (Φhat u)) (Φhat^[J] (Φstar u)) +
          dist (Φhat^[J] (Φstar u)) (Φstar^[J] (Φstar u)) := dist_triangle _ _ _
      _ ≤ _ := by linarith

/-- Finite-time error propagation for a class of inputs (second display of
`prop:propagation`), in `ℝ≥0∞`. -/
@[blueprint "eq:propagation-class"
  (statement := /-- Let $\widehat\Phi:U_0\to U_0$ be Lipschitz and
  $\varnothing\ne\mathcal C\subseteq U_0$. For $J\ge1$,
  \[
   E_J[\widehat\Phi,\mathcal C]
   \le \sum_{j=0}^{J-1}
   \operatorname{Lip}_{U_0}(\widehat\Phi^{J-1-j})\,E_1[\widehat\Phi,\Phi_\ast^j(\mathcal C)].
  \]
  We use $0^0=1$ and omit terms with zero coefficient even if a supremum is infinite
  (in Lean: $0\cdot\infty=0$ in $[0,\infty]$). -/)]
theorem eq_propagation_class (Φstar Φhat : U → U) (C : Set U) {J : ℕ} {K : ℕ → ℝ≥0}
    (hK : ∀ k < J, LipschitzWith (K k) Φhat^[k]) :
    supRolloutError Φhat Φstar C J ≤
      ∑ j ∈ Finset.range J,
        (K (J - 1 - j) : ℝ≥0∞) * supRolloutError Φhat Φstar (Φstar^[j] '' C) 1 := by
  /-- Take the supremum over $u_0\in\mathcal C$ in \texttt{eq:propagation}: for
  $u_0\in\mathcal C$ the state $u_j$ lies in $\Phi_\ast^j(\mathcal C)$, so
  $e_1(\widehat\Phi;u_j)\le E_1[\widehat\Phi,\Phi_\ast^j(\mathcal C)]$. -/
  refine iSup₂_le fun u hu => ?_
  have h := eq_propagation Φstar Φhat hK u
  calc edist (Φhat^[J] u) (Φstar^[J] u)
      = ENNReal.ofReal (rolloutError Φhat Φstar J u) := edist_dist _ _
    _ ≤ ENNReal.ofReal (∑ j ∈ Finset.range J,
          (K (J - 1 - j) : ℝ) * rolloutError Φhat Φstar 1 (Φstar^[j] u)) :=
        ENNReal.ofReal_le_ofReal h
    _ = ∑ j ∈ Finset.range J,
          (K (J - 1 - j) : ℝ≥0∞) * edist (Φhat^[1] (Φstar^[j] u)) (Φstar^[1] (Φstar^[j] u)) := by
        rw [ENNReal.ofReal_sum_of_nonneg
          (f := fun j => (K (J - 1 - j) : ℝ) * rolloutError Φhat Φstar 1 (Φstar^[j] u))
          fun j _ => mul_nonneg (NNReal.coe_nonneg _) dist_nonneg]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, rolloutError,
          edist_dist]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun j _ => ?_
        gcongr
        exact le_iSup₂ (f := fun w (_ : w ∈ Φstar^[j] '' C) =>
          edist (Φhat^[1] w) (Φstar^[1] w)) (Φstar^[j] u) (Set.mem_image_of_mem _ hu)

/-- `prop:propagation` of the draft: finite-time error propagation, for one input and for a
class of inputs. -/
@[blueprint "prop:propagation"
  (statement := /-- Let $\widehat\Phi:U_0\to U_0$ be Lipschitz and
  $\varnothing\ne\mathcal C\subseteq U_0$. For $J\ge1$ and $u_0\in U_0$,
  \begin{align*}
   e_J(\widehat\Phi;u_0)
   &\le \sum_{j=0}^{J-1}
   \operatorname{Lip}_{U_0}(\widehat\Phi^{J-1-j})\,e_1(\widehat\Phi;u_j),\\
   E_J[\widehat\Phi,\mathcal C]
   &\le \sum_{j=0}^{J-1}
   \operatorname{Lip}_{U_0}(\widehat\Phi^{J-1-j})\,E_1[\widehat\Phi,\Phi_\ast^j(\mathcal C)].
  \end{align*}
  We use $0^0=1$ and omit terms with zero coefficient even if a supremum is infinite. -/)]
theorem prop_propagation (Φstar Φhat : U → U) (C : Set U) {J : ℕ} {K : ℕ → ℝ≥0}
    (hK : ∀ k < J, LipschitzWith (K k) Φhat^[k]) :
    (∀ u : U, rolloutError Φhat Φstar J u ≤
      ∑ j ∈ Finset.range J, (K (J - 1 - j) : ℝ) * rolloutError Φhat Φstar 1 (Φstar^[j] u)) ∧
    supRolloutError Φhat Φstar C J ≤
      ∑ j ∈ Finset.range J,
        (K (J - 1 - j) : ℝ≥0∞) * supRolloutError Φhat Φstar (Φstar^[j] '' C) 1 :=
  ⟨eq_propagation Φstar Φhat hK, eq_propagation_class Φstar Φhat C hK⟩

/-- `eq:finite` of the draft: error propagation with a global Lipschitz bound of the
predictor. -/
@[blueprint "eq:finite"
  (statement := /-- If $\operatorname{Lip}_{U_0}(\widehat\Phi)\le L_{\rm global}<\infty$, then
  for $J\ge1$ and $u_0\in U_0$,
  \[
   e_J(\widehat\Phi;u_0)
   \le\sum_{j=0}^{J-1}L_{\rm global}^{J-1-j}e_1(\widehat\Phi;u_j).
  \]
  We use $0^0=1$. -/)]
theorem eq_finite (Φstar Φhat : U → U) {L : ℝ≥0} (hL : LipschitzWith L Φhat) (J : ℕ) (u : U) :
    rolloutError Φhat Φstar J u ≤
      ∑ j ∈ Finset.range J, (L : ℝ) ^ (J - 1 - j) * rolloutError Φhat Φstar 1 (Φstar^[j] u) := by
  /-- $\operatorname{Lip}_{U_0}(\widehat\Phi^k)\le L_{\rm global}^k$ for $k\ge0$; apply
  \texttt{eq:propagation} with $K_k=L_{\rm global}^k$. -/
  have h := eq_propagation Φstar Φhat (J := J) (K := fun k => L ^ k)
    (fun k _ => hL.iterate k) u
  simpa only [NNReal.coe_pow] using h

/-- `eq:entry` of the draft: if the true radius and the worst-case error at step `J₀` add up
to at most `R`, then the true and the predicted states of every input of the class lie in
the closed ball of radius `R` about `u_*` at step `J₀` (the entry part of `ass:local`). -/
@[blueprint "eq:entry"
  (statement := /-- Let $R_{\mathcal C}(t)=\sup_{u_0\in\mathcal C}\|u(t;u_0)-u_\ast\|_X$.
  Both states lie in the ball $\overline B_R(u_\ast)$ at step $J_0$, for every
  $u_0\in\mathcal C$, if
  \[
   R_{\mathcal C}(J_0T)+E_{J_0}[\widehat\Phi,\mathcal C]\le R.
  \]
  -/)]
theorem eq_entry (Φstar Φhat : U → U) (C : Set U) (ustar : U) {R : ℝ} (hR : 0 ≤ R) (J₀ : ℕ)
    (h : trueRadius Φstar C ustar J₀ + supRolloutError Φhat Φstar C J₀ ≤ ENNReal.ofReal R) :
    (∀ u ∈ C, Φstar^[J₀] u ∈ closedBall ustar R) ∧
      (∀ u ∈ C, Φhat^[J₀] u ∈ closedBall ustar R) := by
  /-- For $u_0\in\mathcal C$, $\|u_{J_0}-u_\ast\|\le R_{\mathcal C}(J_0T)$ and, by the
  triangle inequality,
  $\|\widehat u_{J_0}-u_\ast\|\le e_{J_0}(\widehat\Phi;u_0)+\|u_{J_0}-u_\ast\|
  \le E_{J_0}[\widehat\Phi,\mathcal C]+R_{\mathcal C}(J_0T)$. -/
  have htrue : ∀ u ∈ C, edist (Φstar^[J₀] u) ustar ≤ trueRadius Φstar C ustar J₀ :=
    fun u hu => le_iSup₂ (f := fun w (_ : w ∈ C) => edist (Φstar^[J₀] w) ustar) u hu
  have herr : ∀ u ∈ C, edist (Φhat^[J₀] u) (Φstar^[J₀] u) ≤ supRolloutError Φhat Φstar C J₀ :=
    fun u hu => le_iSup₂ (f := fun w (_ : w ∈ C) => edist (Φhat^[J₀] w) (Φstar^[J₀] w)) u hu
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · rw [mem_closedBall, ← edist_le_ofReal hR]
    exact ((htrue u hu).trans le_self_add).trans h
  · rw [mem_closedBall, ← edist_le_ofReal hR]
    calc edist (Φhat^[J₀] u) ustar
        ≤ edist (Φhat^[J₀] u) (Φstar^[J₀] u) + edist (Φstar^[J₀] u) ustar :=
          edist_triangle _ _ _
      _ ≤ supRolloutError Φhat Φstar C J₀ + trueRadius Φstar C ustar J₀ :=
          add_le_add (herr u hu) (htrue u hu)
      _ = trueRadius Φstar C ustar J₀ + supRolloutError Φhat Φstar C J₀ := add_comm _ _
      _ ≤ ENNReal.ofReal R := h

/-- `eq:entry-propagated` of the draft: a sufficient condition for `eq:entry` in terms of
one-step errors along the true trajectories. -/
@[blueprint "eq:entry-propagated"
  (statement := /-- If $\operatorname{Lip}_{U_0}(\widehat\Phi)\le L_{\rm global}<\infty$, then
  \[
   R_{\mathcal C}(J_0T)+
   \sum_{j=0}^{J_0-1}L_{\rm global}^{J_0-1-j}
   E_1[\widehat\Phi,\Phi_\ast^j(\mathcal C)]\le R
  \]
  implies $R_{\mathcal C}(J_0T)+E_{J_0}[\widehat\Phi,\mathcal C]\le R$. For $J_0=0$ the
  empty sum is zero and the condition reduces to
  $\mathcal C\subseteq\overline B_R(u_\ast)$. -/)]
theorem eq_entry_propagated (Φstar Φhat : U → U) (C : Set U) (ustar : U) {R : ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L Φhat) (J₀ : ℕ)
    (h : trueRadius Φstar C ustar J₀ +
        ∑ j ∈ Finset.range J₀,
          (L : ℝ≥0∞) ^ (J₀ - 1 - j) * supRolloutError Φhat Φstar (Φstar^[j] '' C) 1 ≤
      ENNReal.ofReal R) :
    trueRadius Φstar C ustar J₀ + supRolloutError Φhat Φstar C J₀ ≤ ENNReal.ofReal R := by
  /-- Apply \texttt{eq:propagation-class} with
  $\operatorname{Lip}_{U_0}(\widehat\Phi^k)\le L_{\rm global}^k$ to bound
  $E_{J_0}[\widehat\Phi,\mathcal C]$ by the sum. -/
  have hprop := eq_propagation_class Φstar Φhat C (J := J₀) (K := fun k => L ^ k)
    (fun k _ => hL.iterate k)
  simp only [ENNReal.coe_pow] at hprop
  exact (add_le_add_right hprop _).trans h

end LongTime
