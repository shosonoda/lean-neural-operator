import NeuralOperator.ToMathlib.BernoulliTail

/-!
# Counts of i.i.d. sample points in measurable sets

General lemmas (candidates for Mathlib) about the number of points of an i.i.d. sample that
fall into given measurable sets.

Let `P` be a probability measure on `U`, let `S : Fin n → U` be a point of the product space
with the product measure `Measure.pi fun _ => P` (an i.i.d. sample of size `n`), and for a
set `K ⊆ U` write `N_K(S) = ∑ i, 𝟙{S i ∈ K}` for the number of sample points in `K`; its
mean is `n P(K)`.

* `ProbabilityTheory.measureReal_pi_count_lt_half_le`: for a measurable set `K`,
  `P^n {N_K < n P(K) / 2} ≤ exp (-n P(K) / 8)` (the lower tail bound of
  `ProbabilityTheory.iIndepFun.measureReal_count_lt_half_le` for an i.i.d. sample).
* `ProbabilityTheory.exists_event_forall_count_ge_half`: a union bound over dyadic scales.
  For measurable sets `K j k` (`j : ℕ` a scale, `k` in a finite set `F`), of which those with
  `R j k` are retained, such that the mean count of a retained set at scale `j` is at least
  `2 ^ j * 8 L`: there is one event of probability at least `1 - |F| e^{-L} / (1 - e^{-L})`
  on which `N_{K j k} ≥ n P(K j k) / 2` for all retained sets at all scales simultaneously.

The count is the real-valued sum of indicator functions (no decidability hypotheses), and
probabilities are `Measure.real`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {U : Type*} [MeasurableSpace U]

/-- The number of sample points in a measurable set is a measurable function of the
sample. -/
theorem measurable_pi_count (n : ℕ) {K : Set U} (hK : MeasurableSet K) :
    Measurable fun S : Fin n → U => ∑ i, K.indicator (fun _ => (1 : ℝ)) (S i) :=
  Finset.measurable_fun_sum _ fun i _ =>
    (measurable_const.indicator hK).comp (measurable_pi_apply i)

/-- Lower tail of the number of points of an i.i.d. sample in a measurable set:
`P^n {N_K < n P(K) / 2} ≤ exp (-n P(K) / 8)`. -/
@[blueprint "lem:tm-sample-count-tail"
  (statement := /-- Let $u_1,\dots,u_n$ be i.i.d.\ with law $P$ and let $K$ be a measurable
  set. The count $N_K=\#\{i:u_i\in K\}$ is a sum of $n$ independent indicators with mean
  $\mu=nP(K)$, and
  \[
   \mathbb P\left\{N_K<\frac{\mu}{2}\right\}\le e^{-\frac{\mu}{8}} .
  \]
  -/)]
theorem measureReal_pi_count_lt_half_le (n : ℕ) (P : Measure U) [IsProbabilityMeasure P]
    {K : Set U} (hK : MeasurableSet K) :
    (Measure.pi fun _ : Fin n => P).real
        {S | ∑ i, K.indicator (fun _ => (1 : ℝ)) (S i) < n * P.real K / 2} ≤
      Real.exp (-(n * P.real K) / 8) := by
  /-- The coordinates of the product measure are independent, and each has law $P$; apply
  \texttt{lem:tm-bernoulli-lower-tail} to the events $\{u_i\in K\}$. -/
  have hX : iIndepFun (fun i (S : Fin n → U) => S i) (Measure.pi fun _ : Fin n => P) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hp : ∀ i : Fin n, (Measure.pi fun _ : Fin n => P).real
      ((fun S : Fin n → U => S i) ⁻¹' K) = P.real K := fun i =>
    (measurePreserving_eval (fun _ : Fin n => P) i).measureReal_preimage hK.nullMeasurableSet
  have h := iIndepFun.measureReal_count_lt_half_le hX (B := fun _ => K)
    (fun i => measurable_pi_apply i) (fun _ => hK) Finset.univ
  simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

/-- Union bound over dyadic scales for the counts of an i.i.d. sample. If the mean count of
every retained set `K j k` (`k ∈ F`, `R j k`) at scale `j` is at least `2 ^ j * 8 L`, there
is an event of probability at least `1 - |F| e^{-L} / (1 - e^{-L})` on which every retained
set contains at least half of its mean count. -/
@[blueprint "lem:tm-sample-count-dyadic"
  (statement := /-- Let $u_1,\dots,u_n$ be i.i.d.\ with law $P$. Let $F$ be a finite index
  set and let $K_{j,k}$ ($j\ge0$, $k\in F$) be measurable sets, some of which are
  \emph{retained} (a condition that does not depend on the sample). Let $L>0$ and suppose
  \[
   nP(K_{j,k})\ge 2^j\cdot 8L\qquad\text{for every retained }(j,k).
  \]
  If $|F|\,e^{-L}/(1-e^{-L})\le\zeta$, there is an event $A$ of the sample space with
  $\mathbb P(A)\ge1-\zeta$ on which, for every retained $(j,k)$,
  \[
   N_{K_{j,k}}=\#\{i:u_i\in K_{j,k}\}\ge\frac{nP(K_{j,k})}{2} .
  \]
  -/)]
theorem exists_event_forall_count_ge_half (n : ℕ) (P : Measure U) [IsProbabilityMeasure P]
    {κ : Type*} (F : Finset κ) (K : ℕ → κ → Set U) (hK : ∀ j k, MeasurableSet (K j k))
    (R : ℕ → κ → Prop) {L ζ : ℝ} (hL : 0 < L)
    (hmass : ∀ j, ∀ k ∈ F, R j k → 2 ^ j * (8 * L) ≤ n * P.real (K j k))
    (hζ : F.card * (Real.exp (-L) / (1 - Real.exp (-L))) ≤ ζ) :
    ∃ A : Set (Fin n → U), MeasurableSet A ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => P).real A ∧
      ∀ S ∈ A, ∀ j, ∀ k ∈ F, R j k →
        n * P.real (K j k) / 2 ≤ ∑ i, (K j k).indicator (fun _ => (1 : ℝ)) (S i) := by
  set q : ℝ := Real.exp (-L) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set Pn : Measure (Fin n → U) := Measure.pi fun _ : Fin n => P with hPn
  set Bad : ℕ → κ → Set (Fin n → U) := fun j k =>
    {S | R j k ∧ ∑ i, (K j k).indicator (fun _ => (1 : ℝ)) (S i) < n * P.real (K j k) / 2}
    with hBad
  have hBadm : ∀ j k, MeasurableSet (Bad j k) := fun j k =>
    (MeasurableSet.const _).inter
      (measurableSet_lt (measurable_pi_count n (hK j k)) measurable_const)
  /-- Step 1. For a retained set at scale $j$ the lower tail bound
  (\texttt{lem:tm-sample-count-tail}) gives
  $\mathbb P\{N_{K_{j,k}}<\mu_{j,k}/2\}\le e^{-\mu_{j,k}/8}\le(e^{-L})^{2^j}\le(e^{-L})^{j+1}$,
  since $2^j\ge j+1$. -/
  have hBadP : ∀ j, ∀ k ∈ F, Pn.real (Bad j k) ≤ q ^ (j + 1) := by
    intro j k hk
    by_cases hR : R j k
    · have hμ := hmass j k hk hR
      calc Pn.real (Bad j k)
          ≤ Pn.real {S | ∑ i, (K j k).indicator (fun _ => (1 : ℝ)) (S i) <
              n * P.real (K j k) / 2} := measureReal_mono fun S hS => hS.2
        _ ≤ Real.exp (-(n * P.real (K j k)) / 8) := measureReal_pi_count_lt_half_le n P (hK j k)
        _ ≤ Real.exp ((2 ^ j : ℕ) * (-L)) := by
            apply Real.exp_le_exp.2
            push_cast
            linarith
        _ = q ^ (2 ^ j) := by rw [Real.exp_natCast_mul]
        _ ≤ q ^ (j + 1) :=
            pow_le_pow_of_le_one hq0.le hq1.le (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    · have hempty : Bad j k = ∅ := by
        ext S
        simp [hBad, hR]
      rw [hempty, measureReal_empty]
      positivity
  /-- Step 2. Union bound over $k\in F$ at each scale: the failure probability at scale $j$
  is at most $|F|(e^{-L})^{j+1}$. -/
  set BadJ : ℕ → Set (Fin n → U) := fun j => ⋃ k ∈ F, Bad j k with hBadJ
  have hBadJm : ∀ j, MeasurableSet (BadJ j) := fun j =>
    Finset.measurableSet_biUnion F fun k _ => hBadm j k
  have hBadJP : ∀ j, Pn.real (BadJ j) ≤ F.card * q ^ (j + 1) := by
    intro j
    calc Pn.real (BadJ j) ≤ ∑ k ∈ F, Pn.real (Bad j k) := measureReal_biUnion_finset_le F _
      _ ≤ ∑ _k ∈ F, q ^ (j + 1) := Finset.sum_le_sum (hBadP j)
      _ = F.card * q ^ (j + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  /-- Step 3. Union bound over the scales: the total failure probability is at most
  $|F|\sum_{j\ge0}(e^{-L})^{j+1}=|F|e^{-L}/(1-e^{-L})\le\zeta$. The event $A$ is the
  complement of the union of the failure events. -/
  have hζ0 : 0 ≤ ζ :=
    le_trans (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hq0.le (sub_nonneg.2 hq1.le))) hζ
  have hunion : Pn.real (⋃ j, BadJ j) ≤ ζ := by
    have hsum : HasSum (fun j : ℕ => (F.card : ℝ) * q ^ (j + 1))
        (F.card * (q * (1 - q)⁻¹)) := by
      have := ((hasSum_geometric_of_lt_one hq0.le hq1).mul_left q).mul_left (F.card : ℝ)
      simpa only [pow_succ'] using this
    have h1 : Pn (⋃ j, BadJ j) ≤ ENNReal.ofReal ζ := by
      calc Pn (⋃ j, BadJ j) ≤ ∑' j, Pn (BadJ j) := measure_iUnion_le _
        _ ≤ ∑' j : ℕ, ENNReal.ofReal (F.card * q ^ (j + 1)) := by
            refine tsum_le_tsum fun j => ?_
            rw [← ENNReal.ofReal_toReal (measure_ne_top Pn (BadJ j))]
            exact ENNReal.ofReal_le_ofReal (hBadJP j)
        _ = ENNReal.ofReal (∑' j : ℕ, (F.card : ℝ) * q ^ (j + 1)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum.summable).symm
        _ ≤ ENNReal.ofReal ζ := by
            apply ENNReal.ofReal_le_ofReal
            rw [hsum.tsum_eq, ← div_eq_mul_inv]
            exact hζ
    exact ENNReal.toReal_le_of_le_ofReal hζ0 h1
  refine ⟨(⋃ j, BadJ j)ᶜ, (MeasurableSet.iUnion hBadJm).compl, ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub (MeasurableSet.iUnion hBadJm)]
    linarith
  · intro S hS j k hk hR
    by_contra hcon
    rw [not_le] at hcon
    exact hS (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨k, hk, hR, hcon⟩⟩)

end ProbabilityTheory
