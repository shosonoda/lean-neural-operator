import LongTime.Stat.LocalBound

/-!
# Support and transfer of one-step errors between input laws

Statement of `prop:transfer` of the draft, with proof: for two laws `Π`, `Π'` on a bounded
separable metric space, `supp Π' ⊆ supp Π` if and only if every sequence of nonnegative
`1`-Lipschitz functions that tends to `0` in `L²(Π)` tends to `0` in `L²(Π')`.

## Encoding and deviations from the draft

* **State space.** `U` is a separable pseudometric space whose σ-algebra contains the open
  sets (`[PseudoMetricSpace U] [SecondCountableTopology U] [MeasurableSpace U]
  [OpensMeasurableSpace U]`), bounded: `dist u v ≤ D` for an explicit `D`. No linear
  structure and no completeness are used.
* **Laws.** `P`, `P'` are finite measures (the draft: probability laws); nothing more is
  used.
* **Support.** `supp Π` is `MeasureTheory.Measure.support`: the points all of whose
  neighbourhoods have positive measure, which in a metric space is the draft's "every open
  ball about it has positive probability". The draft's remark that each law gives its
  support full measure is Mathlib's `MeasureTheory.Measure.support_mem_ae` (the space is
  hereditarily Lindelöf because it is second countable).
* **`L²` norms.** `‖h‖_{L²(Π)}` is `Real.sqrt (∫ u, h u ^ 2 ∂P)`, as in `lem_ball`. For a
  Lipschitz function on a bounded space and a finite measure the integrand is bounded and
  continuous, so no Bochner integral in the statement takes a junk value.
* **Each direction separately, with the hypotheses it uses.**
  `tendsto_sqrt_integral_sq_of_support_subset` is (i) ⟹ (ii) for sequences of real functions
  with a common Lipschitz bound `K` (any `K`, not only `1`) and without the sign condition
  `h_k ≥ 0`; it uses separability and boundedness.
  `support_subset_of_forall_ae_eq_zero` and `support_subset_of_transfer` are (ii) ⟹ (i);
  they use neither separability nor boundedness of the space, the measure `P` is arbitrary,
  and (ii) is needed only for one bounded function that vanishes `P`-almost everywhere (a
  constant sequence). The first one is stated with "`h = 0` `P`-almost everywhere", which
  has no integral under `P`. The second one assumes (ii) for uniformly bounded sequences
  only: on an unbounded space an unbounded `h_k` may lie outside `L²(P)`, where
  `Real.sqrt (∫ u, h k u ^ 2 ∂P)` is `0` in Lean, while for a bounded Lipschitz function
  and finite measures all integrals are the mathematical ones.
  `prop_transfer` is the equivalence as stated in the draft, and
  `prop_transfer_lipschitz` the equivalence with the stronger form of (ii).
* **Proof of (i) ⟹ (ii).** As in the draft: `lem:ball` gives pointwise convergence on
  `supp Π`, and dominated convergence under `Π'` concludes. The uniform bound of the `h_k`
  is obtained from their values at one point of `supp Π'` and the bound of the diameter
  (the draft averages over `U₀` under `Π`, which uses that `Π` is a probability law); if
  `supp Π'` is empty then `Π' = 0`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace LongTime

variable {U : Type*} [PseudoMetricSpace U] [MeasurableSpace U] [OpensMeasurableSpace U]

/-- (i) ⟹ (ii) of `prop:transfer`, for sequences with a common Lipschitz bound and without a
sign condition: if `supp P' ⊆ supp P`, then convergence to `0` in `L²(P)` implies
convergence to `0` in `L²(P')`. -/
@[blueprint "lem:lt-transfer-forward"
  (title := /-- Transfer of errors from an inclusion of supports -/)
  (statement := /-- Let $U_0$ be a bounded separable metric space and let $\Pi,\Pi'$ be
  finite Borel measures on $U_0$ with
  $\operatorname{supp}\Pi'\subseteq\operatorname{supp}\Pi$. Let $h_k:U_0\to\mathbb R$ be
  $K$-Lipschitz for all $k$, with one constant $K<\infty$ (no sign condition). Then
  $\|h_k\|_{L^2(\Pi)}\to0$ implies $\|h_k\|_{L^2(\Pi')}\to0$. -/)]
theorem tendsto_sqrt_integral_sq_of_support_subset [SecondCountableTopology U]
    {P P' : Measure U} [IsFiniteMeasure P] [IsFiniteMeasure P'] {D : ℝ}
    (hD : ∀ u v : U, dist u v ≤ D) (hsupp : P'.support ⊆ P.support) {K : ℝ≥0}
    {h : ℕ → U → ℝ} (hlip : ∀ k, LipschitzWith K (h k))
    (hP : Tendsto (fun k => Real.sqrt (∫ u, h k u ^ 2 ∂P)) atTop (𝓝 0)) :
    Tendsto (fun k => Real.sqrt (∫ u, h k u ^ 2 ∂P')) atTop (𝓝 0) := by
  /-- Step 0. If $\operatorname{supp}\Pi'$ is empty, then $\Pi'=0$ (the complement of the
  support is a null set in a separable metric space) and there is nothing to prove. Fix
  $u_0\in\operatorname{supp}\Pi'$. -/
  rcases P'.support.eq_empty_or_nonempty with hempty | ⟨u₀, hu₀⟩
  · have h0 : P' = 0 := Measure.support_eq_empty_iff.1 hempty
    simp [h0]
  have hmeas : ∀ k, Measurable (h k) := fun k => (hlip k).continuous.measurable
  have hbdd : ∀ k (u v : U), |h k u| ≤ |h k v| + K * D := by
    intro k u v
    have h1 : |h k u - h k v| ≤ K * dist u v := by
      simpa [Real.dist_eq] using (hlip k).dist_le_mul u v
    have h2 : (K : ℝ) * dist u v ≤ K * D := mul_le_mul_of_nonneg_left (hD u v) K.coe_nonneg
    have h3 : |h k u| - |h k v| ≤ |h k u - h k v| := abs_sub_abs_le_abs_sub _ _
    linarith
  have hint : ∀ k, Integrable (fun w => h k w ^ 2) P := by
    intro k
    refine Integrable.of_bound ((hmeas k).pow_const 2).aestronglyMeasurable
      ((|h k u₀| + K * D) ^ 2) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbdd k w u₀) 2
  /-- Step 1. At each $u\in\operatorname{supp}\Pi$ and for each $r>0$, \texttt{lem:ball}
  applied to $|h_k|$ with $\eta=K$ gives
  $|h_k(u)|\le Kr+\|h_k\|_{L^2(\Pi)}/\sqrt{\Pi(B_r(u))}$, where $\Pi(B_r(u))>0$. -/
  have hpt : ∀ k, ∀ u ∈ P.support, ∀ r : ℝ, 0 < r →
      |h k u| ≤ K * r + Real.sqrt (∫ w, h k w ^ 2 ∂P) / Real.sqrt (P.real (ball u r)) := by
    intro k u hu r hr
    have hpos : 0 < P (ball u r) :=
      (Measure.mem_support_iff_forall u).1 hu _ (ball_mem_nhds u hr)
    have hloc : ∀ w ∈ ball u r, |h k u| ≤ |h k w| + K * dist u w := by
      intro w _
      have h1 : |h k u - h k w| ≤ K * dist u w := by
        simpa [Real.dist_eq] using (hlip k).dist_le_mul u w
      have h3 : |h k u| - |h k w| ≤ |h k u - h k w| := abs_sub_abs_le_abs_sub _ _
      linarith
    have h1 := lem_ball (P := P) (h := fun w => |h k w|)
      (by simpa only [sq_abs] using hint k) K.coe_nonneg hloc hpos
    simpa only [sq_abs] using h1
  /-- Step 2. Hence $\limsup_k|h_k(u)|\le Kr$ for every $r>0$, so $h_k(u)\to0$ at each
  $u\in\operatorname{supp}\Pi$. -/
  have hlim : ∀ u ∈ P.support, Tendsto (fun k => h k u) atTop (𝓝 0) := by
    intro u hu
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hK1 : (0 : ℝ) < 2 * (K + 1) := by positivity
    have hr0 : 0 < ε / (2 * (K + 1)) := div_pos hε hK1
    have hKr : (K : ℝ) * (ε / (2 * (K + 1))) ≤ ε / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ hK1 two_pos]
      nlinarith [K.coe_nonneg]
    have hm : 0 < P (ball u (ε / (2 * (K + 1)))) :=
      (Measure.mem_support_iff_forall u).1 hu _ (ball_mem_nhds u hr0)
    have h1 : Tendsto (fun k => Real.sqrt (∫ w, h k w ^ 2 ∂P) /
        Real.sqrt (P.real (ball u (ε / (2 * (K + 1)))))) atTop (𝓝 0) := by
      simpa using hP.div_const (Real.sqrt (P.real (ball u (ε / (2 * (K + 1))))))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h1 (ε / 2) (half_pos hε)
    refine ⟨N, fun k hk => ?_⟩
    have h2 := hN k hk
    rw [Real.dist_eq, sub_zero] at h2 ⊢
    have h3 := hpt k u hu _ hr0
    have h4 := (le_abs_self _).trans_lt h2
    linarith
  /-- Step 3. The sequence $h_k(u_0)$ converges, so $|h_k(u_0)|\le M$ for all $k$, and
  $|h_k(u)|\le M+K\operatorname{diam}(U_0)$ for all $k$ and $u$. -/
  obtain ⟨M, hM⟩ := (hlim u₀ (hsupp hu₀)).abs.bddAbove_range
  have hM' : ∀ k, |h k u₀| ≤ M := fun k => hM (Set.mem_range_self k)
  /-- Step 4. $\Pi'$ gives its support full measure, so $h_k\to0$ $\Pi'$-almost everywhere.
  Dominated convergence gives $\int h_k^2\,d\Pi'\to0$, and the square root is
  continuous. -/
  have hsq : Tendsto (fun k => ∫ u, h k u ^ 2 ∂P') atTop (𝓝 0) := by
    have h1 := tendsto_integral_of_dominated_convergence (μ := P')
      (F := fun k u => h k u ^ 2) (f := fun _ => (0 : ℝ)) (fun _ => (M + K * D) ^ 2)
      (fun k => ((hmeas k).pow_const 2).aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hbdd k u u₀).trans (by linarith [hM' k])) 2)
      (by
        filter_upwards [Measure.support_mem_ae (μ := P')] with u hu
        simpa using (hlim u (hsupp hu)).pow 2)
    simpa using h1
  have h2 := (Real.continuous_sqrt.tendsto 0).comp hsq
  rwa [Real.sqrt_zero] at h2

/-- Core of (ii) ⟹ (i) of `prop:transfer`: if every bounded nonnegative `1`-Lipschitz function
that vanishes `P`-almost everywhere has zero mean square under `P'`, then `supp P' ⊆ supp P`.
Neither separability nor boundedness of the space is used, and `P` is an arbitrary
measure. -/
@[blueprint "lem:lt-transfer-bump"
  (title := /-- Inclusion of supports from one bump function -/)
  (statement := /-- Let $\Pi$ be a measure and $\Pi'$ a finite measure on the Borel sets of
  a metric space $U_0$. Suppose that every bounded nonnegative $1$-Lipschitz function $h$
  with $h=0$ $\Pi$-almost everywhere satisfies $\int h^2\,d\Pi'=0$. Then
  $\operatorname{supp}\Pi'\subseteq\operatorname{supp}\Pi$. -/)]
theorem support_subset_of_forall_ae_eq_zero {P P' : Measure U} [IsFiniteMeasure P']
    (H : ∀ (M : ℝ) (h : U → ℝ), (∀ u, 0 ≤ h u) → (∀ u, h u ≤ M) → LipschitzWith 1 h →
      (∀ᵐ u ∂P, h u = 0) → ∫ u, h u ^ 2 ∂P' = 0) :
    P'.support ⊆ P.support := by
  /-- Step 1. Suppose $u\in\operatorname{supp}\Pi'\setminus\operatorname{supp}\Pi$ and
  choose $r>0$ with $\Pi(B_r(u))=0$. -/
  intro u hu
  by_contra hnot
  obtain ⟨V, hV, hPV⟩ := Measure.notMem_support_iff_exists.1 hnot
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  have hPball : P (ball u r) = 0 := measure_mono_null hrV hPV
  /-- Step 2. The function $h(w)=(r-\|w-u\|_X)_+$ is nonnegative, $1$-Lipschitz and bounded
  by $r$, and it vanishes outside $B_r(u)$, hence $\Pi$-almost everywhere. -/
  have hnn : ∀ w : U, 0 ≤ max 0 (r - dist w u) := fun w => le_max_left _ _
  have hlip : LipschitzWith 1 (fun w : U => max 0 (r - dist w u)) := by
    have h1 : LipschitzWith 1 (fun w : U => r - dist w u) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, NNReal.coe_one, one_mul,
        show r - dist x u - (r - dist y u) = dist y u - dist x u by ring]
      rw [dist_comm x y]
      exact abs_dist_sub_le y x u
    exact h1.const_max 0
  have hP0 : ∀ᵐ w ∂P, max 0 (r - dist w u) = 0 := by
    have hae : ∀ᵐ w ∂P, w ∉ ball u r := measure_eq_zero_iff_ae_notMem.1 hPball
    filter_upwards [hae] with w hw
    have hle : r - dist w u ≤ 0 := by
      rw [mem_ball, not_lt] at hw
      linarith
    exact max_eq_left hle
  /-- Step 3. By hypothesis $\int h^2\,d\Pi'=0$, so $h=0$ $\Pi'$-almost everywhere. But
  $h\ge r/2>0$ on $B_{r/2}(u)$, a set of positive $\Pi'$-measure because
  $u\in\operatorname{supp}\Pi'$: a contradiction. -/
  have hle : ∀ w : U, max 0 (r - dist w u) ≤ r := fun w =>
    max_le hr.le (by linarith [dist_nonneg (x := w) (y := u)])
  have hP'0 := H r _ hnn hle hlip hP0
  have hint : Integrable (fun w : U => max 0 (r - dist w u) ^ 2) P' := by
    refine Integrable.of_bound (hlip.continuous.measurable.pow_const 2).aestronglyMeasurable
      (r ^ 2) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hnn w) (hle w) 2
  have hae : (fun w : U => max 0 (r - dist w u) ^ 2) =ᵐ[P'] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun w => sq_nonneg _) hint).1 hP'0
  have hpos : 0 < P' (ball u (r / 2)) :=
    (Measure.mem_support_iff_forall u).1 hu _ (ball_mem_nhds u (half_pos hr))
  have hzero : P' (ball u (r / 2)) = 0 := by
    refine measure_mono_null (fun w hw => ?_) (ae_iff.1 hae)
    have h1 : dist w u < r / 2 := mem_ball.1 hw
    have h2 : 0 < max 0 (r - dist w u) := lt_max_of_lt_right (by linarith)
    simpa using h2.ne'
  exact hpos.ne' hzero

/-- (ii) ⟹ (i) of `prop:transfer`: if convergence to `0` in `L²(P)` of uniformly bounded
sequences of nonnegative `1`-Lipschitz functions implies convergence to `0` in `L²(P')`, then
`supp P' ⊆ supp P`. Neither separability nor boundedness of the space is used. -/
@[blueprint "lem:lt-transfer-backward"
  (title := /-- Inclusion of supports from the transfer of errors -/)
  (statement := /-- Let $\Pi$ be a measure and $\Pi'$ a finite measure on the Borel sets of
  a metric space $U_0$. Suppose that for every uniformly bounded sequence of nonnegative
  $1$-Lipschitz functions $h_k$ on $U_0$, $\|h_k\|_{L^2(\Pi)}\to0$ implies
  $\|h_k\|_{L^2(\Pi')}\to0$. Then $\operatorname{supp}\Pi'\subseteq\operatorname{supp}\Pi$. -/)]
theorem support_subset_of_transfer {P P' : Measure U} [IsFiniteMeasure P']
    (H : ∀ (M : ℝ) (h : ℕ → U → ℝ), (∀ k u, 0 ≤ h k u) → (∀ k u, h k u ≤ M) →
      (∀ k, LipschitzWith 1 (h k)) →
      Tendsto (fun k => Real.sqrt (∫ u, h k u ^ 2 ∂P)) atTop (𝓝 0) →
      Tendsto (fun k => Real.sqrt (∫ u, h k u ^ 2 ∂P')) atTop (𝓝 0)) :
    P'.support ⊆ P.support := by
  /-- For a nonnegative $1$-Lipschitz $h\le M$ that vanishes $\Pi$-almost everywhere, the
  constant sequence $h_k=h$ has $\|h_k\|_{L^2(\Pi)}=0\to0$; the hypothesis gives
  $\|h\|_{L^2(\Pi')}=0$, that is $\int h^2\,d\Pi'=0$. Apply
  \texttt{lem:lt-transfer-bump}. -/
  refine support_subset_of_forall_ae_eq_zero fun M h hnn hM hlip h0 => ?_
  have hP0 : ∫ u, h u ^ 2 ∂P = 0 :=
    integral_eq_zero_of_ae (by filter_upwards [h0] with u hu; simp [hu])
  have h1 := H M (fun _ => h) (fun _ => hnn) (fun _ => hM) (fun _ => hlip) (by simp [hP0])
  have h2 : Real.sqrt (∫ u, h u ^ 2 ∂P') = 0 := tendsto_const_nhds_iff.1 h1
  exact (Real.sqrt_eq_zero (integral_nonneg fun u => sq_nonneg _)).1 h2

/-- `prop:transfer` of the draft (support and transfer of errors): for finite measures on a
bounded separable metric space, the inclusion of supports is equivalent to the transfer of
`L²` convergence to `0` for sequences of nonnegative `1`-Lipschitz functions. -/
@[blueprint "prop:transfer"
  (statement := /-- For probability laws $\Pi,\Pi'$ on $U_0$ (bounded and separable), the
  following conditions are equivalent.
  \begin{enumerate}
   \item[(i)] $\operatorname{supp}\Pi'\subseteq\operatorname{supp}\Pi$.
   \item[(ii)] For every sequence of nonnegative $1$-Lipschitz functions $h_k$ on $U_0$,
   $\|h_k\|_{L^2(\Pi)}\to0$ implies $\|h_k\|_{L^2(\Pi')}\to0$.
  \end{enumerate}
  In Lean $U_0$ is a bounded separable metric space and $\Pi,\Pi'$ are finite Borel
  measures. -/)]
theorem prop_transfer [SecondCountableTopology U] {P P' : Measure U} [IsFiniteMeasure P]
    [IsFiniteMeasure P'] {D : ℝ} (hD : ∀ u v : U, dist u v ≤ D) :
    P'.support ⊆ P.support ↔
      ∀ h : ℕ → U → ℝ, (∀ k u, 0 ≤ h k u) → (∀ k, LipschitzWith 1 (h k)) →
        Tendsto (fun k => Real.sqrt (∫ u, h k u ^ 2 ∂P)) atTop (𝓝 0) →
        Tendsto (fun k => Real.sqrt (∫ u, h k u ^ 2 ∂P')) atTop (𝓝 0) := by
  /-- (i) $\Rightarrow$ (ii) is \texttt{lem:lt-transfer-forward} with $K=1$ (the sign
  condition is not used); (ii) $\Rightarrow$ (i) is \texttt{lem:lt-transfer-backward}. -/
  exact ⟨fun hsupp h _ hlip hP => tendsto_sqrt_integral_sq_of_support_subset hD hsupp hlip hP,
    fun H => support_subset_of_transfer fun _ h hnn _ hlip hP => H h hnn hlip hP⟩

/-- `prop:transfer` with the stronger form of (ii): sequences of real functions with a common
Lipschitz bound, without a sign condition. -/
@[blueprint "lem:lt-transfer-lipschitz"
  (title := /-- Support and transfer of errors, for a common Lipschitz bound -/)
  (statement := /-- For finite Borel measures $\Pi,\Pi'$ on a bounded separable metric
  space $U_0$, the following conditions are equivalent.
  \begin{enumerate}
   \item[(i)] $\operatorname{supp}\Pi'\subseteq\operatorname{supp}\Pi$.
   \item[(ii')] For every $K<\infty$ and every sequence of $K$-Lipschitz functions
   $h_k:U_0\to\mathbb R$, $\|h_k\|_{L^2(\Pi)}\to0$ implies $\|h_k\|_{L^2(\Pi')}\to0$.
  \end{enumerate}
  -/)]
theorem prop_transfer_lipschitz [SecondCountableTopology U] {P P' : Measure U}
    [IsFiniteMeasure P] [IsFiniteMeasure P'] {D : ℝ} (hD : ∀ u v : U, dist u v ≤ D) :
    P'.support ⊆ P.support ↔
      ∀ (K : ℝ≥0) (h : ℕ → U → ℝ), (∀ k, LipschitzWith K (h k)) →
        Tendsto (fun k => Real.sqrt (∫ u, h k u ^ 2 ∂P)) atTop (𝓝 0) →
        Tendsto (fun k => Real.sqrt (∫ u, h k u ^ 2 ∂P')) atTop (𝓝 0) := by
  /-- (i) $\Rightarrow$ (ii') is \texttt{lem:lt-transfer-forward}; (ii') contains (ii) of
  \texttt{prop:transfer}, which implies (i). -/
  exact ⟨fun hsupp K h hlip hP => tendsto_sqrt_integral_sq_of_support_subset hD hsupp hlip hP,
    fun H => support_subset_of_transfer fun _ h _ _ hlip hP => H 1 h hlip hP⟩

end LongTime
