import LongTime.Setting.Dyadic
import LongTime.Setting.Rollout
import NeuralOperator.ToMathlib.BernoulliTail

/-!
# A finite-sample bound for squared errors from uniform covers

Statements and proofs of `thm:dyadic`, `eq:penalty` and `eq:sample` of the draft: a one-sided
bound of the population mean of `g²` by its empirical mean, uniformly over a class of bounded
functions that has finite nets in the uniform norm at the dyadic scales `r_k = B 2^{-k}`.

## Main statements

* `LongTime.thm_dyadic` (`thm:dyadic`): with probability at least `1 - ζ`, for every `g` of
  the class, `Π g² ≤ 16 c₀ Π^{(n)} g² + (3 c₀ / n) ∑_{k ≥ 1} r_k² D_k`.
* `LongTime.eq_penalty` (`eq:penalty`): if `0 ≤ H_k ≤ A₀ + A₁ / r_k` then the series is
  summable and
  `(3 c₀ / n) ∑_{k ≥ 1} r_k² D_k ≤ (c₀ / n) [B² (A₀ + (4 / 3) log 2 + log (1 / ζ)) + 3 B A₁]`.
* `LongTime.thm_dyadic_penalty`: the two combined, for nets with
  `log |net k| ≤ A₀ + A₁ / r_k`.
* `LongTime.eq_sample_explicit`, `LongTime.eq_sample` (`eq:sample`): for a family of maps
  with a fixed target, covered in this way through its one-step errors, the one-step
  population risk of every member is at most `16 c₀ \hat L_n + (c₀ / n) [...]`, hence at most
  `C (\hat L_n + (1 + log (1 / ζ)) / n)` with `C = sampleConst B A₀ A₁`.
* `LongTime.thm_dyadic_stratified`, `LongTime.dyadic_stratified_truncated`: the bound for
  independent inputs with prescribed laws `P_i` (the draft's remark on stratified samples),
  and its form with a finite sum and a remainder, which needs no summability.

## Encoding and deviations from the draft

* **Sample space and event.** As in `LongTime.thm_direct`: the inputs are a point
  `S : Fin n → U` of the product space with the product measure, and "with probability at
  least `1 - ζ`, simultaneously for every `g`" is a measurable event `A` with
  `1 - ζ ≤ P(A)` such that the bound holds for every `S ∈ A` and every `g` of the class.
  The class may be uncountable: the event is built from the countably many elements of the
  nets and from the common set only.
* **Common set.** The draft's "common measurable set of `Π`-probability one" is a measurable
  set `V` with `P Vᶜ = 0`; the envelope and the nets are required on `V` only (`V = univ` is
  allowed).
* **Nets.** A net at the scale `k ≥ 1` is a `Finset` of functions; "`r_k / 4`-net in the
  uniform norm on the common set" is `∀ g ∈ 𝓗, ∃ f ∈ net k, ∀ u ∈ V, |g u - f u| ≤ r_k / 4`.
  `thm_dyadic` assumes `net k ⊆ 𝓗` as the draft does; the proof only uses that the elements
  of the nets are measurable, and `thm_dyadic_stratified` is stated in that generality.
* **Summability.** `∑_{k ≥ 1} r_k² D_k` is a `tsum`; `thm_dyadic` assumes that the series is
  summable (otherwise the draft's right-hand side is `+∞` and the Lean value would be `0`).
  `eq_penalty` proves summability under `0 ≤ H_k ≤ A₀ + A₁ / r_k`;
  `dyadic_stratified_truncated` needs no summability.
* **Hypotheses.** `n ≥ 1` is needed (the draft divides by `n`; for `n = 0` the Lean
  right-hand side would be `0`). The draft's `B > 0`, `ζ < 1`, "nonempty class" and
  `A₀, A₁ ≥ 0` are not used and are not assumed; only `ζ > 0` is. `eq_sample` assumes
  `ζ ≤ 1` so that `log (1 / ζ) ≥ 0`. The scales start at `k = 1` as in the draft: the level
  `r_0 = B` is not needed because `g ≤ B`, and the union bound over `k ≥ 1` costs exactly
  `∑_{k ≥ 1} ζ 2^{-k} = ζ`.
* **Proof.** The draft integrates the layer-cake formula
  `Π g² = ∫₀ᴮ 2 t Π(g ≥ t) dt ≤ 3 ∑_{k ≥ 1} r_k² Π(g ≥ r_k)`. Here the same inequality is
  obtained by integrating the pointwise bound
  `x² ≤ 3 ∑_{k=1}^K r_k² 𝟙{x ≥ r_k} + r_K²` (`0 ≤ x ≤ B`), and the empirical side uses
  `3 ∑_{k=1}^K r_k² 𝟙{x ≥ r_k / 2} ≤ 16 x²` (`x ≥ 0`). The constants `16 c₀` and `3 c₀` are
  those of the draft.
* **`eq:sample`.** The model class is a family `Φ θ : U → U` indexed by a set `M` of
  parameters (a class of maps is the case `Φ = id`), and the class of functions is
  `{u ↦ dist (Φ θ u) (Φ_* u) | θ ∈ M}` (the one-step errors `e_1(Φ; ·)`). Measurability is
  assumed for the error functions; it follows from measurability of the maps when `U` is
  second countable. A net with `dist (Φ θ u) (Φ ϑ u) ≤ r_k / 4` on `V` satisfies the covering
  hypothesis, since
  `|dist (Φ θ u) (Φ_* u) - dist (Φ ϑ u) (Φ_* u)| ≤ dist (Φ θ u) (Φ ϑ u)`. The conclusion
  holds for every member of the class on one event, so it holds for any fit in the class,
  however it depends on the sample.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LongTime

variable {U : Type*}

/-! ### Dyadic scales -/

theorem c₀_pos : 0 < c₀ := by
  have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  exact inv_pos.2 (by linarith)

theorem dyadicScale_zero (B : ℝ) : dyadicScale B 0 = B := by simp [dyadicScale]

theorem dyadicScale_succ (B : ℝ) (k : ℕ) : dyadicScale B (k + 1) = dyadicScale B k / 2 := by
  rw [dyadicScale, dyadicScale, pow_succ, div_div]

theorem dyadicScale_nonneg {B : ℝ} (hB : 0 ≤ B) (k : ℕ) : 0 ≤ dyadicScale B k :=
  div_nonneg hB (by positivity)

theorem dyadicScale_eq_mul (B : ℝ) (k : ℕ) : dyadicScale B k = B * (1 / 2) ^ k := by
  rw [dyadicScale, one_div, inv_pow, div_eq_mul_inv]

theorem tendsto_dyadicScale_sq (B : ℝ) :
    Tendsto (fun K : ℕ => dyadicScale B K ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun K : ℕ => (1 / 2 : ℝ) ^ K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 := (h.const_mul B).pow 2
  simpa [dyadicScale_eq_mul] using h2

/-! ### Two pointwise inequalities -/

/-- Pointwise form of the layer-cake bound: for `0 ≤ x ≤ B` and every `K`,
`x² ≤ 3 ∑_{k=1}^K r_k² 𝟙{x ≥ r_k} + r_K²`. -/
@[blueprint "lem:lt-dyadic-layer"
  (statement := /-- Let $r_k=B2^{-k}$ and $0\le x\le B$. For every integer $K\ge0$,
  \[
   x^2\le3\sum_{k=1}^{K}r_k^2\,\mathbf 1\{x\ge r_k\}+r_K^2 .
  \]
  Integrating in $x=g(u)$ gives the layer-cake bound
  $\Pi g^2\le3\sum_{k=1}^K r_k^2\,\Pi(g\ge r_k)+r_K^2$. -/)]
theorem sq_le_dyadic_sum {B x : ℝ} (hx0 : 0 ≤ x) (hxB : x ≤ B) (K : ℕ) :
    x ^ 2 ≤ 3 * ∑ k ∈ Finset.range K, dyadicScale B (k + 1) ^ 2 *
        (Ici (dyadicScale B (k + 1))).indicator (fun _ => (1 : ℝ)) x +
      dyadicScale B K ^ 2 := by
  /-- Induction on $K$. For $K=0$ the claim is $x^2\le B^2$. For the step use
  $r_K^2=4r_{K+1}^2$: if $x\ge r_{K+1}$ the new term $3r_{K+1}^2$ and the new remainder
  $r_{K+1}^2$ add up to the old remainder $r_K^2$; if $x<r_{K+1}$ then $x^2\le r_{K+1}^2$
  and the sum is nonnegative. -/
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, dyadicScale_zero]
    exact pow_le_pow_left₀ hx0 hxB 2
  | succ K ih =>
    have hs : 0 ≤ ∑ k ∈ Finset.range K, dyadicScale B (k + 1) ^ 2 *
        (Ici (dyadicScale B (k + 1))).indicator (fun _ => (1 : ℝ)) x :=
      Finset.sum_nonneg fun k _ =>
        mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _)
    have h4 : dyadicScale B K ^ 2 = 4 * dyadicScale B (K + 1) ^ 2 := by
      rw [dyadicScale_succ]; ring
    rw [Finset.sum_range_succ]
    by_cases h : dyadicScale B (K + 1) ≤ x
    · rw [indicator_of_mem (mem_Ici.2 h)]
      linarith
    · rw [indicator_of_notMem (by simpa using h)]
      have hlt : x < dyadicScale B (K + 1) := not_le.1 h
      have : x ^ 2 ≤ dyadicScale B (K + 1) ^ 2 := pow_le_pow_left₀ hx0 hlt.le 2
      linarith

/-- Auxiliary form of `dyadic_sum_half_le` that is stable under induction on `K`. -/
theorem dyadic_sum_half_le_max {B x : ℝ} (hB : 0 ≤ B) (hx0 : 0 ≤ x) (K : ℕ) :
    3 * ∑ k ∈ Finset.range K, dyadicScale B (k + 1) ^ 2 *
        (Ici (dyadicScale B (k + 1) / 2)).indicator (fun _ => (1 : ℝ)) x +
      dyadicScale B K ^ 2 ≤ max (16 * x ^ 2) (dyadicScale B K ^ 2) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h4 : dyadicScale B K ^ 2 = 4 * dyadicScale B (K + 1) ^ 2 := by
      rw [dyadicScale_succ]; ring
    have hr : 0 ≤ dyadicScale B (K + 1) := dyadicScale_nonneg hB _
    rw [Finset.sum_range_succ]
    by_cases h : dyadicScale B (K + 1) / 2 ≤ x
    · rw [indicator_of_mem (mem_Ici.2 h)]
      have h1 : dyadicScale B (K + 1) ^ 2 ≤ (2 * x) ^ 2 :=
        pow_le_pow_left₀ hr (by linarith) 2
      have h2 : max (16 * x ^ 2) (dyadicScale B K ^ 2) = 16 * x ^ 2 :=
        max_eq_left (by rw [h4]; nlinarith)
      rw [h2] at ih
      exact le_max_of_le_left (by linarith)
    · rw [indicator_of_notMem (by simpa using h)]
      have hlt : x < dyadicScale B (K + 1) / 2 := not_le.1 h
      have h1 : (2 * x) ^ 2 ≤ dyadicScale B (K + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2 : max (16 * x ^ 2) (dyadicScale B K ^ 2) = dyadicScale B K ^ 2 :=
        max_eq_right (by rw [h4]; nlinarith)
      rw [h2] at ih
      exact le_max_of_le_right (by linarith)

/-- The sum over the dyadic levels below `2 x`: for `x ≥ 0` and every `K`,
`3 ∑_{k=1}^K r_k² 𝟙{x ≥ r_k / 2} ≤ 16 x²`. -/
@[blueprint "lem:lt-dyadic-level-sum"
  (statement := /-- Let $r_k=B2^{-k}$ with $B\ge0$ and let $x\ge0$. For every integer
  $K\ge0$,
  \[
   3\sum_{k=1}^{K}r_k^2\,\mathbf 1\{x\ge r_k/2\}\le16x^2 .
  \]
  (For $x>0$ and $k_0$ the first index with $r_{k_0}\le2x$, the full series equals
  $4r_{k_0}^2/3\le16x^2/3$; the sum is zero for $x=0$ and $B>0$.) -/)]
theorem dyadic_sum_half_le {B x : ℝ} (hB : 0 ≤ B) (hx0 : 0 ≤ x) (K : ℕ) :
    3 * ∑ k ∈ Finset.range K, dyadicScale B (k + 1) ^ 2 *
        (Ici (dyadicScale B (k + 1) / 2)).indicator (fun _ => (1 : ℝ)) x ≤ 16 * x ^ 2 := by
  /-- By induction on $K$, with $r_K^2=4r_{K+1}^2$,
  \[
   3\sum_{k=1}^{K}r_k^2\,\mathbf 1\{x\ge r_k/2\}+r_K^2\le\max\{16x^2,r_K^2\}:
  \]
  if $x\ge r_{K+1}/2$ then $r_K^2=4r_{K+1}^2\le16x^2$ and the maximum is $16x^2$; otherwise
  $16x^2<r_K^2$, the induction hypothesis says that the sum up to $K$ vanishes, and the new
  term vanishes too. Subtract $r_K^2$. -/
  have h := dyadic_sum_half_le_max hB hx0 K
  rcases max_cases (16 * x ^ 2) (dyadicScale B K ^ 2) with ⟨h1, _⟩ | ⟨h1, h2⟩
  · rw [h1] at h
    nlinarith [sq_nonneg (dyadicScale B K)]
  · rw [h1] at h
    nlinarith [sq_nonneg x]

/-! ### Sums over the dyadic scales -/

theorem hasSum_dyadicScale_succ (B : ℝ) : HasSum (fun k : ℕ => dyadicScale B (k + 1)) B := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (B / 2)
  convert h using 1
  · ext k; rw [dyadicScale_eq_mul]; ring
  · norm_num

theorem hasSum_dyadicScale_sq_succ (B : ℝ) :
    HasSum (fun k : ℕ => dyadicScale B (k + 1) ^ 2) (B ^ 2 / 3) := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (B ^ 2 / 4)
  convert h using 1
  · ext k
    have h4 : (1 / 4 : ℝ) ^ k = ((1 / 2) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [dyadicScale_eq_mul, h4]; ring
  · norm_num; ring

theorem hasSum_mul_dyadicScale_sq_succ (B : ℝ) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * dyadicScale B (k + 1) ^ 2) (4 * B ^ 2 / 9) := by
  have h0 : HasSum (fun m : ℕ => (m : ℝ) * (1 / 4 : ℝ) ^ m) ((1 / 4) / (1 - 1 / 4) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num)
  have h1 := ((hasSum_nat_add_iff' 1).2 h0).mul_left (B ^ 2)
  convert h1 using 1
  · ext k
    have h4 : (1 / 4 : ℝ) ^ (k + 1) = ((1 / 2) ^ (k + 1)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [dyadicScale_eq_mul, h4]; ring
  · norm_num; ring

theorem sq_mul_div_self (r A : ℝ) : r ^ 2 * (A / r) = A * r := by
  rcases eq_or_ne r 0 with h | h
  · simp [h]
  · field_simp

/-- If `0 ≤ H_k ≤ A₀ + A₁ / r_k` for `k ≥ 1`, the series `∑_{k ≥ 1} r_k² D_k` is summable. -/
theorem summable_dyadicPenalty {B A₀ A₁ ζ : ℝ} {H : ℕ → ℝ} (hH0 : ∀ k, 1 ≤ k → 0 ≤ H k)
    (hH : ∀ k, 1 ≤ k → H k ≤ A₀ + A₁ / dyadicScale B k) :
    Summable (fun k : ℕ => dyadicScale B (k + 1) ^ 2 * dyadicD H ζ (k + 1)) := by
  have h1 : Summable (fun k : ℕ => dyadicScale B (k + 1) ^ 2 * H (k + 1)) := by
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (sq_nonneg _) (hH0 _ (Nat.le_add_left 1 k))) (fun k => ?_)
      (((hasSum_dyadicScale_sq_succ B).summable.mul_left A₀).add
        ((hasSum_dyadicScale_succ B).summable.mul_left A₁))
    calc dyadicScale B (k + 1) ^ 2 * H (k + 1)
        ≤ dyadicScale B (k + 1) ^ 2 * (A₀ + A₁ / dyadicScale B (k + 1)) :=
          mul_le_mul_of_nonneg_left (hH _ (Nat.le_add_left 1 k)) (sq_nonneg _)
      _ = A₀ * dyadicScale B (k + 1) ^ 2 + A₁ * dyadicScale B (k + 1) := by
          rw [mul_add, sq_mul_div_self]; ring
  have h2 := (hasSum_mul_dyadicScale_sq_succ B).summable.mul_left (Real.log 2)
  have h3 := (hasSum_dyadicScale_sq_succ B).summable.mul_left (Real.log (1 / ζ))
  refine ((h1.add h2).add h3).congr fun k => ?_
  rw [dyadicD]; ring

/-- The value of the series under `0 ≤ H_k ≤ A₀ + A₁ / r_k`:
`3 ∑_{k ≥ 1} r_k² D_k ≤ B² (A₀ + (4 / 3) log 2 + log (1 / ζ)) + 3 B A₁`. -/
theorem three_mul_dyadicPenalty_le {B A₀ A₁ ζ : ℝ} {H : ℕ → ℝ} (hH0 : ∀ k, 1 ≤ k → 0 ≤ H k)
    (hH : ∀ k, 1 ≤ k → H k ≤ A₀ + A₁ / dyadicScale B k) :
    3 * dyadicPenalty B H ζ ≤
      B ^ 2 * (A₀ + 4 / 3 * Real.log 2 + Real.log (1 / ζ)) + 3 * B * A₁ := by
  have hs := (summable_dyadicPenalty (ζ := ζ) hH0 hH).hasSum
  have hu := ((((hasSum_dyadicScale_sq_succ B).mul_left (A₀ + Real.log (1 / ζ))).add
    ((hasSum_dyadicScale_succ B).mul_left A₁)).add
    ((hasSum_mul_dyadicScale_sq_succ B).mul_left (Real.log 2)))
  have hle := hasSum_le (fun k => ?_) hs hu
  · rw [dyadicPenalty]
    linarith
  · have h1 : dyadicScale B (k + 1) ^ 2 * H (k + 1) ≤
        A₀ * dyadicScale B (k + 1) ^ 2 + A₁ * dyadicScale B (k + 1) := by
      calc dyadicScale B (k + 1) ^ 2 * H (k + 1)
          ≤ dyadicScale B (k + 1) ^ 2 * (A₀ + A₁ / dyadicScale B (k + 1)) :=
            mul_le_mul_of_nonneg_left (hH _ (Nat.le_add_left 1 k)) (sq_nonneg _)
        _ = A₀ * dyadicScale B (k + 1) ^ 2 + A₁ * dyadicScale B (k + 1) := by
            rw [mul_add, sq_mul_div_self]; ring
    rw [dyadicD]
    nlinarith [h1]

/-- `eq:penalty` of the draft (evaluating the sum): if `0 ≤ H_k ≤ A₀ + A₁ / r_k` for
`k ≥ 1`, then the series `∑_{k ≥ 1} r_k² D_k` is summable and
`(3 c₀ / n) ∑_{k ≥ 1} r_k² D_k ≤ (c₀ / n) [B² (A₀ + (4 / 3) log 2 + log (1 / ζ)) + 3 B A₁]`.

`0 ≤ H_k` holds for a bound of the logarithm of a cardinality; it makes the series
summable. No sign condition on `B`, `A₀`, `A₁`, `ζ` is needed. -/
@[blueprint "eq:penalty"
  (statement := /-- Let $r_k=B2^{-k}$ and $D_k=H_k+k\log2+\log(1/\zeta)$. If
  $0\le H_k\le A_0+A_1/r_k$ for $k\ge1$, then $\sum_{k\ge1}r_k^2D_k$ converges and
  \[
   \frac{3c_0}{n}\sum_{k\ge1}r_k^2 D_k
   \le\frac{c_0}{n}
   \left[B^2\left(A_0+\frac{4}{3}\log2+\log(1/\zeta)\right)+3BA_1\right].
  \]
  -/)]
theorem eq_penalty {B A₀ A₁ ζ : ℝ} {H : ℕ → ℝ} (hH0 : ∀ k, 1 ≤ k → 0 ≤ H k)
    (hH : ∀ k, 1 ≤ k → H k ≤ A₀ + A₁ / dyadicScale B k) (n : ℕ) :
    Summable (fun k : ℕ => dyadicScale B (k + 1) ^ 2 * dyadicD H ζ (k + 1)) ∧
      3 * c₀ / n * dyadicPenalty B H ζ ≤
        c₀ / n * (B ^ 2 * (A₀ + 4 / 3 * Real.log 2 + Real.log (1 / ζ)) + 3 * B * A₁) := by
  /-- Step 1. $\sum_{k\ge1}r_k=B$, $\sum_{k\ge1}r_k^2=B^2/3$ and
  $\sum_{k\ge1}kr_k^2=4B^2/9$ (geometric series with ratios $1/2$ and $1/4$). -/
  /-- Step 2. Since $0\le r_k^2H_k\le A_0r_k^2+A_1r_k$, the series $\sum_kr_k^2H_k$
  converges by comparison; hence so does $\sum_kr_k^2D_k$. -/
  refine ⟨summable_dyadicPenalty hH0 hH, ?_⟩
  /-- Step 3. Termwise,
  $r_k^2D_k\le(A_0+\log(1/\zeta))r_k^2+A_1r_k+(\log2)\,kr_k^2$; summing,
  $3\sum_{k\ge1}r_k^2D_k\le B^2(A_0+\log(1/\zeta))+3BA_1+\frac43B^2\log2$. Multiply by
  $c_0/n\ge0$. -/
  have h := three_mul_dyadicPenalty_le (ζ := ζ) hH0 hH
  calc 3 * c₀ / n * dyadicPenalty B H ζ = c₀ / n * (3 * dyadicPenalty B H ζ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (div_nonneg c₀_pos.le (Nat.cast_nonneg n))

/-! ### The event -/

/-- A one-sided bound of probabilities by empirical frequencies, uniform over countably many
events: for independent inputs with laws `P_i`, finite families `net k` (`k ≥ 1`) of
measurable functions with `log |net k| ≤ H_k`, thresholds `c k` and `ζ > 0`, with
probability at least `1 - ζ` all inputs lie in the common set `V` and, for all `k ≥ 1` and
`f ∈ net k`,
`∑ᵢ P_i(f ≥ c_k) < c₀ (#{i | f(u_{0,i}) ≥ c_k} + D_k)`. -/
@[blueprint "lem:lt-dyadic-event"
  (statement := /-- Let $u_{0,1},\dots,u_{0,n}$ be independent with laws $P_1,\dots,P_n$,
  and let $V$ be a measurable set with $P_i(V)=1$ for all $i$. For $k\ge1$ let
  $\mathcal H_k$ be a finite set of measurable functions with $\log|\mathcal H_k|\le H_k$
  and let $c_k\in\mathbb R$. Let $\zeta>0$, $c_0=(1-e^{-1})^{-1}$ and
  $D_k=H_k+k\log2+\log(1/\zeta)$. Then there is a measurable event of probability at least
  $1-\zeta$ on which every input lies in $V$ and, for all $k\ge1$ and $f\in\mathcal H_k$,
  \[
   \sum_{i=1}^nP_i(f\ge c_k)<c_0\Bigl(\#\{i:f(u_{0,i})\ge c_k\}+D_k\Bigr).
  \]
  For identically distributed inputs this reads
  $\Pi(f\ge c_k)<c_0(\Pi^{(n)}(f\ge c_k)+D_k/n)$. -/)]
theorem exists_dyadic_event [MeasurableSpace U] {n : ℕ} (P : Fin n → Measure U)
    [∀ i, IsProbabilityMeasure (P i)] {V : Set U} (hV : MeasurableSet V)
    (hPV : ∀ i, P i Vᶜ = 0) (net : ℕ → Finset (U → ℝ))
    (hnetm : ∀ k, 1 ≤ k → ∀ f ∈ net k, Measurable f) {H : ℕ → ℝ}
    (hH : ∀ k, 1 ≤ k → Real.log (net k).card ≤ H k) (c : ℕ → ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ A : Set (Fin n → U), MeasurableSet A ∧ 1 - ζ ≤ (Measure.pi P).real A ∧
      ∀ S ∈ A, (∀ i, S i ∈ V) ∧ ∀ k, 1 ≤ k → ∀ f ∈ net k,
        ∑ i, (P i).real (f ⁻¹' Ici (c k)) <
          c₀ * (∑ i, (Ici (c k)).indicator (fun _ => (1 : ℝ)) (f (S i)) + dyadicD H ζ k) := by
  classical
  set Pn : Measure (Fin n → U) := Measure.pi P with hPn
  have hX : ProbabilityTheory.iIndepFun (fun i (S : Fin n → U) => S i) Pn :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hp : ∀ (i : Fin n) (s : Set U), MeasurableSet s →
      Pn.real ((fun S : Fin n → U => S i) ⁻¹' s) = (P i).real s := fun i s hs =>
    (measurePreserving_eval P i).measureReal_preimage hs.nullMeasurableSet
  /-- Step 1. For $k\ge1$ and $f\in\mathcal H_k$ put $A=\{f\ge c_k\}$ and
  $Z_i=\mathbf 1_A(u_{0,i})$. The $Z_i$ are independent, and the one-sided bound
  \texttt{lem:tm-bernoulli-one-sided} (Markov's inequality for
  $\exp(\sum_iP_i(A)/c_0-\sum_iZ_i)$, whose expectation is at most $1$) gives
  \[
   \mathbb P\Bigl\{c_0\Bigl(\sum_iZ_i+D_k\Bigr)\le\sum_iP_i(A)\Bigr\}\le e^{-D_k}.
  \]
  -/
  set Bad1 : ℕ → (U → ℝ) → Set (Fin n → U) := fun k f =>
    {S | c₀ * (∑ i, (Ici (c k)).indicator (fun _ => (1 : ℝ)) (f (S i)) + dyadicD H ζ k) ≤
      ∑ i, (P i).real (f ⁻¹' Ici (c k))} with hBad1
  have hBad1m : ∀ k f, Measurable f → MeasurableSet (Bad1 k f) := by
    intro k f hf
    have hind : Measurable ((Ici (c k)).indicator fun _ : ℝ => (1 : ℝ)) :=
      measurable_const.indicator measurableSet_Ici
    have hsumm : Measurable fun S : Fin n → U =>
        ∑ i, (Ici (c k)).indicator (fun _ => (1 : ℝ)) (f (S i)) :=
      Finset.measurable_fun_sum _ fun i _ => hind.comp (hf.comp (measurable_pi_apply i))
    exact measurableSet_le (measurable_const.mul (hsumm.add measurable_const)) measurable_const
  have hBad1P : ∀ k f, Measurable f → Pn.real (Bad1 k f) ≤ Real.exp (-dyadicD H ζ k) := by
    intro k f hf
    have h := ProbabilityTheory.iIndepFun.measureReal_mean_ge_le hX
      (B := fun _ => f ⁻¹' Ici (c k)) (fun i => measurable_pi_apply i)
      (fun _ => hf measurableSet_Ici) Finset.univ (dyadicD H ζ k)
    simp only [hp _ _ (hf measurableSet_Ici)] at h
    exact h
  /-- Step 2. Union bound over $f\in\mathcal H_k$: since $|\mathcal H_k|\le e^{H_k}$, the
  failure probability at the scale $k$ is at most $e^{H_k-D_k}=\zeta2^{-k}$. -/
  set Bad : ℕ → Set (Fin n → U) := fun j => ⋃ f ∈ net (j + 1), Bad1 (j + 1) f with hBad
  have hBadm : ∀ j, MeasurableSet (Bad j) := fun j =>
    Finset.measurableSet_biUnion _ fun f hf =>
      hBad1m _ f (hnetm _ (Nat.le_add_left 1 j) f hf)
  have hBadP : ∀ j, Pn.real (Bad j) ≤ ζ * (1 / 2) ^ (j + 1) := by
    intro j
    have hk : 1 ≤ j + 1 := Nat.le_add_left 1 j
    have hcard : ((net (j + 1)).card : ℝ) ≤ Real.exp (H (j + 1)) := by
      rcases Nat.eq_zero_or_pos (net (j + 1)).card with h0 | hpos
      · rw [h0]
        simpa using (Real.exp_pos (H (j + 1))).le
      · have hpos' : (0 : ℝ) < (net (j + 1)).card := by exact_mod_cast hpos
        calc ((net (j + 1)).card : ℝ) = Real.exp (Real.log (net (j + 1)).card) :=
              (Real.exp_log hpos').symm
          _ ≤ Real.exp (H (j + 1)) := Real.exp_le_exp.2 (hH _ hk)
    calc Pn.real (Bad j) ≤ ∑ f ∈ net (j + 1), Pn.real (Bad1 (j + 1) f) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _f ∈ net (j + 1), Real.exp (-dyadicD H ζ (j + 1)) :=
          Finset.sum_le_sum fun f hf => hBad1P _ f (hnetm _ hk f hf)
      _ = (net (j + 1)).card * Real.exp (-dyadicD H ζ (j + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (H (j + 1)) * Real.exp (-dyadicD H ζ (j + 1)) := by gcongr
      _ = ζ * (1 / 2) ^ (j + 1) := by
          rw [← Real.exp_add, dyadicD]
          have : H (j + 1) + -(H (j + 1) + ((j + 1 : ℕ) : ℝ) * Real.log 2 + Real.log (1 / ζ)) =
              Real.log ζ + ((j + 1 : ℕ) : ℝ) * Real.log (1 / 2) := by
            rw [one_div, Real.log_inv, one_div, Real.log_inv]; ring
          rw [this, Real.exp_add, Real.exp_log hζ, Real.exp_natCast_mul,
            Real.exp_log (by norm_num)]
  /-- Step 3. Union bound over $k\ge1$: the total failure probability is at most
  $\sum_{k\ge1}\zeta2^{-k}=\zeta$. -/
  have hunion : Pn.real (⋃ j, Bad j) ≤ ζ := by
    have hsum : HasSum (fun j : ℕ => ζ * (1 / 2 : ℝ) ^ (j + 1)) ζ := by
      have := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).mul_left (ζ / 2)
      convert this using 1
      · ext j; ring
      · norm_num
    have h1 : Pn (⋃ j, Bad j) ≤ ENNReal.ofReal ζ := by
      calc Pn (⋃ j, Bad j) ≤ ∑' j, Pn (Bad j) := measure_iUnion_le _
        _ ≤ ∑' j : ℕ, ENNReal.ofReal (ζ * (1 / 2) ^ (j + 1)) := by
            refine tsum_le_tsum fun j => ?_
            rw [← ENNReal.ofReal_toReal (measure_ne_top Pn (Bad j))]
            exact ENNReal.ofReal_le_ofReal (hBadP j)
        _ = ENNReal.ofReal (∑' j : ℕ, ζ * (1 / 2) ^ (j + 1)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum.summable).symm
        _ = ENNReal.ofReal ζ := by rw [hsum.tsum_eq]
    exact ENNReal.toReal_le_of_le_ofReal hζ.le h1
  /-- Step 4. The event that every input lies in the common set $V$ is measurable and has
  probability one. Intersect it with the complement of the union of the failure events:
  this is a single measurable event, built from countably many functions, of probability at
  least $1-\zeta$. -/
  set W : Set (Fin n → U) := {S | ∀ i, S i ∈ V} with hW
  have hWm : MeasurableSet W := by
    have : W = ⋂ i, (fun S : Fin n → U => S i) ⁻¹' V := by
      ext S; simp [hW]
    rw [this]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i hV
  have hWc : Pn.real Wᶜ = 0 := by
    have hsub : Wᶜ ⊆ ⋃ i, (fun S : Fin n → U => S i) ⁻¹' Vᶜ := by
      intro S hS
      simp only [hW, mem_compl_iff, mem_ofPred_eq, not_forall] at hS
      obtain ⟨i, hi⟩ := hS
      exact mem_iUnion.2 ⟨i, hi⟩
    have h0 : Pn (⋃ i, (fun S : Fin n → U => S i) ⁻¹' Vᶜ) = 0 :=
      measure_iUnion_null fun i => by
        rw [(measurePreserving_eval P i).measure_preimage hV.compl.nullMeasurableSet]
        exact hPV i
    rw [measureReal_def, measure_mono_null hsub h0, ENNReal.toReal_zero]
  have hAm : MeasurableSet ((⋃ j, Bad j)ᶜ ∩ W) :=
    ((MeasurableSet.iUnion hBadm).compl).inter hWm
  refine ⟨(⋃ j, Bad j)ᶜ ∩ W, hAm, ?_, ?_⟩
  · have hc : Pn.real ((⋃ j, Bad j)ᶜ ∩ W)ᶜ ≤ ζ := by
      rw [compl_inter, compl_compl]
      calc Pn.real ((⋃ j, Bad j) ∪ Wᶜ) ≤ Pn.real (⋃ j, Bad j) + Pn.real Wᶜ :=
            measureReal_union_le _ _
        _ ≤ ζ := by rw [hWc, add_zero]; exact hunion
    rw [probReal_compl_eq_one_sub hAm] at hc
    linarith
  · rintro S ⟨hS1, hS2⟩
    refine ⟨hS2, fun k hk f hf => ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact hS1 (mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨f, hf, hcon⟩⟩)

/-! ### The bound from uniform covers -/

theorem integral_indicator_Ici_comp [MeasurableSpace U] (μ : Measure U) {g : U → ℝ}
    (hg : Measurable g) (r : ℝ) :
    ∫ u, (Ici r).indicator (fun _ => (1 : ℝ)) (g u) ∂μ = μ.real (g ⁻¹' Ici r) := by
  have h := integral_indicator_const (μ := μ) (1 : ℝ)
    (hg measurableSet_Ici : MeasurableSet (g ⁻¹' Ici r))
  rw [smul_eq_mul, mul_one] at h
  exact h

theorem integrable_indicator_Ici_comp [MeasurableSpace U] (μ : Measure U) [IsFiniteMeasure μ]
    {g : U → ℝ} (hg : Measurable g) (r : ℝ) :
    Integrable (fun u => (Ici r).indicator (fun _ => (1 : ℝ)) (g u)) μ :=
  (integrable_const (1 : ℝ)).indicator (hg measurableSet_Ici : MeasurableSet (g ⁻¹' Ici r))

theorem dyadic_sum_comm_left {n K : ℕ} (a : ℕ → ℝ) (p : Fin n → ℕ → ℝ) (ρ : ℝ) :
    ∑ i : Fin n, (3 * ∑ k ∈ Finset.range K, a k * p i k + ρ) =
      3 * ∑ k ∈ Finset.range K, a k * ∑ i, p i k + n * ρ := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem dyadic_sum_comm_right {n K : ℕ} (a d : ℕ → ℝ) (q : Fin n → ℕ → ℝ) (c : ℝ) :
    3 * ∑ k ∈ Finset.range K, a k * (c * (∑ i, q i k + d k)) =
      c * ∑ i : Fin n, (3 * ∑ k ∈ Finset.range K, a k * q i k) +
        3 * c * ∑ k ∈ Finset.range K, a k * d k := by
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun k _ => by ring

/-- The bound from uniform covers with a finite sum and a remainder, for independent inputs
with prescribed laws `P_i`: with probability at least `1 - ζ`, for every `g` of the class
and every `K`,
`n⁻¹ ∑ᵢ P_i g² ≤ 16 c₀ Π^{(n)} g² + (3 c₀ / n) ∑_{k=1}^K r_k² D_k + r_K²`.

The event does not depend on `K`. No summability is assumed, and the nets need not be
contained in the class: their elements only have to be measurable. -/
@[blueprint "lem:lt-dyadic-stratified-truncated"
  (statement := /-- Let $n\ge1$ and let $u_{0,1},\dots,u_{0,n}$ be independent with laws
  $P_1,\dots,P_n$; put $\Pi=n^{-1}\sum_iP_i$, so that $\Pi f=n^{-1}\sum_i\int f\,dP_i$. Let
  $V$ be a measurable set with $P_i(V)=1$ for all $i$, and let $\mathcal H$ be a class of
  measurable functions with $0\le g\le B$ on $V$ for every $g\in\mathcal H$. For $k\ge1$,
  set $r_k=B2^{-k}$ and let $\mathcal H_k$ be a finite set of measurable functions with
  $\log|\mathcal H_k|\le H_k$ such that every $g\in\mathcal H$ is within $r_k/4$ of some
  $f\in\mathcal H_k$ uniformly on $V$. For $\zeta>0$, set $c_0=(1-e^{-1})^{-1}$ and
  $D_k=H_k+k\log2+\log(1/\zeta)$. With probability at least $1-\zeta$, simultaneously for
  every $g\in\mathcal H$ and every integer $K\ge0$,
  \[
   \Pi g^2\le16c_0\Pi^{(n)}g^2+\frac{3c_0}{n}\sum_{k=1}^{K}r_k^2D_k+r_K^2 .
  \]
  -/)]
theorem dyadic_stratified_truncated [MeasurableSpace U] {n : ℕ} (hn : 0 < n)
    (P : Fin n → Measure U) [∀ i, IsProbabilityMeasure (P i)]
    {V : Set U} (hV : MeasurableSet V) (hPV : ∀ i, P i Vᶜ = 0)
    {𝓗 : Set (U → ℝ)} (hmeas : ∀ g ∈ 𝓗, Measurable g) {B : ℝ}
    (hbound : ∀ g ∈ 𝓗, ∀ u ∈ V, 0 ≤ g u ∧ g u ≤ B)
    (net : ℕ → Finset (U → ℝ)) (hnetm : ∀ k, 1 ≤ k → ∀ f ∈ net k, Measurable f)
    (hnet : ∀ k, 1 ≤ k → ∀ g ∈ 𝓗, ∃ f ∈ net k, ∀ u ∈ V, |g u - f u| ≤ dyadicScale B k / 4)
    {H : ℕ → ℝ} (hH : ∀ k, 1 ≤ k → Real.log (net k).card ≤ H k)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ A : Set (Fin n → U), MeasurableSet A ∧ 1 - ζ ≤ (Measure.pi P).real A ∧
      ∀ S ∈ A, ∀ g ∈ 𝓗, ∀ K : ℕ,
        (n : ℝ)⁻¹ * ∑ i, ∫ u, g u ^ 2 ∂(P i) ≤ 16 * c₀ * empMean (fun u => g u ^ 2) S +
          3 * c₀ / n * ∑ k ∈ Finset.range K, dyadicScale B (k + 1) ^ 2 * dyadicD H ζ (k + 1) +
          dyadicScale B K ^ 2 := by
  /-- Step 0. Take the event of \texttt{lem:lt-dyadic-event} with the thresholds
  $c_k=3r_k/4$: every input lies in $V$ and, for all $k\ge1$ and $f\in\mathcal H_k$ with
  $A_f=\{f\ge3r_k/4\}$,
  $\sum_iP_i(A_f)<c_0(\#\{i:u_{0,i}\in A_f\}+D_k)$. It is a single measurable event for the
  whole class. Fix a sample in it, $g\in\mathcal H$ and $K$. Since $n\ge1$, the envelope at
  the first input gives $B\ge0$. -/
  obtain ⟨A, hAm, hAP, hA⟩ := exists_dyadic_event P hV hPV net hnetm hH
    (fun k => 3 * dyadicScale B k / 4) hζ
  refine ⟨A, hAm, hAP, fun S hS g hg K => ?_⟩
  obtain ⟨hSV, hSk⟩ := hA S hS
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hgm := hmeas g hg
  have hB : 0 ≤ B :=
    (hbound g hg (S ⟨0, hn⟩) (hSV _)).1.trans (hbound g hg (S ⟨0, hn⟩) (hSV _)).2
  /-- Step 1. For each $k\ge1$ choose $f\in\mathcal H_k$ within $r_k/4$ of $g$ on $V$.
  There $\{g\ge r_k\}\subseteq A_f\subseteq\{g\ge r_k/2\}$. Since $P_i(V)=1$ and the inputs
  lie in $V$,
  \[
   \sum_iP_i(g\ge r_k)\le\sum_iP_i(A_f)
   \le c_0\Bigl(\#\{i:g(u_{0,i})\ge r_k/2\}+D_k\Bigr).
  \]
  -/
  have hk : ∀ k, 1 ≤ k → ∑ i, (P i).real (g ⁻¹' Ici (dyadicScale B k)) ≤
      c₀ * (∑ i, (Ici (dyadicScale B k / 2)).indicator (fun _ => (1 : ℝ)) (g (S i)) +
        dyadicD H ζ k) := by
    intro k hk1
    obtain ⟨f, hf, hgf⟩ := hnet k hk1 g hg
    have h1 := hSk k hk1 f hf
    have h2 : ∀ i, (P i).real (g ⁻¹' Ici (dyadicScale B k)) ≤
        (P i).real (f ⁻¹' Ici (3 * dyadicScale B k / 4)) := by
      intro i
      have hsub : g ⁻¹' Ici (dyadicScale B k) ⊆ f ⁻¹' Ici (3 * dyadicScale B k / 4) ∪ Vᶜ := by
        intro u hu
        by_cases huV : u ∈ V
        · left
          have := abs_le.1 (hgf u huV)
          simp only [mem_preimage, mem_Ici] at hu ⊢
          linarith [this.1, this.2]
        · exact Or.inr huV
      calc (P i).real (g ⁻¹' Ici (dyadicScale B k))
          ≤ (P i).real (f ⁻¹' Ici (3 * dyadicScale B k / 4) ∪ Vᶜ) := measureReal_mono hsub
        _ ≤ (P i).real (f ⁻¹' Ici (3 * dyadicScale B k / 4)) + (P i).real Vᶜ :=
            measureReal_union_le _ _
        _ = (P i).real (f ⁻¹' Ici (3 * dyadicScale B k / 4)) := by
            rw [measureReal_def (P i) Vᶜ, hPV i, ENNReal.toReal_zero, add_zero]
    have h3 : ∀ i, (Ici (3 * dyadicScale B k / 4)).indicator (fun _ => (1 : ℝ)) (f (S i)) ≤
        (Ici (dyadicScale B k / 2)).indicator (fun _ => (1 : ℝ)) (g (S i)) := by
      intro i
      by_cases h : 3 * dyadicScale B k / 4 ≤ f (S i)
      · have := abs_le.1 (hgf (S i) (hSV i))
        have h' : dyadicScale B k / 2 ≤ g (S i) := by linarith [this.1, this.2]
        rw [indicator_of_mem (mem_Ici.2 h), indicator_of_mem (mem_Ici.2 h')]
      · rw [indicator_of_notMem (by simpa using h)]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
    calc ∑ i, (P i).real (g ⁻¹' Ici (dyadicScale B k))
        ≤ ∑ i, (P i).real (f ⁻¹' Ici (3 * dyadicScale B k / 4)) :=
          Finset.sum_le_sum fun i _ => h2 i
      _ ≤ c₀ * (∑ i, (Ici (3 * dyadicScale B k / 4)).indicator (fun _ => (1 : ℝ)) (f (S i)) +
            dyadicD H ζ k) := h1.le
      _ ≤ c₀ * (∑ i, (Ici (dyadicScale B k / 2)).indicator (fun _ => (1 : ℝ)) (g (S i)) +
            dyadicD H ζ k) := by
          have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i
          exact mul_le_mul_of_nonneg_left (by linarith) c₀_pos.le
  /-- Step 2. Integrate the pointwise bound \texttt{lem:lt-dyadic-layer}, which holds
  $P_i$-almost everywhere because $0\le g\le B$ on $V$:
  \[
   \int g^2\,dP_i\le3\sum_{k=1}^{K}r_k^2P_i(g\ge r_k)+r_K^2 .
  \]
  This replaces the layer-cake formula
  $\Pi g^2=\int_0^B2t\,\Pi(g\ge t)\,dt\le3\sum_{k\ge1}r_k^2\Pi(g\ge r_k)$. -/
  have hint : ∀ i, ∫ u, g u ^ 2 ∂(P i) ≤
      3 * ∑ k ∈ Finset.range K, dyadicScale B (k + 1) ^ 2 *
          (P i).real (g ⁻¹' Ici (dyadicScale B (k + 1))) + dyadicScale B K ^ 2 := by
    intro i
    have hae : ∀ᵐ u ∂(P i), u ∈ V := by
      rw [ae_iff]; exact hPV i
    have hterm : ∀ k : ℕ, Integrable (fun u => dyadicScale B (k + 1) ^ 2 *
        (Ici (dyadicScale B (k + 1))).indicator (fun _ => (1 : ℝ)) (g u)) (P i) := fun k =>
      (integrable_indicator_Ici_comp (P i) hgm _).const_mul _
    have hI3 : Integrable (fun u => 3 * ∑ k ∈ Finset.range K, dyadicScale B (k + 1) ^ 2 *
        (Ici (dyadicScale B (k + 1))).indicator (fun _ => (1 : ℝ)) (g u)) (P i) :=
      (integrable_finsetSum _ fun k _ => hterm k).const_mul 3
    calc ∫ u, g u ^ 2 ∂(P i)
        ≤ ∫ u, (3 * ∑ k ∈ Finset.range K, dyadicScale B (k + 1) ^ 2 *
            (Ici (dyadicScale B (k + 1))).indicator (fun _ => (1 : ℝ)) (g u) +
              dyadicScale B K ^ 2) ∂(P i) :=
          integral_mono_of_nonneg (ae_of_all _ fun u => sq_nonneg _)
            (hI3.add (integrable_const _))
            (hae.mono fun u hu => sq_le_dyadic_sum (hbound g hg u hu).1 (hbound g hg u hu).2 K)
      _ = 3 * ∑ k ∈ Finset.range K, dyadicScale B (k + 1) ^ 2 *
            (P i).real (g ⁻¹' Ici (dyadicScale B (k + 1))) + dyadicScale B K ^ 2 := by
          rw [integral_add hI3 (integrable_const _), integral_const_mul,
            integral_finsetSum _ fun k _ => hterm k]
          simp only [integral_const_mul, integral_indicator_Ici_comp (P i) hgm, integral_const,
            probReal_univ, one_smul]
  /-- Step 3. Apply \texttt{lem:lt-dyadic-level-sum} at each $x=g(u_{0,i})\ge0$:
  $3\sum_{k=1}^Kr_k^2\mathbf 1\{g(u_{0,i})\ge r_k/2\}\le16g(u_{0,i})^2$. -/
  have hsq : ∀ i, 3 * ∑ k ∈ Finset.range K, dyadicScale B (k + 1) ^ 2 *
      (Ici (dyadicScale B (k + 1) / 2)).indicator (fun _ => (1 : ℝ)) (g (S i)) ≤
        16 * g (S i) ^ 2 := fun i =>
    dyadic_sum_half_le hB (hbound g hg (S i) (hSV i)).1 K
  /-- Step 4. Sum Step 2 over $i$, exchange the two finite sums, and insert Steps 1 and 3:
  \[
  \begin{aligned}
   \sum_i\int g^2\,dP_i
   &\le3\sum_{k=1}^Kr_k^2\sum_iP_i(g\ge r_k)+nr_K^2\\
   &\le3c_0\sum_{k=1}^Kr_k^2\Bigl(\#\{i:g(u_{0,i})\ge r_k/2\}+D_k\Bigr)+nr_K^2\\
   &\le16c_0\sum_ig(u_{0,i})^2+3c_0\sum_{k=1}^Kr_k^2D_k+nr_K^2 .
  \end{aligned}
  \]
  Divide by $n$. -/
  have hmain : ∑ i, ∫ u, g u ^ 2 ∂(P i) ≤ 16 * c₀ * ∑ i, g (S i) ^ 2 +
      3 * c₀ * ∑ k ∈ Finset.range K, dyadicScale B (k + 1) ^ 2 * dyadicD H ζ (k + 1) +
      n * dyadicScale B K ^ 2 := by
    calc ∑ i, ∫ u, g u ^ 2 ∂(P i)
        ≤ ∑ i, (3 * ∑ k ∈ Finset.range K, dyadicScale B (k + 1) ^ 2 *
            (P i).real (g ⁻¹' Ici (dyadicScale B (k + 1))) + dyadicScale B K ^ 2) :=
          Finset.sum_le_sum fun i _ => hint i
      _ = 3 * ∑ k ∈ Finset.range K, dyadicScale B (k + 1) ^ 2 *
            ∑ i, (P i).real (g ⁻¹' Ici (dyadicScale B (k + 1))) + n * dyadicScale B K ^ 2 :=
          dyadic_sum_comm_left _ _ _
      _ ≤ 3 * ∑ k ∈ Finset.range K, dyadicScale B (k + 1) ^ 2 *
            (c₀ * (∑ i, (Ici (dyadicScale B (k + 1) / 2)).indicator (fun _ => (1 : ℝ))
              (g (S i)) + dyadicD H ζ (k + 1))) + n * dyadicScale B K ^ 2 := by
          gcongr with k _
          exact hk (k + 1) (Nat.le_add_left 1 k)
      _ = c₀ * ∑ i, (3 * ∑ k ∈ Finset.range K, dyadicScale B (k + 1) ^ 2 *
            (Ici (dyadicScale B (k + 1) / 2)).indicator (fun _ => (1 : ℝ)) (g (S i))) +
          3 * c₀ * ∑ k ∈ Finset.range K, dyadicScale B (k + 1) ^ 2 * dyadicD H ζ (k + 1) +
          n * dyadicScale B K ^ 2 := by
          rw [dyadic_sum_comm_right (fun k => dyadicScale B (k + 1) ^ 2)
            (fun k => dyadicD H ζ (k + 1))
            (fun i k => (Ici (dyadicScale B (k + 1) / 2)).indicator (fun _ => (1 : ℝ))
              (g (S i))) c₀]
      _ ≤ c₀ * ∑ i, 16 * g (S i) ^ 2 +
          3 * c₀ * ∑ k ∈ Finset.range K, dyadicScale B (k + 1) ^ 2 * dyadicD H ζ (k + 1) +
          n * dyadicScale B K ^ 2 := by
          have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hsq i
          have := mul_le_mul_of_nonneg_left this c₀_pos.le
          linarith
      _ = _ := by rw [← Finset.mul_sum]; ring
  calc (n : ℝ)⁻¹ * ∑ i, ∫ u, g u ^ 2 ∂(P i)
      ≤ (n : ℝ)⁻¹ * (16 * c₀ * ∑ i, g (S i) ^ 2 +
        3 * c₀ * ∑ k ∈ Finset.range K, dyadicScale B (k + 1) ^ 2 * dyadicD H ζ (k + 1) +
        n * dyadicScale B K ^ 2) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by
        rw [empMean]
        field_simp

/-- The bound from uniform covers for independent inputs with prescribed laws `P_i` (the
draft's remark on independent stratified samples): with probability at least `1 - ζ`, for
every `g` of the class,
`n⁻¹ ∑ᵢ P_i g² ≤ 16 c₀ Π^{(n)} g² + (3 c₀ / n) ∑_{k ≥ 1} r_k² D_k`.

The left-hand side is `Π g²` for `Π = n⁻¹ ∑ᵢ P_i`. The nets need not be contained in the
class: their elements only have to be measurable. -/
@[blueprint "lem:lt-dyadic-stratified"
  (statement := /-- \texttt{thm:dyadic} also holds for independent inputs with prescribed
  laws $P_i$ if $\Pi=n^{-1}\sum_iP_i$ and the common set has full measure under each $P_i$:
  under the hypotheses of \texttt{lem:lt-dyadic-stratified-truncated}, if
  $\sum_{k\ge1}r_k^2D_k$ converges, then with probability at least $1-\zeta$,
  simultaneously for every $g\in\mathcal H$,
  \[
   \Pi g^2\le16c_0\Pi^{(n)}g^2+\frac{3c_0}{n}\sum_{k\ge1}r_k^2D_k .
  \]
  This includes fixed proportions of constant and nonconstant training inputs. The nets
  need not be contained in $\mathcal H$. -/)]
theorem thm_dyadic_stratified [MeasurableSpace U] {n : ℕ} (hn : 0 < n)
    (P : Fin n → Measure U) [∀ i, IsProbabilityMeasure (P i)]
    {V : Set U} (hV : MeasurableSet V) (hPV : ∀ i, P i Vᶜ = 0)
    {𝓗 : Set (U → ℝ)} (hmeas : ∀ g ∈ 𝓗, Measurable g) {B : ℝ}
    (hbound : ∀ g ∈ 𝓗, ∀ u ∈ V, 0 ≤ g u ∧ g u ≤ B)
    (net : ℕ → Finset (U → ℝ)) (hnetm : ∀ k, 1 ≤ k → ∀ f ∈ net k, Measurable f)
    (hnet : ∀ k, 1 ≤ k → ∀ g ∈ 𝓗, ∃ f ∈ net k, ∀ u ∈ V, |g u - f u| ≤ dyadicScale B k / 4)
    {H : ℕ → ℝ} (hH : ∀ k, 1 ≤ k → Real.log (net k).card ≤ H k)
    {ζ : ℝ} (hζ : 0 < ζ)
    (hsum : Summable fun k : ℕ => dyadicScale B (k + 1) ^ 2 * dyadicD H ζ (k + 1)) :
    ∃ A : Set (Fin n → U), MeasurableSet A ∧ 1 - ζ ≤ (Measure.pi P).real A ∧
      ∀ S ∈ A, ∀ g ∈ 𝓗,
        (n : ℝ)⁻¹ * ∑ i, ∫ u, g u ^ 2 ∂(P i) ≤ 16 * c₀ * empMean (fun u => g u ^ 2) S +
          3 * c₀ / n * dyadicPenalty B H ζ := by
  /-- On the event of \texttt{lem:lt-dyadic-stratified-truncated} the bound with the finite
  sum $\sum_{k=1}^K$ and the remainder $r_K^2$ holds for every $K$. Let $K\to\infty$: the
  partial sums converge to the series and $r_K^2=B^24^{-K}\to0$. -/
  obtain ⟨A, hAm, hAP, hA⟩ :=
    dyadic_stratified_truncated hn P hV hPV hmeas hbound net hnetm hnet hH hζ
  refine ⟨A, hAm, hAP, fun S hS g hg => ?_⟩
  have hlim : Tendsto (fun K : ℕ => 16 * c₀ * empMean (fun u => g u ^ 2) S +
      3 * c₀ / n * ∑ k ∈ Finset.range K, dyadicScale B (k + 1) ^ 2 * dyadicD H ζ (k + 1) +
      dyadicScale B K ^ 2) atTop
      (𝓝 (16 * c₀ * empMean (fun u => g u ^ 2) S + 3 * c₀ / n * dyadicPenalty B H ζ + 0)) :=
    ((hsum.hasSum.tendsto_sum_nat.const_mul _).const_add _).add (tendsto_dyadicScale_sq B)
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim (hA S hS g hg)

/-- `thm:dyadic` of the draft (a bound from uniform covers).

Fix a class `𝓗` of measurable functions with `0 ≤ g ≤ B` on a common measurable set `V` of
probability one, and for each `k ≥ 1` a finite `r_k / 4`-net `net k ⊆ 𝓗` in the uniform
norm on `V` with `log |net k| ≤ H_k`, where `r_k = B 2^{-k}`. If the series
`∑_{k ≥ 1} r_k² D_k` is summable, then for `ζ > 0` there is a measurable event of samples of
probability at least `1 - ζ` on which every `g ∈ 𝓗` satisfies
`Π g² ≤ 16 c₀ Π^{(n)} g² + (3 c₀ / n) ∑_{k ≥ 1} r_k² D_k`. -/
@[blueprint "thm:dyadic"
  (statement := /-- Fix a class $\mathcal H$ of measurable functions before sampling, and
  take $n\ge1$ independent inputs $u_{0,i}\sim\Pi$. Write $\Pi f=\int f\,d\Pi$ and
  $\Pi^{(n)}f=n^{-1}\sum_{i=1}^nf(u_{0,i})$. On a common measurable set of
  $\Pi$-probability one, assume $0\le g\le B$ for every $g\in\mathcal H$.
  For $k\ge1$, set $r_k=B2^{-k}$. Suppose $\mathcal H$ has a finite $r_k/4$-net
  $\mathcal H_k\subseteq\mathcal H$ in the uniform norm on this set, with
  $\log|\mathcal H_k|\le H_k$.
  For $\zeta>0$, set $c_0=(1-e^{-1})^{-1}$ and $D_k=H_k+k\log 2+\log(1/\zeta)$, and suppose
  that $\sum_{k\ge1}r_k^2D_k$ converges.
  With probability at least $1-\zeta$, simultaneously for every $g\in\mathcal H$,
  \[
   \Pi g^2\le16c_0\Pi^{(n)}g^2+\frac{3c_0}{n}\sum_{k\ge1}r_k^2D_k.
  \]
  The event is measurable and depends only on the inputs, the nets and the fixed
  parameters. -/)]
theorem thm_dyadic [MeasurableSpace U] {n : ℕ} (hn : 0 < n) (P : Measure U)
    [IsProbabilityMeasure P] {V : Set U} (hV : MeasurableSet V) (hPV : P Vᶜ = 0)
    {𝓗 : Set (U → ℝ)} (hmeas : ∀ g ∈ 𝓗, Measurable g) {B : ℝ}
    (hbound : ∀ g ∈ 𝓗, ∀ u ∈ V, 0 ≤ g u ∧ g u ≤ B)
    (net : ℕ → Finset (U → ℝ)) (hsub : ∀ k, 1 ≤ k → ↑(net k) ⊆ 𝓗)
    (hnet : ∀ k, 1 ≤ k → ∀ g ∈ 𝓗, ∃ f ∈ net k, ∀ u ∈ V, |g u - f u| ≤ dyadicScale B k / 4)
    {H : ℕ → ℝ} (hH : ∀ k, 1 ≤ k → Real.log (net k).card ≤ H k)
    {ζ : ℝ} (hζ : 0 < ζ)
    (hsum : Summable fun k : ℕ => dyadicScale B (k + 1) ^ 2 * dyadicD H ζ (k + 1)) :
    ∃ A : Set (Fin n → U), MeasurableSet A ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => P).real A ∧
      ∀ S ∈ A, ∀ g ∈ 𝓗,
        ∫ u, g u ^ 2 ∂P ≤ 16 * c₀ * empMean (fun u => g u ^ 2) S +
          3 * c₀ / n * dyadicPenalty B H ζ := by
  /-- Step 1 (\texttt{lem:lt-dyadic-event}). For each $f\in\mathcal H_k$, set
  $A=\{f\ge3r_k/4\}$, $p=\Pi(A)$ and $Z_i=\mathbf 1_A(u_{0,i})$. Independence and
  $1-x\le e^{-x}$ give $\mathbb E\exp(np/c_0-\sum_iZ_i)\le1$. By Markov's inequality,
  $p\le c_0(\Pi^{(n)}(A)+D_k/n)$ except on an event of probability at most $e^{-D_k}$. A
  union bound over $k$ and $f$ costs at most $\sum_{k\ge1}e^{H_k-D_k}=\zeta$. Intersect the
  resulting event with the event that every sample lies in the common set. -/
  /-- Step 2 (\texttt{lem:lt-dyadic-stratified-truncated}). For each $g\in\mathcal H$ and
  each $k$, choose $f\in\mathcal H_k$ within $r_k/4$ of $g$ on the common set; there
  $\{g\ge r_k\}\subseteq A\subseteq\{g\ge r_k/2\}$. With
  $\Pi g^2\le3\sum_{k=1}^Kr_k^2\Pi(g\ge r_k)+r_K^2$ and
  $3\sum_{k=1}^Kr_k^2\mathbf 1\{x\ge r_k/2\}\le16x^2$ at each $x=g(u_{0,i})$,
  \[
   \Pi g^2\le16c_0\Pi^{(n)}g^2+\frac{3c_0}{n}\sum_{k=1}^Kr_k^2D_k+r_K^2 .
  \]
  -/
  /-- Step 3 (\texttt{lem:lt-dyadic-stratified}). Let $K\to\infty$. The statement for
  identically distributed inputs is the case $P_i=\Pi$; the elements of the nets are
  measurable because $\mathcal H_k\subseteq\mathcal H$. -/
  obtain ⟨A, hAm, hAP, hA⟩ := thm_dyadic_stratified hn (fun _ : Fin n => P) hV (fun _ => hPV)
    hmeas hbound net (fun k hk f hf => hmeas f (hsub k hk hf)) hnet hH hζ hsum
  refine ⟨A, hAm, hAP, fun S hS g hg => ?_⟩
  have h := hA S hS g hg
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hn'] at h

/-- `thm:dyadic` combined with `eq:penalty`: if the nets satisfy
`log |net k| ≤ A₀ + A₁ / r_k` for `k ≥ 1`, then with probability at least `1 - ζ`, for every
`g` of the class,
`Π g² ≤ 16 c₀ Π^{(n)} g² + (c₀ / n) [B² (A₀ + (4 / 3) log 2 + log (1 / ζ)) + 3 B A₁]`.
No summability hypothesis is needed. -/
@[blueprint "lem:lt-dyadic-penalty"
  (statement := /-- Under the hypotheses of \texttt{thm:dyadic} on the class, the common
  set and the nets, suppose $\log|\mathcal H_k|\le A_0+A_1/r_k$ for $k\ge1$. Then for
  $\zeta>0$, with probability at least $1-\zeta$, simultaneously for every
  $g\in\mathcal H$,
  \[
   \Pi g^2\le16c_0\Pi^{(n)}g^2+\frac{c_0}{n}
   \left[B^2\left(A_0+\frac{4}{3}\log2+\log(1/\zeta)\right)+3BA_1\right].
  \]
  -/)]
theorem thm_dyadic_penalty [MeasurableSpace U] {n : ℕ} (hn : 0 < n) (P : Measure U)
    [IsProbabilityMeasure P] {V : Set U} (hV : MeasurableSet V) (hPV : P Vᶜ = 0)
    {𝓗 : Set (U → ℝ)} (hmeas : ∀ g ∈ 𝓗, Measurable g) {B : ℝ}
    (hbound : ∀ g ∈ 𝓗, ∀ u ∈ V, 0 ≤ g u ∧ g u ≤ B)
    (net : ℕ → Finset (U → ℝ)) (hsub : ∀ k, 1 ≤ k → ↑(net k) ⊆ 𝓗)
    (hnet : ∀ k, 1 ≤ k → ∀ g ∈ 𝓗, ∃ f ∈ net k, ∀ u ∈ V, |g u - f u| ≤ dyadicScale B k / 4)
    {A₀ A₁ : ℝ} (hcard : ∀ k, 1 ≤ k → Real.log (net k).card ≤ A₀ + A₁ / dyadicScale B k)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ A : Set (Fin n → U), MeasurableSet A ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => P).real A ∧
      ∀ S ∈ A, ∀ g ∈ 𝓗,
        ∫ u, g u ^ 2 ∂P ≤ 16 * c₀ * empMean (fun u => g u ^ 2) S +
          c₀ / n * (B ^ 2 * (A₀ + 4 / 3 * Real.log 2 + Real.log (1 / ζ)) + 3 * B * A₁) := by
  /-- Take $H_k=\log|\mathcal H_k|\ge0$. By \texttt{eq:penalty} the series
  $\sum_{k\ge1}r_k^2D_k$ converges and is bounded as stated; apply \texttt{thm:dyadic}. -/
  obtain ⟨hsum, hpen⟩ := eq_penalty (B := B) (A₀ := A₀) (A₁ := A₁) (ζ := ζ)
    (H := fun k => Real.log (net k).card) (fun k _ => Real.log_natCast_nonneg _) hcard n
  obtain ⟨A, hAm, hAP, hA⟩ := thm_dyadic hn P hV hPV hmeas hbound net hsub hnet
    (H := fun k => Real.log (net k).card) (fun k _ => le_rfl) hζ hsum
  exact ⟨A, hAm, hAP, fun S hS g hg => (hA S hS g hg).trans (by linarith)⟩

/-! ### The one-step population bound -/

/-- The explicit bound of `eq_sample_explicit` is at most
`C (L + (1 + log (1 / ζ)) / n)` with `C = sampleConst B A₀ A₁`, for `L ≥ 0`, `n ≥ 1` and
`0 < ζ ≤ 1`. -/
@[blueprint "lem:lt-sample-const"
  (statement := /-- Let $n\ge1$, $0<\zeta\le1$, $L\ge0$ and
  $C=c_0\max\{16,B^2,B^2(A_0+\frac43\log2)+3BA_1\}$. Then
  \[
   16c_0L+\frac{c_0}{n}
   \left[B^2\left(A_0+\frac{4}{3}\log2+\log(1/\zeta)\right)+3BA_1\right]
   \le C\left(L+\frac{1+\log(1/\zeta)}{n}\right).
  \]
  -/)]
theorem sample_bound_le {B A₀ A₁ ζ L : ℝ} {n : ℕ} (hn : 0 < n) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hL : 0 ≤ L) :
    16 * c₀ * L +
        c₀ / n * (B ^ 2 * (A₀ + 4 / 3 * Real.log 2 + Real.log (1 / ζ)) + 3 * B * A₁) ≤
      sampleConst B A₀ A₁ * (L + (1 + Real.log (1 / ζ)) / n) := by
  /-- With $M=\max\{16,B^2,B^2(A_0+\frac43\log2)+3BA_1\}$ and $\log(1/\zeta)\ge0$:
  $16L\le ML$ and
  $B^2(A_0+\frac43\log2)+3BA_1+B^2\log(1/\zeta)\le M(1+\log(1/\zeta))$. -/
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hℓ : 0 ≤ Real.log (1 / ζ) := Real.log_nonneg (by rw [le_div_iff₀ hζ]; linarith)
  rw [sampleConst]
  set M : ℝ := max 16 (max (B ^ 2) (B ^ 2 * (A₀ + 4 / 3 * Real.log 2) + 3 * B * A₁)) with hM
  have h16 : 16 ≤ M := le_max_left _ _
  have hB2 : B ^ 2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hX : B ^ 2 * (A₀ + 4 / 3 * Real.log 2) + 3 * B * A₁ ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  have h1 : 16 * L ≤ M * L := mul_le_mul_of_nonneg_right h16 hL
  have h2 : B ^ 2 * (A₀ + 4 / 3 * Real.log 2 + Real.log (1 / ζ)) + 3 * B * A₁ ≤
      M * (1 + Real.log (1 / ζ)) := by
    have := mul_le_mul_of_nonneg_right hB2 hℓ
    linarith
  have h3 := div_le_div_of_nonneg_right h2 hn'.le
  calc 16 * c₀ * L +
        c₀ / n * (B ^ 2 * (A₀ + 4 / 3 * Real.log 2 + Real.log (1 / ζ)) + 3 * B * A₁)
      = c₀ * (16 * L +
          (B ^ 2 * (A₀ + 4 / 3 * Real.log 2 + Real.log (1 / ζ)) + 3 * B * A₁) / n) := by ring
    _ ≤ c₀ * (M * L + M * (1 + Real.log (1 / ζ)) / n) :=
        mul_le_mul_of_nonneg_left (by linarith) c₀_pos.le
    _ = c₀ * M * (L + (1 + Real.log (1 / ζ)) / n) := by ring

/-- The cardinality of an image is at most the cardinality of the set, on the logarithmic
scale (also when the set is empty, where both sides are `0`). -/
theorem log_card_image_le {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) :
    Real.log (s.image f).card ≤ Real.log s.card := by
  rcases Nat.eq_zero_or_pos (s.image f).card with h0 | hpos
  · rw [h0]
    simpa using Real.log_natCast_nonneg s.card
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Finset.card_image_le)

/-- The one-step population bound in explicit form: for a family `Φ θ` of maps indexed by
the parameters `θ` of a model class `M` and a fixed target `Φ_*`, if the one-step errors
`u ↦ dist (Φ θ u) (Φ_* u)` are measurable, bounded by `B` on a common set of probability one
and covered at every dyadic scale `r_k` by the errors of finitely many members with
`log |net k| ≤ A₀ + A₁ / r_k`, then with probability at least `1 - ζ` every member
satisfies
`L[Φ θ, Π] ≤ 16 c₀ \hat L_n[Φ θ] + (c₀ / n) [B² (A₀ + (4 / 3) log 2 + log (1 / ζ)) + 3 B A₁]`.

A class of maps `𝓜 : Set (U → U)` is the case `Θ = (U → U)`, `Φ = id`, `M = 𝓜`. -/
@[blueprint "lem:lt-sample-explicit"
  (statement := /-- Apply \texttt{thm:dyadic} and \texttt{eq:penalty} to
  $\mathcal H=\{e_1(\Phi;\cdot):\Phi\text{ in the model class}\}$ with a fixed target
  $\Phi_\ast$, where the model class is a family $\Phi_\theta$, $\theta\in M$. Let $n\ge1$
  and $u_{0,i}\sim\Pi_{\mathrm{train}}$ be i.i.d. Suppose that the one-step errors
  $e_1(\Phi_\theta;\cdot)$ are measurable and at most $B$ on a common measurable set of full
  training probability, and that for every $k\ge1$ there is a finite subset $M_k\subseteq M$
  with $\log|M_k|\le A_0+A_1/r_k$, $r_k=B2^{-k}$, such that for every $\theta\in M$ some
  $\vartheta\in M_k$ satisfies
  $|e_1(\Phi_\theta;u)-e_1(\Phi_\vartheta;u)|\le r_k/4$ on the common set. Then for
  $\zeta>0$, with probability at least $1-\zeta$, every $\Phi=\Phi_\theta$, $\theta\in M$,
  satisfies
  \[
   L[\Phi,\Pi_{\mathrm{train}}]\le16c_0\widehat L_n[\Phi]
   +\frac{c_0}{n}\left[
   B^2\left(A_0+\frac{4}{3}\log2+\log(1/\zeta)\right)+3BA_1\right].
  \]
  The covering condition holds if $\|\Phi_\theta(u)-\Phi_\vartheta(u)\|_X\le r_k/4$ on the
  common set: the target cancels. -/)]
theorem eq_sample_explicit [PseudoMetricSpace U] [MeasurableSpace U] {Θ : Type*} {n : ℕ}
    (hn : 0 < n) (P : Measure U) [IsProbabilityMeasure P] (Φstar : U → U) (Φ : Θ → U → U)
    {V : Set U} (hV : MeasurableSet V) (hPV : P Vᶜ = 0)
    {M : Set Θ} (hmeas : ∀ θ ∈ M, Measurable fun u => dist (Φ θ u) (Φstar u)) {B : ℝ}
    (hbound : ∀ θ ∈ M, ∀ u ∈ V, dist (Φ θ u) (Φstar u) ≤ B)
    (net : ℕ → Finset Θ) (hsub : ∀ k, 1 ≤ k → ↑(net k) ⊆ M)
    (hnet : ∀ k, 1 ≤ k → ∀ θ ∈ M, ∃ ϑ ∈ net k, ∀ u ∈ V,
      |dist (Φ θ u) (Φstar u) - dist (Φ ϑ u) (Φstar u)| ≤ dyadicScale B k / 4)
    {A₀ A₁ : ℝ} (hcard : ∀ k, 1 ≤ k → Real.log (net k).card ≤ A₀ + A₁ / dyadicScale B k)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ A : Set (Fin n → U), MeasurableSet A ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => P).real A ∧
      ∀ S ∈ A, ∀ θ ∈ M,
        risk (Φ θ) Φstar P 1 ≤ 16 * c₀ * empRisk (Φ θ) Φstar S +
          c₀ / n * (B ^ 2 * (A₀ + 4 / 3 * Real.log 2 + Real.log (1 / ζ)) + 3 * B * A₁) := by
  classical
  /-- Apply \texttt{lem:lt-dyadic-penalty} to the class
  $\mathcal H=\{e_1(\Phi_\theta;\cdot):\theta\in M\}$ with the nets
  $\mathcal H_k=\{e_1(\Phi_\vartheta;\cdot):\vartheta\in M_k\}$: $0\le e_1\le B$ on the
  common set, $|\mathcal H_k|\le|M_k|$, and $\Pi e_1(\Phi;\cdot)^2=L[\Phi,\Pi]$,
  $\Pi^{(n)}e_1(\Phi;\cdot)^2=\widehat L_n[\Phi]$. -/
  set e : Θ → U → ℝ := fun θ u => dist (Φ θ u) (Φstar u) with he
  obtain ⟨A, hAm, hAP, hA⟩ := thm_dyadic_penalty hn P hV hPV (𝓗 := e '' M) (B := B)
    (by rintro g ⟨θ, hθ, rfl⟩; exact hmeas θ hθ)
    (by rintro g ⟨θ, hθ, rfl⟩ u hu; exact ⟨dist_nonneg, hbound θ hθ u hu⟩)
    (fun k => (net k).image e)
    (by
      intro k hk g hg
      obtain ⟨ϑ, hϑ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
      exact ⟨ϑ, hsub k hk hϑ, rfl⟩)
    (by
      rintro k hk g ⟨θ, hθ, rfl⟩
      obtain ⟨ϑ, hϑ, h⟩ := hnet k hk θ hθ
      exact ⟨e ϑ, Finset.mem_image_of_mem e hϑ, h⟩)
    (fun k hk => (log_card_image_le (net k) e).trans (hcard k hk)) hζ
  refine ⟨A, hAm, hAP, fun S hS θ hθ => ?_⟩
  exact hA S hS (e θ) ⟨θ, hθ, rfl⟩

/-- `eq:sample` of the draft (a one-step population bound): under the envelope and covering
conditions of `eq_sample_explicit` and for `0 < ζ ≤ 1`, with probability at least `1 - ζ`
every member `Φ θ` of the class satisfies `L[Φ θ, Π] ≤ ε_n²` with
`ε_n² = C (\hat L_n[Φ θ] + (1 + log (1 / ζ)) / n)`, where `C = sampleConst B A₀ A₁` depends
only on `B`, `A₀`, `A₁`.

The event is fixed before the map, so the bound holds for any fit in the class (measurable
in the sample or not): this is `eq:good` with this `ε_n`. -/
@[blueprint "eq:sample"
  (statement := /-- Apply \texttt{thm:dyadic} and \texttt{eq:penalty} to
  $\mathcal H=\{e_1(\Phi;\cdot):\Phi\text{ in the model class}\}$ with a fixed target.
  If the envelope and covering conditions of \texttt{lem:lt-sample-explicit} hold and
  $0<\zeta_n\le1$, then with probability at least $1-\zeta_n$ every $\Phi$ in the class
  satisfies $L[\Phi,\Pi_{\mathrm{train}}]\le\varepsilon_n^2$ with
  \[
   \varepsilon_n^2=C\left(\widehat L_n[\Phi]+
   \frac{1+\log(1/\zeta_n)}{n}\right),\qquad
   C=c_0\max\left\{16,\ B^2,\ B^2\left(A_0+\tfrac43\log2\right)+3BA_1\right\},
  \]
  where $C$ depends only on $B,A_0,A_1$. In particular any fit $\widehat\Phi_n$ in the class
  satisfies
  $\mathbb P\{L[\widehat\Phi_n,\Pi_{\mathrm{train}}]\le\varepsilon_n^2\}\ge1-\zeta_n$.
  This is a one-sided bound. -/)]
theorem eq_sample [PseudoMetricSpace U] [MeasurableSpace U] {Θ : Type*} {n : ℕ}
    (hn : 0 < n) (P : Measure U) [IsProbabilityMeasure P] (Φstar : U → U) (Φ : Θ → U → U)
    {V : Set U} (hV : MeasurableSet V) (hPV : P Vᶜ = 0)
    {M : Set Θ} (hmeas : ∀ θ ∈ M, Measurable fun u => dist (Φ θ u) (Φstar u)) {B : ℝ}
    (hbound : ∀ θ ∈ M, ∀ u ∈ V, dist (Φ θ u) (Φstar u) ≤ B)
    (net : ℕ → Finset Θ) (hsub : ∀ k, 1 ≤ k → ↑(net k) ⊆ M)
    (hnet : ∀ k, 1 ≤ k → ∀ θ ∈ M, ∃ ϑ ∈ net k, ∀ u ∈ V,
      |dist (Φ θ u) (Φstar u) - dist (Φ ϑ u) (Φstar u)| ≤ dyadicScale B k / 4)
    {A₀ A₁ : ℝ} (hcard : ∀ k, 1 ≤ k → Real.log (net k).card ≤ A₀ + A₁ / dyadicScale B k)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    ∃ A : Set (Fin n → U), MeasurableSet A ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => P).real A ∧
      ∀ S ∈ A, ∀ θ ∈ M,
        risk (Φ θ) Φstar P 1 ≤
          sampleConst B A₀ A₁ * (empRisk (Φ θ) Φstar S + (1 + Real.log (1 / ζ)) / n) := by
  /-- On the event of \texttt{lem:lt-sample-explicit},
  $L[\Phi,\Pi]\le16c_0\widehat L_n[\Phi]+\frac{c_0}{n}[\dots]$; conclude by
  \texttt{lem:lt-sample-const} with $L=\widehat L_n[\Phi]\ge0$. -/
  obtain ⟨A, hAm, hAP, hA⟩ :=
    eq_sample_explicit hn P Φstar Φ hV hPV hmeas hbound net hsub hnet hcard hζ
  refine ⟨A, hAm, hAP, fun S hS θ hθ => (hA S hS θ hθ).trans ?_⟩
  refine sample_bound_le hn hζ hζ1 ?_
  rw [empRisk]
  positivity

/-! ### Non-vacuity

A single measurable function with values in `[0, B]` is a class that is its own net at every
scale (`A₀ = A₁ = 0`): the hypotheses of `thm_dyadic_penalty` can be satisfied, and the bound
reads `Π g² ≤ 16 c₀ Π^{(n)} g² + (c₀ / n) B² ((4 / 3) log 2 + log (1 / ζ))`. -/

example [MeasurableSpace U] {n : ℕ} (hn : 0 < n) (P : Measure U) [IsProbabilityMeasure P]
    {g : U → ℝ} (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hgB : ∀ u, 0 ≤ g u ∧ g u ≤ B)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ A : Set (Fin n → U), MeasurableSet A ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => P).real A ∧
      ∀ S ∈ A, ∫ u, g u ^ 2 ∂P ≤ 16 * c₀ * empMean (fun u => g u ^ 2) S +
        c₀ / n * (B ^ 2 * (4 / 3 * Real.log 2 + Real.log (1 / ζ))) := by
  obtain ⟨A, hAm, hAP, hA⟩ := thm_dyadic_penalty hn P MeasurableSet.univ (by simp)
    (𝓗 := {g}) (B := B) (by rintro f rfl; exact hg) (by rintro f rfl u _; exact hgB u)
    (fun _ => {g}) (by intro k _; simp)
    (by
      rintro k _ f rfl
      exact ⟨f, by simp, fun u _ => by
        simpa using div_nonneg (dyadicScale_nonneg hB k) (by norm_num : (0 : ℝ) ≤ 4)⟩)
    (A₀ := 0) (A₁ := 0) (by intro k _; simp) hζ
  exact ⟨A, hAm, hAP, fun S hS => by simpa using hA S hS g rfl⟩

end LongTime
