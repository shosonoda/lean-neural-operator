import NeuralOperator.Setting.Rademacher
import NeuralOperator.ToFoML.BlockRademacher

/-!
# Uniform deviation of the block empirical risk (Remark D.1)

Theorem module for `rem:uniform-deviation` (Remark D.1) and the two one-sided estimates used in
the proof of `thm:generalization` (Theorem 5.1).

The sample consists of `n` independent blocks `(W_i, z_{i,1}, …, z_{i,q}) ∼ ν ⊗ μ^{⊗q}`; the
block losses `φ_i(b) = (1/q) ∑_j |b(a_i, z_{i,j}) - y_{i,j}|²` take values in `[0, 4M²]`.

## Statements

* `rem_uniform_deviation`: for a sup-norm separable class of jointly measurable
  `[-M, M]`-valued functions and a jointly measurable `[-M, M]`-valued target, there is a
  measurable event of probability at least `1 - ζ` on which, for every member of the class,
  `|L[b] - L̂[b]| ≤ 16 M R̂_S(𝓑) + 12 M² √(log (4 / ζ) / (2 n))`.
* `rem_uniform_deviation_paper`: the form of the paper,
  `|L[b] - L̂[b]| ≤ C M R̂_S(𝓑) + C M² √(log (2 / ζ) / n)` with `C = 16`
  (`sqrt_log_four_div_le`: `√(log (4 / ζ) / (2 n)) ≤ √(log (2 / ζ) / n)` for `0 < ζ ≤ 1`).
* `uniform_deviation_oneSided`: the one-sided form, `L[b] - L̂[b] ≤ 16 M R̂_S(𝓑) +
  12 M² √(log (2 / ζ) / (2 n))` for every member of the class, on an event of probability at
  least `1 - ζ`.
* `fixed_deviation`: Hoeffding's inequality for one function, `L̂[b₀] - L[b₀] ≤
  4 M² √(log (1 / ζ) / (2 n))` on an event of probability at least `1 - ζ`.

## Proof

A block is one observation of the law `ν ⊗ μ^{⊗q}`, and `blockLoss inp y b` is the block loss
`φ(b)`: its mean is `L[b]` (`integral_blockLoss`), the empirical mean over the `n` blocks is
`L̂[b]`, and the centred block losses `φ(b) - 2M²` take values in `[-2M², 2M²]`.

1. `exists_event_signed_countable`: one-sided uniform deviation of a countable class with the
   observed Rademacher complexity (FoML: symmetrization and McDiarmid, twice): off an event of
   probability `2 exp (-n ε² / (8 M⁴))`, `sup_b s (L̂[b] - L[b]) ≤ 2 R̂_n(φ ∘ 𝓑)(S) + 3 ε`
   for a sign `s = ±1`. Vector contraction (Maurer, constant `√3`): `φ` is `4M / √q`-Lipschitz
   for the Euclidean norm of `ℝ^q` on `[-M, M]^q` (`abs_blockLoss_sub_le_sqrt`), hence
   `R̂_n(φ ∘ 𝓑)(S) ≤ 4 √3 M R̂_S(𝓑) ≤ 8 M R̂_S(𝓑)` sample by sample.
2. `exists_event_signed`: sup-norm separability reduces the class to a countable dense
   subclass; the risks are `4M`-Lipschitz for the sup norm, and the Rademacher complexity of
   the subclass is at most that of the class.
3. `uniform_deviation_signed`: `ε = 4 M² √(log (2 / ζ) / (2 n))` gives the one-sided statement
   for both signs; `uniform_deviation_oneSided` is the sign `s = -1`, and
   `rem_uniform_deviation` is the intersection of the two one-sided events with `ζ / 2` each.
4. `fixed_deviation`: for one function, Hoeffding's inequality for the empirical mean of the
   centred block loss (`BlockRademacher.measureReal_empiricalMean_sub_ge_le`, from FoML's
   McDiarmid inequality): `exp (-n t² / (8 M⁴)) = ζ` for `t = 4 M² √(log (1 / ζ) / (2 n))`.

The general lemmas (Boolean signs versus FoML's signs, vector contraction for FoML's
complexity, Hoeffding for one function) are in `NeuralOperator.ToFoML.BlockRademacher`.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace NeuralOperator

/-! ### The block loss -/

section BlockLoss

variable {W 𝒳 Z ι : Type*} {n q : ℕ}

/-- The block loss `φ(b)(w, z₁, …, z_q) = (1/q) ∑_j |b(A(w), z_j) - y(w, z_j)|²` of a function
`b₀ : 𝒳 → Z → ℝ` on one trajectory block. -/
@[blueprint "def:no-block-loss"
  (title := /-- Block loss -/)
  (statement := /-- For $b:\mathcal X\times Q_T\to\mathbb R$, the block loss of $b$ on a
    trajectory block $(w,z_1,\dots,z_q)$ is
    \[
      \phi(b)(w,z_1,\dots,z_q):=\frac1q\sum_{j=1}^q\ell\bigl(b(A(w),z_j),y(w,z_j)\bigr).
    \]
    The empirical risk $\widehat L_{\mathcal X,n,q}[b]$ is the empirical mean of $\phi(b)$
    over the $n$ blocks. If $b$ and $y$ take values in $[-M,M]$, then
    $0\le\phi(b)\le4M^2$. -/)]
noncomputable def blockLoss (inp : W → 𝒳) (y : W → Z → ℝ) (b₀ : 𝒳 → Z → ℝ)
    (p : W × (Fin q → Z)) : ℝ :=
  (q : ℝ)⁻¹ * ∑ j : Fin q, sqLoss (b₀ (inp p.1) (p.2 j)) (y p.1 (p.2 j))

/-- The empirical risk is the empirical mean of the block losses. -/
theorem empRiskObs_eq_blockLoss (inp : W → 𝒳) (y : W → Z → ℝ) (b₀ : 𝒳 → Z → ℝ)
    (S : BlockSample n q W Z) :
    empRiskObs inp y b₀ S = (n : ℝ)⁻¹ * ∑ k : Fin n, blockLoss inp y b₀ (S k) :=
  rfl

theorem blockLoss_nonneg (inp : W → 𝒳) (y : W → Z → ℝ) (b₀ : 𝒳 → Z → ℝ)
    (p : W × (Fin q → Z)) : 0 ≤ blockLoss inp y b₀ p :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => sqLoss_nonneg _ _)

theorem blockLoss_le {M : ℝ} {inp : W → 𝒳} {y : W → Z → ℝ} {b₀ : 𝒳 → Z → ℝ}
    (hy : ∀ w z, |y w z| ≤ M) (hb₀ : ∀ a z, |b₀ a z| ≤ M) (p : W × (Fin q → Z)) :
    blockLoss inp y b₀ p ≤ 4 * M ^ 2 := by
  have h : ∑ j : Fin q, sqLoss (b₀ (inp p.1) (p.2 j)) (y p.1 (p.2 j)) ≤ q * (4 * M ^ 2) :=
    calc ∑ j : Fin q, sqLoss (b₀ (inp p.1) (p.2 j)) (y p.1 (p.2 j))
        ≤ ∑ _j : Fin q, 4 * M ^ 2 := Finset.sum_le_sum fun j _ => sqLoss_le (hb₀ _ _) (hy _ _)
      _ = q * (4 * M ^ 2) := by simp
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [blockLoss, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    positivity
  · have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    rw [blockLoss, inv_mul_le_iff₀ hq']
    exact h

/-- The centred block loss `φ(b) - 2M²` takes values in `[-2M², 2M²]`. -/
theorem abs_blockLoss_sub_le_const {M : ℝ} {inp : W → 𝒳} {y : W → Z → ℝ} {b₀ : 𝒳 → Z → ℝ}
    (hy : ∀ w z, |y w z| ≤ M) (hb₀ : ∀ a z, |b₀ a z| ≤ M) (p : W × (Fin q → Z)) :
    |blockLoss inp y b₀ p - 2 * M ^ 2| ≤ 2 * M ^ 2 :=
  abs_le.2 ⟨by linarith [blockLoss_nonneg inp y b₀ p],
    by linarith [blockLoss_le (inp := inp) hy hb₀ p]⟩

theorem empRiskObs_nonneg (inp : W → 𝒳) (y : W → Z → ℝ) (b₀ : 𝒳 → Z → ℝ)
    (S : BlockSample n q W Z) : 0 ≤ empRiskObs inp y b₀ S :=
  empRisk_nonneg y (lift inp b₀) S

theorem empRiskObs_le {M : ℝ} {inp : W → 𝒳} {y : W → Z → ℝ} {b₀ : 𝒳 → Z → ℝ}
    (hy : ∀ w z, |y w z| ≤ M) (hb₀ : ∀ a z, |b₀ a z| ≤ M) (S : BlockSample n q W Z) :
    empRiskObs inp y b₀ S ≤ 4 * M ^ 2 := by
  have h : ∑ k : Fin n, blockLoss inp y b₀ (S k) ≤ n * (4 * M ^ 2) :=
    calc ∑ k : Fin n, blockLoss inp y b₀ (S k)
        ≤ ∑ _k : Fin n, 4 * M ^ 2 := Finset.sum_le_sum fun k _ => blockLoss_le hy hb₀ (S k)
      _ = n * (4 * M ^ 2) := by simp
  rw [empRiskObs_eq_blockLoss]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    positivity
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [inv_mul_le_iff₀ hn']
    exact h

/-- The difference of the block losses of two functions is at most `4M` times the mean of the
absolute differences of their values at the `q` query points of the block. -/
theorem abs_blockLoss_sub_le_sum {M : ℝ} {inp : W → 𝒳} {y : W → Z → ℝ} {b₁ b₂ : 𝒳 → Z → ℝ}
    (hy : ∀ w z, |y w z| ≤ M) (hb₁ : ∀ a z, |b₁ a z| ≤ M) (hb₂ : ∀ a z, |b₂ a z| ≤ M)
    (p : W × (Fin q → Z)) :
    |blockLoss inp y b₁ p - blockLoss inp y b₂ p| ≤
      (q : ℝ)⁻¹ * (4 * M * ∑ j : Fin q, |b₁ (inp p.1) (p.2 j) - b₂ (inp p.1) (p.2 j)|) := by
  have hq : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  unfold blockLoss
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hq, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => abs_sqLoss_sub_le (hb₁ _ _) (hb₂ _ _) (hy _ _))) hq

/-- **The block loss is `4M / √q`-Lipschitz for the Euclidean norm** of the vector of the `q`
values of the function on the block. -/
@[blueprint "lem:no-block-loss-lipschitz"
  (title := /-- The block loss is Lipschitz for the Euclidean norm -/)
  (statement := /-- Let $q\ge1$ and let $b_1,b_2:\mathcal X\times Q_T\to[-M,M]$ and $y$ be
    $[-M,M]$-valued. For every block $(w,z_1,\dots,z_q)$,
    \[
      |\phi(b_1)-\phi(b_2)|(w,z_1,\dots,z_q)
      \le\frac{4M}{\sqrt q}\Bigl(\sum_{j=1}^q|b_1(A(w),z_j)-b_2(A(w),z_j)|^2\Bigr)^{1/2}.
    \] -/)]
theorem abs_blockLoss_sub_le_sqrt {M : ℝ} (hq : 0 < q) {inp : W → 𝒳} {y : W → Z → ℝ}
    {b₁ b₂ : 𝒳 → Z → ℝ} (hy : ∀ w z, |y w z| ≤ M) (hb₁ : ∀ a z, |b₁ a z| ≤ M)
    (hb₂ : ∀ a z, |b₂ a z| ≤ M) (p : W × (Fin q → Z)) :
    |blockLoss inp y b₁ p - blockLoss inp y b₂ p| ≤
      4 * M / √(q : ℝ) *
        √(∑ j : Fin q, (b₁ (inp p.1) (p.2 j) - b₂ (inp p.1) (p.2 j)) ^ 2) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hy p.1 (p.2 ⟨0, hq⟩))
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hsq : (0 : ℝ) < √(q : ℝ) := Real.sqrt_pos.2 hq'
  set d : Fin q → ℝ := fun j => b₁ (inp p.1) (p.2 j) - b₂ (inp p.1) (p.2 j) with hd
  /-- Step 1 (Cauchy--Schwarz). With $d_j=b_1(A(w),z_j)-b_2(A(w),z_j)$,
  $\sum_j|d_j|\le\sqrt q\,(\sum_jd_j^2)^{1/2}$. -/
  have h2 : ∑ j, |d j| ≤ √(q : ℝ) * √(∑ j, d j ^ 2) := by
    rw [← Real.sqrt_mul hq'.le]
    refine Real.le_sqrt_of_sq_le ?_
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q))) (f := fun j => |d j|)
    simpa [sq_abs] using h
  have hinv : (q : ℝ)⁻¹ = (√(q : ℝ))⁻¹ * (√(q : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hq'.le]
  /-- Step 2. The squared loss is $4M$-Lipschitz in the prediction on $[-M,M]$, so
  $|\phi(b_1)-\phi(b_2)|\le\frac1q\sum_j4M|d_j|\le\frac{4M}{\sqrt q}(\sum_jd_j^2)^{1/2}$. -/
  calc |blockLoss inp y b₁ p - blockLoss inp y b₂ p|
      ≤ (q : ℝ)⁻¹ * (4 * M * ∑ j, |d j|) := abs_blockLoss_sub_le_sum hy hb₁ hb₂ p
    _ ≤ (q : ℝ)⁻¹ * (4 * M * (√(q : ℝ) * √(∑ j, d j ^ 2))) := by gcongr
    _ = 4 * M / √(q : ℝ) * √(∑ j, d j ^ 2) := by
        rw [hinv]
        field_simp

/-- The block loss is `4M`-Lipschitz for the sup norm of the function. -/
theorem abs_blockLoss_sub_le {M η : ℝ} (hM : 0 ≤ M) (hq : 0 < q) {inp : W → 𝒳} {y : W → Z → ℝ}
    {b₁ b₂ : 𝒳 → Z → ℝ} (hy : ∀ w z, |y w z| ≤ M) (hb₁ : ∀ a z, |b₁ a z| ≤ M)
    (hb₂ : ∀ a z, |b₂ a z| ≤ M) (hη : ∀ a z, |b₁ a z - b₂ a z| ≤ η) (p : W × (Fin q → Z)) :
    |blockLoss inp y b₁ p - blockLoss inp y b₂ p| ≤ 4 * M * η := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  calc |blockLoss inp y b₁ p - blockLoss inp y b₂ p|
      ≤ (q : ℝ)⁻¹ * (4 * M * ∑ j : Fin q, |b₁ (inp p.1) (p.2 j) - b₂ (inp p.1) (p.2 j)|) :=
        abs_blockLoss_sub_le_sum hy hb₁ hb₂ p
    _ ≤ (q : ℝ)⁻¹ * (4 * M * ∑ _j : Fin q, η) := by
        gcongr with j _
        exact hη _ _
    _ = 4 * M * η := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- The empirical risk is `4M`-Lipschitz for the sup norm of the function. -/
@[blueprint "lem:no-emp-risk-sup-lipschitz"
  (title := /-- The empirical risk is Lipschitz for the sup norm -/)
  (statement := /-- Let $n,q\ge1$, $M\ge0$, and let $b_1,b_2:\mathcal X\times Q_T\to[-M,M]$
    and $y$ be $[-M,M]$-valued with $\sup_{a,z}|b_1(a,z)-b_2(a,z)|\le\eta$. Then
    $|\widehat L_{\mathcal X,n,q}[b_1]-\widehat L_{\mathcal X,n,q}[b_2]|\le4M\eta$ on every
    sample. -/)]
theorem abs_empRiskObs_sub_le {M η : ℝ} (hM : 0 ≤ M) (hn : 0 < n) (hq : 0 < q) {inp : W → 𝒳}
    {y : W → Z → ℝ} {b₁ b₂ : 𝒳 → Z → ℝ} (hy : ∀ w z, |y w z| ≤ M) (hb₁ : ∀ a z, |b₁ a z| ≤ M)
    (hb₂ : ∀ a z, |b₂ a z| ≤ M) (hη : ∀ a z, |b₁ a z - b₂ a z| ≤ η) (S : BlockSample n q W Z) :
    |empRiskObs inp y b₁ S - empRiskObs inp y b₂ S| ≤ 4 * M * η := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 hn'.le
  rw [empRiskObs_eq_blockLoss, empRiskObs_eq_blockLoss, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg hn0]
  calc (n : ℝ)⁻¹ * |∑ k : Fin n, (blockLoss inp y b₁ (S k) - blockLoss inp y b₂ (S k))|
      ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n, 4 * M * η :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ => abs_blockLoss_sub_le hM hq hy hb₁ hb₂ hη (S k))) hn0
    _ = 4 * M * η := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

variable [MeasurableSpace W] [MeasurableSpace Z]

/-- The population risk is `4M`-Lipschitz for the sup norm of the function. -/
@[blueprint "lem:no-risk-sup-lipschitz"
  (title := /-- The population risk is Lipschitz for the sup norm -/)
  (statement := /-- Let $M\ge0$, and let $b_1,b_2:\mathcal X\times Q_T\to[-M,M]$ and $y$ be
    $[-M,M]$-valued and jointly measurable with $\sup_{a,z}|b_1(a,z)-b_2(a,z)|\le\eta$. Then
    $|L_{\mathcal X}[b_1]-L_{\mathcal X}[b_2]|\le4M\eta$. -/)]
theorem abs_riskObs_sub_le (ν : Measure W) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] {M η : ℝ} (hM : 0 ≤ M) {inp : W → 𝒳} {y : W → Z → ℝ}
    {b₁ b₂ : 𝒳 → Z → ℝ} (hy : ∀ w z, |y w z| ≤ M) (hb₁ : ∀ a z, |b₁ a z| ≤ M)
    (hb₂ : ∀ a z, |b₂ a z| ≤ M) (hy_meas : Measurable (Function.uncurry y))
    (hb₁_meas : Measurable (Function.uncurry (lift inp b₁)))
    (hb₂_meas : Measurable (Function.uncurry (lift inp b₂)))
    (hη : ∀ a z, |b₁ a z - b₂ a z| ≤ η) :
    |riskObs ν μ inp y b₁ - riskObs ν μ inp y b₂| ≤ 4 * M * η := by
  have h1 : Integrable (fun p : W × Z => sqLoss (b₁ (inp p.1) p.2) (y p.1 p.2)) (ν.prod μ) :=
    integrable_sqLoss ν μ hb₁_meas hy_meas (fun v z => hb₁ (inp v) z) hy
  have h2 : Integrable (fun p : W × Z => sqLoss (b₂ (inp p.1) p.2) (y p.1 p.2)) (ν.prod μ) :=
    integrable_sqLoss ν μ hb₂_meas hy_meas (fun v z => hb₂ (inp v) z) hy
  /-- The integrands are integrable and differ by at most $4M\eta$ pointwise, because the
  squared loss is $4M$-Lipschitz in the prediction on $[-M,M]$; integrate over the
  probability measure $\nu\otimes\mu$. -/
  have h := norm_integral_le_of_norm_le_const (μ := ν.prod μ) (C := 4 * M * η)
    (f := fun p : W × Z => sqLoss (b₁ (inp p.1) p.2) (y p.1 p.2) -
      sqLoss (b₂ (inp p.1) p.2) (y p.1 p.2))
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]
      exact (abs_sqLoss_sub_le (hb₁ _ _) (hb₂ _ _) (hy _ _)).trans
        (mul_le_mul_of_nonneg_left (hη _ _) (by positivity)))
  rw [integral_sub h1 h2, Real.norm_eq_abs] at h
  simpa [riskObs, lift] using h

/-- The block loss is a measurable function of the block. -/
theorem measurable_blockLoss {inp : W → 𝒳} {y : W → Z → ℝ} {b₀ : 𝒳 → Z → ℝ}
    (hy_meas : Measurable (Function.uncurry y))
    (hb₀_meas : Measurable (Function.uncurry (lift inp b₀))) :
    Measurable (blockLoss (q := q) inp y b₀) := by
  have hg : Measurable fun p : W × Z => sqLoss (b₀ (inp p.1) p.2) (y p.1 p.2) :=
    (hb₀_meas.sub hy_meas).pow_const 2
  unfold blockLoss
  refine (Finset.measurable_fun_sum _ fun j _ => ?_).const_mul _
  exact hg.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))

/-- The empirical risk is a measurable function of the sample. -/
theorem measurable_empRiskObs {inp : W → 𝒳} {y : W → Z → ℝ} {b₀ : 𝒳 → Z → ℝ}
    (hy_meas : Measurable (Function.uncurry y))
    (hb₀_meas : Measurable (Function.uncurry (lift inp b₀))) :
    Measurable fun S : BlockSample n q W Z => empRiskObs inp y b₀ S := by
  simp only [empRiskObs_eq_blockLoss]
  exact (Finset.measurable_fun_sum _ fun k _ =>
    (measurable_blockLoss hy_meas hb₀_meas).comp (measurable_pi_apply k)).const_mul _

/-- **The mean of the block loss is the population risk.** -/
@[blueprint "lem:no-block-loss-mean"
  (title := /-- The mean of the block loss is the population risk -/)
  (statement := /-- Let $q\ge1$ and let $b:\mathcal X\times Q_T\to[-M,M]$ and $y$ be
    $[-M,M]$-valued and jointly measurable. Then
    \[
      \int\phi(b)\,d(\nu\otimes\mu^{\otimes q})=L_{\mathcal X}[b].
    \] -/)]
theorem integral_blockLoss (ν : Measure W) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (hq : 0 < q) {M : ℝ} {inp : W → 𝒳} {y : W → Z → ℝ}
    {b₀ : 𝒳 → Z → ℝ} (hy : ∀ w z, |y w z| ≤ M) (hb₀ : ∀ a z, |b₀ a z| ≤ M)
    (hy_meas : Measurable (Function.uncurry y))
    (hb₀_meas : Measurable (Function.uncurry (lift inp b₀))) :
    ∫ p, blockLoss (q := q) inp y b₀ p ∂(ν.prod (Measure.pi fun _ : Fin q => μ)) =
      riskObs ν μ inp y b₀ := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hg : Measurable fun p : W × Z => sqLoss (b₀ (inp p.1) p.2) (y p.1 p.2) :=
    (hb₀_meas.sub hy_meas).pow_const 2
  have hgi := integrable_sqLoss ν μ hb₀_meas hy_meas (fun v z => hb₀ (inp v) z) hy
  /-- Step 1. For every $j$ the map $(w,z_1,\dots,z_q)\mapsto(w,z_j)$ sends
  $\nu\otimes\mu^{\otimes q}$ to $\nu\otimes\mu$ (\texttt{lem:tf-block-coordinate}), so the
  $j$-th term of the block loss is integrable with integral $L_{\mathcal X}[b]$. -/
  have hk : ∀ j : Fin q, ∫ p : W × (Fin q → Z), sqLoss (b₀ (inp p.1) (p.2 j)) (y p.1 (p.2 j))
      ∂(ν.prod (Measure.pi fun _ : Fin q => μ)) = riskObs ν μ inp y b₀ := fun j =>
    BlockRademacher.integral_prod_eval ν μ j hg.aestronglyMeasurable
  have hint : ∀ j : Fin q, Integrable
      (fun p : W × (Fin q → Z) => sqLoss (b₀ (inp p.1) (p.2 j)) (y p.1 (p.2 j)))
      (ν.prod (Measure.pi fun _ : Fin q => μ)) := fun j =>
    (BlockRademacher.measurePreserving_prod_eval ν μ j).integrable_comp_of_integrable hgi
  /-- Step 2. The mean of the $q$ equal integrals is $L_{\mathcal X}[b]$ ($q\ge1$). -/
  unfold blockLoss
  rw [integral_const_mul, integral_finsetSum _ fun j _ => hint j]
  simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The deviation of the empirical mean of the signed centred block losses
`s (φ(b) - 2M²)` from their mean is `s (L̂[b] - L[b])`. -/
@[blueprint "lem:no-block-loss-deviation"
  (title := /-- Deviation of the centred block losses -/)
  (statement := /-- Let $n,q\ge1$ and let $b:\mathcal X\times Q_T\to[-M,M]$ and $y$ be
    $[-M,M]$-valued and jointly measurable. For $s\in\mathbb R$ and a sample
    $(x_1,\dots,x_n)$ of $n$ blocks, the empirical mean of $f:=s(\phi(b)-2M^2)$ minus its mean
    is the signed deviation of the risks:
    \[
      \frac1n\sum_{k=1}^nf(x_k)-\int f\,d(\nu\otimes\mu^{\otimes q})
      =s\bigl(\widehat L_{\mathcal X,n,q}[b]-L_{\mathcal X}[b]\bigr).
    \] -/)]
theorem empMean_blockLoss_sub_integral (ν : Measure W) [IsProbabilityMeasure ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] (hn : 0 < n) (hq : 0 < q) {M : ℝ} {inp : W → 𝒳} {y : W → Z → ℝ}
    {b₀ : 𝒳 → Z → ℝ} (hy : ∀ w z, |y w z| ≤ M) (hb₀ : ∀ a z, |b₀ a z| ≤ M)
    (hy_meas : Measurable (Function.uncurry y))
    (hb₀_meas : Measurable (Function.uncurry (lift inp b₀))) (s : ℝ)
    (S : BlockSample n q W Z) :
    (n : ℝ)⁻¹ * ∑ k : Fin n, s * (blockLoss inp y b₀ (S k) - 2 * M ^ 2) -
        ∫ p, s * (blockLoss (q := q) inp y b₀ p - 2 * M ^ 2)
          ∂(ν.prod (Measure.pi fun _ : Fin q => μ)) =
      s * (empRiskObs inp y b₀ S - riskObs ν μ inp y b₀) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hint : Integrable (blockLoss (q := q) inp y b₀)
      (ν.prod (Measure.pi fun _ : Fin q => μ)) :=
    FoML.ToFoML.integrable_of_measurable_of_abs_le (measurable_blockLoss hy_meas hb₀_meas)
      (C := 4 * M ^ 2) fun p => by
        rw [abs_of_nonneg (blockLoss_nonneg inp y b₀ p)]
        exact blockLoss_le hy hb₀ p
  /-- The block loss is bounded and measurable, hence integrable, with mean
  $L_{\mathcal X}[b]$ (\texttt{lem:no-block-loss-mean}); its empirical mean over the blocks is
  $\widehat L_{\mathcal X,n,q}[b]$, and the constant $2M^2$ cancels ($n\ge1$). -/
  rw [integral_const_mul, integral_sub hint (integrable_const _),
    integral_blockLoss ν μ hq hy hb₀ hy_meas hb₀_meas, empRiskObs_eq_blockLoss]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  field_simp
  ring

end BlockLoss

/-! ### The Rademacher complexity of the class on the observed sample -/

section Rademacher

variable {W 𝒳 Z ι : Type*} {n q : ℕ}

/-- The empirical Rademacher complexity of a nonempty uniformly bounded class is nonnegative. -/
@[blueprint "lem:no-rademacher-nonneg"
  (title := /-- The empirical Rademacher complexity is nonnegative -/)
  (statement := /-- Let $\mathcal B\neq\emptyset$ be a class of functions
    $\mathcal X\times Q_T\to[-M,M]$, $M\ge0$. Then
    $\widehat{\mathfrak R}^{\rm pt}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal B)\ge0$ for every
    sample. -/)]
theorem empRademacherPt_nonneg [Nonempty ι] {M : ℝ} (hM : 0 ≤ M) (b : ι → 𝒳 → Z → ℝ)
    (S : BlockSample n q 𝒳 Z) (hb : ∀ i a z, |b i a z| ≤ M) : 0 ≤ empRademacherPt b S := by
  /-- The Rademacher sums are bounded by $M$ and change sign when all the signs are flipped;
  apply \texttt{lem:tf-sum-sup-odd-nonneg}. -/
  unfold empRademacherPt
  refine mul_nonneg (by positivity) ?_
  refine BlockRademacher.sum_iSup_nonneg_of_odd
    (Equiv.piCongrRight fun _ : Fin n => Equiv.piCongrRight fun _ : Fin q => Equiv.boolNot)
    (fun σ i => rademacherSum σ (b i) S) (fun σ i => ?_)
    (fun σ => bddAbove_rademacherSum σ S hM fun k i j => hb k _ _)
  unfold rademacherSum
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- The empirical Rademacher complexity of a subfamily is at most that of the family. -/
theorem empRademacher_comp_le {κ : Type*} [Nonempty κ] (e : κ → ι) {M : ℝ} (hM : 0 ≤ M)
    (b : ι → 𝒳 → Z → ℝ) (S : BlockSample n q 𝒳 Z) (hb : ∀ i a z, |b i a z| ≤ M) :
    empRademacher (fun k => b (e k)) S ≤ empRademacher b S := by
  unfold empRademacher empRademacherPt
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun σ _ => ?_) (by positivity)) (Real.sqrt_nonneg _)
  exact ciSup_le fun k => le_ciSup (bddAbove_rademacherSum σ S hM fun k i j => hb k _ _) (e k)

/-- The average over the sign patterns of the suprema of the unnormalized Rademacher sums is
`n q R̂^pt_S(𝓑)`. -/
theorem inv_mul_sum_iSup_eq (hn : 0 < n) (hq : 0 < q) (c : ι → 𝒳 → Z → ℝ)
    (S : BlockSample n q 𝒳 Z) :
    ((2 : ℝ) ^ (n * q))⁻¹ * ∑ σ : Fin n → Fin q → Bool,
        ⨆ t, ∑ k, ∑ j, (if σ k j then (1 : ℝ) else -1) * c t (S k).1 ((S k).2 j) =
      n * q * empRademacherPt c S := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hnq : (0 : ℝ) < n * q := by positivity
  unfold empRademacherPt rademacherSum
  simp only [← Real.mul_iSup_of_nonneg (inv_nonneg.2 hnq.le), ← Finset.mul_sum]
  rw [mul_left_comm (((2 : ℝ) ^ (n * q))⁻¹), ← mul_assoc, mul_inv_cancel₀ hnq.ne', one_mul]
  rfl

/-- The empirical Rademacher complexity of a countable jointly measurable class on the
observed sample is a measurable function of the sample. -/
theorem measurable_empRademacher_mapInput [MeasurableSpace W] [MeasurableSpace Z] [Countable ι]
    {inp : W → 𝒳} {c : ι → 𝒳 → Z → ℝ}
    (hc_meas : ∀ i, Measurable (Function.uncurry (lift inp (c i)))) :
    Measurable fun S : BlockSample n q W Z => empRademacher c (S.mapInput inp) := by
  unfold empRademacher empRademacherPt rademacherSum
  refine ((Finset.measurable_fun_sum _ fun σ _ => Measurable.iSup fun i =>
    (Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun j _ =>
      Measurable.const_mul ?_ _).const_mul _).const_mul _).const_mul _
  exact (hc_meas i).comp ((measurable_pi_apply k).fst.prodMk
    ((measurable_pi_apply j).comp (measurable_pi_apply k).snd))

end Rademacher

/-! ### Signed one-sided deviation -/

section Signed

variable {W 𝒳 Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]

/-- **One-sided uniform deviation of a countable class**, with a sign `s = ±1` and a free
deviation parameter `ε`: off an event of probability `2 exp (-n ε² / (8 M⁴))`, every member
satisfies `s (L̂[c] - L[c]) ≤ 16 M R̂_S(𝓒) + 3 ε`. -/
@[blueprint "lem:no-uniform-deviation-countable"
  (title := /-- One-sided uniform deviation of a countable class -/)
  (statement := /-- Let $M>0$, $n,q\ge1$, and let $\mathcal C=\{c_i\}_{i\in I}$ be a countable
    nonempty family of functions $\mathcal X\times Q_T\to[-M,M]$ such that the functions
    $(w,z)\mapsto c_i(A(w),z)$ and the $[-M,M]$-valued target $y$ are jointly measurable. Let
    $s\in\{+1,-1\}$ and $\varepsilon\ge0$. There is a measurable event of probability at
    least $1-2\exp\bigl(-n\varepsilon^2/(8M^4)\bigr)$ on which, for every $i\in I$,
    \[
      s\bigl(\widehat L_{\mathcal X,n,q}[c_i]-L_{\mathcal X}[c_i]\bigr)
      \le 16M\,\widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal C)+3\varepsilon .
    \] -/)]
theorem exists_event_signed_countable {κ : Type*} [Countable κ] [Nonempty κ]
    (ν : Measure W) [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ]
    {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {M : ℝ} (hM : 0 < M)
    (inp : W → 𝒳) (y : W → Z → ℝ) (c : κ → 𝒳 → Z → ℝ)
    (hy : ∀ w z, |y w z| ≤ M) (hc : ∀ i a z, |c i a z| ≤ M)
    (hy_meas : Measurable (Function.uncurry y))
    (hc_meas : ∀ i, Measurable (Function.uncurry (lift inp (c i))))
    {s : ℝ} (hs : |s| = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ G : Set (BlockSample n q W Z), MeasurableSet G ∧
      1 - 2 * Real.exp (-ε ^ 2 * n / (2 * (2 * M ^ 2) ^ 2)) ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ i,
        s * (empRiskObs inp y (c i) S - riskObs ν μ inp y (c i)) ≤
          16 * M * empRademacher c (S.mapInput inp) + 3 * ε := by
  have hW : Nonempty W := nonempty_of_isProbabilityMeasure ν
  have hZ : Nonempty Z := nonempty_of_isProbabilityMeasure μ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hsq : (0 : ℝ) < √(q : ℝ) := Real.sqrt_pos.2 hq'
  /-- Step 1 (blocks as observations). A block is one observation of the law
  $P_0=\nu\otimes\mu^{\otimes q}$, and the sample consists of $n$ independent observations.
  The functions $f_i:=s(\phi(c_i)-2M^2)$ of a block are measurable with values in
  $[-2M^2,2M^2]$, and the empirical mean of $f_i$ minus its mean is
  $s(\widehat L_{\mathcal X,n,q}[c_i]-L_{\mathcal X}[c_i])$
  (\texttt{lem:no-block-loss-deviation}). -/
  set P₀ : Measure (W × (Fin q → Z)) := ν.prod (Measure.pi fun _ : Fin q => μ) with hP₀
  set f : κ → W × (Fin q → Z) → ℝ := fun i p => s * (blockLoss inp y (c i) p - 2 * M ^ 2)
    with hf
  have hf_meas : ∀ i, Measurable (f i) := fun i =>
    ((measurable_blockLoss hy_meas (hc_meas i)).sub_const _).const_mul _
  have hf_bdd : ∀ i p, |f i p| ≤ 2 * M ^ 2 := fun i p => by
    simp only [hf]
    rw [abs_mul, hs, one_mul]
    exact abs_blockLoss_sub_le_const hy (hc i) p
  have hdev : ∀ (i : κ) (S : BlockSample n q W Z),
      (n : ℝ)⁻¹ * ∑ k : Fin n, f i (S k) - ∫ p, f i p ∂P₀ =
        s * (empRiskObs inp y (c i) S - riskObs ν μ inp y (c i)) := fun i S =>
    empMean_blockLoss_sub_integral ν μ hn hq hy (hc i) hy_meas (hc_meas i) s S
  /-- Step 2 (vector contraction). Fix a sample. Since $|s|=1$, the map
  $c_i\mapsto f_i(w_k,z_{k,1},\dots,z_{k,q})$ is $4M/\sqrt q$-Lipschitz for the Euclidean norm
  of $(c_i(a_k,z_{k,j}))_{j}$ (\texttt{lem:no-block-loss-lipschitz}). Maurer's vector
  contraction inequality (\texttt{lem:tf-rademacher-vector-contraction}) bounds the one-sided
  empirical Rademacher complexity of $\{f_i\}$ on the $n$ blocks by
  $\sqrt3\cdot\frac{4M}{\sqrt q}\cdot\frac1n\cdot nq\,
  \widehat{\mathfrak R}^{\rm pt}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal C)
  =4\sqrt3M\,\widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal C)
  \le8M\,\widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal C)$, because the
  complexity is nonnegative (\texttt{lem:no-rademacher-nonneg}). -/
  set C : (Fin n → W × (Fin q → Z)) → ℝ := fun S =>
    8 * M * empRademacher c (BlockSample.mapInput inp S) with hC
  have hCle : ∀ S : Fin n → W × (Fin q → Z),
      empiricalRademacherComplexity_without_abs n f S ≤ C S := by
    intro S
    have hL : 0 ≤ 4 * M / √(q : ℝ) := by positivity
    have h := BlockRademacher.empiricalRademacherComplexity_without_abs_le_vector f S
      (fun t k j => c t (inp (S k).1) ((S k).2 j)) hL (fun k t t' => ?_)
      ⟨M, fun t k j => hc _ _ _⟩
    · have hR : 0 ≤ empRademacherPt c (BlockSample.mapInput inp S) :=
        empRademacherPt_nonneg hM.le c _ hc
      have h3 : √(3 : ℝ) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      have hE : ((2 : ℝ) ^ (n * q))⁻¹ * ∑ σ : Fin n → Fin q → Bool,
          ⨆ t, ∑ k, ∑ j, (if σ k j then (1 : ℝ) else -1) * c t (inp (S k).1) ((S k).2 j) =
          n * q * empRademacherPt c (BlockSample.mapInput inp S) :=
        inv_mul_sum_iSup_eq hn hq c (BlockSample.mapInput inp S)
      rw [hE] at h
      calc empiricalRademacherComplexity_without_abs n f S
          ≤ √3 * (4 * M / √(q : ℝ)) *
              ((n : ℝ)⁻¹ * (n * q * empRademacherPt c (BlockSample.mapInput inp S))) := h
        _ = √3 * (4 * M * (√(q : ℝ) * empRademacherPt c (BlockSample.mapInput inp S))) := by
            field_simp
            rw [Real.sq_sqrt hq'.le]
        _ ≤ 2 * (4 * M * (√(q : ℝ) * empRademacherPt c (BlockSample.mapInput inp S))) := by
            gcongr
        _ = C S := by
            simp only [hC, empRademacher]
            ring
    · simp only [hf]
      rw [← mul_sub, abs_mul, hs, one_mul, sub_sub_sub_cancel_right]
      exact abs_blockLoss_sub_le_sqrt hq hy (hc t) (hc t') (S k)
  /-- Step 3 (symmetrization and McDiarmid). The one-sided tail bound of FoML for a countable
  class bounded by $2M^2$, with the observed complexity (one-sided symmetrization, McDiarmid's
  inequality for the one-sided deviation and for the empirical complexity): with $x_k$ the
  $k$-th block, the event
  $\sup_i\bigl(\frac1n\sum_kf_i(x_k)-\mathbb Ef_i\bigr)\ge
  2\cdot8M\,\widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal C)+3\varepsilon$
  has probability at most $2\exp\bigl(-n\varepsilon^2/(2(2M^2)^2)\bigr)$. -/
  have key := FoML.ToFoML.oneSidedDeviation_tail_bound_countable_of_sample_empirical_le
    (μ := P₀) (n := n) f hf_meas id measurable_id C (b := 2 * M ^ 2) (by positivity) hf_bdd
    hCle hε
  rw [← measureReal_def] at key
  /-- Step 4 (the event). Let $G$ be the set of samples on which the claimed bound holds for
  every $i$. It is a countable intersection of measurable sets: the empirical risks and the
  Rademacher complexity of the countable class are measurable functions of the sample. Its
  complement is contained in the event of Step 3. -/
  set G : Set (BlockSample n q W Z) := {S | ∀ i,
    s * (empRiskObs inp y (c i) S - riskObs ν μ inp y (c i)) ≤
      16 * M * empRademacher c (S.mapInput inp) + 3 * ε} with hG
  have hGm : MeasurableSet G := by
    have hGi : G = ⋂ i, {S : BlockSample n q W Z |
        s * (empRiskObs inp y (c i) S - riskObs ν μ inp y (c i)) ≤
          16 * M * empRademacher c (S.mapInput inp) + 3 * ε} := by
      ext S
      simp [hG]
    rw [hGi]
    refine MeasurableSet.iInter fun i => measurableSet_le ?_ ?_
    · exact ((measurable_empRiskObs hy_meas (hc_meas i)).sub_const _).const_mul _
    · exact ((measurable_empRademacher_mapInput hc_meas).const_mul _).add_const _
  refine ⟨G, hGm, ?_, fun S hS i => hS i⟩
  have hsub : Gᶜ ⊆ {ω : Fin n → W × (Fin q → Z) |
      2 * C (id ∘ ω) + 3 * ε ≤ FoML.ToFoML.oneSidedDeviation n f P₀ id (id ∘ ω)} := by
    intro S hS
    simp only [hG, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hS
    obtain ⟨i, hi⟩ := hS
    have h1 := FoML.ToFoML.le_oneSidedDeviation (μ := P₀) hn id hf_bdd S i
    simp only [id_eq] at h1
    rw [hdev] at h1
    change 2 * C S + 3 * ε ≤ FoML.ToFoML.oneSidedDeviation n f P₀ id S
    simp only [hC]
    linarith
  have hbad : (blockMeasure ν μ n q).real Gᶜ ≤
      2 * Real.exp (-ε ^ 2 * n / (2 * (2 * M ^ 2) ^ 2)) :=
    (measureReal_mono hsub).trans key
  rw [probReal_compl_eq_one_sub hGm] at hbad
  linarith

/-- **One-sided uniform deviation of a sup-norm separable class**, with a sign `s = ±1` and a
free deviation parameter `ε`. -/
@[blueprint "lem:no-uniform-deviation-separable"
  (title := /-- One-sided uniform deviation of a separable class -/)
  (statement := /-- Let $M>0$, $n,q\ge1$, and let $\mathcal B$ be a sup-norm separable class of
    functions $\mathcal X\times Q_T\to[-M,M]$ such that the functions $(w,z)\mapsto b(A(w),z)$
    and the $[-M,M]$-valued target $y$ are jointly measurable. Let $s\in\{+1,-1\}$ and
    $\varepsilon\ge0$. There is a measurable event of probability at least
    $1-2\exp\bigl(-n\varepsilon^2/(8M^4)\bigr)$ on which, for every $b\in\mathcal B$,
    \[
      s\bigl(\widehat L_{\mathcal X,n,q}[b]-L_{\mathcal X}[b]\bigr)
      \le 16M\,\widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal B)+3\varepsilon .
    \] -/)]
theorem exists_event_signed {ι : Type*}
    (ν : Measure W) [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ]
    {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {M : ℝ} (hM : 0 < M)
    (inp : W → 𝒳) (y : W → Z → ℝ) (b : ι → 𝒳 → Z → ℝ)
    (hy : ∀ w z, |y w z| ≤ M) (hb : ∀ i a z, |b i a z| ≤ M)
    (hy_meas : Measurable (Function.uncurry y))
    (hb_meas : ∀ i, Measurable (Function.uncurry (lift inp (b i))))
    (hsep : IsSupSeparable b)
    {s : ℝ} (hs : |s| = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ G : Set (BlockSample n q W Z), MeasurableSet G ∧
      1 - 2 * Real.exp (-ε ^ 2 * n / (2 * (2 * M ^ 2) ^ 2)) ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ i,
        s * (empRiskObs inp y (b i) S - riskObs ν μ inp y (b i)) ≤
          16 * M * empRademacher b (S.mapInput inp) + 3 * ε := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · /-- Step 0. If the class is empty, the whole sample space is the event. -/
    refine ⟨Set.univ, MeasurableSet.univ, ?_, fun S _ i => isEmptyElim i⟩
    rw [probReal_univ]
    linarith [Real.exp_pos (-ε ^ 2 * n / (2 * (2 * M ^ 2) ^ 2))]
  /-- Step 1 (countable subclass). Let $\mathcal D\subset\mathcal B$ be a countable subclass
  that is dense for the sup norm; it is nonempty. Let $G$ be the event of
  \texttt{lem:no-uniform-deviation-countable} for $\mathcal D$. -/
  obtain ⟨D, hD, hdense⟩ := hsep
  have hDne : Nonempty D := by
    obtain ⟨i₀⟩ := hι
    obtain ⟨i', hi', -⟩ := hdense i₀ 1 one_pos
    exact ⟨⟨i', hi'⟩⟩
  have hDc : Countable D := hD.to_subtype
  obtain ⟨G, hGm, hGp, hG⟩ := exists_event_signed_countable ν μ hn hq hM inp y
    (fun i : D => b i) hy (fun i => hb i) hy_meas (fun i => hb_meas i) hs hε
  refine ⟨G, hGm, hGp, fun S hS i => ?_⟩
  /-- Step 2. The Rademacher complexity of the subclass is at most that of the class:
  $\widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal D)\le
  \widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal B)$ (suprema of bounded
  families over a subfamily). -/
  have hR : empRademacher (fun i : D => b i) (S.mapInput inp) ≤
      empRademacher b (S.mapInput inp) :=
    empRademacher_comp_le (fun i : D => (i : ι)) hM.le b _ hb
  /-- Step 3 (approximation). Let $b\in\mathcal B$ and $\delta>0$, and take
  $b'\in\mathcal D$ with $\sup|b-b'|\le\delta/(8M)$. The empirical and the population risk
  are $4M$-Lipschitz for the sup norm (\texttt{lem:no-emp-risk-sup-lipschitz},
  \texttt{lem:no-risk-sup-lipschitz}), so on $G$,
  $s(\widehat L_{\mathcal X,n,q}[b]-L_{\mathcal X}[b])
  \le s(\widehat L_{\mathcal X,n,q}[b']-L_{\mathcal X}[b'])+\delta
  \le16M\,\widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal B)+3\varepsilon+\delta$.
  Let $\delta\to0$. -/
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨i', hi', hclose⟩ := hdense i (δ / (8 * M)) (by positivity)
  have h1 := hG S hS ⟨i', hi'⟩
  have h2 := abs_empRiskObs_sub_le hM.le hn hq (inp := inp) hy (hb i) (hb i') hclose S
  have h3 := abs_riskObs_sub_le ν μ hM.le hy (hb i) (hb i') hy_meas (hb_meas i) (hb_meas i')
    hclose
  have h4 : 4 * M * (δ / (8 * M)) = δ / 2 := by
    field_simp
    ring
  rw [h4] at h2 h3
  have h5 : s * (empRiskObs inp y (b i) S - riskObs ν μ inp y (b i)) -
      s * (empRiskObs inp y (b i') S - riskObs ν μ inp y (b i')) ≤ δ := by
    have h6 : s * (empRiskObs inp y (b i) S - riskObs ν μ inp y (b i)) -
        s * (empRiskObs inp y (b i') S - riskObs ν μ inp y (b i')) =
        s * ((empRiskObs inp y (b i) S - empRiskObs inp y (b i') S) -
          (riskObs ν μ inp y (b i) - riskObs ν μ inp y (b i'))) := by ring
    rw [h6]
    calc s * ((empRiskObs inp y (b i) S - empRiskObs inp y (b i') S) -
          (riskObs ν μ inp y (b i) - riskObs ν μ inp y (b i')))
        ≤ |s * ((empRiskObs inp y (b i) S - empRiskObs inp y (b i') S) -
          (riskObs ν μ inp y (b i) - riskObs ν μ inp y (b i')))| := le_abs_self _
      _ = |(empRiskObs inp y (b i) S - empRiskObs inp y (b i') S) -
          (riskObs ν μ inp y (b i) - riskObs ν μ inp y (b i'))| := by rw [abs_mul, hs, one_mul]
      _ ≤ |empRiskObs inp y (b i) S - empRiskObs inp y (b i') S| +
          |riskObs ν μ inp y (b i) - riskObs ν μ inp y (b i')| := abs_sub _ _
      _ ≤ δ := by linarith
  have h7 : 16 * M * empRademacher (fun i : D => b i) (S.mapInput inp) ≤
      16 * M * empRademacher b (S.mapInput inp) :=
    mul_le_mul_of_nonneg_left hR (by positivity)
  linarith

/-- The confidence level of the deviation `4M² √(log x / (2n))`:
`exp (-n t² / (8 M⁴)) = 1 / x`. -/
theorem exp_neg_confidence {M : ℝ} (hM : 0 < M) {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (-(4 * M ^ 2 * √(Real.log x / (2 * n))) ^ 2 * n / (2 * (2 * M ^ 2) ^ 2)) =
      x⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log x / (2 * n) := div_nonneg (Real.log_nonneg hx) (by positivity)
  have h : -(4 * M ^ 2 * √(Real.log x / (2 * n))) ^ 2 * n / (2 * (2 * M ^ 2) ^ 2) =
      -Real.log x := by
    rw [mul_pow, Real.sq_sqrt hlog]
    field_simp
    ring
  rw [h, Real.exp_neg, Real.exp_log (by linarith)]

/-- **One-sided uniform deviation with a sign.** For `s = ±1`, on a measurable event of
probability at least `1 - ζ`, every member of the class satisfies
`s (L̂[b] - L[b]) ≤ 16 M R̂_S(𝓑) + 12 M² √(log (2 / ζ) / (2 n))`. -/
@[blueprint "lem:no-uniform-deviation-signed"
  (title := /-- One-sided uniform deviation with a sign -/)
  (statement := /-- In the setting of the uniform deviation estimate (sup-norm separable class
    $\mathcal B$ of $[-M,M]$-valued functions, jointly measurable, $[-M,M]$-valued jointly
    measurable target, $n,q\ge1$, $0<\zeta<1$) let $s\in\{+1,-1\}$. There is a measurable event
    of probability at least $1-\zeta$ on which, for every $b\in\mathcal B$,
    \[
      s\bigl(\widehat L_{\mathcal X,n,q}[b]-L_{\mathcal X}[b]\bigr)
      \le 16M\,\widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal B)
      +12M^2\sqrt{\frac{\log(2/\zeta)}{2n}} .
    \] -/)]
theorem uniform_deviation_signed {ι : Type*}
    (ν : Measure W) [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ]
    {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {M : ℝ}
    (inp : W → 𝒳) (y : W → Z → ℝ) (b : ι → 𝒳 → Z → ℝ)
    (hy : ∀ w z, |y w z| ≤ M) (hb : ∀ i a z, |b i a z| ≤ M)
    (hy_meas : Measurable (Function.uncurry y))
    (hb_meas : ∀ i, Measurable (Function.uncurry (lift inp (b i))))
    (hsep : IsSupSeparable b)
    {s : ℝ} (hs : |s| = 1) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q W Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ i,
        s * (empRiskObs inp y (b i) S - riskObs ν μ inp y (b i)) ≤
          16 * M * empRademacher b (S.mapInput inp) +
            12 * M ^ 2 * √(Real.log (2 / ζ) / (2 * n)) := by
  have hW : Nonempty W := nonempty_of_isProbabilityMeasure ν
  have hZ : Nonempty Z := nonempty_of_isProbabilityMeasure μ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hy (Classical.arbitrary W) (Classical.arbitrary Z))
  rcases hM0.eq_or_lt with rfl | hM
  · /-- Step 0 (the case $M=0$). The target takes values in $[-M,M]$, so $M\ge0$. If $M=0$,
    all functions vanish, both risks are $0$, and the whole sample space is the event. -/
    refine ⟨Set.univ, MeasurableSet.univ, ?_, fun S _ i => ?_⟩
    · rw [probReal_univ]
      linarith
    · have h1 : empRiskObs inp y (b i) S = 0 :=
        le_antisymm (by simpa using empRiskObs_le hy (hb i) S) (empRiskObs_nonneg _ _ _ _)
      have h2' : riskObs ν μ inp y (b i) ≤ 4 * (0 : ℝ) ^ 2 :=
        risk_le ν μ (Γ := lift inp (b i)) (fun v z => hb i _ _) hy
      have h2 : riskObs ν μ inp y (b i) = 0 :=
        le_antisymm (by simpa using h2') (risk_nonneg ν μ y (lift inp (b i)))
      simp [h1, h2]
  · /-- Step 1 (the confidence level). Let $M>0$ and apply
    \texttt{lem:no-uniform-deviation-separable} with
    $\varepsilon=4M^2\sqrt{\log(2/\zeta)/(2n)}$: then
    $2\exp\bigl(-n\varepsilon^2/(8M^4)\bigr)=2\exp(-\log(2/\zeta))=\zeta$ and
    $3\varepsilon=12M^2\sqrt{\log(2/\zeta)/(2n)}$. -/
    obtain ⟨G, hGm, hGp, hG⟩ := exists_event_signed ν μ hn hq hM inp y b hy hb hy_meas hb_meas
      hsep hs (ε := 4 * M ^ 2 * √(Real.log (2 / ζ) / (2 * n))) (by positivity)
    have hx : (1 : ℝ) ≤ 2 / ζ := by
      rw [le_div_iff₀ hζ]
      linarith
    rw [exp_neg_confidence hM hn hx] at hGp
    have hζ' : 2 * (2 / ζ)⁻¹ = ζ := by
      field_simp
    rw [hζ'] at hGp
    exact ⟨G, hGm, hGp, fun S hS i => (hG S hS i).trans (le_of_eq (by ring))⟩

end Signed

/-! ### Remark D.1: uniform deviation -/

/-- **Remark D.1 (uniform deviation estimate)**, with explicit constants: on a measurable
event of probability at least `1 - ζ`,
`|L[b] - L̂[b]| ≤ 16 M R̂_S(𝓑) + 12 M² √(log (4 / ζ) / (2 n))` for every member of the class.
`W` is the latent trajectory variable with law `ν`, `inp : W → 𝒳` the model input (the paper's
`A`), `y : W → Z → ℝ` the target, `b : ι → 𝒳 → Z → ℝ` the class. -/
@[blueprint "rem:uniform-deviation"
  (title := /-- Uniform deviation estimate -/)
  (statement := /-- Let $\mathcal X$ be an input space and let
    $\mathcal B\subset\{b:\mathcal X\times Q_T\to[-M,M]\}$.
    Let $W$ be a latent trajectory variable with law $\nu$, let
    $A(W)\in\mathcal X$ be the model input, and let
    $y(W,z)\in[-M,M]$ be the target value at the query point $z$. For independent
    blocks $(W_i,z_{i,1},\ldots,z_{i,q})\sim \nu\otimes\mu^{\otimes q}$, set
    $a_i=A(W_i)$ and $y_{i,j}=y(W_i,z_{i,j})$. Define
    \[
      L_{\mathcal X}[b]
      :=
      \mathbb E_{W\sim\nu,z\sim\mu}
      \ell_{\Lambda_{\mathrm{clip}}}\bigl(b(A(W),z),y(W,z)\bigr)
    \]
    and
    \[
      \widehat L_{\mathcal X,n,q}[b]
      :=
      \frac1n\sum_{i=1}^n\frac1q\sum_{j=1}^q
      \ell_{\Lambda_{\mathrm{clip}}}\bigl(b(a_i,z_{i,j}),y_{i,j}\bigr).
    \]
    Then there exists a universal constant $C>0$ such that, with probability at
    least $1-\zeta$,
    \[
      \sup_{b\in\mathcal B}
      \left|
      L_{\mathcal X}[b]-\widehat L_{\mathcal X,n,q}[b]
      \right|
      \le
      C M
      \widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal B)
      +
      C M^2
      \sqrt{\frac{\log(2/\zeta)}{n}} .
    \]

    \emph{Formalization.} The loss is the squared loss (the clipped loss of the paper on
    $[-M,M]$, Lemma \ref{lem:no-clipped-loss-eq}). The class is sup-norm separable (a
    countable subclass is dense in the sup norm; the paper assumes that every member is the
    pointwise limit of a sequence from a fixed countable subclass), and the functions
    $(w,z)\mapsto b(A(w),z)$ and $y$ are jointly measurable. For $0<\zeta<1$ and $n,q\ge1$
    there is a measurable event of probability at least $1-\zeta$ on which, for every
    $b\in\mathcal B$,
    \[
      \left|L_{\mathcal X}[b]-\widehat L_{\mathcal X,n,q}[b]\right|
      \le 16M\,\widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal B)
      +12M^2\sqrt{\frac{\log(4/\zeta)}{2n}} .
    \]
    The bound of the paper follows with $C=16$
    (Remark \ref{rem:uniform-deviation-paper}), because
    $\log(4/\zeta)\le2\log(2/\zeta)$ for $0<\zeta\le1$. -/)]
theorem rem_uniform_deviation {W 𝒳 Z ι : Type*} [MeasurableSpace W] [MeasurableSpace Z]
    (ν : Measure W) [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ]
    {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {M : ℝ}
    (inp : W → 𝒳) (y : W → Z → ℝ) (b : ι → 𝒳 → Z → ℝ)
    (hy : ∀ w z, |y w z| ≤ M) (hb : ∀ i a z, |b i a z| ≤ M)
    (hy_meas : Measurable (Function.uncurry y))
    (hb_meas : ∀ i, Measurable (Function.uncurry (lift inp (b i))))
    (hsep : IsSupSeparable b)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q W Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ i,
        |riskObs ν μ inp y (b i) - empRiskObs inp y (b i) S| ≤
          16 * M * empRademacher b (S.mapInput inp) +
            12 * M ^ 2 * √(Real.log (4 / ζ) / (2 * n)) := by
  /-- Step 1 (two one-sided events). Apply the signed one-sided estimate
  (\texttt{lem:no-uniform-deviation-signed}) with the confidence level $\zeta/2$ to the sign
  $s=+1$ and to the sign $s=-1$: there are measurable events $G_+$ and $G_-$, each of
  probability at least $1-\zeta/2$, on which
  $\pm(\widehat L_{\mathcal X,n,q}[b]-L_{\mathcal X}[b])\le
  16M\,\widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal B)
  +12M^2\sqrt{\log(4/\zeta)/(2n)}$ for every $b\in\mathcal B$, because
  $\log(2/(\zeta/2))=\log(4/\zeta)$. -/
  have hζ2 : 0 < ζ / 2 := by positivity
  have hζ21 : ζ / 2 < 1 := by linarith
  obtain ⟨G₁, hG₁m, hG₁p, hG₁⟩ := uniform_deviation_signed ν μ hn hq inp y b hy hb hy_meas
    hb_meas hsep (s := 1) (by simp) hζ2 hζ21
  obtain ⟨G₂, hG₂m, hG₂p, hG₂⟩ := uniform_deviation_signed ν μ hn hq inp y b hy hb hy_meas
    hb_meas hsep (s := -1) (by simp) hζ2 hζ21
  have h4 : (2 : ℝ) / (ζ / 2) = 4 / ζ := by
    field_simp
    ring
  rw [h4] at hG₁ hG₂
  /-- Step 2 (union bound). The event $G=G_+\cap G_-$ is measurable, and its complement
  $G_+^c\cup G_-^c$ has probability at most $\zeta/2+\zeta/2=\zeta$. On $G$ both one-sided
  bounds hold, which is the bound for the absolute value. -/
  refine ⟨G₁ ∩ G₂, hG₁m.inter hG₂m, ?_, fun S hS i => abs_le.2 ⟨?_, ?_⟩⟩
  · have h := measureReal_union_le (μ := blockMeasure ν μ n q) G₁ᶜ G₂ᶜ
    rw [← Set.compl_inter, probReal_compl_eq_one_sub (hG₁m.inter hG₂m),
      probReal_compl_eq_one_sub hG₁m, probReal_compl_eq_one_sub hG₂m] at h
    linarith
  · linarith [hG₁ S hS.1 i]
  · linarith [hG₂ S hS.2 i]

/-- `√(log (4 / ζ) / (2 n)) ≤ √(log (2 / ζ) / n)` for `0 < ζ ≤ 1`: the confidence terms of the
formal statements are at most those of the paper. -/
@[blueprint "lem:no-confidence-term"
  (title := /-- The confidence term of the paper -/)
  (statement := /-- For $0<\zeta\le1$ and $n\in\mathbb N$,
    \[
      \sqrt{\frac{\log(4/\zeta)}{2n}}\le\sqrt{\frac{\log(2/\zeta)}{n}} .
    \] -/)]
theorem sqrt_log_four_div_le {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (n : ℕ) :
    √(Real.log (4 / ζ) / (2 * n)) ≤ √(Real.log (2 / ζ) / n) := by
  /-- $4/\zeta\le(2/\zeta)^2$ because $\zeta\le1$, hence
  $\log(4/\zeta)\le2\log(2/\zeta)$; divide by $2n$. -/
  have h2 : (4 : ℝ) / ζ ≤ (2 / ζ) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hζ (by positivity)]
    nlinarith
  have h1 : Real.log (4 / ζ) ≤ 2 * Real.log (2 / ζ) :=
    calc Real.log (4 / ζ) ≤ Real.log ((2 / ζ) ^ 2) := Real.log_le_log (by positivity) h2
      _ = 2 * Real.log (2 / ζ) := by
        rw [Real.log_pow]
        norm_num
  refine Real.sqrt_le_sqrt ?_
  calc Real.log (4 / ζ) / (2 * n) ≤ 2 * Real.log (2 / ζ) / (2 * n) := by gcongr
    _ = Real.log (2 / ζ) / n := mul_div_mul_left _ _ two_ne_zero

/-- **Remark D.1 (uniform deviation estimate) in the form of the paper**, with the universal
constant `C = 16`: on a measurable event of probability at least `1 - ζ`,
`|L[b] - L̂[b]| ≤ 16 M R̂_S(𝓑) + 16 M² √(log (2 / ζ) / n)` for every member of the class. -/
@[blueprint "rem:uniform-deviation-paper"
  (title := /-- Uniform deviation estimate, the form of the paper -/)
  (statement := /-- In the setting of Remark \ref{rem:uniform-deviation}, with probability at
    least $1-\zeta$,
    \[
      \sup_{b\in\mathcal B}
      \left|L_{\mathcal X}[b]-\widehat L_{\mathcal X,n,q}[b]\right|
      \le C M\widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal B)
      +C M^2\sqrt{\frac{\log(2/\zeta)}{n}}
    \]
    with the universal constant $C=16$.

    \emph{Formalization.} The number $16$ plays the role of $C$ in both terms. The hypotheses
    are those of the formal Remark \ref{rem:uniform-deviation}: the loss is the squared loss,
    $0<\zeta<1$, $n,q\ge1$, the class is sup-norm separable, and the functions
    $(w,z)\mapsto b(A(w),z)$ and $y$ are jointly measurable; the conclusion holds for every
    sample of a measurable event of probability at least $1-\zeta$ and every
    $b\in\mathcal B$. -/)]
theorem rem_uniform_deviation_paper {W 𝒳 Z ι : Type*} [MeasurableSpace W] [MeasurableSpace Z]
    (ν : Measure W) [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ]
    {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {M : ℝ}
    (inp : W → 𝒳) (y : W → Z → ℝ) (b : ι → 𝒳 → Z → ℝ)
    (hy : ∀ w z, |y w z| ≤ M) (hb : ∀ i a z, |b i a z| ≤ M)
    (hy_meas : Measurable (Function.uncurry y))
    (hb_meas : ∀ i, Measurable (Function.uncurry (lift inp (b i))))
    (hsep : IsSupSeparable b)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q W Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ i,
        |riskObs ν μ inp y (b i) - empRiskObs inp y (b i) S| ≤
          16 * M * empRademacher b (S.mapInput inp) +
            16 * M ^ 2 * √(Real.log (2 / ζ) / n) := by
  /-- By Remark \ref{rem:uniform-deviation} and Lemma \ref{lem:no-confidence-term},
  $12M^2\sqrt{\log(4/\zeta)/(2n)}\le12M^2\sqrt{\log(2/\zeta)/n}
    \le16M^2\sqrt{\log(2/\zeta)/n}$. -/
  obtain ⟨G, hGm, hGp, hG⟩ := rem_uniform_deviation ν μ hn hq inp y b hy hb hy_meas hb_meas
    hsep hζ hζ1
  refine ⟨G, hGm, hGp, fun S hS i => (hG S hS i).trans ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (sqrt_log_four_div_le hζ hζ1.le n)
    (by positivity : (0 : ℝ) ≤ 12 * M ^ 2)
  have h2 := mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * M ^ 2)
    (Real.sqrt_nonneg (Real.log (2 / ζ) / n))
  linarith

/-- **One-sided uniform deviation.** The setting is that of `rem_uniform_deviation`; only the
side `L[b] - L̂[b]` is controlled, with `log (2 / ζ)`. -/
@[blueprint "lem:no-uniform-deviation-one-sided"
  (title := /-- One-sided uniform deviation -/)
  (statement := /-- In the setting of the uniform deviation estimate (sup-norm separable class
    $\mathcal B$ of $[-M,M]$-valued functions, jointly measurable, $[-M,M]$-valued jointly
    measurable target, $n,q\ge1$, $0<\zeta<1$) there is a measurable event of probability at
    least $1-\zeta$ on which, for every $b\in\mathcal B$,
    \[
      L_{\mathcal X}[b]-\widehat L_{\mathcal X,n,q}[b]
      \le 16M\,\widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal B)
      +12M^2\sqrt{\frac{\log(2/\zeta)}{2n}} .
    \] -/)]
theorem uniform_deviation_oneSided {W 𝒳 Z ι : Type*} [MeasurableSpace W] [MeasurableSpace Z]
    (ν : Measure W) [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ]
    {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {M : ℝ}
    (inp : W → 𝒳) (y : W → Z → ℝ) (b : ι → 𝒳 → Z → ℝ)
    (hy : ∀ w z, |y w z| ≤ M) (hb : ∀ i a z, |b i a z| ≤ M)
    (hy_meas : Measurable (Function.uncurry y))
    (hb_meas : ∀ i, Measurable (Function.uncurry (lift inp (b i))))
    (hsep : IsSupSeparable b)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q W Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G, ∀ i,
        riskObs ν μ inp y (b i) - empRiskObs inp y (b i) S ≤
          16 * M * empRademacher b (S.mapInput inp) +
            12 * M ^ 2 * √(Real.log (2 / ζ) / (2 * n)) := by
  /-- This is the signed one-sided estimate (\texttt{lem:no-uniform-deviation-signed}) for the
  sign $s=-1$: $-(\widehat L_{\mathcal X,n,q}[b]-L_{\mathcal X}[b])
  =L_{\mathcal X}[b]-\widehat L_{\mathcal X,n,q}[b]$. -/
  obtain ⟨G, hGm, hGp, hG⟩ := uniform_deviation_signed ν μ hn hq inp y b hy hb hy_meas
    hb_meas hsep (s := -1) (by simp) hζ hζ1
  exact ⟨G, hGm, hGp, fun S hS i => by linarith [hG S hS i]⟩

/-- **Hoeffding's inequality for one function.** The empirical block risk of a fixed
`[-M, M]`-valued function exceeds its risk by at most `4 M² √(log (1 / ζ) / (2 n))` on an event
of probability at least `1 - ζ`. -/
@[blueprint "lem:no-fixed-deviation"
  (title := /-- Deviation of the empirical risk of one function -/)
  (statement := /-- Let $b_0:\mathcal X\times Q_T\to[-M,M]$ and the target $y$ be
    $[-M,M]$-valued and jointly measurable, $n,q\ge1$ and $0<\zeta<1$. There is a measurable
    event of probability at least $1-\zeta$ on which
    \[
      \widehat L_{\mathcal X,n,q}[b_0]-L_{\mathcal X}[b_0]
      \le 4M^2\sqrt{\frac{\log(1/\zeta)}{2n}} .
    \] -/)]
theorem fixed_deviation {W 𝒳 Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]
    (ν : Measure W) [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ]
    {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {M : ℝ}
    (inp : W → 𝒳) (y : W → Z → ℝ) (b₀ : 𝒳 → Z → ℝ)
    (hy : ∀ w z, |y w z| ≤ M) (hb₀ : ∀ a z, |b₀ a z| ≤ M)
    (hy_meas : Measurable (Function.uncurry y))
    (hb₀_meas : Measurable (Function.uncurry (lift inp b₀)))
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ G : Set (BlockSample n q W Z), MeasurableSet G ∧
      1 - ζ ≤ (blockMeasure ν μ n q).real G ∧
      ∀ S ∈ G,
        empRiskObs inp y b₀ S - riskObs ν μ inp y b₀ ≤
          4 * M ^ 2 * √(Real.log (1 / ζ) / (2 * n)) := by
  have hW : Nonempty W := nonempty_of_isProbabilityMeasure ν
  have hZ : Nonempty Z := nonempty_of_isProbabilityMeasure μ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hy (Classical.arbitrary W) (Classical.arbitrary Z))
  rcases hM0.eq_or_lt with rfl | hM
  · /-- Step 0 (the case $M=0$). Then $b_0$ and $y$ vanish, both risks are $0$, and the
    whole sample space is the event. -/
    refine ⟨Set.univ, MeasurableSet.univ, ?_, fun S _ => ?_⟩
    · rw [probReal_univ]
      linarith
    · have h1 : empRiskObs inp y b₀ S = 0 :=
        le_antisymm (by simpa using empRiskObs_le hy hb₀ S) (empRiskObs_nonneg _ _ _ _)
      have h2' : riskObs ν μ inp y b₀ ≤ 4 * (0 : ℝ) ^ 2 :=
        risk_le ν μ (Γ := lift inp b₀) (fun v z => hb₀ _ _) hy
      have h2 : riskObs ν μ inp y b₀ = 0 :=
        le_antisymm (by simpa using h2') (risk_nonneg ν μ y (lift inp b₀))
      simp [h1, h2]
  · /-- Step 1 (Hoeffding). Let $M>0$. A block is one observation of the law
    $\nu\otimes\mu^{\otimes q}$, and the centred block loss
    $\phi(b_0)-2M^2$ is measurable with values in $[-2M^2,2M^2]$; its empirical mean minus
    its mean is $\widehat L_{\mathcal X,n,q}[b_0]-L_{\mathcal X}[b_0]$
    (\texttt{lem:no-block-loss-deviation}). Hoeffding's inequality
    (\texttt{lem:tf-hoeffding-empirical-mean}) gives, for $t\ge0$,
    $\mathbb P(\widehat L_{\mathcal X,n,q}[b_0]-L_{\mathcal X}[b_0]\ge t)
    \le\exp(-nt^2/(8M^4))$. -/
    have key := BlockRademacher.measureReal_empiricalMean_sub_ge_le
      (ν.prod (Measure.pi fun _ : Fin q => μ)) hn
      (g := fun p => 1 * (blockLoss inp y b₀ p - 2 * M ^ 2))
      (((measurable_blockLoss hy_meas hb₀_meas).sub_const _).const_mul _)
      (b := 2 * M ^ 2) (by positivity)
      (fun p => by rw [one_mul]; exact abs_blockLoss_sub_le_const hy hb₀ p)
      (ε := 4 * M ^ 2 * √(Real.log (1 / ζ) / (2 * n))) (by positivity)
    /-- Step 2 (the confidence level). For $t=4M^2\sqrt{\log(1/\zeta)/(2n)}$ the bound is
    $\exp(-\log(1/\zeta))=\zeta$. The event
    $G=\{\widehat L_{\mathcal X,n,q}[b_0]-L_{\mathcal X}[b_0]\le t\}$ is measurable and
    its complement is contained in the event of Step 1. -/
    have hx : (1 : ℝ) ≤ 1 / ζ := by
      rw [le_div_iff₀ hζ]
      linarith
    rw [exp_neg_confidence hM hn hx, one_div, inv_inv] at key
    have hGm : MeasurableSet {S : BlockSample n q W Z |
        empRiskObs inp y b₀ S - riskObs ν μ inp y b₀ ≤
          4 * M ^ 2 * √(Real.log ζ⁻¹ / (2 * n))} :=
      measurableSet_le ((measurable_empRiskObs hy_meas hb₀_meas).sub_const _) measurable_const
    refine ⟨{S | empRiskObs inp y b₀ S - riskObs ν μ inp y b₀ ≤
      4 * M ^ 2 * √(Real.log ζ⁻¹ / (2 * n))}, hGm, ?_, fun S hS => by rwa [one_div]⟩
    have hsub : {S : BlockSample n q W Z | empRiskObs inp y b₀ S - riskObs ν μ inp y b₀ ≤
        4 * M ^ 2 * √(Real.log ζ⁻¹ / (2 * n))}ᶜ ⊆
        {ω : Fin n → W × (Fin q → Z) | 4 * M ^ 2 * √(Real.log ζ⁻¹ / (2 * n)) ≤
          (n : ℝ)⁻¹ * ∑ k, 1 * (blockLoss inp y b₀ (ω k) - 2 * M ^ 2) -
            ∫ p, 1 * (blockLoss inp y b₀ p - 2 * M ^ 2)
              ∂(ν.prod (Measure.pi fun _ : Fin q => μ))} := by
      intro S hS
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hS
      change 4 * M ^ 2 * √(Real.log ζ⁻¹ / (2 * n)) ≤
        (n : ℝ)⁻¹ * ∑ k, 1 * (blockLoss inp y b₀ (S k) - 2 * M ^ 2) -
          ∫ p, 1 * (blockLoss inp y b₀ p - 2 * M ^ 2)
            ∂(ν.prod (Measure.pi fun _ : Fin q => μ))
      rw [empMean_blockLoss_sub_integral ν μ hn hq hy hb₀ hy_meas hb₀_meas 1 S, one_mul]
      exact hS.le
    have hbad : (blockMeasure ν μ n q).real {S : BlockSample n q W Z |
        empRiskObs inp y b₀ S - riskObs ν μ inp y b₀ ≤
          4 * M ^ 2 * √(Real.log ζ⁻¹ / (2 * n))}ᶜ ≤ ζ :=
      (measureReal_mono hsub).trans key
    rw [probReal_compl_eq_one_sub hGm] at hbad
    linarith

end NeuralOperator
