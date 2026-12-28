import Mathlib
import Architect

/-!
# The Schur test for a matrix with nonnegative entries

A general lemma (candidate for Mathlib): a real matrix `P` with nonnegative entries whose row
sums are at most `r` and whose column sums are at most `c` satisfies, for every real
`p ≥ 1`,

`∑ x, |(P v) x| ^ p ≤ r ^ (p - 1) * c * ∑ y, |v y| ^ p`,

that is `‖P‖_{ℓ^p → ℓ^p} ≤ r ^ (1 - 1/p) * c ^ (1/p)` (the Schur test, or the Riesz–Thorin
bound between `ℓ^∞` and `ℓ^1` for a nonnegative kernel). The proof is Jensen's inequality on
each row (in the form `Real.inner_le_weight_mul_Lp_of_nonneg`) followed by an exchange of the
two sums.

* `Matrix.sum_abs_mulVec_rpow_le`: the statement above, for a rectangular matrix;
* `Matrix.sum_abs_mulVec_rpow_le_of_sum_le`: the case `r = c = δ`, with the constant `δ ^ p`.

Mathlib has Hölder's and Jensen's inequalities for finite sums
(`Real.inner_le_Lp_mul_Lq`, `Real.inner_le_weight_mul_Lp_of_nonneg`) and the operator norms
`ℓ^∞ → ℓ^∞` and `ℓ^2 → ℓ^2` of matrices, but not this interpolation bound.
-/

open scoped Matrix

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The Schur test: a matrix with nonnegative entries, row sums at most `r` and column sums
at most `c` satisfies `∑ x, |(P v) x| ^ p ≤ r ^ (p - 1) * c * ∑ y, |v y| ^ p` for `p ≥ 1`. -/
@[blueprint "lem:tm-schur-test"
  (statement := /-- Let $P=(P_{xy})$ be a real matrix with $P_{xy}\ge0$,
  $\sum_yP_{xy}\le r$ for every row $x$ and $\sum_xP_{xy}\le c$ for every column $y$, where
  $r\ge0$. For every real $p\ge1$ and every vector $v$,
  \[
   \sum_x|(Pv)_x|^p\le r^{p-1}c\sum_y|v_y|^p .
  \]
  -/)]
theorem sum_abs_mulVec_rpow_le {P : Matrix m n ℝ} {r c p : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r)
    (hP : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y ≤ r) (hcol : ∀ y, ∑ x, P x y ≤ c)
    (v : n → ℝ) : ∑ x, |(P *ᵥ v) x| ^ p ≤ r ^ (p - 1) * c * ∑ y, |v y| ^ p := by
  have hp0 : 0 < p := by linarith
  /-- Step 1. Fix a row $x$ and put $s_x=\sum_yP_{xy}\le r$. By the triangle inequality and
  Jensen's inequality with the weights $P_{xy}$,
  \[
   |(Pv)_x|\le\sum_yP_{xy}|v_y|\le s_x^{1-\frac1p}\Big(\sum_yP_{xy}|v_y|^p\Big)^{\frac1p},
  \]
  hence $|(Pv)_x|^p\le s_x^{p-1}\sum_yP_{xy}|v_y|^p\le r^{p-1}\sum_yP_{xy}|v_y|^p$. -/
  have hpt : ∀ x, |(P *ᵥ v) x| ^ p ≤ r ^ (p - 1) * ∑ y, P x y * |v y| ^ p := by
    intro x
    have h1 : |(P *ᵥ v) x| ≤ ∑ y, P x y * |v y| := by
      simp only [mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [abs_mul, abs_of_nonneg (hP x y)]
    have h2 := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ hp (P x) (fun y => |v y|)
      (hP x) (fun y => abs_nonneg _)
    have hrow0 : 0 ≤ ∑ y, P x y := Finset.sum_nonneg fun y _ => hP x y
    have hs0 : 0 ≤ ∑ y, P x y * |v y| ^ p :=
      Finset.sum_nonneg fun y _ => mul_nonneg (hP x y) (Real.rpow_nonneg (abs_nonneg _) _)
    calc |(P *ᵥ v) x| ^ p
        ≤ ((∑ y, P x y) ^ (1 - p⁻¹) * (∑ y, P x y * |v y| ^ p) ^ p⁻¹) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) (h1.trans h2) hp0.le
      _ = (∑ y, P x y) ^ (p - 1) * ∑ y, P x y * |v y| ^ p := by
          rw [Real.mul_rpow (Real.rpow_nonneg hrow0 _) (Real.rpow_nonneg hs0 _),
            ← Real.rpow_mul hrow0, ← Real.rpow_mul hs0, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
          congr 2
          field_simp
      _ ≤ r ^ (p - 1) * ∑ y, P x y * |v y| ^ p :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hrow0 (hrow x) (by linarith)) hs0
  /-- Step 2. Sum over $x$ and exchange the two sums:
  $\sum_x\sum_yP_{xy}|v_y|^p=\sum_y\big(\sum_xP_{xy}\big)|v_y|^p\le c\sum_y|v_y|^p$. -/
  have hr0 : 0 ≤ r ^ (p - 1) := Real.rpow_nonneg hr _
  calc ∑ x, |(P *ᵥ v) x| ^ p ≤ ∑ x, r ^ (p - 1) * ∑ y, P x y * |v y| ^ p :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = r ^ (p - 1) * ∑ y, (∑ x, P x y) * |v y| ^ p := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ r ^ (p - 1) * ∑ y, c * |v y| ^ p := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hr0
        exact mul_le_mul_of_nonneg_right (hcol y) (Real.rpow_nonneg (abs_nonneg _) _)
    _ = r ^ (p - 1) * c * ∑ y, |v y| ^ p := by
        rw [← Finset.mul_sum, mul_assoc]

/-- The Schur test with equal bounds: a matrix with nonnegative entries whose row sums and
column sums are at most `δ` satisfies `∑ x, |(P v) x| ^ p ≤ δ ^ p * ∑ y, |v y| ^ p` for
`p ≥ 1`. -/
@[blueprint "lem:tm-schur-test-equal"
  (statement := /-- Let $P$ be a real matrix with $P_{xy}\ge0$ whose row sums and column sums
  are at most $\delta$, where $\delta\ge0$. For every real $p\ge1$ and every vector $v$,
  \[
   \sum_x|(Pv)_x|^p\le\delta^p\sum_y|v_y|^p ,
  \]
  that is $\|Pv\|_{\ell^p}\le\delta\|v\|_{\ell^p}$. -/)]
theorem sum_abs_mulVec_rpow_le_of_sum_le {P : Matrix m n ℝ} {δ p : ℝ} (hp : 1 ≤ p)
    (hδ : 0 ≤ δ) (hP : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y ≤ δ)
    (hcol : ∀ y, ∑ x, P x y ≤ δ) (v : n → ℝ) :
    ∑ x, |(P *ᵥ v) x| ^ p ≤ δ ^ p * ∑ y, |v y| ^ p := by
  /-- Apply \texttt{lem:tm-schur-test} with $r=c=\delta$ and use
  $\delta^{p-1}\delta=\delta^p$. -/
  have h := sum_abs_mulVec_rpow_le hp hδ hP hrow hcol v
  have he : δ ^ (p - 1) * δ = δ ^ p := by
    have h1 := Real.rpow_add' hδ (show p - 1 + 1 ≠ 0 by linarith)
    rw [Real.rpow_one] at h1
    rw [← h1]
    congr 1
    ring
  rwa [he] at h

end Matrix
