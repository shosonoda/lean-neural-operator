import Mathlib
import Architect

/-!
# The lower Khintchine inequality in `L¹` for Rademacher sums

For real coefficients `v₁, …, v_q` and independent Rademacher signs `σ₁, …, σ_q`, the
Rademacher sum `X = ∑ⱼ σⱼ vⱼ` satisfies `‖v‖₂ ≤ √3 · 𝔼|X|`. This file proves it in a finite,
combinatorial form: a sign pattern is a function `σ : Fin q → Bool`, the sign of a Boolean `s`
is `if s then 1 else -1`, and the expectation is the average `2⁻ᵠ ∑_σ` over the `2ᵠ` sign
patterns. No measure theory is used.

## Main results

* `Fintype.sum_pi_fin_succ`, `Fintype.sum_pi_bool_fin_succ`: a sum over tuples
  `Fin (n + 1) → α` splits into a sum over the first entry and a sum over the tail
  (`Fin.cons`); for `α = Bool` this is the averaging identity
  `𝔼_σ f(σ) = ½ (𝔼_τ f(true, τ) + 𝔼_τ f(false, τ))` before the normalization.
* `Fintype.sum_pi_bool_not`: a sum over sign patterns is invariant under the flip of all signs.
* `Finset.sum_sq_pow_three_le`: the interpolation inequality
  `(∑ Xᵢ²)³ ≤ (∑ |Xᵢ|)² · ∑ Xᵢ⁴` (Hölder, or Cauchy–Schwarz twice).
* `sum_boolSign_mul_sq`: the second moment `∑_σ X(σ)² = 2ᵠ ∑ⱼ vⱼ²`.
* `sum_boolSign_mul_pow_four_le`: the fourth moment `∑_σ X(σ)⁴ ≤ 3 · 2ᵠ (∑ⱼ vⱼ²)²`.
* `khintchine_lower`: `√(∑ⱼ vⱼ²) ≤ √3 · 2⁻ᵠ ∑_σ |∑ⱼ σⱼ vⱼ|`.

The optimal constant is `√2` (Szarek); `√3` is what the fourth moment gives.
-/

open Finset

/-! ### Sums over tuples and over sign patterns -/

/-- A sum over the tuples `Fin (n + 1) → α` is the iterated sum over the first entry and over
the tail. -/
@[blueprint "lem:tm-khintchine-sum-cons"
  (statement := /-- For a finite type $\alpha$ and a function $f$ on $\alpha^{n+1}$ with values
  in a commutative monoid,
  \[
    \sum_{\sigma\in\alpha^{n+1}}f(\sigma)=\sum_{x\in\alpha}\sum_{\tau\in\alpha^n}f(x,\tau).
  \]
  -/)]
theorem Fintype.sum_pi_fin_succ {α M : Type*} [Fintype α] [AddCommMonoid M] {n : ℕ}
    (f : (Fin (n + 1) → α) → M) :
    ∑ σ : Fin (n + 1) → α, f σ = ∑ x : α, ∑ τ : Fin n → α, f (Fin.cons x τ) := by
  /-- Step 1. Write the iterated sum as a sum over the product $\alpha\times\alpha^n$. -/
  rw [← Fintype.sum_prod_type']
  /-- Step 2. Reindex by the bijection $(x,\tau)\mapsto(x,\tau)$ of \texttt{Fin.consEquiv}. -/
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => α) _ _ fun _ => rfl).symm

/-- A sum over the sign patterns `Fin (n + 1) → Bool` splits according to the first sign. -/
@[blueprint "lem:tm-khintchine-sum-bool-cons"
  (statement := /-- For a function $f$ on $\{\pm1\}^{n+1}$ with values in a commutative monoid,
  \[
    \sum_{\sigma\in\{\pm1\}^{n+1}}f(\sigma)
      =\sum_{\tau\in\{\pm1\}^n}\bigl(f(+1,\tau)+f(-1,\tau)\bigr).
  \]
  -/)]
theorem Fintype.sum_pi_bool_fin_succ {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : (Fin (n + 1) → Bool) → M) :
    ∑ σ : Fin (n + 1) → Bool, f σ =
      ∑ τ : Fin n → Bool, (f (Fin.cons true τ) + f (Fin.cons false τ)) := by
  /-- Split off the first sign (\texttt{lem:tm-khintchine-sum-cons}) and exchange the two
  sums. -/
  rw [Fintype.sum_pi_fin_succ, Fintype.sum_bool, Finset.sum_add_distrib]

/-- A sum over sign patterns is invariant under the flip of all signs. -/
@[blueprint "lem:tm-khintchine-sum-not"
  (statement := /-- For a finite index set $\kappa$ and a function $f$ on $\{\pm1\}^\kappa$
  with values in a commutative monoid,
  $\sum_{\sigma}f(-\sigma)=\sum_{\sigma}f(\sigma)$. -/)]
theorem Fintype.sum_pi_bool_not {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommMonoid M]
    (f : (κ → Bool) → M) :
    ∑ σ : κ → Bool, f (fun j => !σ j) = ∑ σ : κ → Bool, f σ := by
  /-- The flip $\sigma\mapsto-\sigma$ is a bijection of the sign patterns. -/
  exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.boolNot) _ _ fun _ => rfl

/-- The number of sign patterns: a constant summed over `Fin q → Bool`. -/
theorem Fintype.sum_pi_bool_fin_const (q : ℕ) (c : ℝ) :
    ∑ _σ : Fin q → Bool, c = 2 ^ q * c := by
  simp

/-! ### An interpolation inequality -/

/-- The interpolation inequality `(∑ Xᵢ²)³ ≤ (∑ |Xᵢ|)² · ∑ Xᵢ⁴` between the first, second and
fourth moments of a finite family. -/
@[blueprint "lem:tm-khintchine-interpolation"
  (statement := /-- For a finite family $(X_i)_{i\in s}$ of real numbers,
  \[
    \Bigl(\sum_{i\in s}X_i^2\Bigr)^3\le\Bigl(\sum_{i\in s}|X_i|\Bigr)^2\sum_{i\in s}X_i^4 .
  \]
  -/)]
theorem Finset.sum_sq_pow_three_le {ι : Type*} (s : Finset ι) (X : ι → ℝ) :
    (∑ i ∈ s, X i ^ 2) ^ 3 ≤ (∑ i ∈ s, |X i|) ^ 2 * ∑ i ∈ s, X i ^ 4 := by
  have hA : 0 ≤ ∑ i ∈ s, |X i| := sum_nonneg fun i _ => abs_nonneg _
  have hB : 0 ≤ ∑ i ∈ s, X i ^ 2 := sum_nonneg fun i _ => by positivity
  have hC : 0 ≤ ∑ i ∈ s, |X i| ^ 3 := sum_nonneg fun i _ => by positivity
  have hD : 0 ≤ ∑ i ∈ s, X i ^ 4 := sum_nonneg fun i _ => by positivity
  /-- Step 1 (Cauchy--Schwarz). $(\sum X_i^2)^2\le\sum|X_i|\cdot\sum|X_i|^3$, because
  $(X_i^2)^2=|X_i|\cdot|X_i|^3$. -/
  have h1 : (∑ i ∈ s, X i ^ 2) ^ 2 ≤ (∑ i ∈ s, |X i|) * ∑ i ∈ s, |X i| ^ 3 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => abs_nonneg _)
      (fun i _ => by positivity) fun i _ => le_of_eq ?_
    rw [← sq_abs (X i)]
    ring
  /-- Step 2 (Cauchy--Schwarz). $(\sum|X_i|^3)^2\le\sum X_i^2\cdot\sum X_i^4$, because
  $(|X_i|^3)^2=X_i^2\cdot X_i^4$. -/
  have h2 : (∑ i ∈ s, |X i| ^ 3) ^ 2 ≤ (∑ i ∈ s, X i ^ 2) * ∑ i ∈ s, X i ^ 4 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => by positivity)
      (fun i _ => by positivity) fun i _ => le_of_eq ?_
    rw [← sq_abs (X i), ← Even.pow_abs (by decide : Even 4) (X i)]
    ring
  /-- Step 3. With $A=\sum|X_i|$, $B=\sum X_i^2$, $C=\sum|X_i|^3$, $D=\sum X_i^4$ we get
  $B^4\le A^2C^2\le A^2BD$. If $B=0$ the claim is trivial, otherwise divide by $B$. -/
  rcases hB.eq_or_lt with hB0 | hBpos
  · rw [← hB0, zero_pow three_ne_zero]
    positivity
  · refine le_of_mul_le_mul_left ?_ hBpos
    calc (∑ i ∈ s, X i ^ 2) * (∑ i ∈ s, X i ^ 2) ^ 3
        = ((∑ i ∈ s, X i ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ ((∑ i ∈ s, |X i|) * ∑ i ∈ s, |X i| ^ 3) ^ 2 := by
          gcongr
      _ = (∑ i ∈ s, |X i|) ^ 2 * (∑ i ∈ s, |X i| ^ 3) ^ 2 := by ring
      _ ≤ (∑ i ∈ s, |X i|) ^ 2 * ((∑ i ∈ s, X i ^ 2) * ∑ i ∈ s, X i ^ 4) := by
          gcongr
      _ = (∑ i ∈ s, X i ^ 2) * ((∑ i ∈ s, |X i|) ^ 2 * ∑ i ∈ s, X i ^ 4) := by ring

/-! ### Moments of a Rademacher sum -/

/-- The second moment of a Rademacher sum: `∑_σ (∑ⱼ σⱼ vⱼ)² = 2ᵠ ∑ⱼ vⱼ²`. -/
@[blueprint "lem:tm-khintchine-second-moment"
  (statement := /-- For $v\in\mathbb R^q$,
  \[
    \sum_{\sigma\in\{\pm1\}^q}\Bigl(\sum_{j=1}^q\sigma_jv_j\Bigr)^2=2^q\sum_{j=1}^qv_j^2 ,
  \]
  that is, $\mathbb E_\sigma\bigl(\sum_j\sigma_jv_j\bigr)^2=\|v\|_2^2$. -/)]
theorem sum_boolSign_mul_sq {q : ℕ} (v : Fin q → ℝ) :
    ∑ σ : Fin q → Bool, (∑ j, (if σ j then (1 : ℝ) else -1) * v j) ^ 2 =
      2 ^ q * ∑ j, v j ^ 2 := by
  /-- Induction on $q$. Split off the first sign: with $X'$ the Rademacher sum of the
  remaining coordinates, $(v_0+X')^2+(-v_0+X')^2=2v_0^2+2X'^2$. -/
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fintype.sum_pi_bool_fin_succ]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ↓reduceIte,
      Bool.false_eq_true]
    have h : ∀ τ : Fin q → Bool,
        (1 * v 0 + ∑ j, (if τ j then (1 : ℝ) else -1) * v j.succ) ^ 2 +
          (-1 * v 0 + ∑ j, (if τ j then (1 : ℝ) else -1) * v j.succ) ^ 2 =
        2 * v 0 ^ 2 + 2 * (∑ j, (if τ j then (1 : ℝ) else -1) * v j.succ) ^ 2 := by
      intro τ
      ring
    rw [Finset.sum_congr rfl fun τ _ => h τ, Finset.sum_add_distrib,
      Fintype.sum_pi_bool_fin_const, ← Finset.mul_sum, ih fun j => v j.succ]
    ring

/-- The fourth moment of a Rademacher sum: `∑_σ (∑ⱼ σⱼ vⱼ)⁴ ≤ 3 · 2ᵠ (∑ⱼ vⱼ²)²`. -/
@[blueprint "lem:tm-khintchine-fourth-moment"
  (statement := /-- For $v\in\mathbb R^q$,
  \[
    \sum_{\sigma\in\{\pm1\}^q}\Bigl(\sum_{j=1}^q\sigma_jv_j\Bigr)^4
      \le3\cdot2^q\Bigl(\sum_{j=1}^qv_j^2\Bigr)^2 ,
  \]
  that is, $\mathbb E_\sigma\bigl(\sum_j\sigma_jv_j\bigr)^4\le3\|v\|_2^4$. -/)]
theorem sum_boolSign_mul_pow_four_le {q : ℕ} (v : Fin q → ℝ) :
    ∑ σ : Fin q → Bool, (∑ j, (if σ j then (1 : ℝ) else -1) * v j) ^ 4 ≤
      3 * (2 ^ q * (∑ j, v j ^ 2) ^ 2) := by
  /-- Induction on $q$. Split off the first sign: with $X'$ the Rademacher sum of the
  remaining coordinates and $S'=\sum_{j\ge1}v_j^2$,
  $(v_0+X')^4+(-v_0+X')^4=2v_0^4+12v_0^2X'^2+2X'^4$. Summing over the remaining signs, the
  second moment and the induction hypothesis give
  $2^{q}(2v_0^4+12v_0^2S'+6S'^2)\le3\cdot2^{q+1}(v_0^2+S')^2$. -/
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fintype.sum_pi_bool_fin_succ]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ↓reduceIte,
      Bool.false_eq_true]
    have h : ∀ τ : Fin q → Bool,
        (1 * v 0 + ∑ j, (if τ j then (1 : ℝ) else -1) * v j.succ) ^ 4 +
          (-1 * v 0 + ∑ j, (if τ j then (1 : ℝ) else -1) * v j.succ) ^ 4 =
        2 * v 0 ^ 4 + 12 * v 0 ^ 2 * (∑ j, (if τ j then (1 : ℝ) else -1) * v j.succ) ^ 2 +
          2 * (∑ j, (if τ j then (1 : ℝ) else -1) * v j.succ) ^ 4 := by
      intro τ
      ring
    rw [Finset.sum_congr rfl fun τ _ => h τ, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Fintype.sum_pi_bool_fin_const, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_boolSign_mul_sq fun j => v j.succ]
    have ih' := ih fun j => v j.succ
    have h0 : (0 : ℝ) ≤ 2 ^ q * v 0 ^ 4 := by positivity
    rw [pow_succ (2 : ℝ) q]
    nlinarith [ih', h0]

/-! ### The lower Khintchine inequality -/

/-- **Khintchine's inequality**, lower bound in `L¹` with the constant `√3`:
`‖v‖₂ ≤ √3 · 𝔼_σ |∑ⱼ σⱼ vⱼ|`, the expectation being the average over the `2ᵠ` sign patterns
`σ : Fin q → Bool`. -/
@[blueprint "lem:tm-khintchine-lower"
  (title := /-- Khintchine's inequality, lower bound in $L^1$ -/)
  (statement := /-- For $v\in\mathbb R^q$ and independent Rademacher variables
  $\sigma_1,\dots,\sigma_q$,
  \[
    \Bigl(\sum_{j=1}^qv_j^2\Bigr)^{1/2}
      \le\sqrt3\,\mathbb E_\sigma\Bigl|\sum_{j=1}^q\sigma_jv_j\Bigr|
      =\sqrt3\cdot2^{-q}\sum_{\sigma\in\{\pm1\}^q}\Bigl|\sum_{j=1}^q\sigma_jv_j\Bigr| .
  \]
  -/)]
theorem khintchine_lower {q : ℕ} (v : Fin q → ℝ) :
    √(∑ j, v j ^ 2) ≤
      √3 * (((2 : ℝ) ^ q)⁻¹ *
        ∑ σ : Fin q → Bool, |∑ j, (if σ j then (1 : ℝ) else -1) * v j|) := by
  have hS : 0 ≤ ∑ j, v j ^ 2 := sum_nonneg fun j _ => by positivity
  have hA : 0 ≤ ∑ σ : Fin q → Bool, |∑ j, (if σ j then (1 : ℝ) else -1) * v j| :=
    sum_nonneg fun σ _ => abs_nonneg _
  have hN : (0 : ℝ) < 2 ^ q := by positivity
  /-- Step 1. Let $X(\sigma)=\sum_j\sigma_jv_j$, $S=\sum_jv_j^2$ and $A=\sum_\sigma|X(\sigma)|$.
  The interpolation inequality (\texttt{lem:tm-khintchine-interpolation}) with the second and
  the fourth moment gives $(2^qS)^3\le A^2\cdot3\cdot2^qS^2$. -/
  have h3 : (2 ^ q * ∑ j, v j ^ 2) ^ 3 ≤
      (∑ σ : Fin q → Bool, |∑ j, (if σ j then (1 : ℝ) else -1) * v j|) ^ 2 *
        (3 * (2 ^ q * (∑ j, v j ^ 2) ^ 2)) := by
    have h := Finset.sum_sq_pow_three_le (univ : Finset (Fin q → Bool))
      fun σ => ∑ j, (if σ j then (1 : ℝ) else -1) * v j
    rw [sum_boolSign_mul_sq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (sum_boolSign_mul_pow_four_le v) (sq_nonneg _))
  /-- Step 2. Hence $(2^q)^2S\le3A^2$: trivial for $S=0$, and for $S>0$ divide by
  $2^qS^2$. -/
  have key : (2 ^ q) ^ 2 * ∑ j, v j ^ 2 ≤
      3 * (∑ σ : Fin q → Bool, |∑ j, (if σ j then (1 : ℝ) else -1) * v j|) ^ 2 := by
    rcases hS.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      positivity
    · refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 ^ q * (∑ j, v j ^ 2) ^ 2 by positivity)
      calc 2 ^ q * (∑ j, v j ^ 2) ^ 2 * ((2 ^ q) ^ 2 * ∑ j, v j ^ 2)
          = (2 ^ q * ∑ j, v j ^ 2) ^ 3 := by ring
        _ ≤ _ := h3
        _ = _ := by ring
  /-- Step 3. Take square roots: $\sqrt S\le\sqrt3\,2^{-q}A$. -/
  rw [Real.sqrt_le_left (by positivity)]
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_pow, inv_pow]
  rw [← mul_assoc, mul_comm (3 : ℝ), mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  linarith
