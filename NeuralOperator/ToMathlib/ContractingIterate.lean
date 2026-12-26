import Mathlib
import Architect

/-!
# Iterates of two nearby Lipschitz maps, and geometric recursions

General lemmas, independent of the rest of the library (candidates for Mathlib).

* `LipschitzWith.edist_iterate_iterate_le`, `LipschitzWith.dist_iterate_iterate_le`: if `f` is
  `K`-Lipschitz and `g` is uniformly `η`-close to `f`, then
  `dist (f^[n] x) (g^[n] y) ≤ K ^ n * dist x y + (∑ i < n, K ^ i) * η`. Only `f` has to be
  Lipschitz; `g` is arbitrary.
* `LipschitzWith.dist_iterate_iterate_le_of_lt_one`: for `K < 1` and the same starting point,
  `dist (f^[n] x) (g^[n] x) ≤ (1 - K ^ n) / (1 - K) * η`. This is the perturbation estimate for
  the `n`-th iterates of two `K`-contractions at uniform distance `η`; the bound does not
  exceed `η / (1 - K)`, uniformly in `n`.
* `le_pow_mul_add_geom_sum_of_succ_le`: the recursion `e (j + 1) ≤ a * e j + b` gives
  `e j ≤ a ^ j * e 0 + (∑ i < j, a ^ i) * b`.
* `NNReal.geom_sum_eq_of_lt_one`: `∑ i < n, K ^ i = (1 - K ^ n) / (1 - K)` in `ℝ` for
  `K : ℝ≥0`, `K < 1`.

Mathlib has `ContractingWith.fixedPoint_lipschitz_in_map` (the fixed points of two uniformly
close contractions) and `LipschitzWith.dist_iterate_succ_le_geometric`, but not the estimate
for finite iterates.
-/

open scoped NNReal ENNReal
open Function

/-- The geometric sum of a nonnegative real number `K < 1`:
`∑ i < n, K ^ i = (1 - K ^ n) / (1 - K)`. -/
theorem NNReal.geom_sum_eq_of_lt_one {K : ℝ≥0} (hK : K < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, (K : ℝ) ^ i = (1 - (K : ℝ) ^ n) / (1 - K) := by
  have hK' : (K : ℝ) ≠ 1 := (NNReal.coe_lt_one.2 hK).ne
  rw [geom_sum_eq hK' n, ← neg_sub (1 : ℝ) ((K : ℝ) ^ n), ← neg_sub (1 : ℝ) (K : ℝ), neg_div_neg_eq]

namespace LipschitzWith

variable {α : Type*}

/-- If `f` is `K`-Lipschitz and `edist (f x) (g x) ≤ η` for all `x`, then the `n`-th iterates of
`f` and `g` satisfy
`edist (f^[n] x) (g^[n] y) ≤ K ^ n * edist x y + (∑ i < n, K ^ i) * η`. -/
@[blueprint "lem:tm-iterate-perturb-edist"
  (statement := /-- Let $f,g$ be self-maps of a pseudo-metric space (distances in $[0,\infty]$), $f$
    $K$-Lipschitz, with $d(f(x),g(x))\le\eta$ for all $x$. Then for all $x,y$ and $n$,
    $d(f^{n}(x),g^{n}(y))\le K^n d(x,y)+\bigl(\sum_{i<n}K^i\bigr)\eta$. -/)]
theorem edist_iterate_iterate_le [PseudoEMetricSpace α] {f g : α → α} {K : ℝ≥0}
    (hf : LipschitzWith K f) {η : ℝ≥0∞} (hfg : ∀ x, edist (f x) (g x) ≤ η) (x y : α) (n : ℕ) :
    edist (f^[n] x) (g^[n] y) ≤
      (K : ℝ≥0∞) ^ n * edist x y + (∑ i ∈ Finset.range n, (K : ℝ≥0∞) ^ i) * η := by
  /-- Induction on $n$. With $e_n := d(f^{n}x, g^{n}y)$, the triangle inequality gives
  $e_{n+1}\le d(f(f^{n}x), f(g^{n}y)) + d(f(g^{n}y), g(g^{n}y)) \le K e_n + \eta$. -/
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc edist (f (f^[n] x)) (g (g^[n] y))
        ≤ edist (f (f^[n] x)) (f (g^[n] y)) + edist (f (g^[n] y)) (g (g^[n] y)) :=
          edist_triangle _ _ _
      _ ≤ K * edist (f^[n] x) (g^[n] y) + η := add_le_add (hf _ _) (hfg _)
      _ ≤ K * ((K : ℝ≥0∞) ^ n * edist x y + (∑ i ∈ Finset.range n, (K : ℝ≥0∞) ^ i) * η) + η := by
          gcongr
      _ = (K : ℝ≥0∞) ^ (n + 1) * edist x y +
            (∑ i ∈ Finset.range (n + 1), (K : ℝ≥0∞) ^ i) * η := by
          rw [geom_sum_succ]; ring

/-- If `f` is `K`-Lipschitz and `dist (f x) (g x) ≤ η` for all `x`, then the `n`-th iterates of
`f` and `g` satisfy
`dist (f^[n] x) (g^[n] y) ≤ K ^ n * dist x y + (∑ i < n, K ^ i) * η`. -/
@[blueprint "lem:tm-iterate-perturb"
  (statement := /-- Let $f,g$ be self-maps of a pseudo-metric space, $f$ $K$-Lipschitz, with
    $d(f(x),g(x))\le\eta$ for all $x$. Then for all $x,y$ and $n$,
    $d(f^{n}(x),g^{n}(y))\le K^n d(x,y)+\bigl(\sum_{i<n}K^i\bigr)\eta$. -/)]
theorem dist_iterate_iterate_le [PseudoMetricSpace α] {f g : α → α} {K : ℝ≥0}
    (hf : LipschitzWith K f) {η : ℝ} (hfg : ∀ x, dist (f x) (g x) ≤ η) (x y : α) (n : ℕ) :
    dist (f^[n] x) (g^[n] y) ≤
      (K : ℝ) ^ n * dist x y + (∑ i ∈ Finset.range n, (K : ℝ) ^ i) * η := by
  /-- Induction on $n$. With $e_n := d(f^{n}x, g^{n}y)$, the triangle inequality gives
  $e_{n+1}\le d(f(f^{n}x), f(g^{n}y)) + d(f(g^{n}y), g(g^{n}y)) \le K e_n + \eta$. -/
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc dist (f (f^[n] x)) (g (g^[n] y))
        ≤ dist (f (f^[n] x)) (f (g^[n] y)) + dist (f (g^[n] y)) (g (g^[n] y)) :=
          dist_triangle _ _ _
      _ ≤ K * dist (f^[n] x) (g^[n] y) + η := add_le_add (hf.dist_le_mul _ _) (hfg _)
      _ ≤ K * ((K : ℝ) ^ n * dist x y + (∑ i ∈ Finset.range n, (K : ℝ) ^ i) * η) + η := by
          gcongr
      _ = (K : ℝ) ^ (n + 1) * dist x y + (∑ i ∈ Finset.range (n + 1), (K : ℝ) ^ i) * η := by
          rw [geom_sum_succ]; ring

/-- Two maps at uniform distance `≤ η`, one of which is a `K`-contraction (`K < 1`), have `n`-th
iterates from the same point at distance `≤ (1 - K ^ n) / (1 - K) * η`. -/
@[blueprint "lem:tm-iterate-perturb-contraction"
  (statement := /-- Let $f,g$ be self-maps of a pseudo-metric space with
    $d(f(x),g(x))\le\eta$ for all $x$, and let $f$ be $K$-Lipschitz with $K<1$. Then
    $d(f^{n}(x),g^{n}(x))\le\frac{1-K^n}{1-K}\,\eta$ for all $x$ and $n$. -/)]
theorem dist_iterate_iterate_le_of_lt_one [PseudoMetricSpace α] {f g : α → α} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hK : K < 1) {η : ℝ} (hfg : ∀ x, dist (f x) (g x) ≤ η) (x : α)
    (n : ℕ) :
    dist (f^[n] x) (g^[n] x) ≤ (1 - (K : ℝ) ^ n) / (1 - K) * η := by
  /-- Apply the previous lemma with $y=x$ and sum the geometric series:
  $\sum_{i<n}K^i=(1-K^n)/(1-K)$. -/
  have h := hf.dist_iterate_iterate_le hfg x x n
  rwa [dist_self, mul_zero, zero_add, NNReal.geom_sum_eq_of_lt_one hK] at h

/-- The same estimate with extended distances: for `K < 1`,
`edist (f^[n] x) (g^[n] x) ≤ ((1 - K ^ n) / (1 - K)) * η`, with `η : ℝ≥0∞`. -/
@[blueprint "lem:tm-iterate-perturb-contraction-edist"
  (statement := /-- The same estimate with distances and $\eta$ in $[0,\infty]$:
    $d(f^{n}(x),g^{n}(x))\le\frac{1-K^n}{1-K}\,\eta$ for $K<1$. -/)]
theorem edist_iterate_iterate_le_of_lt_one [PseudoEMetricSpace α] {f g : α → α} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hK : K < 1) {η : ℝ≥0∞} (hfg : ∀ x, edist (f x) (g x) ≤ η) (x : α)
    (n : ℕ) :
    edist (f^[n] x) (g^[n] x) ≤ ENNReal.ofReal ((1 - (K : ℝ) ^ n) / (1 - K)) * η := by
  /-- Apply the lemma for extended distances with $y=x$ and sum the geometric series. -/
  have h := hf.edist_iterate_iterate_le hfg x x n
  have hsum : ∑ i ∈ Finset.range n, (K : ℝ≥0∞) ^ i =
      ENNReal.ofReal ((1 - (K : ℝ) ^ n) / (1 - K)) := by
    rw [← NNReal.geom_sum_eq_of_lt_one hK n]
    have : ∑ i ∈ Finset.range n, (K : ℝ) ^ i = ((∑ i ∈ Finset.range n, K ^ i : ℝ≥0) : ℝ) := by
      push_cast; rfl
    rw [this, ENNReal.ofReal_coe_nnreal]
    push_cast; rfl
  rwa [edist_self, mul_zero, zero_add, hsum] at h

end LipschitzWith

/-- The geometric recursion on a finite horizon: if `e (j + 1) ≤ a * e j + b` for `j < N` and
`0 ≤ a`, then `e j ≤ a ^ j * e 0 + (∑ i < j, a ^ i) * b` for `j ≤ N`. -/
@[blueprint "lem:tm-geom-recursion-finite"
  (statement := /-- Let $a\ge0$ and let $(e_j)$ satisfy $e_{j+1}\le a e_j+b$ for $j<N$. Then
    $e_j\le a^je_0+\bigl(\sum_{i<j}a^i\bigr)b$ for $j\le N$. -/)]
theorem le_pow_mul_add_geom_sum_of_succ_le {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {e : ℕ → R} {a b : R} (ha : 0 ≤ a) {N : ℕ}
    (h : ∀ j < N, e (j + 1) ≤ a * e j + b) {j : ℕ} (hj : j ≤ N) :
    e j ≤ a ^ j * e 0 + (∑ i ∈ Finset.range j, a ^ i) * b := by
  /-- Induction on $j$:
  $e_{j+1}\le a e_j+b\le a\bigl(a^je_0+\sum_{i<j}a^i\,b\bigr)+b
    =a^{j+1}e_0+\sum_{i<j+1}a^i\,b$. -/
  induction j with
  | zero => simp
  | succ j ih =>
    calc e (j + 1) ≤ a * e j + b := h j hj
      _ ≤ a * (a ^ j * e 0 + (∑ i ∈ Finset.range j, a ^ i) * b) + b := by
          gcongr
          exact ih (Nat.le_of_succ_le hj)
      _ = a ^ (j + 1) * e 0 + (∑ i ∈ Finset.range (j + 1), a ^ i) * b := by
          rw [geom_sum_succ, pow_succ', mul_add, add_mul, one_mul, mul_assoc, mul_assoc, add_assoc]

/-- The geometric recursion: if `e (j + 1) ≤ a * e j + b` for all `j` and `0 ≤ a`, then
`e j ≤ a ^ j * e 0 + (∑ i < j, a ^ i) * b`. -/
@[blueprint "lem:tm-geom-recursion"
  (statement := /-- Let $a\ge0$ and let $(e_j)$ satisfy $e_{j+1}\le a e_j+b$ for all $j$. Then
    $e_j\le a^je_0+\bigl(\sum_{i<j}a^i\bigr)b$ for all $j$. -/)]
theorem le_pow_mul_add_geom_sum_of_forall_succ_le {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {e : ℕ → R} {a b : R} (ha : 0 ≤ a)
    (h : ∀ j, e (j + 1) ≤ a * e j + b) (j : ℕ) :
    e j ≤ a ^ j * e 0 + (∑ i ∈ Finset.range j, a ^ i) * b := by
  /-- The finite-horizon statement with $N=j$. -/
  exact le_pow_mul_add_geom_sum_of_succ_le ha (fun i _ => h i) le_rfl
