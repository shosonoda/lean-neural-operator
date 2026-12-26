import Mathlib
import Architect

/-!
# Contractions on a closed ball

General lemmas (candidates for Mathlib) about a self-map `f` of a (pseudo)metric space that is
`K`-Lipschitz on a closed ball `closedBall x R` and moves the centre by at most `(1 - K) * R`:

* `LipschitzOnWith.mapsTo_closedBall`: `f` maps the ball into itself;
* `LipschitzOnWith.dist_iterate_le`: the affine recursion
  `dist (f^[n] z) x ≤ K ^ n * dist z x + dist (f x) x * ∑ i < n, K ^ i` for `z` in the ball,
  and its closed form `LipschitzOnWith.dist_iterate_le_of_lt_one` for `K < 1`;
* `LipschitzOnWith.existsUnique_isFixedPt_mem_closedBall`: for `K < 1` and a complete metric
  space, `f` has exactly one fixed point in the ball;
* `LipschitzOnWith.dist_fixedPoint_le`, `LipschitzOnWith.le_dist_fixedPoint`: a fixed point
  `y` in the ball satisfies `b / (1 + K) ≤ dist y x ≤ b / (1 - K)` with `b = dist (f x) x`;
* `LipschitzOnWith.dist_iterate_fixedPoint_le`: iterates started in the ball converge to a
  fixed point `y` in the ball at the rate `K ^ n`.

Mathlib's `ContractingWith` API (`Mathlib/Topology/MetricSpace/Contracting.lean`) handles maps
that contract on the whole space or on a forward-invariant complete set; these lemmas are the
glue from a `LipschitzOnWith` hypothesis on a ball, where the invariance of the ball is a
consequence of the displacement bound and not a hypothesis.

The Lipschitz constant is an explicit `K : ℝ≥0`. A ball of negative radius is empty; the
hypothesis `dist (f x) x ≤ (1 - K) * R` with `K ≤ 1` then cannot hold, so no hypothesis
`0 ≤ R` is needed where it is assumed.

-/

open Metric Function Filter Topology Set
open scoped NNReal

namespace LipschitzOnWith

variable {α : Type*}

section PseudoMetricSpace

variable [PseudoMetricSpace α] {f : α → α} {x : α} {R : ℝ} {K : ℝ≥0}

/-- A map that is `K`-Lipschitz on `closedBall x R` and moves the centre by at most
`(1 - K) * R` maps the ball into itself. -/
@[blueprint "lem:tm-ball-mapsTo"
  (statement := /-- Let $f$ be a self-map of a metric space that is $K$-Lipschitz on the
  closed ball $\overline B_R(x)$ and satisfies $d(f(x),x)\le(1-K)R$. Then
  $f(\overline B_R(x))\subseteq\overline B_R(x)$. -/)]
theorem mapsTo_closedBall (hf : LipschitzOnWith K f (closedBall x R))
    (hx : dist (f x) x ≤ (1 - K) * R) :
    MapsTo f (closedBall x R) (closedBall x R) := by
  /-- For $z$ in the ball, $d(f(z),x)\le d(f(z),f(x))+d(f(x),x)\le K\,d(z,x)+(1-K)R\le R$.
  The ball is nonempty, so $R\ge0$ and $x$ lies in it. -/
  intro z hz
  have hzR : dist z x ≤ R := mem_closedBall.1 hz
  have hxmem : x ∈ closedBall x R := mem_closedBall_self (dist_nonneg.trans hzR)
  have h1 : dist (f z) (f x) ≤ K * dist z x := hf.dist_le_mul z hz x hxmem
  rw [mem_closedBall]
  calc dist (f z) x ≤ dist (f z) (f x) + dist (f x) x := dist_triangle _ _ _
    _ ≤ K * dist z x + (1 - K) * R := add_le_add h1 hx
    _ ≤ K * R + (1 - K) * R := by gcongr
    _ = R := by ring

/-- Affine recursion for the distance to the centre of the iterates of a map that is
`K`-Lipschitz on a closed ball and maps the ball into itself through the displacement
bound. -/
@[blueprint "lem:tm-ball-iterate"
  (statement := /-- Under the hypotheses of \texttt{lem:tm-ball-mapsTo}, for $z$ in the ball
  and $n\ge0$,
  \[
   d(f^n(z),x)\le K^n d(z,x)+d(f(x),x)\sum_{i=0}^{n-1}K^i .
  \]
  -/)]
theorem dist_iterate_le (hf : LipschitzOnWith K f (closedBall x R))
    (hx : dist (f x) x ≤ (1 - K) * R) {z : α} (hz : z ∈ closedBall x R) (n : ℕ) :
    dist (f^[n] z) x ≤
      (K : ℝ) ^ n * dist z x + dist (f x) x * ∑ i ∈ Finset.range n, (K : ℝ) ^ i := by
  /-- Induction on $n$: the iterates stay in the ball, and
  $d(f(w),x)\le K\,d(w,x)+d(f(x),x)$ for $w$ in the ball. -/
  have hxmem : x ∈ closedBall x R :=
    mem_closedBall_self (dist_nonneg.trans (mem_closedBall.1 hz))
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : f^[n] z ∈ closedBall x R := (mapsTo_closedBall hf hx).iterate n hz
    have h1 : dist (f (f^[n] z)) (f x) ≤ K * dist (f^[n] z) x :=
      hf.dist_le_mul _ hmem x hxmem
    rw [Function.iterate_succ_apply', geom_sum_succ]
    calc dist (f (f^[n] z)) x ≤ dist (f (f^[n] z)) (f x) + dist (f x) x := dist_triangle _ _ _
      _ ≤ K * dist (f^[n] z) x + dist (f x) x := by gcongr
      _ ≤ K * ((K : ℝ) ^ n * dist z x + dist (f x) x * ∑ i ∈ Finset.range n, (K : ℝ) ^ i) +
            dist (f x) x := by gcongr
      _ = (K : ℝ) ^ (n + 1) * dist z x +
            dist (f x) x * ((K : ℝ) * ∑ i ∈ Finset.range n, (K : ℝ) ^ i + 1) := by ring

/-- Closed form of `LipschitzOnWith.dist_iterate_le` for `K < 1`. -/
@[blueprint "lem:tm-ball-iterate-closed"
  (statement := /-- Under the hypotheses of \texttt{lem:tm-ball-mapsTo} with $K<1$ and
  $b=d(f(x),x)$, for $z$ in the ball and $n\ge0$,
  \[
   d(f^n(z),x)\le\left(R-\frac{b}{1-K}\right)K^n+\frac{b}{1-K}.
  \]
  -/)]
theorem dist_iterate_le_of_lt_one (hf : LipschitzOnWith K f (closedBall x R)) (hK : K < 1)
    (hx : dist (f x) x ≤ (1 - K) * R) {z : α} (hz : z ∈ closedBall x R) (n : ℕ) :
    dist (f^[n] z) x ≤
      (R - dist (f x) x / (1 - K)) * (K : ℝ) ^ n + dist (f x) x / (1 - K) := by
  /-- Use $\sum_{i<n}K^i=(1-K^n)/(1-K)$ and $d(z,x)\le R$ in the affine recursion. -/
  have hK' : (K : ℝ) < 1 := by exact_mod_cast hK
  have h1K : (0 : ℝ) < 1 - K := sub_pos.2 hK'
  have hzR : dist z x ≤ R := mem_closedBall.1 hz
  have hsum : ∑ i ∈ Finset.range n, (K : ℝ) ^ i = (1 - (K : ℝ) ^ n) / (1 - K) := by
    rw [geom_sum_eq hK'.ne, ← neg_sub (1 : ℝ) ((K : ℝ) ^ n), ← neg_sub (1 : ℝ) (K : ℝ),
      neg_div_neg_eq]
  calc dist (f^[n] z) x
      ≤ (K : ℝ) ^ n * dist z x + dist (f x) x * ∑ i ∈ Finset.range n, (K : ℝ) ^ i :=
        dist_iterate_le hf hx hz n
    _ ≤ (K : ℝ) ^ n * R + dist (f x) x * ((1 - (K : ℝ) ^ n) / (1 - K)) := by
        rw [hsum]; gcongr
    _ = (R - dist (f x) x / (1 - K)) * (K : ℝ) ^ n + dist (f x) x / (1 - K) := by
        field_simp; ring

/-- Upper bound for the distance between the centre and a fixed point in the ball. -/
@[blueprint "lem:tm-ball-fixed-upper"
  (statement := /-- Let $f$ be $K$-Lipschitz on $\overline B_R(x)$ with $K<1$ and let
  $y\in\overline B_R(x)$ be a fixed point of $f$. Then $d(y,x)\le d(f(x),x)/(1-K)$. -/)]
theorem dist_fixedPoint_le (hf : LipschitzOnWith K f (closedBall x R)) (hK : K < 1) {y : α}
    (hy : y ∈ closedBall x R) (hfy : IsFixedPt f y) :
    dist y x ≤ dist (f x) x / (1 - K) := by
  /-- $d(y,x)\le d(f(y),f(x))+d(f(x),x)\le K\,d(y,x)+d(f(x),x)$; divide by $1-K>0$. -/
  have hK' : (K : ℝ) < 1 := by exact_mod_cast hK
  have h1K : (0 : ℝ) < 1 - K := sub_pos.2 hK'
  have hxmem : x ∈ closedBall x R :=
    mem_closedBall_self (dist_nonneg.trans (mem_closedBall.1 hy))
  have h1 : dist (f y) (f x) ≤ K * dist y x := hf.dist_le_mul y hy x hxmem
  have h2 : dist y x ≤ dist (f y) (f x) + dist (f x) x := by
    simpa only [hfy.eq] using dist_triangle y (f x) x
  rw [le_div_iff₀ h1K]
  linarith

/-- Lower bound for the distance between the centre and a fixed point in the ball. -/
@[blueprint "lem:tm-ball-fixed-lower"
  (statement := /-- Let $f$ be $K$-Lipschitz on $\overline B_R(x)$ and let
  $y\in\overline B_R(x)$ be a fixed point of $f$. Then $d(f(x),x)/(1+K)\le d(y,x)$. -/)]
theorem le_dist_fixedPoint (hf : LipschitzOnWith K f (closedBall x R)) {y : α}
    (hy : y ∈ closedBall x R) (hfy : IsFixedPt f y) :
    dist (f x) x / (1 + K) ≤ dist y x := by
  /-- $d(f(x),x)\le d(f(x),f(y))+d(y,x)\le(1+K)\,d(y,x)$. -/
  have h1K : (0 : ℝ) < 1 + K := by positivity
  have hxmem : x ∈ closedBall x R :=
    mem_closedBall_self (dist_nonneg.trans (mem_closedBall.1 hy))
  have h1 : dist (f x) (f y) ≤ K * dist x y := hf.dist_le_mul x hxmem y hy
  have h2 : dist (f x) x ≤ dist (f x) (f y) + dist y x := by
    simpa only [hfy.eq] using dist_triangle (f x) (f y) x
  rw [div_le_iff₀ h1K, dist_comm y x]
  rw [dist_comm y x] at h2
  linarith

/-- Iterates started in the ball converge to a fixed point in the ball at the rate `K ^ n`. -/
@[blueprint "lem:tm-ball-rate"
  (statement := /-- Under the hypotheses of \texttt{lem:tm-ball-mapsTo}, let
  $y\in\overline B_R(x)$ be a fixed point of $f$. For $z$ in the ball and $n\ge0$,
  $d(f^n(z),y)\le K^n d(z,y)\le 2RK^n$. -/)]
theorem dist_iterate_fixedPoint_le (hf : LipschitzOnWith K f (closedBall x R))
    (hx : dist (f x) x ≤ (1 - K) * R) {y z : α} (hy : y ∈ closedBall x R)
    (hfy : IsFixedPt f y) (hz : z ∈ closedBall x R) (n : ℕ) :
    dist (f^[n] z) y ≤ (K : ℝ) ^ n * dist z y ∧ dist (f^[n] z) y ≤ (K : ℝ) ^ n * (2 * R) := by
  /-- Induction on $n$, using that the iterates stay in the ball and $f(y)=y$; then
  $d(z,y)\le d(z,x)+d(x,y)\le 2R$. -/
  have hrate : dist (f^[n] z) y ≤ (K : ℝ) ^ n * dist z y := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hmem : f^[n] z ∈ closedBall x R := (mapsTo_closedBall hf hx).iterate n hz
      have h1 : dist (f (f^[n] z)) (f y) ≤ K * dist (f^[n] z) y :=
        hf.dist_le_mul _ hmem y hy
      rw [hfy.eq] at h1
      rw [Function.iterate_succ_apply']
      calc dist (f (f^[n] z)) y ≤ K * dist (f^[n] z) y := h1
        _ ≤ K * ((K : ℝ) ^ n * dist z y) := by gcongr
        _ = (K : ℝ) ^ (n + 1) * dist z y := by ring
  have hzy : dist z y ≤ 2 * R := by
    have h1 : dist z x ≤ R := mem_closedBall.1 hz
    have h2 : dist x y ≤ R := by rw [dist_comm]; exact mem_closedBall.1 hy
    linarith [dist_triangle z x y]
  exact ⟨hrate, hrate.trans (by gcongr)⟩

end PseudoMetricSpace

section MetricSpace

variable [MetricSpace α] [CompleteSpace α] {f : α → α} {x : α} {R : ℝ} {K : ℝ≥0}

/-- A map of a complete metric space that is `K`-Lipschitz (`K < 1`) on `closedBall x R` and
moves the centre by at most `(1 - K) * R` has exactly one fixed point in the ball. -/
@[blueprint "lem:tm-ball-fixed-point"
  (statement := /-- Let $f$ be a self-map of a complete metric space that is $K$-Lipschitz on
  $\overline B_R(x)$ with $K<1$ and satisfies $d(f(x),x)\le(1-K)R$. Then $f$ has exactly one
  fixed point in $\overline B_R(x)$. -/)]
theorem existsUnique_isFixedPt_mem_closedBall (hf : LipschitzOnWith K f (closedBall x R))
    (hK : K < 1) (hx : dist (f x) x ≤ (1 - K) * R) :
    ∃! y, y ∈ closedBall x R ∧ IsFixedPt f y := by
  /-- The ball is closed in a complete space, hence complete, and $f$ maps it into itself
  (\texttt{lem:tm-ball-mapsTo}). The restriction of $f$ to the ball is a contraction; apply
  the contraction mapping theorem (\texttt{ContractingWith}). Uniqueness: two fixed points
  $y,y'$ in the ball satisfy $d(y,y')\le K\,d(y,y')$. -/
  have hK' : (K : ℝ) < 1 := by exact_mod_cast hK
  have hmaps : MapsTo f (closedBall x R) (closedBall x R) := mapsTo_closedBall hf hx
  have hR : 0 ≤ R := by
    have h1K : (0 : ℝ) < 1 - K := sub_pos.2 hK'
    by_contra hneg
    have : (1 - (K : ℝ)) * R < 0 := mul_neg_of_pos_of_neg h1K (not_le.1 hneg)
    linarith [dist_nonneg (x := f x) (y := x)]
  have hxmem : x ∈ closedBall x R := mem_closedBall_self hR
  have hcontr : ContractingWith K (hmaps.restrict f (closedBall x R) (closedBall x R)) :=
    ⟨hK, hf.mapsToRestrict hmaps⟩
  obtain ⟨y, hy, hfy, -, -⟩ :=
    hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hxmem (edist_ne_top _ _)
  refine ⟨y, ⟨hy, hfy⟩, ?_⟩
  rintro y' ⟨hy', hfy'⟩
  have h1 : dist (f y') (f y) ≤ K * dist y' y := hf.dist_le_mul y' hy' y hy
  rw [hfy.eq, hfy'.eq] at h1
  have h2 : dist y' y ≤ 0 := by nlinarith [dist_nonneg (x := y') (y := y)]
  exact dist_le_zero.1 h2

end MetricSpace

end LipschitzOnWith
