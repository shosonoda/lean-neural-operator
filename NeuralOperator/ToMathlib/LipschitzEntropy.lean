import Mathlib
import Architect

/-!
# Metric entropy of a one-dimensional Lipschitz class

For `M ≥ 0` and `L ≥ 0` let `𝓕_{M,L}` be the class of `L`-Lipschitz functions
`F : [-M, M] → ℝ` with `F 0 = 0`, with the sup norm. This file proves the elementary entropy
estimate `log N(𝓕_{M,L}, ‖·‖_∞, r) ≤ C M L / r` (equation `eq:F:lipschitz-class-entropy` of
the paper, where only a sketch is given) with the explicit constant `C = 6 log 3`, for the
internal covering number (the centres of the balls are members of the class), and the
consequences that a Dudley entropy integral needs.

## Main definitions and statements

* `lipClass M L : Set C(Set.Icc (-M) M, ℝ)`: the class `𝓕_{M,L}`.
* `Metric.exists_finset_isCover_of_code`, `Metric.coveringNumber_le_card_of_code`: a general
  lemma. If a map `c` (a "code") sends a set `A` into a finite set `T` and two points of `A`
  with the same code are at distance at most `ε`, then `A` has an internal `ε`-net with at
  most `T.card` points.
* `exists_finset_dist_le_lipClass` (plain form), `exists_finset_isCover_lipClass`,
  `coveringNumber_lipClass_le`: for `r > 0` there is a finite set `N ⊆ 𝓕_{M,L}` with at most
  `3 ^ (2 * ⌈2 M L / r⌉₊)` elements such that every member of the class is within `r` of an
  element of `N`; hence `Metric.coveringNumber r (lipClass M L) ≤ 3 ^ (2 * ⌈2 M L / r⌉₊)`.
* `coveringNumber_lipClass_le_one`: if `M L ≤ r`, the zero function alone is an `r`-net.
* `log_coveringNumber_lipClass_le`: `log N(𝓕_{M,L}, r) ≤ 6 log 3 * M * L / r` for `r > 0`.
* `norm_le_of_mem_lipClass`, `diam_lipClass_le`: every member has norm at most `M L`, and the
  diameter of the class is at most `2 M L`.
* `lipschitzWith_IccExtend_of_mem_lipClass`: the extension of a member to `ℝ` by the
  projection onto `[-M, M]` (`Set.IccExtend`) is `L`-Lipschitz and vanishes at `0` (the bridge
  to nonlinearities `ℝ → ℝ`).
* `isClosed_lipClass`, `totallyBounded_lipClass`, `isCompact_lipClass`,
  `coveringNumber_lipClass_ne_top`: the class is compact, and its covering numbers are finite.
* `lipClassEntropy M L ε`: the entropy `log N(𝓕_{M,L}, ε)` as a function of a real radius;
  `lipClassEntropy_le`, `sqrt_lipClassEntropy_le` (`√(log N(ε)) ≤ √(6 log 3 * M L / ε)`),
  `intervalIntegrable_sqrt_lipClassEntropy` and `integral_sqrt_lipClassEntropy_le`
  (`∫₀ᵇ √(log N(ε)) dε ≤ 2 √(6 log 3 * M L b)`).

## Encoding

* **The class.** A member of the class is a continuous map on the compact interval,
  `F : C(Set.Icc (-M) M, ℝ)`. On this type the distance of Mathlib is the sup distance, which
  is the `L^∞([-M, M])` distance of the paper for continuous functions; the space is complete,
  so that "closed and totally bounded" gives compactness, and Mathlib's covering numbers
  `Metric.coveringNumber : ℝ≥0 → Set X → ℕ∞` (internal covers by closed balls) apply directly.
  The Lipschitz constant is `L : ℝ≥0`, as in `LipschitzWith`. The normalisation `F 0 = 0` is
  written `∀ x, (x : ℝ) = 0 → F x = 0`, which needs no proof of `0 ∈ [-M, M]` inside the
  definition; for `0 ≤ M` it is `F ⟨0, _⟩ = 0` (`mem_lipClass_iff`). For `M < 0` the interval
  is empty and the class is the one-point space; the quantitative statements assume `0 ≤ M`.
* **The net.** The paper's sketch quantizes the values on a grid and interpolates. Here the
  net is obtained without constructing piecewise affine functions: with `m = ⌈2 M L / r⌉₊`,
  mesh `h = M / m` and quantization step `δ = r / 2` (so that `L h ≤ δ`), the code of `F` is
  the sequence of the `2 m` increments `⌊F((k+1)h) / δ⌋ - ⌊F(kh) / δ⌋`, `-m ≤ k < m`. Each
  increment is `-1`, `0` or `1` because `|F((k+1)h) - F(kh)| ≤ L h ≤ δ`. As `F 0 = 0`, the code
  determines every `⌊F(kh) / δ⌋`, so two members with the same code differ by less than `δ`
  at the grid points and by at most `δ + L h ≤ 2 δ = r` everywhere (every point is within
  `h / 2` of a grid point). One representative of each code that occurs is a net inside the
  class with at most `3 ^ (2 m)` elements.
* **Constants.** `m = ⌈2 M L / r⌉₊`, `N ≤ 3 ^ (2 m)`; if `M L ≤ r` then `N ≤ 1`, and otherwise
  `m ≤ 3 M L / r`, which gives `log N ≤ 6 log 3 * M L / r` for every `r > 0`.
* **Junk values.** `lipClassEntropy M L ε` is `log` of the covering number converted by
  `ENat.toNat`; the covering number is finite for `ε > 0` (`coveringNumber_lipClass_ne_top`),
  so nothing is lost there. For `ε ≤ 0` the radius is `0`.
-/

open Set
open scoped NNReal ENNReal

/-! ### Nets from finite codes -/

namespace Metric

variable {X ι : Type*} [PseudoEMetricSpace X] {A : Set X} {ε : ℝ≥0}

/-- If a code `c` maps `A` into a finite set `T` and points of `A` with the same code are
`ε`-close, then `A` has an internal `ε`-net with at most `T.card` elements. -/
@[blueprint "lem:tm-lipschitz-entropy-code"
  (statement := /-- Let $A$ be a subset of a (pseudo, extended) metric space, $T$ a finite set
  and $c$ a map with $c(A)\subseteq T$ such that $d(x,y)\le\varepsilon$ whenever $x,y\in A$
  and $c(x)=c(y)$. Then there is a finite set $N\subseteq A$ with $|N|\le|T|$ such that every
  $x\in A$ satisfies $d(x,y)\le\varepsilon$ for some $y\in N$. -/)]
theorem exists_finset_isCover_of_code (c : X → ι) (T : Finset ι) (hT : ∀ x ∈ A, c x ∈ T)
    (hc : ∀ x ∈ A, ∀ y ∈ A, c x = c y → edist x y ≤ ε) :
    ∃ N : Finset X, (N : Set X) ⊆ A ∧ N.card ≤ T.card ∧ IsCover ε A (N : Set X) := by
  classical
  /-- Step 1. For every $t\in T$ that is the code of a point of $A$, choose a point
  $g(t)\in A$ with $c(g(t))=t$, and let $N$ be the set of the chosen points; then
  $|N|\le|T|$. -/
  have hex : ∀ t ∈ T.filter (fun t => ∃ x ∈ A, c x = t), ∃ x ∈ A, c x = t := fun t ht =>
    (Finset.mem_filter.1 ht).2
  choose g hgA hgc using hex
  refine ⟨(T.filter (fun t => ∃ x ∈ A, c x = t)).attach.image (fun t => g t.val t.prop), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact hgA t.val t.prop
  · calc ((T.filter (fun t => ∃ x ∈ A, c x = t)).attach.image (fun t => g t.val t.prop)).card
        ≤ (T.filter (fun t => ∃ x ∈ A, c x = t)).attach.card := Finset.card_image_le
      _ = (T.filter (fun t => ∃ x ∈ A, c x = t)).card := Finset.card_attach
      _ ≤ T.card := Finset.card_filter_le _ _
  · /-- Step 2. For $x\in A$ the point $g(c(x))\in N$ has the same code as $x$, hence
    $d(x,g(c(x)))\le\varepsilon$. -/
    intro x hx
    have hmem : c x ∈ T.filter (fun t => ∃ x ∈ A, c x = t) :=
      Finset.mem_filter.2 ⟨hT x hx, x, hx, rfl⟩
    refine ⟨g (c x) hmem, ?_, ?_⟩
    · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨c x, hmem⟩, Finset.mem_attach _ _, rfl⟩)
    · exact hc x hx _ (hgA _ hmem) (hgc _ hmem).symm

/-- Covering-number form of `Metric.exists_finset_isCover_of_code`. -/
@[blueprint "lem:tm-lipschitz-entropy-code-covering"
  (statement := /-- Under the hypotheses of \texttt{lem:tm-lipschitz-entropy-code}, the
  internal covering number satisfies $N(A,d,\varepsilon)\le|T|$. -/)]
theorem coveringNumber_le_card_of_code (c : X → ι) (T : Finset ι) (hT : ∀ x ∈ A, c x ∈ T)
    (hc : ∀ x ∈ A, ∀ y ∈ A, c x = c y → edist x y ≤ ε) :
    coveringNumber ε A ≤ T.card := by
  /-- The net of \texttt{lem:tm-lipschitz-entropy-code} is an internal cover with at most
  $|T|$ elements. -/
  obtain ⟨N, hNA, hcard, hcov⟩ := exists_finset_isCover_of_code c T hT hc
  calc coveringNumber ε A ≤ (N : Set X).encard := hcov.coveringNumber_le_encard hNA
    _ = (N.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard N
    _ ≤ T.card := by exact_mod_cast hcard

end Metric

/-! ### Quantization of a Lipschitz function on a grid -/

namespace LipschitzEntropy

/-- If `|a - b| ≤ 1` then `⌊a⌋ - ⌊b⌋ ∈ {-1, 0, 1}`. -/
@[blueprint "lem:tm-lipschitz-entropy-floor"
  (statement := /-- If $a,b\in\mathbb R$ and $|a-b|\le1$, then
  $\lfloor a\rfloor-\lfloor b\rfloor\in\{-1,0,1\}$. -/)]
theorem floor_sub_floor_mem_Icc {a b : ℝ} (h : |a - b| ≤ 1) :
    ⌊a⌋ - ⌊b⌋ ∈ Finset.Icc (-1 : ℤ) 1 := by
  /-- $\lfloor b\rfloor-1=\lfloor b-1\rfloor\le\lfloor a\rfloor\le\lfloor b+1\rfloor
  =\lfloor b\rfloor+1$ by the monotonicity of the floor. -/
  rw [Finset.mem_Icc]
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor
  · have h3 : ⌊b - 1⌋ ≤ ⌊a⌋ := Int.floor_le_floor (by linarith)
    rw [Int.floor_sub_one] at h3
    linarith
  · have h3 : ⌊a⌋ ≤ ⌊b + 1⌋ := Int.floor_le_floor (by linarith)
    rw [Int.floor_add_one] at h3
    linarith

/-- Two integer sequences that agree at `0` and have the same increments on `[-m, m)` agree on
`[-m, m]`. -/
@[blueprint "lem:tm-lipschitz-entropy-increments"
  (statement := /-- Let $u,v\colon\mathbb Z\to\mathbb Z$ and $m\in\mathbb N$ with $u_0=v_0$ and
  $u_{k+1}-u_k=v_{k+1}-v_k$ for $-m\le k<m$. Then $u_k=v_k$ for $-m\le k\le m$. -/)]
theorem eq_of_increments_eq {u v : ℤ → ℤ} {m : ℕ} (h0 : u 0 = v 0)
    (hinc : ∀ k : ℤ, -(m : ℤ) ≤ k → k < m → u (k + 1) - u k = v (k + 1) - v k) :
    ∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ m → u k = v k := by
  /-- Induction on $n\le m$ for the two statements $u_n=v_n$ and $u_{-n}=v_{-n}$: the step
  uses the increments at $k=n$ and at $k=-(n+1)$. -/
  have key : ∀ n : ℕ, n ≤ m → u n = v n ∧ u (-(n : ℤ)) = v (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => intro _; simpa using h0
    | succ n ih =>
      intro hn
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hn)
      have e1 := hinc n (by omega) (by omega)
      have e2 := hinc (-((n : ℤ) + 1)) (by omega) (by omega)
      rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring] at e2
      push_cast
      constructor <;> omega
  intro k hk1 hk2
  rcases Int.natAbs_eq k with hk | hk
  · rw [hk]; exact (key k.natAbs (by omega)).1
  · rw [hk]; exact (key k.natAbs (by omega)).2

/-- Every point of `[-m h, m h]` is within `h / 2` of a grid point `k h`, `-m ≤ k ≤ m`. -/
@[blueprint "lem:tm-lipschitz-entropy-grid"
  (statement := /-- Let $h>0$, $m\in\mathbb N$ and $|x|\le mh$. Then there is an integer $k$
  with $-m\le k\le m$ and $|x-kh|\le h/2$. -/)]
theorem exists_grid_point {h x : ℝ} {m : ℕ} (hh : 0 < h) (hx : |x| ≤ m * h) :
    ∃ k : ℤ, -(m : ℤ) ≤ k ∧ k ≤ m ∧ |x - k * h| ≤ h / 2 := by
  /-- Take $k$ the integer nearest to $x/h$: $|x/h-k|\le1/2$ and $|x/h|\le m$, so
  $|k|\le m+1/2$, that is $|k|\le m$. -/
  have hr := abs_sub_round (x / h)
  have hxh : |x / h| ≤ m := by
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    exact hx
  obtain ⟨a1, a2⟩ := abs_le.1 hr
  obtain ⟨b1, b2⟩ := abs_le.1 hxh
  refine ⟨round (x / h), ?_, ?_, ?_⟩
  · have h1 : ((-(m : ℤ) - 1 : ℤ) : ℝ) < (round (x / h) : ℝ) := by push_cast; linarith
    have h2 : -(m : ℤ) - 1 < round (x / h) := by exact_mod_cast h1
    omega
  · have h1 : (round (x / h) : ℝ) < (((m : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h2 : round (x / h) < (m : ℤ) + 1 := by exact_mod_cast h1
    omega
  · have h1 : x - round (x / h) * h = (x / h - round (x / h)) * h := by field_simp
    rw [h1, abs_mul, abs_of_pos hh]
    nlinarith

/-- Two `L`-Lipschitz functions with the same quantized value at `y` differ by at most `2 δ`
at distance at most `h / 2` from `y`, when `L h ≤ δ`. -/
@[blueprint "lem:tm-lipschitz-entropy-local"
  (statement := /-- Let $f,g\colon\mathbb R\to\mathbb R$ be $L$-Lipschitz, $\delta>0$ and
  $Lh\le\delta$. If $\lfloor f(y)/\delta\rfloor=\lfloor g(y)/\delta\rfloor$ and
  $|x-y|\le h/2$, then $|f(x)-g(x)|\le2\delta$. -/)]
theorem abs_sub_le_of_floor_eq {f g : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hg : LipschitzWith L g) {δ h x y : ℝ} (hδ : 0 < δ) (hLh : L * h ≤ δ)
    (hq : ⌊f y / δ⌋ = ⌊g y / δ⌋) (hxy : |x - y| ≤ h / 2) :
    |f x - g x| ≤ 2 * δ := by
  /-- $|f(y)-g(y)|<\delta$ because $f(y)/\delta$ and $g(y)/\delta$ have the same integer
  part, and $|f(x)-f(y)|,|g(x)-g(y)|\le L|x-y|\le Lh/2\le\delta/2$. -/
  have h1 : |f x - f y| ≤ L * |x - y| := by
    simpa [Real.dist_eq] using hf.dist_le_mul x y
  have h2 : |g x - g y| ≤ L * |x - y| := by
    simpa [Real.dist_eq] using hg.dist_le_mul x y
  have h3 : |f y - g y| < δ := by
    have h := Int.abs_sub_lt_one_of_floor_eq_floor hq
    rwa [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h
  have h4 : (L : ℝ) * |x - y| ≤ δ / 2 := by
    calc (L : ℝ) * |x - y| ≤ L * (h / 2) := by gcongr
      _ = (L * h) / 2 := by ring
      _ ≤ δ / 2 := by linarith
  calc |f x - g x| = |(f x - f y) + (f y - g y) - (g x - g y)| := by ring_nf
    _ ≤ |(f x - f y) + (f y - g y)| + |g x - g y| := abs_sub _ _
    _ ≤ |f x - f y| + |f y - g y| + |g x - g y| := by gcongr; exact abs_add_le _ _
    _ ≤ 2 * δ := by linarith

/-- The increments of the quantized grid values of an `L`-Lipschitz function are `-1`, `0` or
`1` when `L h ≤ δ`. -/
@[blueprint "lem:tm-lipschitz-entropy-increment-range"
  (statement := /-- Let $f\colon\mathbb R\to\mathbb R$ be $L$-Lipschitz, $h\ge0$, $\delta>0$
  and $Lh\le\delta$. Then for every integer $k$,
  $\lfloor f((k+1)h)/\delta\rfloor-\lfloor f(kh)/\delta\rfloor\in\{-1,0,1\}$. -/)]
theorem quantized_increment_mem_Icc {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {δ h : ℝ}
    (hδ : 0 < δ) (hh : 0 ≤ h) (hLh : L * h ≤ δ) (k : ℤ) :
    ⌊f (((k + 1 : ℤ) : ℝ) * h) / δ⌋ - ⌊f (k * h) / δ⌋ ∈ Finset.Icc (-1 : ℤ) 1 := by
  /-- $|f((k+1)h)-f(kh)|\le Lh\le\delta$; divide by $\delta$ and apply
  \texttt{lem:tm-lipschitz-entropy-floor}. -/
  apply floor_sub_floor_mem_Icc
  have h1 : |f (((k + 1 : ℤ) : ℝ) * h) - f (k * h)| ≤ L * h := by
    have h2 := hf.dist_le_mul (((k + 1 : ℤ) : ℝ) * h) (k * h)
    rw [Real.dist_eq, Real.dist_eq] at h2
    have h3 : ((k + 1 : ℤ) : ℝ) * h - k * h = h := by push_cast; ring
    rwa [h3, abs_of_nonneg hh] at h2
  rw [← sub_div, abs_div, abs_of_pos hδ, div_le_one hδ]
  exact h1.trans hLh

/-- Two `L`-Lipschitz functions vanishing at `0` whose quantized grid values have the same
increments on `[-m, m)` differ by at most `2 δ` on `[-m h, m h]`, when `L h ≤ δ`. -/
@[blueprint "lem:tm-lipschitz-entropy-same-code"
  (statement := /-- Let $f,g\colon\mathbb R\to\mathbb R$ be $L$-Lipschitz with $f(0)=g(0)=0$,
  let $h,\delta>0$ with $Lh\le\delta$ and $m\in\mathbb N$. If
  \[
   \lfloor f((k+1)h)/\delta\rfloor-\lfloor f(kh)/\delta\rfloor
   =\lfloor g((k+1)h)/\delta\rfloor-\lfloor g(kh)/\delta\rfloor
   \qquad(-m\le k<m),
  \]
  then $|f(x)-g(x)|\le2\delta$ for $|x|\le mh$. -/)]
theorem abs_sub_le_of_quantized_increments_eq {f g : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hg : LipschitzWith L g) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hLh : L * h ≤ δ) {m : ℕ}
    (hinc : ∀ k : ℤ, -(m : ℤ) ≤ k → k < m →
      ⌊f (((k + 1 : ℤ) : ℝ) * h) / δ⌋ - ⌊f (k * h) / δ⌋ =
        ⌊g (((k + 1 : ℤ) : ℝ) * h) / δ⌋ - ⌊g (k * h) / δ⌋)
    {x : ℝ} (hx : |x| ≤ m * h) :
    |f x - g x| ≤ 2 * δ := by
  /-- Step 1. The quantized values $\lfloor f(kh)/\delta\rfloor$ and
  $\lfloor g(kh)/\delta\rfloor$ agree at $k=0$ (both are $0$) and have the same increments,
  hence agree for $-m\le k\le m$ (\texttt{lem:tm-lipschitz-entropy-increments}). -/
  have hq := eq_of_increments_eq (u := fun k : ℤ => ⌊f (k * h) / δ⌋)
    (v := fun k : ℤ => ⌊g (k * h) / δ⌋) (m := m) (by simp [hf0, hg0]) hinc
  /-- Step 2. Choose a grid point $kh$ with $|x-kh|\le h/2$
  (\texttt{lem:tm-lipschitz-entropy-grid}) and apply
  \texttt{lem:tm-lipschitz-entropy-local}. -/
  obtain ⟨k, hk1, hk2, hk⟩ := exists_grid_point hh hx
  exact abs_sub_le_of_floor_eq hf hg hδ hLh (hq k hk1 hk2) hk

end LipschitzEntropy

/-! ### The Lipschitz class -/

/-- The class `𝓕_{M,L}` of `L`-Lipschitz functions `F : [-M, M] → ℝ` with `F 0 = 0`, as a set
of continuous maps on the compact interval (with the sup distance). -/
@[blueprint "def:tm-lipschitz-entropy-class"
  (title := /-- One-dimensional Lipschitz class -/)
  (statement := /-- For $M,L\ge0$,
  \[
   \mathcal F_{M,L}=\{F\colon[-M,M]\to\mathbb R\mid F(0)=0,\ |F(x)-F(y)|\le L|x-y|\},
  \]
  a subset of $C([-M,M])$ with the sup norm.

  \emph{Formalization.} The class is a set of continuous maps on the interval $[-M,M]$ seen as
  a compact space of its own (a subtype of $\mathbb R$); the condition $F(0)=0$ is written
  ``$F(x)=0$ for every $x$ of the interval with $x=0$'', so that the definition needs no proof
  of $0\in[-M,M]$. For $M<0$ the interval is empty and the class has one element. -/)]
def lipClass (M : ℝ) (L : ℝ≥0) : Set C(Set.Icc (-M) M, ℝ) :=
  {F | (∀ x : Set.Icc (-M) M, (x : ℝ) = 0 → F x = 0) ∧ LipschitzWith L F}

section LipClass

variable {M : ℝ} {L : ℝ≥0}

/-- For `0 ≤ M`, membership in `lipClass M L` is `F 0 = 0` and `L`-Lipschitz continuity. -/
@[blueprint "lem:tm-lipschitz-entropy-mem"
  (statement := /-- For $M\ge0$, $F\in\mathcal F_{M,L}$ if and only if $F(0)=0$ and $F$ is
  $L$-Lipschitz. -/)]
theorem mem_lipClass_iff (hM : 0 ≤ M) {F : C(Set.Icc (-M) M, ℝ)} :
    F ∈ lipClass M L ↔ F ⟨0, neg_nonpos.2 hM, hM⟩ = 0 ∧ LipschitzWith L F := by
  /-- The only point $x$ of the interval with $x=0$ is $0$. -/
  constructor
  · exact fun hF => ⟨hF.1 _ rfl, hF.2⟩
  · rintro ⟨h0, hF⟩
    refine ⟨fun x hx => ?_, hF⟩
    have : x = ⟨0, neg_nonpos.2 hM, hM⟩ := Subtype.ext hx
    rw [this, h0]

/-- The zero function belongs to the class. -/
@[blueprint "lem:tm-lipschitz-entropy-zero-mem"
  (statement := /-- $0\in\mathcal F_{M,L}$. -/)]
theorem zero_mem_lipClass (M : ℝ) (L : ℝ≥0) : (0 : C(Set.Icc (-M) M, ℝ)) ∈ lipClass M L := by
  /-- The zero function vanishes at $0$ and is $0$-Lipschitz. -/
  refine ⟨fun _ _ => rfl, ?_⟩
  have h : LipschitzWith 0 (fun _ : Set.Icc (-M) M => (0 : ℝ)) := LipschitzWith.const 0
  exact h.weaken zero_le

/-- A member of the class satisfies `|F x| ≤ L |x|`. -/
@[blueprint "lem:tm-lipschitz-entropy-abs-le"
  (statement := /-- For $F\in\mathcal F_{M,L}$ and $x\in[-M,M]$, $|F(x)|\le L|x|\le ML$. -/)]
theorem abs_apply_le_of_mem_lipClass {F : C(Set.Icc (-M) M, ℝ)} (hF : F ∈ lipClass M L)
    (x : Set.Icc (-M) M) : |F x| ≤ L * |(x : ℝ)| ∧ |F x| ≤ M * L := by
  /-- $|F(x)|=|F(x)-F(0)|\le L|x-0|$ and $|x|\le M$. -/
  have hM : 0 ≤ M := by linarith [x.prop.1, x.prop.2]
  have h0 : F ⟨0, neg_nonpos.2 hM, hM⟩ = 0 := hF.1 _ rfl
  have h1 := hF.2.dist_le_mul x ⟨0, neg_nonpos.2 hM, hM⟩
  rw [h0, Real.dist_eq, sub_zero, Subtype.dist_eq, Real.dist_eq, sub_zero] at h1
  refine ⟨h1, h1.trans ?_⟩
  have h2 : |(x : ℝ)| ≤ M := abs_le.2 x.prop
  calc (L : ℝ) * |(x : ℝ)| ≤ L * M := by gcongr
    _ = M * L := mul_comm _ _

/-- A member of the class has sup norm at most `M L`. -/
@[blueprint "lem:tm-lipschitz-entropy-norm-le"
  (statement := /-- For $M\ge0$ and $F\in\mathcal F_{M,L}$, $\|F\|_\infty\le ML$. -/)]
theorem norm_le_of_mem_lipClass (hM : 0 ≤ M) {F : C(Set.Icc (-M) M, ℝ)}
    (hF : F ∈ lipClass M L) : ‖F‖ ≤ M * L := by
  /-- Pointwise bound of \texttt{lem:tm-lipschitz-entropy-abs-le}. -/
  rw [ContinuousMap.norm_le _ (by positivity)]
  exact fun x => (abs_apply_le_of_mem_lipClass hF x).2

/-- Two members of the class are at distance at most `2 M L`. -/
@[blueprint "lem:tm-lipschitz-entropy-dist-le"
  (statement := /-- For $M\ge0$ and $F,G\in\mathcal F_{M,L}$, $\|F-G\|_\infty\le2ML$. -/)]
theorem dist_le_of_mem_lipClass (hM : 0 ≤ M) {F G : C(Set.Icc (-M) M, ℝ)}
    (hF : F ∈ lipClass M L) (hG : G ∈ lipClass M L) : dist F G ≤ 2 * M * L := by
  /-- Triangle inequality through $0$ and \texttt{lem:tm-lipschitz-entropy-norm-le}. -/
  have h1 := norm_le_of_mem_lipClass hM hF
  have h2 := norm_le_of_mem_lipClass hM hG
  calc dist F G ≤ dist F 0 + dist 0 G := dist_triangle _ _ _
    _ = ‖F‖ + ‖G‖ := by rw [dist_zero_right, dist_zero_left]
    _ ≤ 2 * M * L := by linarith

/-- The diameter of the class is at most `2 M L`. -/
@[blueprint "lem:tm-lipschitz-entropy-diam"
  (statement := /-- For $M\ge0$, $\operatorname{diam}(\mathcal F_{M,L})\le2ML$ in the sup
  norm. -/)]
theorem diam_lipClass_le (hM : 0 ≤ M) (L : ℝ≥0) : Metric.diam (lipClass M L) ≤ 2 * M * L := by
  /-- Pairwise bound of \texttt{lem:tm-lipschitz-entropy-dist-le}. -/
  exact Metric.diam_le_of_forall_dist_le (by positivity) fun _ hF _ hG =>
    dist_le_of_mem_lipClass hM hF hG

/-- The extension of a member of the class to `ℝ` by the projection onto `[-M, M]`
(`Set.IccExtend`) is `L`-Lipschitz and vanishes at `0`. -/
@[blueprint "lem:tm-lipschitz-entropy-extend"
  (statement := /-- Let $M\ge0$ and $F\in\mathcal F_{M,L}$, and let
  $\tilde F(t)=F(\max(-M,\min(M,t)))$ be its extension to $\mathbb R$. Then $\tilde F$ is
  $L$-Lipschitz on $\mathbb R$ and $\tilde F(0)=0$. -/)]
theorem lipschitzWith_IccExtend_of_mem_lipClass (hM : 0 ≤ M) {F : C(Set.Icc (-M) M, ℝ)}
    (hF : F ∈ lipClass M L) :
    LipschitzWith L (Set.IccExtend (neg_le_self hM) F) ∧
      Set.IccExtend (neg_le_self hM) F 0 = 0 := by
  /-- The projection onto $[-M,M]$ is $1$-Lipschitz and fixes $0$. -/
  constructor
  · have h := hF.2.comp (LipschitzWith.projIcc (neg_le_self hM))
    rw [mul_one] at h
    exact h
  · rw [Set.IccExtend_of_mem (neg_le_self hM) F ⟨neg_nonpos.2 hM, hM⟩]
    exact hF.1 _ rfl

/-- The class is closed in `C([-M, M])`. -/
@[blueprint "lem:tm-lipschitz-entropy-closed"
  (statement := /-- $\mathcal F_{M,L}$ is closed in $C([-M,M])$. -/)]
theorem isClosed_lipClass (M : ℝ) (L : ℝ≥0) : IsClosed (lipClass M L) := by
  /-- Both conditions are closed for pointwise convergence: $F(x)=0$ is a closed condition on
  $F$, and so is $|F(x)-F(y)|\le L|x-y|$. -/
  have h1 : IsClosed {F : C(Set.Icc (-M) M, ℝ) | ∀ x : Set.Icc (-M) M, (x : ℝ) = 0 → F x = 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun _ => ?_
    exact isClosed_eq (continuous_eval_const x) continuous_const
  have h2 : IsClosed {F : C(Set.Icc (-M) M, ℝ) | LipschitzWith L F} :=
    (isClosed_setOfPred_lipschitzWith L).preimage continuous_coeFun
  exact h1.inter h2

end LipClass

/-! ### The net and the covering number -/

section Covering

variable {M : ℝ} {L : ℝ≥0}

/-- If `M L ≤ r`, the zero function alone is an `r`-net of the class. -/
@[blueprint "lem:tm-lipschitz-entropy-trivial-net"
  (statement := /-- Let $M\ge0$ and $ML\le r$. Then every $F\in\mathcal F_{M,L}$ satisfies
  $\|F-0\|_\infty\le r$: the set $\{0\}\subseteq\mathcal F_{M,L}$ is an $r$-net. -/)]
theorem isCover_singleton_zero_lipClass (hM : 0 ≤ M) {r : ℝ≥0} (hML : M * L ≤ r) :
    Metric.IsCover r (lipClass M L) {0} := by
  /-- $\|F\|_\infty\le ML\le r$ (\texttt{lem:tm-lipschitz-entropy-norm-le}). -/
  intro F hF
  refine ⟨0, rfl, ?_⟩
  change edist F 0 ≤ (r : ℝ≥0∞)
  rw [edist_le_coe, ← NNReal.coe_le_coe, coe_nnDist, dist_zero_right]
  exact (norm_le_of_mem_lipClass hM hF).trans hML

/-- If `M L ≤ r`, the covering number of the class at radius `r` is at most `1`. -/
@[blueprint "lem:tm-lipschitz-entropy-covering-le-one"
  (statement := /-- Let $M\ge0$ and $ML\le r$. Then
  $N(\mathcal F_{M,L},\|\cdot\|_\infty,r)\le1$. -/)]
theorem coveringNumber_lipClass_le_one (hM : 0 ≤ M) {r : ℝ≥0} (hML : M * L ≤ r) :
    Metric.coveringNumber r (lipClass M L) ≤ 1 := by
  /-- The net $\{0\}$ of \texttt{lem:tm-lipschitz-entropy-trivial-net} lies in the class. -/
  have h := (isCover_singleton_zero_lipClass hM hML).coveringNumber_le_encard
    (Set.singleton_subset_iff.2 (zero_mem_lipClass M L))
  simpa using h

/-- **The net of the Lipschitz class.** For `r > 0` there is a finite subset of the class with
at most `3 ^ (2 * ⌈2 M L / r⌉₊)` elements that is an `r`-net of the class. -/
@[blueprint "lem:tm-lipschitz-entropy-net"
  (title := /-- Net of the Lipschitz class -/)
  (statement := /-- Let $M\ge0$, $L\ge0$, $r>0$ and $m=\lceil 2ML/r\rceil$. There is a finite
  set $N\subseteq\mathcal F_{M,L}$ with $|N|\le3^{2m}$ such that every $F\in\mathcal F_{M,L}$
  satisfies $\|F-G\|_\infty\le r$ for some $G\in N$. -/)]
theorem exists_finset_isCover_lipClass (hM : 0 ≤ M) (L : ℝ≥0) {r : ℝ≥0} (hr : 0 < r) :
    ∃ N : Finset C(Set.Icc (-M) M, ℝ), (N : Set C(Set.Icc (-M) M, ℝ)) ⊆ lipClass M L ∧
      N.card ≤ 3 ^ (2 * ⌈2 * M * L / r⌉₊) ∧
      Metric.IsCover r (lipClass M L) (N : Set C(Set.Icc (-M) M, ℝ)) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  by_cases hML : M * L ≤ r
  · /-- Step 1. If $ML\le r$, take $N=\{0\}$
    (\texttt{lem:tm-lipschitz-entropy-trivial-net}). -/
    refine ⟨{0}, ?_, ?_, ?_⟩
    · simpa using zero_mem_lipClass M L
    · simpa using Nat.one_le_pow _ 3 (by norm_num)
    · simpa using isCover_singleton_zero_lipClass hM hML
  · /-- Step 2. Let $ML>r$; then $M>0$ and $m=\lceil2ML/r\rceil\ge1$. Put $h=M/m$ and
    $\delta=r/2$, so that $mh=M$ and $Lh\le\delta$. -/
    push Not at hML
    have hMLpos : 0 < M * L := hr'.trans hML
    have hMpos : 0 < M := by
      rcases hM.eq_or_lt with h | h
      · rw [← h, zero_mul] at hMLpos
        exact absurd hMLpos (lt_irrefl _)
      · exact h
    set m : ℕ := ⌈2 * M * L / r⌉₊
    have hmpos : 0 < m := Nat.ceil_pos.2 (div_pos (by linarith) hr')
    have hmpos' : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hmle : 2 * M * L / r ≤ m := Nat.le_ceil _
    have hh : 0 < M / m := div_pos hMpos hmpos'
    have hmh : (m : ℝ) * (M / m) = M := by field_simp
    have hδ : (0 : ℝ) < r / 2 := by positivity
    have hLh : (L : ℝ) * (M / m) ≤ r / 2 := by
      have h1 : 2 * M * L ≤ m * r := by rwa [div_le_iff₀ hr'] at hmle
      rw [show (L : ℝ) * (M / m) = (M * L) / m by ring, div_le_iff₀ hmpos']
      linarith
    have hMM : -M ≤ M := neg_le_self hM
    /-- Step 3. Extend $F\in\mathcal F_{M,L}$ to $\mathbb R$ by the projection onto $[-M,M]$
    (still $L$-Lipschitz and vanishing at $0$, \texttt{lem:tm-lipschitz-entropy-extend}), and
    let the code of $F$ be the sequence of increments
    $\lfloor F((k+1)h)/\delta\rfloor-\lfloor F(kh)/\delta\rfloor$, $-m\le k<m$.
    The codes lie in $\{-1,0,1\}^{2m}$ (\texttt{lem:tm-lipschitz-entropy-increment-range}),
    a set with $3^{2m}$ elements. -/
    have hlip : ∀ F ∈ lipClass M L, LipschitzWith L (Set.IccExtend hMM F) := fun F hF =>
      (lipschitzWith_IccExtend_of_mem_lipClass hM hF).1
    have h0 : ∀ F ∈ lipClass M L, Set.IccExtend hMM F 0 = 0 := fun F hF =>
      (lipschitzWith_IccExtend_of_mem_lipClass hM hF).2
    let code : C(Set.Icc (-M) M, ℝ) → (↥(Finset.Ico (-(m : ℤ)) m) → ℤ) := fun F k =>
      ⌊Set.IccExtend hMM F ((((k : ℤ) + 1 : ℤ) : ℝ) * (M / m)) / (r / 2)⌋ -
        ⌊Set.IccExtend hMM F (((k : ℤ) : ℝ) * (M / m)) / (r / 2)⌋
    let T : Finset (↥(Finset.Ico (-(m : ℤ)) m) → ℤ) :=
      Fintype.piFinset fun _ => Finset.Icc (-1 : ℤ) 1
    have hTcard : T.card = 3 ^ (2 * m) := by
      have h1 : (Finset.Icc (-1 : ℤ) 1).card = 3 := by simp
      have h2 : Fintype.card ↥(Finset.Ico (-(m : ℤ)) m) = 2 * m := by
        rw [Fintype.card_coe, Int.card_Ico]
        omega
      simp only [T, Fintype.card_piFinset, h1, Finset.prod_const, Finset.card_univ, h2]
    have hT : ∀ F ∈ lipClass M L, code F ∈ T := fun F hF =>
      Fintype.mem_piFinset.2 fun k =>
        LipschitzEntropy.quantized_increment_mem_Icc (hlip F hF) hδ hh.le hLh k
    /-- Step 4. Two members $F,G$ with the same code satisfy $|F(x)-G(x)|\le2\delta=r$ for
    $|x|\le mh=M$ (\texttt{lem:tm-lipschitz-entropy-same-code}), so
    \texttt{lem:tm-lipschitz-entropy-code} gives the net. -/
    have hc : ∀ F ∈ lipClass M L, ∀ G ∈ lipClass M L, code F = code G →
        edist F G ≤ (r : ℝ≥0∞) := by
      intro F hF G hG hFG
      rw [edist_le_coe, ← NNReal.coe_le_coe, coe_nnDist, ContinuousMap.dist_le r.coe_nonneg]
      intro x
      have hx : |(x : ℝ)| ≤ m * (M / m) := by
        rw [hmh]
        exact abs_le.2 x.prop
      have h1 := LipschitzEntropy.abs_sub_le_of_quantized_increments_eq (hlip F hF) (hlip G hG)
        (h0 F hF) (h0 G hG) hδ hh hLh
        (fun k hk1 hk2 => congrFun hFG ⟨k, Finset.mem_Ico.2 ⟨hk1, hk2⟩⟩) hx
      rw [Set.IccExtend_val, Set.IccExtend_val] at h1
      rw [Real.dist_eq]
      linarith
    obtain ⟨N, hNA, hcard, hcov⟩ := Metric.exists_finset_isCover_of_code code T hT hc
    exact ⟨N, hNA, hcard.trans_eq hTcard, hcov⟩

/-- Plain form of the net: real radius and `dist`. -/
@[blueprint "lem:tm-lipschitz-entropy-net-dist"
  (statement := /-- Let $M\ge0$, $L\ge0$ and $r>0$ (a real number). There is a finite set
  $N\subseteq\mathcal F_{M,L}$ with $|N|\le3^{2\lceil2ML/r\rceil}$ such that for every
  $F\in\mathcal F_{M,L}$ there is $G\in N$ with $\sup_{|x|\le M}|F(x)-G(x)|\le r$. -/)]
theorem exists_finset_dist_le_lipClass (hM : 0 ≤ M) (L : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∃ N : Finset C(Set.Icc (-M) M, ℝ), (N : Set C(Set.Icc (-M) M, ℝ)) ⊆ lipClass M L ∧
      N.card ≤ 3 ^ (2 * ⌈2 * M * L / r⌉₊) ∧ ∀ F ∈ lipClass M L, ∃ G ∈ N, dist F G ≤ r := by
  /-- Restatement of \texttt{lem:tm-lipschitz-entropy-net} for the radius $r$ seen as a
  nonnegative real. -/
  obtain ⟨N, hNA, hcard, hcov⟩ :=
    exists_finset_isCover_lipClass hM L (r := r.toNNReal) (Real.toNNReal_pos.2 hr)
  rw [Real.coe_toNNReal r hr.le] at hcard
  refine ⟨N, hNA, hcard, fun F hF => ?_⟩
  obtain ⟨G, hG, hFG⟩ := hcov hF
  refine ⟨G, hG, ?_⟩
  change edist F G ≤ ((r.toNNReal : ℝ≥0) : ℝ≥0∞) at hFG
  rwa [edist_le_coe, ← NNReal.coe_le_coe, coe_nnDist, Real.coe_toNNReal r hr.le] at hFG

/-- **Covering number of the Lipschitz class.**
`N(𝓕_{M,L}, ‖·‖_∞, r) ≤ 3 ^ (2 * ⌈2 M L / r⌉₊)` for `r > 0`. -/
@[blueprint "lem:tm-lipschitz-entropy-covering"
  (title := /-- Covering number of the Lipschitz class -/)
  (statement := /-- For $M\ge0$, $L\ge0$ and $r>0$, the internal covering number of
  $\mathcal F_{M,L}$ in the sup norm satisfies
  \[
   N(\mathcal F_{M,L},\|\cdot\|_{L^\infty([-M,M])},r)\le3^{2\lceil2ML/r\rceil}.
  \]
  -/)]
theorem coveringNumber_lipClass_le (hM : 0 ≤ M) (L : ℝ≥0) {r : ℝ≥0} (hr : 0 < r) :
    Metric.coveringNumber r (lipClass M L) ≤ 3 ^ (2 * ⌈2 * M * L / r⌉₊) := by
  /-- The net of \texttt{lem:tm-lipschitz-entropy-net} is an internal cover. -/
  obtain ⟨N, hNA, hcard, hcov⟩ := exists_finset_isCover_lipClass hM L hr
  calc Metric.coveringNumber r (lipClass M L)
      ≤ (N : Set C(Set.Icc (-M) M, ℝ)).encard := hcov.coveringNumber_le_encard hNA
    _ = (N.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard N
    _ ≤ ((3 ^ (2 * ⌈2 * M * L / r⌉₊) : ℕ) : ℕ∞) := by exact_mod_cast hcard
    _ = 3 ^ (2 * ⌈2 * M * L / r⌉₊) := by push_cast; rfl

end Covering

/-! ### Compactness -/

section Compact

/-- The class is totally bounded. -/
@[blueprint "lem:tm-lipschitz-entropy-totally-bounded"
  (statement := /-- $\mathcal F_{M,L}$ is totally bounded in $C([-M,M])$. -/)]
theorem totallyBounded_lipClass (M : ℝ) (L : ℝ≥0) : TotallyBounded (lipClass M L) := by
  /-- For $M\ge0$ and $\varepsilon>0$, the net of
  \texttt{lem:tm-lipschitz-entropy-net-dist} with $r=\varepsilon/2$ is a finite set whose open
  $\varepsilon$-balls cover the class. For $M<0$ the interval is empty and $C([-M,M])$ has
  one point. -/
  rcases le_or_gt 0 M with hM | hM
  · rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨N, -, -, hN⟩ := exists_finset_dist_le_lipClass hM L (half_pos hε)
    refine ⟨N, N.finite_toSet, fun F hF => ?_⟩
    obtain ⟨G, hG, hFG⟩ := hN F hF
    exact Set.mem_iUnion₂.2 ⟨G, hG, Metric.mem_ball.2 (by linarith)⟩
  · have : IsEmpty (Set.Icc (-M) M) := ⟨fun x => by linarith [x.prop.1, x.prop.2]⟩
    have hsub : (lipClass M L).Subsingleton := fun F _ G _ =>
      ContinuousMap.ext fun x => isEmptyElim x
    exact hsub.totallyBounded

/-- The class is compact. -/
@[blueprint "lem:tm-lipschitz-entropy-compact"
  (statement := /-- $\mathcal F_{M,L}$ is a compact subset of $C([-M,M])$ (sup norm). -/)]
theorem isCompact_lipClass (M : ℝ) (L : ℝ≥0) : IsCompact (lipClass M L) := by
  /-- The class is closed (\texttt{lem:tm-lipschitz-entropy-closed}) and totally bounded
  (\texttt{lem:tm-lipschitz-entropy-totally-bounded}) in the complete space $C([-M,M])$. -/
  exact (totallyBounded_lipClass M L).isCompact_of_isClosed (isClosed_lipClass M L)

/-- The covering numbers of the class are finite. -/
@[blueprint "lem:tm-lipschitz-entropy-covering-finite"
  (statement := /-- For $r>0$, $N(\mathcal F_{M,L},\|\cdot\|_\infty,r)<\infty$. -/)]
theorem coveringNumber_lipClass_ne_top (M : ℝ) (L : ℝ≥0) {r : ℝ≥0} (hr : r ≠ 0) :
    Metric.coveringNumber r (lipClass M L) ≠ ⊤ := by
  /-- A compact set has a finite internal $r$-net. -/
  obtain ⟨N, hNA, hfin, hcov⟩ :=
    Metric.exists_finite_isCover_of_isCompact hr (isCompact_lipClass M L)
  exact ((hcov.coveringNumber_le_encard hNA).trans_lt hfin.encard_lt_top).ne

end Compact

/-! ### Entropy -/

section Entropy

variable {M : ℝ} {L : ℝ≥0}

/-- **Metric entropy of the Lipschitz class.**
`log N(𝓕_{M,L}, ‖·‖_∞, r) ≤ 6 log 3 * M L / r` for every `r > 0`. -/
@[blueprint "lem:tm-lipschitz-entropy"
  (title := /-- Metric entropy of the Lipschitz class -/)
  (statement := /-- For $M\ge0$, $L\ge0$ and every $r>0$,
  \[
   \log N(\mathcal F_{M,L},\|\cdot\|_{L^\infty([-M,M])},r)\le 6\log 3\,\frac{ML}{r}
  \]
  (internal covering number; this is \texttt{eq:F:lipschitz-class-entropy} of the paper with
  $C=6\log3$). -/)]
theorem log_coveringNumber_lipClass_le (hM : 0 ≤ M) (L : ℝ≥0) {r : ℝ≥0} (hr : 0 < r) :
    Real.log ((Metric.coveringNumber r (lipClass M L)).toNat : ℝ) ≤
      6 * Real.log 3 * M * L / r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  by_cases hML : M * L ≤ r
  · /-- Step 1. If $ML\le r$ then $N\le1$
    (\texttt{lem:tm-lipschitz-entropy-covering-le-one}), so $\log N=0$. -/
    have h1 : (Metric.coveringNumber r (lipClass M L)).toNat ≤ 1 := by
      simpa using ENat.toNat_le_toNat (coveringNumber_lipClass_le_one hM hML) (by simp)
    have h2 : Real.log ((Metric.coveringNumber r (lipClass M L)).toNat : ℝ) = 0 := by
      interval_cases (Metric.coveringNumber r (lipClass M L)).toNat <;> simp
    rw [h2]
    positivity
  · /-- Step 2. If $ML>r$ then $m=\lceil2ML/r\rceil\le2ML/r+1\le3ML/r$, and
    $\log N\le2m\log3\le6\log3\cdot ML/r$ by \texttt{lem:tm-lipschitz-entropy-covering}. -/
    push Not at hML
    have hle : Metric.coveringNumber r (lipClass M L) ≤
        ((3 ^ (2 * ⌈2 * M * L / r⌉₊) : ℕ) : ℕ∞) := by
      simpa using coveringNumber_lipClass_le hM L hr
    have h2 : (Metric.coveringNumber r (lipClass M L)).toNat ≤ 3 ^ (2 * ⌈2 * M * L / r⌉₊) := by
      have h := ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)
      rwa [ENat.toNat_natCast] at h
    have hm : (⌈2 * M * L / r⌉₊ : ℝ) ≤ 3 * M * L / r := by
      have h3 := (Nat.ceil_lt_add_one (a := 2 * M * L / r) (by positivity)).le
      have h4 : 1 ≤ M * L / r := by
        rw [le_div_iff₀ hr']
        linarith
      calc (⌈2 * M * L / r⌉₊ : ℝ) ≤ 2 * M * L / r + 1 := h3
        _ ≤ 2 * M * L / r + M * L / r := by linarith
        _ = 3 * M * L / r := by ring
    rcases Nat.eq_zero_or_pos (Metric.coveringNumber r (lipClass M L)).toNat with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      positivity
    · calc Real.log ((Metric.coveringNumber r (lipClass M L)).toNat : ℝ)
          ≤ Real.log ((3 ^ (2 * ⌈2 * M * L / r⌉₊) : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast h2)
        _ = 2 * (⌈2 * M * L / r⌉₊ : ℝ) * Real.log 3 := by
            push_cast
            rw [Real.log_pow]
            push_cast
            ring
        _ ≤ 2 * (3 * M * L / r) * Real.log 3 := by gcongr
        _ = 6 * Real.log 3 * M * L / r := by ring

/-- The metric entropy `ε ↦ log N(𝓕_{M,L}, ‖·‖_∞, ε)` of the Lipschitz class as a function of a
real radius (the radius is `0` for `ε ≤ 0`; `ENat.toNat` loses nothing for `ε > 0`, where the
covering number is finite). -/
@[blueprint "def:tm-lipschitz-entropy-function"
  (statement := /-- The metric entropy of the Lipschitz class is the function
  $H_{M,L}(\varepsilon)=\log N(\mathcal F_{M,L},\|\cdot\|_{L^\infty([-M,M])},\varepsilon)$,
  $\varepsilon>0$. -/)]
noncomputable def lipClassEntropy (M : ℝ) (L : ℝ≥0) (ε : ℝ) : ℝ :=
  Real.log ((Metric.coveringNumber ε.toNNReal (lipClass M L)).toNat : ℝ)

/-- The entropy is nonnegative. -/
@[blueprint "lem:tm-lipschitz-entropy-nonneg"
  (statement := /-- $H_{M,L}(\varepsilon)\ge0$. -/)]
theorem lipClassEntropy_nonneg (M : ℝ) (L : ℝ≥0) (ε : ℝ) : 0 ≤ lipClassEntropy M L ε := by
  /-- The logarithm of a natural number is nonnegative (with $\log0=0$). -/
  exact Real.log_natCast_nonneg _

/-- `H(ε) ≤ 6 log 3 * M L / ε` for `ε > 0`. -/
@[blueprint "lem:tm-lipschitz-entropy-function-le"
  (statement := /-- For $M\ge0$ and $\varepsilon>0$,
  $H_{M,L}(\varepsilon)\le6\log3\cdot ML/\varepsilon$. -/)]
theorem lipClassEntropy_le (hM : 0 ≤ M) (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    lipClassEntropy M L ε ≤ 6 * Real.log 3 * M * L / ε := by
  /-- \texttt{lem:tm-lipschitz-entropy} for the radius $\varepsilon$. -/
  have h := log_coveringNumber_lipClass_le hM L (r := ε.toNNReal) (Real.toNNReal_pos.2 hε)
  rwa [Real.coe_toNNReal ε hε.le] at h

/-- `H(ε) = 0` for `ε ≥ M L`. -/
@[blueprint "lem:tm-lipschitz-entropy-function-eq-zero"
  (statement := /-- For $M\ge0$ and $\varepsilon\ge ML$, $H_{M,L}(\varepsilon)=0$. -/)]
theorem lipClassEntropy_eq_zero (hM : 0 ≤ M) {ε : ℝ} (hML : M * L ≤ ε) :
    lipClassEntropy M L ε = 0 := by
  /-- The covering number is at most $1$
  (\texttt{lem:tm-lipschitz-entropy-covering-le-one}). -/
  have hε : 0 ≤ ε := le_trans (by positivity) hML
  have h1 : (Metric.coveringNumber ε.toNNReal (lipClass M L)).toNat ≤ 1 := by
    have h := coveringNumber_lipClass_le_one (L := L) hM (r := ε.toNNReal)
      (by rwa [Real.coe_toNNReal ε hε])
    simpa using ENat.toNat_le_toNat h (by simp)
  unfold lipClassEntropy
  interval_cases (Metric.coveringNumber ε.toNNReal (lipClass M L)).toNat <;> simp

/-- The entropy is antitone on `(0, ∞)`. -/
@[blueprint "lem:tm-lipschitz-entropy-function-antitone"
  (statement := /-- $H_{M,L}$ is nonincreasing on $(0,\infty)$. -/)]
theorem antitoneOn_lipClassEntropy (M : ℝ) (L : ℝ≥0) :
    AntitoneOn (lipClassEntropy M L) (Set.Ioi 0) := by
  /-- Covering numbers are nonincreasing in the radius and finite for positive radii
  (\texttt{lem:tm-lipschitz-entropy-covering-finite}), and $\log$ is nondecreasing on the
  natural numbers. -/
  intro a ha b _ hab
  have h1 : Metric.coveringNumber b.toNNReal (lipClass M L) ≤
      Metric.coveringNumber a.toNNReal (lipClass M L) :=
    Metric.coveringNumber_anti (Real.toNNReal_le_toNNReal hab)
  have h2 := coveringNumber_lipClass_ne_top M L (r := a.toNNReal)
    (Real.toNNReal_pos.2 (Set.mem_Ioi.1 ha)).ne'
  have h3 := ENat.toNat_le_toNat h1 h2
  unfold lipClassEntropy
  rcases Nat.eq_zero_or_pos (Metric.coveringNumber b.toNNReal (lipClass M L)).toNat with h0 | hpos
  · rw [h0]
    simpa using Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast h3)

/-- `√H(ε) ≤ √(6 log 3 * M L / ε)` for `ε > 0`. -/
@[blueprint "lem:tm-lipschitz-entropy-sqrt"
  (statement := /-- For $M\ge0$ and $\varepsilon>0$,
  \[
   \sqrt{\log N(\mathcal F_{M,L},\|\cdot\|_\infty,\varepsilon)}
   \le\sqrt{6\log3\cdot ML/\varepsilon}=\sqrt{6\log3\cdot ML}\;\varepsilon^{-1/2}.
  \]
  -/)]
theorem sqrt_lipClassEntropy_le (hM : 0 ≤ M) (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    √(lipClassEntropy M L ε) ≤ √(6 * Real.log 3 * M * L / ε) ∧
      √(lipClassEntropy M L ε) ≤ √(6 * Real.log 3 * M * L) * ε ^ (-(1 / 2 : ℝ)) := by
  /-- Monotonicity of the square root in \texttt{lem:tm-lipschitz-entropy-function-le}, and
  $\sqrt{K/\varepsilon}=\sqrt K\,\varepsilon^{-1/2}$. -/
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h1 : √(lipClassEntropy M L ε) ≤ √(6 * Real.log 3 * M * L / ε) :=
    Real.sqrt_le_sqrt (lipClassEntropy_le hM L hε)
  refine ⟨h1, h1.trans_eq ?_⟩
  rw [Real.sqrt_div (by positivity), Real.rpow_neg hε.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- `ε ↦ √H(ε)` is integrable on `(0, b]`. -/
@[blueprint "lem:tm-lipschitz-entropy-integrable"
  (statement := /-- For $M\ge0$ and $b\ge0$, the function
  $\varepsilon\mapsto\sqrt{\log N(\mathcal F_{M,L},\|\cdot\|_\infty,\varepsilon)}$ is
  integrable on $(0,b]$. -/)]
theorem intervalIntegrable_sqrt_lipClassEntropy (hM : 0 ≤ M) (L : ℝ≥0) {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun ε => √(lipClassEntropy M L ε)) MeasureTheory.volume 0 b := by
  /-- The function is nonincreasing on $(0,b]$, hence measurable there, and it is dominated
  by $\sqrt{6\log3\cdot ML}\,\varepsilon^{-1/2}$ (\texttt{lem:tm-lipschitz-entropy-sqrt}),
  which is integrable on $(0,b]$. -/
  have hg : IntervalIntegrable
      (fun ε : ℝ => √(6 * Real.log 3 * M * L) * ε ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 b :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb] at hg ⊢
  refine MeasureTheory.Integrable.mono' hg ?_ ?_
  · have hanti : AntitoneOn (fun ε => √(lipClassEntropy M L ε)) (Set.Ioc 0 b) :=
      fun x hx y hy hxy => Real.sqrt_le_sqrt
        (antitoneOn_lipClassEntropy M L (Set.mem_Ioi.2 hx.1) (Set.mem_Ioi.2 hy.1) hxy)
    exact (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hanti).aestronglyMeasurable
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun ε hε => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (sqrt_lipClassEntropy_le hM L hε.1).2

/-- **Entropy integral of the Lipschitz class.**
`∫₀ᵇ √(log N(𝓕_{M,L}, ε)) dε ≤ 2 √(6 log 3 * M L b)`. -/
@[blueprint "lem:tm-lipschitz-entropy-integral"
  (title := /-- Entropy integral of the Lipschitz class -/)
  (statement := /-- For $M\ge0$, $L\ge0$ and $b\ge0$,
  \[
   \int_0^b\sqrt{\log N(\mathcal F_{M,L},\|\cdot\|_{L^\infty([-M,M])},\varepsilon)}
   \,d\varepsilon\le2\sqrt{6\log3\cdot MLb}.
  \]
  -/)]
theorem integral_sqrt_lipClassEntropy_le (hM : 0 ≤ M) (L : ℝ≥0) {b : ℝ} (hb : 0 ≤ b) :
    ∫ ε in (0 : ℝ)..b, √(lipClassEntropy M L ε) ≤ 2 * √(6 * Real.log 3 * M * L * b) := by
  /-- Integrate the bound $\sqrt{6\log3\cdot ML}\,\varepsilon^{-1/2}$ of
  \texttt{lem:tm-lipschitz-entropy-sqrt}: $\int_0^b\varepsilon^{-1/2}\,d\varepsilon
  =2\sqrt b$. -/
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hK : 0 ≤ 6 * Real.log 3 * M * L := by positivity
  have hg : IntervalIntegrable
      (fun ε : ℝ => √(6 * Real.log 3 * M * L) * ε ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 b :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  calc ∫ ε in (0 : ℝ)..b, √(lipClassEntropy M L ε)
      ≤ ∫ ε in (0 : ℝ)..b, √(6 * Real.log 3 * M * L) * ε ^ (-(1 / 2 : ℝ)) :=
        intervalIntegral.integral_mono_on_of_le_Ioo hb
          (intervalIntegrable_sqrt_lipClassEntropy hM L hb) hg
          (fun ε hε => (sqrt_lipClassEntropy_le hM L hε.1).2)
    _ = √(6 * Real.log 3 * M * L) *
          ((b ^ (-(1 / 2 : ℝ) + 1) - 0 ^ (-(1 / 2 : ℝ) + 1)) / (-(1 / 2 : ℝ) + 1)) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    _ = 2 * √(6 * Real.log 3 * M * L * b) := by
        rw [show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num, Real.zero_rpow (by norm_num),
          ← Real.sqrt_eq_rpow, Real.sqrt_mul hK]
        ring

end Entropy
