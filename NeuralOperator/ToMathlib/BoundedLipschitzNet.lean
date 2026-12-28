import Mathlib
import Architect
import NeuralOperator.ToMathlib.LipschitzEntropy

/-!
# A finite sup-norm net of a class of bounded Lipschitz functions on an interval

Let `𝓡` be a set of functions `ℝ → ℝ` whose members are bounded by `M` and `L`-Lipschitz on an
interval `[lo, hi]` (nothing is assumed outside the interval). For every `ξ > 0` this file
constructs a finite subset `N ⊆ 𝓡` such that every member of `𝓡` is within `ξ` of a member of
`N` uniformly on `[lo, hi]`, with the explicit cardinality bound

`N.card ≤ (3 + 4 M / ξ) * 5 ^ n`, `n = max 1 ⌈4 L (hi - lo) / ξ⌉₊`,

and its logarithmic consequence `log N.card ≤ log 15 + (4 / ξ) (M / 3 + L (hi - lo) log 5)`.
This is the counting step in the proof of the finite-sample corollary for Picard models on a
grid (`cor:picard-risk`), where `𝓡` is the class of reactions, `[lo, hi]` the interval of the
stage values and `ξ = r / (4 Q)`.

## Main statements

* `BoundedLipschitzNet.exists_finset_code_eq`: if a map `c` (a "code") sends a set `A` into a
  finite set `T`, then `A` has a finite subset with at most `T.card` elements that contains a
  point of every code that occurs (no metric is involved).
* `BoundedLipschitzNet.exists_finset_net_sharp`: the net, with the bound
  `N.card ≤ (2 + 4 M / ξ) * 3 ^ n` that the counting gives.
* `BoundedLipschitzNet.exists_finset_net`: the net, with the bound `(3 + 4 M / ξ) * 5 ^ n`
  (a weaker bound, kept because its constants are the ones of the application).
* `BoundedLipschitzNet.log_card_bound_le`: for all `ξ > 0`, `M ≥ 0`, `lo ≤ hi` (no further
  condition), `log ((3 + 4 M / ξ) * 5 ^ n) ≤ log 15 + (4 / ξ) (M / 3 + L (hi - lo) log 5)`.
* `BoundedLipschitzNet.exists_finset_net_log_card_le`: the net with the logarithmic bound.
* `BoundedLipschitzNet.exists_finset_net_of_scale`: the same at the accuracy `ξ = r / (4 Q)`:
  for `r > 0` and `Q ≥ 0` (`Q = 0` included) a net of accuracy `ε` with `Q ε ≤ r / 4` and
  `log N.card ≤ log 15 + (16 Q / r) (M / 3 + L (hi - lo) log 5)`.

## Construction

Put `n = max 1 ⌈4 L (hi - lo) / ξ⌉₊`, `h = (hi - lo) / n` (so that `L h ≤ ξ / 4`), grid points
`x_j = lo + j h` (`0 ≤ j ≤ n`) and the quantization step `δ = ξ / 2`. The code of `ρ` is the
integer `⌊ρ(x_0) / δ⌋` together with the `n` increments `⌊ρ(x_{j+1}) / δ⌋ - ⌊ρ(x_j) / δ⌋`.

* The first integer lies between `⌊-M / δ⌋` and `⌊M / δ⌋`: at most `2 + 2 M / δ = 2 + 4 M / ξ`
  values.
* Each increment is `-1`, `0` or `1`, because `|ρ(x_{j+1}) - ρ(x_j)| ≤ L h ≤ δ`: three values.
* Two members with the same code have the same `⌊ρ(x_j) / δ⌋` for all `j`, hence differ by
  less than `δ` at every grid point, and by at most `δ + 2 L h ≤ ξ` at every point of
  `[lo, hi]` (every point is within `h` of a grid point).

One representative of every code that occurs is the net: it is a subset of the class itself,
so no extension or interpolation is needed, and nothing is used about the functions outside
`[lo, hi]`. The class may be empty (then the net is empty), and `lo = hi`, `M = 0` and `L = 0`
are allowed.
-/

open Set
open scoped NNReal

namespace BoundedLipschitzNet

/-! ### One representative per code -/

/-- If a code `c` maps `A` into a finite set `T`, then `A` has a finite subset with at most
`T.card` elements that contains a point of each code that occurs in `A`. -/
@[blueprint "lem:tm-bounded-lipschitz-net-code"
  (statement := /-- Let $A$ be a subset of a set $X$, $T$ a finite set and $c$ a map on $X$
  with $c(A)\subseteq T$. Then there is a finite set $N\subseteq A$ with $|N|\le|T|$ such that
  for every $x\in A$ some $y\in N$ satisfies $c(y)=c(x)$. -/)]
theorem exists_finset_code_eq {X ι : Type*} {A : Set X} (c : X → ι) (T : Finset ι)
    (hT : ∀ x ∈ A, c x ∈ T) :
    ∃ N : Finset X, (N : Set X) ⊆ A ∧ N.card ≤ T.card ∧ ∀ x ∈ A, ∃ y ∈ N, c y = c x := by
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
  · /-- Step 2. For $x\in A$ the point $g(c(x))\in N$ has the code of $x$. -/
    intro x hx
    have hmem : c x ∈ T.filter (fun t => ∃ x ∈ A, c x = t) :=
      Finset.mem_filter.2 ⟨hT x hx, x, hx, rfl⟩
    exact ⟨g (c x) hmem, Finset.mem_image.2 ⟨⟨c x, hmem⟩, Finset.mem_attach _ _, rfl⟩,
      hgc _ hmem⟩

/-! ### Quantization on a grid -/

/-- If `|a| ≤ M` and `δ > 0`, then `⌊a / δ⌋` lies between `⌊-(M / δ)⌋` and `⌊M / δ⌋`. -/
@[blueprint "lem:tm-bounded-lipschitz-net-floor-range"
  (statement := /-- If $|a|\le M$ and $\delta>0$, then
  $\lfloor -M/\delta\rfloor\le\lfloor a/\delta\rfloor\le\lfloor M/\delta\rfloor$. -/)]
theorem floor_div_mem_Icc {a M δ : ℝ} (hδ : 0 < δ) (ha : |a| ≤ M) :
    ⌊a / δ⌋ ∈ Finset.Icc ⌊-(M / δ)⌋ ⌊M / δ⌋ := by
  /-- $-M/\delta\le a/\delta\le M/\delta$ and the floor is nondecreasing. -/
  obtain ⟨h1, h2⟩ := abs_le.1 ha
  rw [Finset.mem_Icc]
  constructor
  · apply Int.floor_le_floor
    rw [← neg_div]
    gcongr
  · apply Int.floor_le_floor
    gcongr

/-- For `b ≥ 0` there are at most `2 + 2 b` integers between `⌊-b⌋` and `⌊b⌋`. -/
@[blueprint "lem:tm-bounded-lipschitz-net-floor-count"
  (statement := /-- For $b\ge0$, the number of integers $q$ with
  $\lfloor -b\rfloor\le q\le\lfloor b\rfloor$ is at most $2+2b$. -/)]
theorem card_Icc_floor_le {b : ℝ} (hb : 0 ≤ b) :
    ((Finset.Icc ⌊-b⌋ ⌊b⌋).card : ℝ) ≤ 2 + 2 * b := by
  /-- The number is $\lfloor b\rfloor-\lfloor -b\rfloor+1$, with $\lfloor b\rfloor\le b$ and
  $\lfloor -b\rfloor>-b-1$. -/
  have h1 : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
  have h2 : -b < ⌊-b⌋ + 1 := Int.lt_floor_add_one (-b)
  have h3 : 0 ≤ ⌊b⌋ := Int.floor_nonneg.2 hb
  have h4 : ⌊-b⌋ ≤ 0 := Int.floor_nonpos (by linarith)
  have h5 : (((⌊b⌋ + 1 - ⌊-b⌋).toNat : ℤ) : ℝ) = ((⌊b⌋ + 1 - ⌊-b⌋ : ℤ) : ℝ) := by
    rw [Int.toNat_of_nonneg (by omega)]
  rw [Int.card_Icc, ← Int.cast_natCast, h5]
  push_cast
  linarith

/-- Every point of `[0, n h]` is within `h` of a grid point `j h`, `0 ≤ j ≤ n` (also for
`h = 0`). -/
@[blueprint "lem:tm-bounded-lipschitz-net-grid"
  (statement := /-- Let $h\ge0$, $n\in\mathbb N$ and $0\le t\le nh$. Then there is an integer
  $j$ with $0\le j\le n$ and $|t-jh|\le h$. -/)]
theorem exists_grid_point_le {h t : ℝ} {n : ℕ} (hh : 0 ≤ h) (ht0 : 0 ≤ t) (ht : t ≤ n * h) :
    ∃ j : ℕ, j ≤ n ∧ |t - j * h| ≤ h := by
  /-- If $h=0$ then $t=0$ and $j=0$ works. If $h>0$ take $j=\lfloor t/h\rfloor$:
  $jh\le t<(j+1)h$ and $j\le n$. -/
  rcases hh.eq_or_lt with rfl | hpos
  · refine ⟨0, Nat.zero_le n, ?_⟩
    have h0 : t = 0 := le_antisymm (by simpa using ht) ht0
    simp [h0]
  · refine ⟨⌊t / h⌋₊, Nat.floor_le_of_le ((div_le_iff₀ hpos).2 ht), ?_⟩
    have h1 : (⌊t / h⌋₊ : ℝ) ≤ t / h := Nat.floor_le (div_nonneg ht0 hpos.le)
    have h2 : t / h < ⌊t / h⌋₊ + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hpos] at h1
    rw [div_lt_iff₀ hpos] at h2
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Two integer sequences that agree at `0` and have the same increments on `[0, n)` agree on
`[0, n]`. -/
@[blueprint "lem:tm-bounded-lipschitz-net-increments"
  (statement := /-- Let $u,v\colon\mathbb N\to\mathbb Z$ and $n\in\mathbb N$ with $u_0=v_0$
  and $u_{j+1}-u_j=v_{j+1}-v_j$ for $0\le j<n$. Then $u_j=v_j$ for $0\le j\le n$. -/)]
theorem eq_of_nat_increments_eq {u v : ℕ → ℤ} {n : ℕ} (h0 : u 0 = v 0)
    (hinc : ∀ j, j < n → u (j + 1) - u j = v (j + 1) - v j) : ∀ j, j ≤ n → u j = v j := by
  /-- Induction on $j$. -/
  intro j
  induction j with
  | zero => exact fun _ => h0
  | succ j ih =>
    intro hj
    have h1 := ih (Nat.le_of_succ_le hj)
    have h2 := hinc j hj
    omega

/-- Two functions that are `L`-Lipschitz on a set `S` and have the same quantized value at
`y ∈ S` differ by at most `2 δ` at every `x ∈ S` with `L dist(x, y) ≤ δ / 2`. -/
@[blueprint "lem:tm-bounded-lipschitz-net-local"
  (statement := /-- Let $f,g$ be real functions on a (pseudo)metric space that are
  $L$-Lipschitz on a set $S$, let $\delta>0$ and $x,y\in S$ with $L\,d(x,y)\le\delta/2$. If
  $\lfloor f(y)/\delta\rfloor=\lfloor g(y)/\delta\rfloor$, then $|f(x)-g(x)|\le2\delta$. -/)]
theorem abs_sub_le_of_floor_eq {α : Type*} [PseudoMetricSpace α] {f g : α → ℝ} {L : ℝ≥0}
    {S : Set α} (hf : LipschitzOnWith L f S) (hg : LipschitzOnWith L g S) {δ : ℝ} {x y : α}
    (hδ : 0 < δ) (hx : x ∈ S) (hy : y ∈ S) (hq : ⌊f y / δ⌋ = ⌊g y / δ⌋)
    (hxy : L * dist x y ≤ δ / 2) : |f x - g x| ≤ 2 * δ := by
  /-- $|f(y)-g(y)|<\delta$ because $f(y)/\delta$ and $g(y)/\delta$ have the same integer
  part, and $|f(x)-f(y)|,|g(x)-g(y)|\le L\,d(x,y)\le\delta/2$. -/
  have h1 : |f x - f y| ≤ L * dist x y := by
    simpa [Real.dist_eq] using hf.dist_le_mul x hx y hy
  have h2 : |g x - g y| ≤ L * dist x y := by
    simpa [Real.dist_eq] using hg.dist_le_mul x hx y hy
  have h3 : |f y - g y| < δ := by
    have h := Int.abs_sub_lt_one_of_floor_eq_floor hq
    rwa [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h
  calc |f x - g x| = |(f x - f y) + (f y - g y) - (g x - g y)| := by ring_nf
    _ ≤ |(f x - f y) + (f y - g y)| + |g x - g y| := abs_sub _ _
    _ ≤ |f x - f y| + |f y - g y| + |g x - g y| := by gcongr; exact abs_add_le _ _
    _ ≤ 2 * δ := by linarith

/-- The quantized values of a function that is `L`-Lipschitz on `S` at two points `x, y ∈ S`
with `L dist(x, y) ≤ δ` differ by `-1`, `0` or `1`. -/
@[blueprint "lem:tm-bounded-lipschitz-net-increment-range"
  (statement := /-- Let $f$ be a real function on a (pseudo)metric space that is
  $L$-Lipschitz on a set $S$, let $\delta>0$ and $x,y\in S$ with $L\,d(x,y)\le\delta$. Then
  $\lfloor f(x)/\delta\rfloor-\lfloor f(y)/\delta\rfloor\in\{-1,0,1\}$. -/)]
theorem quantized_increment_mem_Icc {α : Type*} [PseudoMetricSpace α] {f : α → ℝ} {L : ℝ≥0}
    {S : Set α} (hf : LipschitzOnWith L f S) {δ : ℝ} {x y : α} (hδ : 0 < δ) (hx : x ∈ S)
    (hy : y ∈ S) (hxy : L * dist x y ≤ δ) :
    ⌊f x / δ⌋ - ⌊f y / δ⌋ ∈ Finset.Icc (-1 : ℤ) 1 := by
  /-- $|f(x)-f(y)|\le L\,d(x,y)\le\delta$; divide by $\delta$ and apply
  \texttt{lem:tm-lipschitz-entropy-floor}. -/
  apply LipschitzEntropy.floor_sub_floor_mem_Icc
  have h1 : |f x - f y| ≤ L * dist x y := by
    simpa [Real.dist_eq] using hf.dist_le_mul x hx y hy
  rw [← sub_div, abs_div, abs_of_pos hδ, div_le_one hδ]
  exact h1.trans hxy

/-! ### The net -/

variable {𝓡 : Set (ℝ → ℝ)} {lo hi Mf ξ : ℝ} {Lf : ℝ≥0}

/-- **The net of a bounded Lipschitz class, with the constants of the counting.** If every
member of `𝓡` is bounded by `Mf` and `Lf`-Lipschitz on `[lo, hi]`, then for `ξ > 0` there is a
finite subset `N ⊆ 𝓡` with at most `(2 + 4 Mf / ξ) * 3 ^ max 1 ⌈4 Lf (hi - lo) / ξ⌉₊` elements
such that every member of `𝓡` is within `ξ` of a member of `N` on `[lo, hi]`. -/
@[blueprint "lem:tm-bounded-lipschitz-net-sharp"
  (title := /-- Net of a bounded Lipschitz class, sharper count -/)
  (statement := /-- Let $a\le b$, $M\ge0$, $L\ge0$, $\xi>0$, and let $\mathcal R$ be a set
  of functions $\rho\colon\mathbb R\to\mathbb R$ such that $|\rho(s)|\le M$ for
  $s\in[a,b]$ and $|\rho(s)-\rho(s')|\le L|s-s'|$ for $s,s'\in[a,b]$ (nothing is assumed
  outside the interval; $\mathcal R$ may be empty). Put
  $n=\max(1,\lceil4L(b-a)/\xi\rceil)$. Then there is a finite set
  $N\subseteq\mathcal R$ with
  \[
   |N|\le\Big(2+\frac{4M}{\xi}\Big)3^{n}
  \]
  such that for every $\rho\in\mathcal R$ some $\rho'\in N$ satisfies
  $\sup_{s\in[a,b]}|\rho(s)-\rho'(s)|\le\xi$. -/)]
theorem exists_finset_net_sharp (hlohi : lo ≤ hi) (hMf : 0 ≤ Mf) (hξ : 0 < ξ)
    (hbound : ∀ ρ ∈ 𝓡, ∀ s ∈ Icc lo hi, |ρ s| ≤ Mf)
    (hlip : ∀ ρ ∈ 𝓡, LipschitzOnWith Lf ρ (Icc lo hi)) :
    ∃ N : Finset (ℝ → ℝ), ↑N ⊆ 𝓡 ∧
      (N.card : ℝ) ≤ (2 + 4 * Mf / ξ) * 3 ^ max 1 ⌈4 * Lf * (hi - lo) / ξ⌉₊ ∧
      ∀ ρ ∈ 𝓡, ∃ ρ' ∈ N, ∀ s ∈ Icc lo hi, |ρ s - ρ' s| ≤ ξ := by
  classical
  /-- Step 1. Put $n=\max(1,\lceil4L(b-a)/\xi\rceil)\ge1$, $h=(b-a)/n\ge0$ and
  $\delta=\xi/2$. Then $nh=b-a$ and $Lh\le\xi/4$, and the grid points $x_j=a+jh$,
  $0\le j\le n$, lie in $[a,b]$ with $|x_{j+1}-x_j|=h$. -/
  have hδ : 0 < ξ / 2 := half_pos hξ
  set n : ℕ := max 1 ⌈4 * Lf * (hi - lo) / ξ⌉₊ with hn
  have hn1 : 1 ≤ n := le_max_left _ _
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  set h : ℝ := (hi - lo) / n with hh
  have hh0 : 0 ≤ h := div_nonneg (sub_nonneg.2 hlohi) hnpos.le
  have hnh : (n : ℝ) * h = hi - lo := by
    rw [hh]
    field_simp
  have hLh : (Lf : ℝ) * h ≤ ξ / 4 := by
    have h1 : 4 * Lf * (hi - lo) / ξ ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    rw [div_le_iff₀ hξ] at h1
    rw [hh, ← mul_div_assoc, div_le_iff₀ hnpos]
    linarith
  have hx : ∀ j : ℕ, j ≤ n → lo + j * h ∈ Icc lo hi := by
    intro j hj
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have h1 : (j : ℝ) * h ≤ n * h := by gcongr
    have h2 : 0 ≤ (j : ℝ) * h := by positivity
    constructor <;> linarith
  have hstep : ∀ j : ℕ, dist (lo + ((j + 1 : ℕ) : ℝ) * h) (lo + (j : ℝ) * h) = h := by
    intro j
    rw [Real.dist_eq, show lo + ((j + 1 : ℕ) : ℝ) * h - (lo + (j : ℝ) * h) = h by push_cast; ring,
      abs_of_nonneg hh0]
  /-- Step 2. The code of $\rho$ is the integer $q_0(\rho)$ together with the increments
  $q_{j+1}(\rho)-q_j(\rho)$, $0\le j<n$, where $q_j(\rho)=\lfloor\rho(x_j)/\delta\rfloor$.
  For $\rho\in\mathcal R$ the first integer lies between $\lfloor -M/\delta\rfloor$ and
  $\lfloor M/\delta\rfloor$ (\texttt{lem:tm-bounded-lipschitz-net-floor-range}), and every
  increment is $-1$, $0$ or $1$ because $L|x_{j+1}-x_j|=Lh\le\delta$
  (\texttt{lem:tm-bounded-lipschitz-net-increment-range}). -/
  let q : (ℝ → ℝ) → ℕ → ℤ := fun ρ j => ⌊ρ (lo + j * h) / (ξ / 2)⌋
  let code : (ℝ → ℝ) → ℤ × (Fin n → ℤ) := fun ρ => (q ρ 0, fun j => q ρ (j + 1) - q ρ j)
  let T : Finset (ℤ × (Fin n → ℤ)) :=
    Finset.Icc ⌊-(Mf / (ξ / 2))⌋ ⌊Mf / (ξ / 2)⌋ ×ˢ Fintype.piFinset fun _ => Finset.Icc (-1 : ℤ) 1
  have hT : ∀ ρ ∈ 𝓡, code ρ ∈ T := by
    intro ρ hρ
    refine Finset.mem_product.2 ⟨?_, Fintype.mem_piFinset.2 fun j => ?_⟩
    · exact floor_div_mem_Icc hδ (hbound ρ hρ _ (hx 0 (Nat.zero_le n)))
    · refine quantized_increment_mem_Icc (hlip ρ hρ) hδ (hx (j + 1) (by omega))
        (hx j (by omega)) ?_
      rw [hstep]
      linarith
  /-- Step 3. The set $T$ of the possible codes has at most
  $(2+2M/\delta)3^n=(2+4M/\xi)3^n$ elements
  (\texttt{lem:tm-bounded-lipschitz-net-floor-count}). -/
  have hTcard : (T.card : ℝ) ≤ (2 + 4 * Mf / ξ) * 3 ^ n := by
    have h1 : (Finset.Icc (-1 : ℤ) 1).card = 3 := by simp
    have h2 : T.card = (Finset.Icc ⌊-(Mf / (ξ / 2))⌋ ⌊Mf / (ξ / 2)⌋).card * 3 ^ n := by
      simp only [T, Finset.card_product, Fintype.card_piFinset, h1, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have h3 := card_Icc_floor_le (b := Mf / (ξ / 2)) (by positivity)
    rw [h2]
    push_cast
    calc ((Finset.Icc ⌊-(Mf / (ξ / 2))⌋ ⌊Mf / (ξ / 2)⌋).card : ℝ) * 3 ^ n
        ≤ (2 + 2 * (Mf / (ξ / 2))) * 3 ^ n := by gcongr
      _ = (2 + 4 * Mf / ξ) * 3 ^ n := by
          congr 1
          field_simp
          ring
  /-- Step 4. Choose one member of $\mathcal R$ for every code that occurs
  (\texttt{lem:tm-bounded-lipschitz-net-code}): this is $N$, and $|N|\le|T|$. -/
  obtain ⟨N, hN𝓡, hcard, hN⟩ := exists_finset_code_eq code T hT
  refine ⟨N, hN𝓡, ?_, fun ρ hρ => ?_⟩
  · exact (by exact_mod_cast hcard : (N.card : ℝ) ≤ T.card).trans hTcard
  · /-- Step 5. Let $\rho\in\mathcal R$ and let $\rho'\in N$ have the same code. Then
    $q_j(\rho)=q_j(\rho')$ for $0\le j\le n$
    (\texttt{lem:tm-bounded-lipschitz-net-increments}). For $s\in[a,b]$ choose $j\le n$ with
    $|s-x_j|\le h$ (\texttt{lem:tm-bounded-lipschitz-net-grid}); as $L|s-x_j|\le Lh\le\delta/2$,
    \texttt{lem:tm-bounded-lipschitz-net-local} gives $|\rho(s)-\rho'(s)|\le2\delta=\xi$. -/
    obtain ⟨ρ', hρ', hcode⟩ := hN ρ hρ
    refine ⟨ρ', hρ', fun s hs => ?_⟩
    have hq : ∀ j, j ≤ n → q ρ j = q ρ' j :=
      eq_of_nat_increments_eq (congrArg Prod.fst hcode).symm fun j hj =>
        (congrFun (congrArg Prod.snd hcode) ⟨j, hj⟩).symm
    obtain ⟨j, hj, hsj⟩ := exists_grid_point_le (t := s - lo) hh0 (sub_nonneg.2 hs.1)
      (by rw [hnh]; linarith [hs.2])
    have hdist : (Lf : ℝ) * dist s (lo + j * h) ≤ ξ / 2 / 2 := by
      have h1 : dist s (lo + j * h) ≤ h := by
        rw [Real.dist_eq, show s - (lo + j * h) = s - lo - j * h by ring]
        exact hsj
      calc (Lf : ℝ) * dist s (lo + j * h) ≤ Lf * h := by gcongr
        _ ≤ ξ / 2 / 2 := by linarith
    have h2 := abs_sub_le_of_floor_eq (hlip ρ hρ) (hlip ρ' (hN𝓡 hρ')) hδ hs (hx j hj)
      (hq j hj) hdist
    linarith

/-- **The net of a bounded Lipschitz class.** If every member of `𝓡` is bounded by `Mf` and
`Lf`-Lipschitz on `[lo, hi]`, then for `ξ > 0` there is a finite subset `N ⊆ 𝓡` with at most
`(3 + 4 Mf / ξ) * 5 ^ max 1 ⌈4 Lf (hi - lo) / ξ⌉₊` elements such that every member of `𝓡` is
within `ξ` of a member of `N` on `[lo, hi]`. -/
@[blueprint "lem:tm-bounded-lipschitz-net"
  (title := /-- Net of a bounded Lipschitz class -/)
  (statement := /-- Let $a\le b$, $M\ge0$, $L\ge0$, $\xi>0$, and let $\mathcal R$ be a set
  of functions $\rho\colon\mathbb R\to\mathbb R$ such that $|\rho(s)|\le M$ for
  $s\in[a,b]$ and $|\rho(s)-\rho(s')|\le L|s-s'|$ for $s,s'\in[a,b]$ (nothing is assumed
  outside the interval; $\mathcal R$ may be empty). Put
  $N_\xi=\max(1,\lceil4L(b-a)/\xi\rceil)$. Then there is a finite set
  $N\subseteq\mathcal R$ with
  \[
   |N|\le\Big(3+\frac{4M}{\xi}\Big)5^{N_\xi}
  \]
  such that for every $\rho\in\mathcal R$ some $\rho'\in N$ satisfies
  $\sup_{s\in[a,b]}|\rho(s)-\rho'(s)|\le\xi$. (This is the count in the proof of
  \texttt{cor:picard-risk}: at most $3+4M/\xi$ choices initially and five at each next
  point.) -/)]
theorem exists_finset_net (hlohi : lo ≤ hi) (hMf : 0 ≤ Mf) (hξ : 0 < ξ)
    (hbound : ∀ ρ ∈ 𝓡, ∀ s ∈ Icc lo hi, |ρ s| ≤ Mf)
    (hlip : ∀ ρ ∈ 𝓡, LipschitzOnWith Lf ρ (Icc lo hi)) :
    ∃ N : Finset (ℝ → ℝ), ↑N ⊆ 𝓡 ∧
      (N.card : ℝ) ≤ (3 + 4 * Mf / ξ) * 5 ^ max 1 ⌈4 * Lf * (hi - lo) / ξ⌉₊ ∧
      ∀ ρ ∈ 𝓡, ∃ ρ' ∈ N, ∀ s ∈ Icc lo hi, |ρ s - ρ' s| ≤ ξ := by
  /-- The net of \texttt{lem:tm-bounded-lipschitz-net-sharp}, with
  $(2+4M/\xi)3^{n}\le(3+4M/\xi)5^{n}$. -/
  obtain ⟨N, hsub, hcard, hnet⟩ := exists_finset_net_sharp hlohi hMf hξ hbound hlip
  refine ⟨N, hsub, hcard.trans ?_, hnet⟩
  have h1 : 0 ≤ 4 * Mf / ξ := by positivity
  gcongr <;> linarith

/-! ### The logarithm of the cardinality -/

/-- The logarithm of the cardinality bound of `exists_finset_net`: for all `ξ > 0`, `Mf ≥ 0`
and `lo ≤ hi`,
`log ((3 + 4 Mf / ξ) * 5 ^ max 1 ⌈4 Lf (hi - lo) / ξ⌉₊) ≤
  log 15 + (4 / ξ) (Mf / 3 + Lf (hi - lo) log 5)`. -/
@[blueprint "lem:tm-bounded-lipschitz-net-log-bound"
  (statement := /-- Let $a\le b$, $M\ge0$, $L\ge0$ and $\xi>0$ (no further condition), and
  $N_\xi=\max(1,\lceil4L(b-a)/\xi\rceil)$. Then
  \[
   \log\Big(\Big(3+\frac{4M}{\xi}\Big)5^{N_\xi}\Big)
   \le\log15+\frac{4}{\xi}\Big(\frac{M}{3}+L(b-a)\log5\Big).
  \]
  -/)]
theorem log_card_bound_le (Lf : ℝ≥0) (hlohi : lo ≤ hi) (hMf : 0 ≤ Mf) (hξ : 0 < ξ) :
    Real.log ((3 + 4 * Mf / ξ) * 5 ^ max 1 ⌈4 * Lf * (hi - lo) / ξ⌉₊) ≤
      Real.log 15 + 4 / ξ * (Mf / 3 + Lf * (hi - lo) * Real.log 5) := by
  have hd : 0 ≤ hi - lo := sub_nonneg.2 hlohi
  have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  /-- Step 1. $N_\xi\le1+4L(b-a)/\xi$, because $\lceil x\rceil\le x+1$ for $x\ge0$. -/
  have hx0 : 0 ≤ 4 * Lf * (hi - lo) / ξ := by positivity
  have hn : ((max 1 ⌈4 * Lf * (hi - lo) / ξ⌉₊ : ℕ) : ℝ) ≤ 1 + 4 * Lf * (hi - lo) / ξ := by
    rw [Nat.cast_max]
    refine max_le ?_ ?_
    · simpa using hx0
    · linarith [(Nat.ceil_lt_add_one hx0).le]
  /-- Step 2. $\log(3+4M/\xi)=\log3+\log(1+4M/(3\xi))\le\log3+4M/(3\xi)$, by
  $\log(1+y)\le y$. -/
  have h3 : Real.log (3 + 4 * Mf / ξ) ≤ Real.log 3 + 4 * Mf / (3 * ξ) := by
    have h1 : 3 + 4 * Mf / ξ = 3 * (1 + 4 * Mf / (3 * ξ)) := by
      field_simp
    have h2 : 0 ≤ 4 * Mf / (3 * ξ) := by positivity
    rw [h1, Real.log_mul (by norm_num) (by linarith)]
    have := Real.log_le_sub_one_of_pos (x := 1 + 4 * Mf / (3 * ξ)) (by linarith)
    linarith
  /-- Step 3. Add: $\log3+\log5=\log15$ and
  $4M/(3\xi)+(4L(b-a)/\xi)\log5=(4/\xi)(M/3+L(b-a)\log5)$. -/
  have h15 : Real.log 15 = Real.log 3 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h0 : 0 ≤ 4 * Mf / ξ := by positivity
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  calc Real.log (3 + 4 * Mf / ξ) +
        ((max 1 ⌈4 * Lf * (hi - lo) / ξ⌉₊ : ℕ) : ℝ) * Real.log 5
      ≤ Real.log 3 + 4 * Mf / (3 * ξ) + (1 + 4 * Lf * (hi - lo) / ξ) * Real.log 5 := by
        gcongr
    _ = Real.log 15 + 4 / ξ * (Mf / 3 + Lf * (hi - lo) * Real.log 5) := by
        rw [h15]
        field_simp
        ring

/-- **The net of a bounded Lipschitz class, logarithmic form.** Under the hypotheses of
`exists_finset_net`, the net satisfies
`log N.card ≤ log 15 + (4 / ξ) (Mf / 3 + Lf (hi - lo) log 5)`. -/
@[blueprint "lem:tm-bounded-lipschitz-net-log"
  (title := /-- Net of a bounded Lipschitz class, logarithmic form -/)
  (statement := /-- Under the hypotheses of \texttt{lem:tm-bounded-lipschitz-net} (for every
  $\xi>0$ and $M\ge0$), there is a finite set $N\subseteq\mathcal R$ with
  \[
   \log|N|\le\log15+\frac{4}{\xi}\Big(\frac{M}{3}+L(b-a)\log5\Big)
  \]
  (with $\log0=0$ when $\mathcal R$ is empty) such that for every $\rho\in\mathcal R$ some
  $\rho'\in N$ satisfies $\sup_{s\in[a,b]}|\rho(s)-\rho'(s)|\le\xi$. -/)]
theorem exists_finset_net_log_card_le (hlohi : lo ≤ hi) (hMf : 0 ≤ Mf) (hξ : 0 < ξ)
    (hbound : ∀ ρ ∈ 𝓡, ∀ s ∈ Icc lo hi, |ρ s| ≤ Mf)
    (hlip : ∀ ρ ∈ 𝓡, LipschitzOnWith Lf ρ (Icc lo hi)) :
    ∃ N : Finset (ℝ → ℝ), ↑N ⊆ 𝓡 ∧
      Real.log N.card ≤ Real.log 15 + 4 / ξ * (Mf / 3 + Lf * (hi - lo) * Real.log 5) ∧
      ∀ ρ ∈ 𝓡, ∃ ρ' ∈ N, ∀ s ∈ Icc lo hi, |ρ s - ρ' s| ≤ ξ := by
  /-- Take the net of \texttt{lem:tm-bounded-lipschitz-net}. If it is empty, $\log|N|=0$ and
  the right-hand side is nonnegative. Otherwise $\log$ is nondecreasing on $[1,\infty)$ and
  \texttt{lem:tm-bounded-lipschitz-net-log-bound} applies. -/
  obtain ⟨N, hsub, hcard, hnet⟩ := exists_finset_net hlohi hMf hξ hbound hlip
  refine ⟨N, hsub, ?_, hnet⟩
  rcases Nat.eq_zero_or_pos N.card with h0 | hpos
  · have hd : 0 ≤ hi - lo := sub_nonneg.2 hlohi
    have h1 : 0 ≤ Real.log 15 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    rw [h0, Nat.cast_zero, Real.log_zero]
    positivity
  · exact (Real.log_le_log (by exact_mod_cast hpos) hcard).trans
      (log_card_bound_le Lf hlohi hMf hξ)

/-- **The net of a bounded Lipschitz class at the scale `ξ = r / (4 Q)`.** For `r > 0` and
`Q ≥ 0` there are an accuracy `ε ≥ 0` with `Q ε ≤ r / 4` (namely `ε = r / (4 Q)` if `Q > 0`)
and a finite subset `N ⊆ 𝓡` with
`log N.card ≤ log 15 + (16 Q / r) (Mf / 3 + Lf (hi - lo) log 5)` such that every member of `𝓡`
is within `ε` of a member of `N` on `[lo, hi]`; in particular `Q |ρ s - ρ' s| ≤ r / 4`
there. -/
@[blueprint "lem:tm-bounded-lipschitz-net-scale"
  (title := /-- Net of a bounded Lipschitz class at a given scale -/)
  (statement := /-- Under the hypotheses of \texttt{lem:tm-bounded-lipschitz-net} on
  $\mathcal R$, $a\le b$, $M\ge0$ and $L$, let $r>0$ and $Q\ge0$. Then there are
  $\varepsilon\ge0$ with $Q\varepsilon\le r/4$ and a finite set $N\subseteq\mathcal R$ with
  \[
   \log|N|\le\log15+\frac{16Q}{r}\Big(\frac{M}{3}+L(b-a)\log5\Big)
  \]
  such that for every $\rho\in\mathcal R$ some $\rho'\in N$ satisfies
  $|\rho(s)-\rho'(s)|\le\varepsilon$ for all $s\in[a,b]$; in particular
  $Q\,|\rho(s)-\rho'(s)|\le r/4$ there. (For $Q>0$ this is
  \texttt{lem:tm-bounded-lipschitz-net-log} with $\xi=\varepsilon=r/(4Q)$; for $Q=0$ one
  member of $\mathcal R$ and $\varepsilon=2M$ suffice.) -/)]
theorem exists_finset_net_of_scale {r Q : ℝ} (hlohi : lo ≤ hi) (hMf : 0 ≤ Mf) (hr : 0 < r)
    (hQ : 0 ≤ Q) (hbound : ∀ ρ ∈ 𝓡, ∀ s ∈ Icc lo hi, |ρ s| ≤ Mf)
    (hlip : ∀ ρ ∈ 𝓡, LipschitzOnWith Lf ρ (Icc lo hi)) :
    ∃ ε : ℝ, 0 ≤ ε ∧ Q * ε ≤ r / 4 ∧ ∃ N : Finset (ℝ → ℝ), ↑N ⊆ 𝓡 ∧
      Real.log N.card ≤
        Real.log 15 + 16 * Q / r * (Mf / 3 + Lf * (hi - lo) * Real.log 5) ∧
      ∀ ρ ∈ 𝓡, ∃ ρ' ∈ N, ∀ s ∈ Icc lo hi, |ρ s - ρ' s| ≤ ε := by
  rcases hQ.eq_or_lt with rfl | hQpos
  · /-- Step 1. If $Q=0$, take $\varepsilon=2M$, so that $Q\varepsilon=0$, and take $N$
    empty if $\mathcal R$ is empty and $N=\{\rho_0\}$ for some $\rho_0\in\mathcal R$
    otherwise: $\log|N|=0$ in both cases, and
    $|\rho(s)-\rho_0(s)|\le|\rho(s)|+|\rho_0(s)|\le2M$ on $[a,b]$. -/
    have h15 : 0 ≤ Real.log 15 := Real.log_nonneg (by norm_num)
    refine ⟨2 * Mf, by positivity, by rw [zero_mul]; positivity, ?_⟩
    rcases 𝓡.eq_empty_or_nonempty with rfl | ⟨ρ₀, hρ₀⟩
    · exact ⟨∅, by simp, by simpa using h15, by simp⟩
    · refine ⟨{ρ₀}, by simpa using hρ₀, by simpa using h15,
        fun ρ hρ => ⟨ρ₀, by simp, fun s hs => ?_⟩⟩
      have h1 := hbound ρ hρ s hs
      have h2 := hbound ρ₀ hρ₀ s hs
      have h3 := abs_sub (ρ s) (ρ₀ s)
      linarith
  · /-- Step 2. If $Q>0$, take $\varepsilon=r/(4Q)$ and apply
    \texttt{lem:tm-bounded-lipschitz-net-log} with $\xi=\varepsilon$: $4/\xi=16Q/r$ and
    $Q\xi=r/4$. -/
    obtain ⟨N, hsub, hcard, hnet⟩ :=
      exists_finset_net_log_card_le (ξ := r / (4 * Q)) hlohi hMf (by positivity) hbound hlip
    refine ⟨r / (4 * Q), by positivity, le_of_eq (by field_simp), N, hsub, ?_, hnet⟩
    rwa [show 4 / (r / (4 * Q)) = 16 * Q / r by field_simp; ring] at hcard

end BoundedLipschitzNet
