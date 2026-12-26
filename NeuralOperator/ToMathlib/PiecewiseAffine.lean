import Mathlib
import Architect

/-!
# Piecewise affine interpolation by a shallow ReLU network

A one-dimensional Lipschitz function is approximated by a scalar network with one hidden ReLU
layer: the piecewise affine interpolant on a uniform grid, extended by constants.

* `ShallowReLU K`: the networks `x ↦ c₀ + ∑ k, a k * max (w k * x + b k) 0` with one hidden
  layer of width `K`; `ShallowReLU.eval` is the function of a network. The *size* of a network
  is its width `K`. `ShallowReLU.exists_eval_eq_of_le`: a function of width `K` is a function
  of every width `K' ≥ K`.
* `PiecewiseAffine.clamp h t = max 0 (min t h)`: the clamp of `t` to `[0, h]`, which is
  `relu t - relu (t - h)` (`clamp_eq_relu_sub`). The clamps of a uniform grid add up to the
  clamp of the whole interval (`sum_clamp`).
* `PiecewiseAffine.clampSum c s a h K x = c + ∑ k < K, s k * clamp h (x - (a + k * h))`: the
  continuous piecewise affine function with the value `c` on `(-∞, a]`, the slope `s k` on
  the `k`-th interval `[a + k * h, a + (k + 1) * h]` and a constant value on
  `[a + K * h, ∞)`. It is `L`-Lipschitz on `ℝ` when all `|s k| ≤ L`
  (`lipschitzWith_clampSum`) and it is the function of a network of width `K + 1`
  (`ShallowReLU.ofClampSum`, `ShallowReLU.eval_ofClampSum`).
* `PiecewiseAffine.gridInterp F a h K`: the interpolant of `F` at the grid points `a + k * h`,
  `k ≤ K`. For `F` `L`-Lipschitz on `[a, a + K * h]` it is `L`-Lipschitz on `ℝ`
  (`lipschitzWith_gridInterp`) and `|F x - gridInterp F a h K x| ≤ L * h / 2` on
  `[a, a + K * h]` (`abs_sub_gridInterp_le`).
* `ShallowReLU.exists_interp`: for `F` `L`-Lipschitz on `[-M, M]` and `n ≥ 1` a network of
  width `2 * n + 1` that interpolates `F` on the grid of mesh `M / n`, is `L`-Lipschitz on
  `ℝ`, constant on `(-∞, -M]` and on `[M, ∞)`, and within `L * M / (2 * n)` of `F` on
  `[-M, M]`.
* `ShallowReLU.exists_approx`: for `F 0 = 0` and `η > 0` a network `ρ` of width
  `2 * max 1 ⌈M * L / (2 * η)⌉₊ + 1` with `ρ 0 = 0`, `|F - ρ| ≤ η` on `[-M, M]`, `ρ`
  `L`-Lipschitz on `ℝ` and `|ρ| ≤ M * L` on `ℝ`. `ShallowReLU.approx_width_le`: this width
  is at most `3 + M * L / η ≤ 3 * (1 + M * L / η)`. `ShallowReLU.exists_approx_width_le`:
  the statement in the form used for the Picard-type Fourier neural operator, a network
  `ρ_F` of size `H(ρ_F) ≤ C * (1 + M * L / η)` with `C = 3`.

The Lipschitz constant is an explicit `L : ℝ≥0`. The mesh `h` is only assumed nonnegative:
for `h = 0` the slopes are `0` (division by zero) and the interpolant is the constant `F a`,
so the degenerate interval `M = 0` needs no separate treatment; for `L = 0` the interpolant
of the constant function `F` is constant.

-/

open Finset
open scoped NNReal

/-- A scalar network with one hidden ReLU layer of width `K`:
`x ↦ c₀ + ∑ k, a k * max (w k * x + b k) 0`. -/
@[blueprint "def:tm-shallow-relu"
  (statement := /-- A \emph{shallow ReLU network of width $K$} (a one-dimensional ReLU network
  of size $K$) is given by inner weights $w\in\mathbb R^K$, biases $b\in\mathbb R^K$, outer
  weights $a\in\mathbb R^K$ and an output bias $c_0\in\mathbb R$. -/)]
structure ShallowReLU (K : ℕ) where
  /-- The weights of the hidden layer. -/
  w : Fin K → ℝ
  /-- The biases of the hidden layer. -/
  b : Fin K → ℝ
  /-- The weights of the output layer. -/
  a : Fin K → ℝ
  /-- The bias of the output layer. -/
  c₀ : ℝ

namespace ShallowReLU

/-- The function `x ↦ c₀ + ∑ k, a k * max (w k * x + b k) 0` of a shallow ReLU network. -/
@[blueprint "def:tm-shallow-relu-eval"
  (statement := /-- The function of a shallow ReLU network $(w,b,a,c_0)$ of width $K$ is
  \[
    \rho(x)=c_0+\sum_{k=1}^{K}a_k\max\{w_kx+b_k,0\},\qquad x\in\mathbb R .
  \]
  -/)]
def eval {K : ℕ} (N : ShallowReLU K) (x : ℝ) : ℝ :=
  N.c₀ + ∑ k, N.a k * max (N.w k * x + N.b k) 0

/-- A function of a shallow ReLU network of width `K` is the function of a network of every
width `K' ≥ K` (add hidden units with zero weights). -/
@[blueprint "lem:tm-relu-width-mono"
  (statement := /-- If $K\le K'$, every function of a shallow ReLU network of width $K$ is the
  function of a shallow ReLU network of width $K'$. -/)]
theorem exists_eval_eq_of_le {K K' : ℕ} (hK : K ≤ K') (N : ShallowReLU K) :
    ∃ N' : ShallowReLU K', N'.eval = N.eval := by
  /-- Append $K'-K$ hidden units with zero weights; they contribute $0$ to the sum. -/
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
  refine ⟨⟨Fin.append N.w 0, Fin.append N.b 0, Fin.append N.a 0, N.c₀⟩, ?_⟩
  funext x
  simp [eval, Fin.sum_univ_add]

end ShallowReLU

namespace PiecewiseAffine

/-! ### The clamp function -/

/-- The clamp of `t` to the interval `[0, h]`. -/
@[blueprint "def:tm-clamp"
  (statement := /-- For $h\ge0$ the \emph{clamp} to $[0,h]$ is
  $\operatorname{clamp}_h(t)=\max\{0,\min\{t,h\}\}$. -/)]
def clamp (h t : ℝ) : ℝ := max 0 (min t h)

section clamp

variable {h t : ℝ}

/-- The clamp vanishes on `(-∞, 0]`. -/
@[blueprint "lem:tm-clamp-of-nonpos"
  (statement := /-- $\operatorname{clamp}_h(t)=0$ for $t\le0$. -/)]
theorem clamp_of_nonpos (ht : t ≤ 0) : clamp h t = 0 := by
  simp only [clamp, max_def, min_def]; split_ifs <;> linarith

/-- The clamp is the identity on `[0, h]`. -/
@[blueprint "lem:tm-clamp-of-mem"
  (statement := /-- $\operatorname{clamp}_h(t)=t$ for $0\le t\le h$. -/)]
theorem clamp_of_mem (h0 : 0 ≤ t) (ht : t ≤ h) : clamp h t = t := by
  simp only [clamp, max_def, min_def]; split_ifs <;> linarith

/-- The clamp is the constant `h` on `[h, ∞)`. -/
@[blueprint "lem:tm-clamp-of-ge"
  (statement := /-- $\operatorname{clamp}_h(t)=h$ for $t\ge h\ge0$. -/)]
theorem clamp_of_ge (hh : 0 ≤ h) (ht : h ≤ t) : clamp h t = h := by
  simp only [clamp, max_def, min_def]; split_ifs <;> linarith

/-- The clamp is a difference of two ReLU units. -/
@[blueprint "lem:tm-clamp-relu"
  (statement := /-- For $h\ge0$ and $t\in\mathbb R$,
  $\operatorname{clamp}_h(t)=\max\{t,0\}-\max\{t-h,0\}$. -/)]
theorem clamp_eq_relu_sub (hh : 0 ≤ h) (t : ℝ) : clamp h t = max t 0 - max (t - h) 0 := by
  /-- Compare the two sides on $t\le0$, $0\le t\le h$ and $t\ge h$. -/
  simp only [clamp, max_def, min_def]; split_ifs <;> linarith

/-- The clamp is nondecreasing. -/
@[blueprint "lem:tm-clamp-mono"
  (statement := /-- $\operatorname{clamp}_h$ is nondecreasing. -/)]
theorem clamp_mono (h : ℝ) : Monotone (clamp h) :=
  fun _ _ hst => max_le_max le_rfl (min_le_min hst le_rfl)

/-- The clamp increases at most as fast as its argument. -/
@[blueprint "lem:tm-clamp-lipschitz"
  (statement := /-- For $s\le t$,
  $\operatorname{clamp}_h(t)-\operatorname{clamp}_h(s)\le t-s$. -/)]
theorem clamp_sub_clamp_le {s : ℝ} (hst : s ≤ t) : clamp h t - clamp h s ≤ t - s := by
  /-- Compare the positions of $s$ and $t$ relative to $0$ and $h$. -/
  simp only [clamp, max_def, min_def]; split_ifs <;> linarith

/-- The clamps of two adjacent intervals add up to the clamp of their union. -/
@[blueprint "lem:tm-clamp-add"
  (statement := /-- For $c,h\ge0$ and $t\in\mathbb R$,
  $\operatorname{clamp}_c(t)+\operatorname{clamp}_h(t-c)=\operatorname{clamp}_{c+h}(t)$. -/)]
theorem clamp_add_clamp {c : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h) (t : ℝ) :
    clamp c t + clamp h (t - c) = clamp (c + h) t := by
  /-- Compare the two sides on $t\le0$, $0\le t\le c$, $c\le t\le c+h$ and $t\ge c+h$. -/
  simp only [clamp, max_def, min_def]; split_ifs <;> linarith

/-- The clamps of the intervals of a uniform grid add up to the clamp of the whole
interval. -/
@[blueprint "lem:tm-clamp-sum"
  (statement := /-- For $h\ge0$, $K\in\mathbb N$ and $t\in\mathbb R$,
  \[
    \sum_{k=0}^{K-1}\operatorname{clamp}_h(t-kh)=\operatorname{clamp}_{Kh}(t).
  \]
  -/)]
theorem sum_clamp (hh : 0 ≤ h) (K : ℕ) (t : ℝ) :
    ∑ k ∈ range K, clamp h (t - k * h) = clamp (K * h) t := by
  /-- Induction on $K$ with \texttt{lem:tm-clamp-add} for $c=Kh$. -/
  induction K with
  | zero => simp [clamp]
  | succ K ih =>
    rw [sum_range_succ, ih, clamp_add_clamp (by positivity) hh]
    congr 1
    push_cast
    ring

end clamp

/-! ### Sums of clamps on a uniform grid -/

/-- The continuous piecewise affine function
`x ↦ c + ∑ k < K, s k * clamp h (x - (a + k * h))` on the uniform grid `a + k * h`: it is
`c` on `(-∞, a]`, has the slope `s k` on `[a + k * h, a + (k + 1) * h]` and is constant on
`[a + K * h, ∞)`. -/
@[blueprint "def:tm-clamp-sum"
  (statement := /-- For $c,a\in\mathbb R$, $h\ge0$, $K\in\mathbb N$ and slopes
  $s_0,\dots,s_{K-1}\in\mathbb R$, with the grid points $x_k=a+kh$,
  \[
    G(x)=c+\sum_{k=0}^{K-1}s_k\operatorname{clamp}_h(x-x_k),\qquad x\in\mathbb R .
  \]
  -/)]
def clampSum (c : ℝ) (s : ℕ → ℝ) (a h : ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  c + ∑ k ∈ range K, s k * clamp h (x - (a + k * h))

section clampSum

variable {c a h x : ℝ} {s : ℕ → ℝ} {K : ℕ}

/-- A clamp sum is the constant `c` to the left of the grid. -/
@[blueprint "lem:tm-clamp-sum-left"
  (statement := /-- With the notation of \texttt{def:tm-clamp-sum}, $G(x)=c$ for $x\le a$. -/)]
theorem clampSum_of_le (hh : 0 ≤ h) (hx : x ≤ a) : clampSum c s a h K x = c := by
  /-- Every clamp vanishes, since $x-x_k\le0$. -/
  unfold clampSum
  rw [sum_eq_zero, add_zero]
  intro k _
  have h0 : 0 ≤ (k : ℝ) * h := by positivity
  rw [clamp_of_nonpos (by linarith), mul_zero]

/-- A clamp sum is constant to the right of the grid. -/
@[blueprint "lem:tm-clamp-sum-right"
  (statement := /-- With the notation of \texttt{def:tm-clamp-sum},
  $G(x)=c+h\sum_{k<K}s_k$ for $x\ge a+Kh$. -/)]
theorem clampSum_of_ge (hh : 0 ≤ h) (hx : a + K * h ≤ x) :
    clampSum c s a h K x = c + (∑ k ∈ range K, s k) * h := by
  /-- Every clamp equals $h$, since $x-x_k\ge(K-k)h\ge h$. -/
  unfold clampSum
  rw [sum_mul]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hk' : (k : ℝ) + 1 ≤ K := by exact_mod_cast Nat.succ_le_of_lt (mem_range.1 hk)
  have h1 := mul_le_mul_of_nonneg_right hk' hh
  rw [clamp_of_ge hh (by linarith)]

/-- A clamp sum is affine with slope `s k` on the `k`-th interval of the grid. -/
@[blueprint "lem:tm-clamp-sum-mem"
  (statement := /-- With the notation of \texttt{def:tm-clamp-sum}, for $k<K$ and
  $x_k\le x\le x_{k+1}$,
  \[
    G(x)=c+h\sum_{j<k}s_j+s_k(x-x_k).
  \]
  -/)]
theorem clampSum_of_mem (hh : 0 ≤ h) {k : ℕ} (hk : k < K) (hx1 : a + k * h ≤ x)
    (hx2 : x ≤ a + (k + 1) * h) :
    clampSum c s a h K x = c + (∑ j ∈ range k, s j) * h + s k * (x - (a + k * h)) := by
  /-- The clamps with $j<k$ equal $h$, the clamp with $j=k$ equals $x-x_k$ and the clamps
  with $j>k$ vanish. -/
  unfold clampSum
  rw [← sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hk), sum_range_succ, sum_mul]
  have h1 : ∑ j ∈ range k, s j * clamp h (x - (a + j * h)) = ∑ j ∈ range k, s j * h := by
    refine sum_congr rfl fun j hj => ?_
    have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (mem_range.1 hj)
    have h1 := mul_le_mul_of_nonneg_right hj' hh
    rw [clamp_of_ge hh (by linarith)]
  have h2 : clamp h (x - (a + k * h)) = x - (a + k * h) :=
    clamp_of_mem (by linarith) (by linarith)
  have h3 : ∑ j ∈ Ico (k + 1) K, s j * clamp h (x - (a + j * h)) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hj' : (k : ℝ) + 1 ≤ j := by exact_mod_cast (mem_Ico.1 hj).1
    have h1 := mul_le_mul_of_nonneg_right hj' hh
    rw [clamp_of_nonpos (by linarith), mul_zero]
  rw [h1, h2, h3]
  ring

/-- A clamp sum depends on `x` only through its projection to `[a, a + K * h]`. -/
@[blueprint "lem:tm-clamp-sum-proj"
  (statement := /-- With the notation of \texttt{def:tm-clamp-sum},
  $G(x)=G\bigl(\max\{a,\min\{x,a+Kh\}\}\bigr)$ for all $x\in\mathbb R$: $G$ is constant on
  $(-\infty,a]$ and on $[a+Kh,\infty)$. -/)]
theorem clampSum_proj (hh : 0 ≤ h) (x : ℝ) :
    clampSum c s a h K (max a (min x (a + K * h))) = clampSum c s a h K x := by
  /-- By \texttt{lem:tm-clamp-sum-left} for $x\le a$ and \texttt{lem:tm-clamp-sum-right} for
  $x\ge a+Kh$; in between the projection is $x$. -/
  have hK : a ≤ a + K * h := by
    have h0 : 0 ≤ (K : ℝ) * h := by positivity
    linarith
  rcases le_total x a with hx | hx
  · rw [min_eq_left (hx.trans hK), max_eq_left hx, clampSum_of_le hh le_rfl,
      clampSum_of_le hh hx]
  · rcases le_total x (a + K * h) with hx' | hx'
    · rw [min_eq_left hx', max_eq_right hx]
    · rw [min_eq_right hx', max_eq_right hK, clampSum_of_ge hh le_rfl, clampSum_of_ge hh hx']

/-- A clamp sum on a uniform grid with slopes bounded by `L` is `L`-Lipschitz on `ℝ`. -/
@[blueprint "lem:tm-clamp-sum-lipschitz"
  (statement := /-- With the notation of \texttt{def:tm-clamp-sum}, if $|s_k|\le L$ for all
  $k<K$, then $|G(x)-G(y)|\le L|x-y|$ for all $x,y\in\mathbb R$. -/)]
theorem lipschitzWith_clampSum {L : ℝ≥0} (hh : 0 ≤ h) (hs : ∀ k < K, |s k| ≤ L) :
    LipschitzWith L (clampSum c s a h K) := by
  /-- Step 1. For $x\le y$ the clamps are nondecreasing
  (\texttt{lem:tm-clamp-mono}) and add up to the clamp of the whole interval
  (\texttt{lem:tm-clamp-sum}), which increases by at most $y-x$
  (\texttt{lem:tm-clamp-lipschitz}):
  \[
    |G(x)-G(y)|
    \le L\sum_{k<K}\bigl(\operatorname{clamp}_h(y-x_k)-\operatorname{clamp}_h(x-x_k)\bigr)
    =L\bigl(\operatorname{clamp}_{Kh}(y-a)-\operatorname{clamp}_{Kh}(x-a)\bigr)\le L(y-x).
  \]
  -/
  have key : ∀ x y : ℝ, x ≤ y →
      |clampSum c s a h K x - clampSum c s a h K y| ≤ L * (y - x) := by
    intro x y hxy
    have hsum : ∀ z : ℝ,
        ∑ k ∈ range K, clamp h (z - (a + k * h)) = clamp (K * h) (z - a) := by
      intro z
      rw [← sum_clamp hh]
      exact sum_congr rfl fun k _ => by rw [sub_add_eq_sub_sub]
    calc |clampSum c s a h K x - clampSum c s a h K y|
        = |∑ k ∈ range K, s k * (clamp h (x - (a + k * h)) - clamp h (y - (a + k * h)))| := by
          unfold clampSum
          rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
          simp only [mul_sub]
      _ ≤ ∑ k ∈ range K,
            |s k * (clamp h (x - (a + k * h)) - clamp h (y - (a + k * h)))| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range K, L * (clamp h (y - (a + k * h)) - clamp h (x - (a + k * h))) := by
          refine sum_le_sum fun k hk => ?_
          have hmono : clamp h (x - (a + k * h)) ≤ clamp h (y - (a + k * h)) :=
            clamp_mono h (by linarith)
          rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hmono)]
          exact mul_le_mul_of_nonneg_right (hs k (mem_range.1 hk)) (sub_nonneg.2 hmono)
      _ = L * (clamp (K * h) (y - a) - clamp (K * h) (x - a)) := by
          rw [← mul_sum, sum_sub_distrib, hsum, hsum]
      _ ≤ L * (y - x) := by
          have h1 := clamp_sub_clamp_le (h := K * h) (sub_le_sub_right hxy a)
          exact mul_le_mul_of_nonneg_left (by linarith) L.coe_nonneg
  /-- Step 2. The general case follows by symmetry in $x$ and $y$. -/
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hxy
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy)]
    exact key x y hxy
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
    exact key y x hxy

end clampSum

end PiecewiseAffine

namespace ShallowReLU

open PiecewiseAffine

/-- The shallow ReLU network of width `K + 1` of a clamp sum on a uniform grid: the `k`-th
hidden unit is `max (x - (a + k * h)) 0` and its outer weight is the change of slope
`s k - s (k - 1)` at the grid point `a + k * h` (with `s (-1) = s K = 0`). -/
@[blueprint "def:tm-relu-of-clamp-sum"
  (statement := /-- With the notation of \texttt{def:tm-clamp-sum}, the network of width $K+1$
  with the hidden units $\max\{x-x_k,0\}$, $k=0,\dots,K$, the outer weights
  $a_k=s_k-s_{k-1}$ (where $s_{-1}=s_K=0$) and the output bias $c$. -/)]
def ofClampSum (c : ℝ) (s : ℕ → ℝ) (a h : ℝ) (K : ℕ) : ShallowReLU (K + 1) where
  w := fun _ => 1
  b := fun k => -(a + k * h)
  a := fun k => (if (k : ℕ) < K then s k else 0) - (if (k : ℕ) = 0 then 0 else s (k - 1))
  c₀ := c

/-- The network `ShallowReLU.ofClampSum` computes the clamp sum. -/
@[blueprint "lem:tm-relu-clamp-sum"
  (statement := /-- For $h\ge0$ the function of the network of \texttt{def:tm-relu-of-clamp-sum}
  is the clamp sum $G$ of \texttt{def:tm-clamp-sum}:
  \[
    c+\sum_{k=0}^{K}(s_k-s_{k-1})\max\{x-x_k,0\}
    =c+\sum_{k=0}^{K-1}s_k\operatorname{clamp}_h(x-x_k).
  \]
  -/)]
theorem eval_ofClampSum (c : ℝ) (s : ℕ → ℝ) (a : ℝ) {h : ℝ} (hh : 0 ≤ h) (K : ℕ) (x : ℝ) :
    (ofClampSum c s a h K).eval x = clampSum c s a h K x := by
  /-- Write $r_k=\max\{x-x_k,0\}$. Summation by parts gives
  $\sum_{k\le K}(s_k-s_{k-1})r_k=\sum_{k<K}s_k(r_k-r_{k+1})$, and
  $r_k-r_{k+1}=\operatorname{clamp}_h(x-x_k)$ by \texttt{lem:tm-clamp-relu}, since
  $x-x_{k+1}=(x-x_k)-h$. -/
  have hfin := Fin.sum_univ_eq_sum_range
    (fun k : ℕ => ((if k < K then s k else 0) - (if k = 0 then 0 else s (k - 1))) *
      max (1 * x + -(a + k * h)) 0) (K + 1)
  have h1 : ∑ k ∈ range (K + 1), (if k < K then s k else 0) * max (1 * x + -(a + k * h)) 0 =
      ∑ k ∈ range K, s k * max (x - (a + k * h)) 0 := by
    rw [sum_range_succ, ite_eq_right (lt_irrefl K), zero_mul, add_zero]
    refine sum_congr rfl fun k hk => ?_
    rw [ite_eq_left (mem_range.1 hk), one_mul, sub_eq_add_neg]
  have h2 : ∑ k ∈ range (K + 1),
      (if k = 0 then 0 else s (k - 1)) * max (1 * x + -(a + k * h)) 0 =
      ∑ k ∈ range K, s k * max (x - (a + k * h) - h) 0 := by
    rw [sum_range_succ', ite_eq_left rfl, zero_mul, add_zero]
    refine sum_congr rfl fun k _ => ?_
    rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
    congr 2
    push_cast
    ring
  unfold eval clampSum
  change c + ∑ k : Fin (K + 1), ((if (k : ℕ) < K then s k else 0) -
    (if (k : ℕ) = 0 then 0 else s (k - 1))) * max (1 * x + -(a + k * h)) 0 = _
  rw [hfin]
  simp only [sub_mul, sum_sub_distrib]
  rw [h1, h2, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [clamp_eq_relu_sub hh, mul_sub]

end ShallowReLU

namespace PiecewiseAffine

/-! ### The piecewise affine interpolant on a uniform grid -/

/-- The secant slope of `F` on the `k`-th interval `[a + k * h, a + (k + 1) * h]` of the
uniform grid (`0` if `h = 0`). -/
@[blueprint "def:tm-grid-slope"
  (statement := /-- For $F:\mathbb R\to\mathbb R$ and the grid points $x_k=a+kh$, the secant
  slopes are $s_k=(F(x_{k+1})-F(x_k))/h$ (and $s_k=0$ if $h=0$). -/)]
noncomputable def gridSlope (F : ℝ → ℝ) (a h : ℝ) (k : ℕ) : ℝ :=
  (F (a + (k + 1) * h) - F (a + k * h)) / h

/-- The continuous piecewise affine interpolant of `F` at the grid points `a + k * h`,
`k ≤ K`, extended by the constants `F a` on `(-∞, a]` and `F (a + K * h)` on
`[a + K * h, ∞)`. -/
@[blueprint "def:tm-grid-interp"
  (statement := /-- The \emph{piecewise affine interpolant} of $F$ on the uniform grid
  $x_k=a+kh$, $k=0,\dots,K$, is the clamp sum (\texttt{def:tm-clamp-sum}) with $c=F(a)$ and
  the secant slopes $s_k$ of \texttt{def:tm-grid-slope}:
  \[
    G_F(x)=F(a)+\sum_{k=0}^{K-1}s_k\operatorname{clamp}_h(x-x_k).
  \]
  -/)]
noncomputable def gridInterp (F : ℝ → ℝ) (a h : ℝ) (K : ℕ) : ℝ → ℝ :=
  clampSum (F a) (gridSlope F a h) a h K

section gridInterp

variable {F : ℝ → ℝ} {a h x : ℝ} {K : ℕ}

/-- The secant slope times the mesh is the increment of `F` (also for `h = 0`). -/
@[blueprint "lem:tm-grid-slope-mul"
  (statement := /-- $s_kh=F(x_{k+1})-F(x_k)$ for the secant slopes of
  \texttt{def:tm-grid-slope}, also if $h=0$. -/)]
theorem gridSlope_mul (F : ℝ → ℝ) (a h : ℝ) (k : ℕ) :
    gridSlope F a h k * h = F (a + (k + 1) * h) - F (a + k * h) := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · rw [gridSlope, div_mul_cancel₀ _ hh]

/-- The secant slopes telescope. -/
@[blueprint "lem:tm-grid-slope-sum"
  (statement := /-- $h\sum_{j<k}s_j=F(x_k)-F(a)$ for the secant slopes of
  \texttt{def:tm-grid-slope}. -/)]
theorem sum_gridSlope_mul (F : ℝ → ℝ) (a h : ℝ) (k : ℕ) :
    (∑ j ∈ range k, gridSlope F a h j) * h = F (a + k * h) - F a := by
  /-- A telescoping sum, by \texttt{lem:tm-grid-slope-mul}. -/
  rw [sum_mul]
  simp only [gridSlope_mul]
  have h1 := sum_range_sub (fun j : ℕ => F (a + j * h)) k
  simpa using h1

/-- The interpolant is the constant `F a` to the left of the grid. -/
@[blueprint "lem:tm-relu-interp-left"
  (statement := /-- $G_F(x)=F(a)$ for $x\le a$. -/)]
theorem gridInterp_of_le (hh : 0 ≤ h) (hx : x ≤ a) : gridInterp F a h K x = F a :=
  clampSum_of_le hh hx

/-- The interpolant is the constant `F (a + K * h)` to the right of the grid. -/
@[blueprint "lem:tm-relu-interp-right"
  (statement := /-- $G_F(x)=F(a+Kh)$ for $x\ge a+Kh$. -/)]
theorem gridInterp_of_ge (hh : 0 ≤ h) (hx : a + K * h ≤ x) :
    gridInterp F a h K x = F (a + K * h) := by
  /-- By \texttt{lem:tm-clamp-sum-right} and the telescoping sum
  \texttt{lem:tm-grid-slope-sum}. -/
  rw [gridInterp, clampSum_of_ge hh hx, sum_gridSlope_mul]
  ring

/-- On the `k`-th interval the interpolant is the secant of `F`. -/
@[blueprint "lem:tm-relu-interp-mem"
  (statement := /-- For $k<K$ and $x_k\le x\le x_{k+1}$,
  $G_F(x)=F(x_k)+s_k(x-x_k)$. -/)]
theorem gridInterp_of_mem (hh : 0 ≤ h) {k : ℕ} (hk : k < K) (hx1 : a + k * h ≤ x)
    (hx2 : x ≤ a + (k + 1) * h) :
    gridInterp F a h K x = F (a + k * h) + gridSlope F a h k * (x - (a + k * h)) := by
  /-- By \texttt{lem:tm-clamp-sum-mem} and the telescoping sum
  \texttt{lem:tm-grid-slope-sum}. -/
  rw [gridInterp, clampSum_of_mem hh hk hx1 hx2, sum_gridSlope_mul]
  ring

/-- The interpolant agrees with `F` at the grid points. -/
@[blueprint "lem:tm-relu-interp-grid"
  (statement := /-- $G_F(x_j)=F(x_j)$ for $j=0,\dots,K$. -/)]
theorem gridInterp_grid (hh : 0 ≤ h) {j : ℕ} (hj : j ≤ K) :
    gridInterp F a h K (a + j * h) = F (a + j * h) := by
  /-- For $j=K$ by \texttt{lem:tm-relu-interp-right}, for $j<K$ by
  \texttt{lem:tm-relu-interp-mem} at the left end point of the $j$-th interval. -/
  rcases hj.eq_or_lt with rfl | hj
  · exact gridInterp_of_ge hh le_rfl
  · rw [gridInterp_of_mem hh hj le_rfl (by linarith), sub_self, mul_zero, add_zero]

/-- The interpolant depends on `x` only through its projection to `[a, a + K * h]`. -/
@[blueprint "lem:tm-relu-interp-proj"
  (statement := /-- $G_F(x)=G_F\bigl(\max\{a,\min\{x,a+Kh\}\}\bigr)$ for all
  $x\in\mathbb R$. -/)]
theorem gridInterp_proj (hh : 0 ≤ h) (x : ℝ) :
    gridInterp F a h K (max a (min x (a + K * h))) = gridInterp F a h K x :=
  clampSum_proj hh x

/-- The secant slopes of an `L`-Lipschitz function are bounded by `L`. -/
@[blueprint "lem:tm-grid-slope-le"
  (statement := /-- If $F$ is $L$-Lipschitz on $[a,a+Kh]$, then $|s_k|\le L$ for $k<K$. -/)]
theorem abs_gridSlope_le {L : ℝ≥0} (hh : 0 ≤ h)
    (hF : LipschitzOnWith L F (Set.Icc a (a + K * h))) {k : ℕ} (hk : k < K) :
    |gridSlope F a h k| ≤ L := by
  /-- $|F(x_{k+1})-F(x_k)|\le L(x_{k+1}-x_k)=Lh$, both points being in $[a,a+Kh]$; for
  $h=0$ the slope is $0$. -/
  rcases hh.eq_or_lt with rfl | hpos
  · simp [gridSlope]
  · have hk' : (k : ℝ) + 1 ≤ K := by exact_mod_cast Nat.succ_le_of_lt hk
    have h1 := mul_le_mul_of_nonneg_right hk' hh
    have h0 : 0 ≤ (k : ℝ) * h := by positivity
    have hm1 : a + (k + 1) * h ∈ Set.Icc a (a + K * h) := ⟨by linarith, by linarith⟩
    have hm2 : a + k * h ∈ Set.Icc a (a + K * h) := ⟨by linarith, by linarith⟩
    have h2 := hF.dist_le_mul _ hm1 _ hm2
    have e : a + (k + 1) * h - (a + k * h) = h := by ring
    rw [Real.dist_eq, Real.dist_eq, e, abs_of_pos hpos] at h2
    rw [gridSlope, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact h2

/-- The interpolant of an `L`-Lipschitz function is `L`-Lipschitz on `ℝ`. -/
@[blueprint "lem:tm-relu-interp-lipschitz"
  (statement := /-- If $F$ is $L$-Lipschitz on $[a,a+Kh]$, then $G_F$ is $L$-Lipschitz on
  $\mathbb R$. -/)]
theorem lipschitzWith_gridInterp {L : ℝ≥0} (hh : 0 ≤ h)
    (hF : LipschitzOnWith L F (Set.Icc a (a + K * h))) :
    LipschitzWith L (gridInterp F a h K) :=
  lipschitzWith_clampSum hh fun _ hk => abs_gridSlope_le hh hF hk

/-- The interpolant of an `L`-Lipschitz function on a grid of mesh `h` is within `L * h / 2`
of the function. -/
@[blueprint "lem:tm-relu-interp-error"
  (statement := /-- If $F$ is $L$-Lipschitz on $[a,a+Kh]$, then
  \[
    |F(x)-G_F(x)|\le\frac{Lh}{2}\qquad\text{for }a\le x\le a+Kh .
  \]
  -/)]
theorem abs_sub_gridInterp_le {L : ℝ≥0} (hh : 0 ≤ h)
    (hF : LipschitzOnWith L F (Set.Icc a (a + K * h))) (hx : x ∈ Set.Icc a (a + K * h)) :
    |F x - gridInterp F a h K x| ≤ L * h / 2 := by
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  /-- Step 1. If $h=0$ then $x=a$, a grid point. -/
  rcases hh.eq_or_lt with rfl | hpos
  · have hxa : x = a := le_antisymm (by simpa using hx.2) hx.1
    rw [hxa, gridInterp_of_le le_rfl le_rfl]
    simp
  /-- Step 2. Let $h>0$ and $k=\lfloor(x-a)/h\rfloor$, so that $x_k\le x<x_{k+1}$. If
  $k\ge K$ then $x=a+Kh$, a grid point. -/
  have hk1 : ((⌊(x - a) / h⌋₊ : ℕ) : ℝ) ≤ (x - a) / h :=
    Nat.floor_le (div_nonneg (sub_nonneg.2 hx.1) hh)
  have hk2 : (x - a) / h < (⌊(x - a) / h⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
  generalize ⌊(x - a) / h⌋₊ = k at hk1 hk2
  rw [le_div_iff₀ hpos] at hk1
  rw [div_lt_iff₀ hpos] at hk2
  rcases lt_or_ge k K with hk | hk
  swap
  · have hK : (K : ℝ) * h ≤ k * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh
    have hxK : x = a + K * h := le_antisymm hx.2 (by linarith)
    rw [hxK, gridInterp_of_ge hh le_rfl, sub_self, abs_zero]
    positivity
  /-- Step 3. Let $k<K$ and $x=x_k+\theta h$ with $0\le\theta\le1$. Then
  $G_F(x)=(1-\theta)F(x_k)+\theta F(x_{k+1})$ (\texttt{lem:tm-relu-interp-mem}), so
  \[
    |F(x)-G_F(x)|\le(1-\theta)|F(x)-F(x_k)|+\theta|F(x)-F(x_{k+1})|
    \le2\theta(1-\theta)Lh\le\frac{Lh}{2}.
  \]
  -/
  have hx1 : a + k * h ≤ x := by linarith
  have hx2 : x ≤ a + (k + 1) * h := by linarith
  have hk' : (k : ℝ) + 1 ≤ K := by exact_mod_cast Nat.succ_le_of_lt hk
  have hKh := mul_le_mul_of_nonneg_right hk' hh
  have h0 : 0 ≤ (k : ℝ) * h := by positivity
  have hm1 : a + k * h ∈ Set.Icc a (a + K * h) := ⟨by linarith, by linarith⟩
  have hm2 : a + (k + 1) * h ∈ Set.Icc a (a + K * h) := ⟨by linarith, by linarith⟩
  have hu := hF.dist_le_mul x hx _ hm1
  have hv := hF.dist_le_mul x hx _ hm2
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hx1)] at hu
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 hx2)] at hv
  rw [gridInterp_of_mem hh hk hx1 hx2]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (x - (a + k * h)) / h := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; exact div_nonneg (sub_nonneg.2 hx1) hh
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hpos]; linarith
  have hxθ : x - (a + k * h) = θ * h := by rw [hθ, div_mul_cancel₀ _ hpos.ne']
  have hxθ' : a + (k + 1) * h - x = (1 - θ) * h := by linarith
  have e : F x - (F (a + k * h) + gridSlope F a h k * (x - (a + k * h))) =
      (1 - θ) * (F x - F (a + k * h)) + θ * (F x - F (a + (k + 1) * h)) := by
    rw [hxθ, mul_comm θ h, ← mul_assoc, gridSlope_mul]
    ring
  rw [hxθ] at hu
  rw [hxθ'] at hv
  rw [e]
  calc |(1 - θ) * (F x - F (a + k * h)) + θ * (F x - F (a + (k + 1) * h))|
      ≤ (1 - θ) * |F x - F (a + k * h)| + θ * |F x - F (a + (k + 1) * h)| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hθ0, abs_of_nonneg (sub_nonneg.2 hθ1)]
    _ ≤ (1 - θ) * (L * (θ * h)) + θ * (L * ((1 - θ) * h)) :=
        add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.2 hθ1))
          (mul_le_mul_of_nonneg_left hv hθ0)
    _ ≤ L * h / 2 := by
        nlinarith [mul_nonneg (mul_nonneg hL hh) (sq_nonneg (2 * θ - 1))]

end gridInterp

end PiecewiseAffine

namespace ShallowReLU

open PiecewiseAffine

/-- The shallow ReLU network of width `K + 1` of the piecewise affine interpolant of `F` at
the grid points `a + k * h`, `k ≤ K`. -/
@[blueprint "def:tm-relu-interp"
  (statement := /-- The \emph{interpolation network} of $F$ on the uniform grid $x_k=a+kh$,
  $k=0,\dots,K$, is the network of \texttt{def:tm-relu-of-clamp-sum} for $c=F(a)$ and the
  secant slopes $s_k$ of $F$; its width is $K+1$, the number of grid points. -/)]
noncomputable def interp (F : ℝ → ℝ) (a h : ℝ) (K : ℕ) : ShallowReLU (K + 1) :=
  ofClampSum (F a) (gridSlope F a h) a h K

/-- The interpolation network computes the piecewise affine interpolant. -/
@[blueprint "lem:tm-relu-interp-eval"
  (statement := /-- For $h\ge0$ the function of the interpolation network of
  \texttt{def:tm-relu-interp} is the piecewise affine interpolant $G_F$ of
  \texttt{def:tm-grid-interp}. -/)]
theorem eval_interp (F : ℝ → ℝ) (a : ℝ) {h : ℝ} (hh : 0 ≤ h) (K : ℕ) :
    (interp F a h K).eval = gridInterp F a h K :=
  funext fun x => eval_ofClampSum (F a) (gridSlope F a h) a hh K x

/-- Interpolation of a Lipschitz function on `[-M, M]` by a shallow ReLU network of width
`2 * n + 1` on the uniform grid of mesh `M / n`. -/
@[blueprint "lem:tm-relu-interp"
  (statement := /-- Let $M\ge0$, $L\ge0$, $n\ge1$ and let $F$ be $L$-Lipschitz on $[-M,M]$.
  There is a shallow ReLU network $\rho$ of width $2n+1$ such that, with $h=M/n$:
  \begin{enumerate}
  \item $\rho(-M+jh)=F(-M+jh)$ for $j=0,\dots,2n$, in particular $\rho(0)=F(0)$;
  \item $|F(x)-\rho(x)|\le LM/(2n)$ for $|x|\le M$;
  \item $\rho$ is $L$-Lipschitz on $\mathbb R$;
  \item $\rho(x)=\rho\bigl(\max\{-M,\min\{x,M\}\}\bigr)$ for all $x\in\mathbb R$, that is,
    $\rho$ is constant on $(-\infty,-M]$ and on $[M,\infty)$.
  \end{enumerate}
  -/)]
theorem exists_interp {M : ℝ} {L : ℝ≥0} {F : ℝ → ℝ} (hM : 0 ≤ M) {n : ℕ} (hn : n ≠ 0)
    (hF : LipschitzOnWith L F (Set.Icc (-M) M)) :
    ∃ N : ShallowReLU (2 * n + 1),
      (∀ j : ℕ, j ≤ 2 * n → N.eval (-M + j * (M / n)) = F (-M + j * (M / n))) ∧
      N.eval 0 = F 0 ∧
      (∀ x ∈ Set.Icc (-M) M, |F x - N.eval x| ≤ L * M / (2 * n)) ∧
      LipschitzWith L N.eval ∧
      ∀ x, N.eval x = N.eval (max (-M) (min x M)) := by
  /-- Take the interpolation network (\texttt{def:tm-relu-interp}) for $a=-M$, $h=M/n$ and
  $K=2n$, so that $a+Kh=M$ and $0=a+nh$ is a grid point. The claims are
  \texttt{lem:tm-relu-interp-grid}, \texttt{lem:tm-relu-interp-error},
  \texttt{lem:tm-relu-interp-lipschitz} and \texttt{lem:tm-relu-interp-proj}. -/
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hh : 0 ≤ M / n := div_nonneg hM hn'.le
  have hb : -M + ((2 * n : ℕ) : ℝ) * (M / n) = M := by
    push_cast
    field_simp
    ring
  have hF' : LipschitzOnWith L F (Set.Icc (-M) (-M + ((2 * n : ℕ) : ℝ) * (M / n))) := by
    rwa [hb]
  refine ⟨interp F (-M) (M / n) (2 * n), ?_, ?_, ?_, ?_, ?_⟩ <;> rw [eval_interp F (-M) hh]
  · intro j hj
    exact gridInterp_grid hh hj
  · have h1 := gridInterp_grid (F := F) (a := -M) hh (show n ≤ 2 * n by omega)
    have e : -M + (n : ℝ) * (M / n) = 0 := by
      field_simp
      ring
    rwa [e] at h1
  · intro x hx
    have h1 := abs_sub_gridInterp_le hh hF' (x := x) (by rwa [hb])
    calc |F x - gridInterp F (-M) (M / n) (2 * n) x| ≤ L * (M / n) / 2 := h1
      _ = L * M / (2 * n) := by
        field_simp
  · exact lipschitzWith_gridInterp hh hF'
  · intro x
    have h1 := gridInterp_proj (F := F) (a := -M) (K := 2 * n) hh x
    rw [hb] at h1
    exact h1.symm

/-- Approximation of a Lipschitz function on `[-M, M]` vanishing at `0` by a shallow ReLU
network within `η`, of width `2 * max 1 ⌈M * L / (2 * η)⌉₊ + 1`. -/
@[blueprint "lem:tm-relu-interp-approx"
  (statement := /-- Let $M\ge0$, $L\ge0$, $\eta>0$ and let $F$ be $L$-Lipschitz on $[-M,M]$
  with $F(0)=0$. Put $n=\max\{1,\lceil ML/(2\eta)\rceil\}$ and $h=M/n$. There is a shallow
  ReLU network $\rho_F$ of width $2n+1$ such that
  \begin{enumerate}
  \item $\rho_F(0)=0$;
  \item $|F(x)-\rho_F(x)|\le\eta$ for $|x|\le M$;
  \item $\rho_F$ is $L$-Lipschitz on $\mathbb R$;
  \item $|\rho_F(x)|\le ML$ for all $x\in\mathbb R$;
  \item $\rho_F(x)=\rho_F\bigl(\max\{-M,\min\{x,M\}\}\bigr)$ for all $x\in\mathbb R$;
  \item $\rho_F(-M+jh)=F(-M+jh)$ for $j=0,\dots,2n$.
  \end{enumerate}
  -/)]
theorem exists_approx {M η : ℝ} {L : ℝ≥0} {F : ℝ → ℝ} (hM : 0 ≤ M) (hη : 0 < η)
    (hF0 : F 0 = 0) (hF : LipschitzOnWith L F (Set.Icc (-M) M)) :
    ∃ N : ShallowReLU (2 * max 1 ⌈M * L / (2 * η)⌉₊ + 1),
      N.eval 0 = 0 ∧
      (∀ x ∈ Set.Icc (-M) M, |F x - N.eval x| ≤ η) ∧
      LipschitzWith L N.eval ∧
      (∀ x, |N.eval x| ≤ M * L) ∧
      (∀ x, N.eval x = N.eval (max (-M) (min x M))) ∧
      ∀ j : ℕ, j ≤ 2 * max 1 ⌈M * L / (2 * η)⌉₊ →
        N.eval (-M + j * (M / (max 1 ⌈M * L / (2 * η)⌉₊ : ℕ))) =
          F (-M + j * (M / (max 1 ⌈M * L / (2 * η)⌉₊ : ℕ))) := by
  /-- Step 1. Apply \texttt{lem:tm-relu-interp} with $n=\max\{1,\lceil ML/(2\eta)\rceil\}$:
  $\rho_F(0)=F(0)=0$, and the error is at most $LM/(2n)\le\eta$ since $n\ge ML/(2\eta)$. -/
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = max 1 ⌈M * L / (2 * η)⌉₊ := ⟨_, rfl⟩
  rw [← hn]
  have hn1 : 1 ≤ n := hn ▸ le_max_left _ _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hceil : M * L / (2 * η) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn ▸ le_max_right _ _)
  obtain ⟨N, hgrid, h0, herr, hlip, hproj⟩ := exists_interp hM (Nat.one_le_iff_ne_zero.1 hn1) hF
  have hN0 : N.eval 0 = 0 := h0.trans hF0
  refine ⟨N, hN0, ?_, hlip, ?_, hproj, hgrid⟩
  · intro x hx
    refine (herr x hx).trans ?_
    rw [div_le_iff₀ (by positivity)] at hceil ⊢
    linarith
  /-- Step 2. For $|y|\le M$, $|\rho_F(y)|=|\rho_F(y)-\rho_F(0)|\le L|y|\le LM$; for
  general $x$ apply this to the projection $y=\max\{-M,\min\{x,M\}\}$ of $x$. -/
  · intro x
    have hy1 : -M ≤ max (-M) (min x M) := le_max_left _ _
    have hy2 : max (-M) (min x M) ≤ M := max_le (by linarith) (min_le_right _ _)
    have h1 := hlip.dist_le_mul (max (-M) (min x M)) 0
    rw [hN0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at h1
    rw [hproj x]
    calc |N.eval (max (-M) (min x M))| ≤ L * |max (-M) (min x M)| := h1
      _ ≤ L * M := mul_le_mul_of_nonneg_left (abs_le.2 ⟨hy1, hy2⟩) hL
      _ = M * L := mul_comm _ _

/-- The width of the network of `ShallowReLU.exists_approx` is at most
`3 + M * L / η ≤ 3 * (1 + M * L / η)`. -/
@[blueprint "lem:tm-relu-interp-width"
  (statement := /-- For $M,L\ge0$ and $\eta>0$,
  \[
    2\max\{1,\lceil ML/(2\eta)\rceil\}+1\le3+\frac{ML}{\eta}\le3\Bigl(1+\frac{ML}{\eta}\Bigr).
  \]
  -/)]
theorem approx_width_le {M η L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hη : 0 < η) :
    ((2 * max 1 ⌈M * L / (2 * η)⌉₊ + 1 : ℕ) : ℝ) ≤ 3 + M * L / η ∧
      3 + M * L / η ≤ 3 * (1 + M * L / η) := by
  /-- $\lceil t\rceil<t+1$ for $t=ML/(2\eta)\ge0$, so the maximum is at most $t+1$. -/
  have ht : 0 ≤ M * L / (2 * η) := by positivity
  have h1 : ((max 1 ⌈M * L / (2 * η)⌉₊ : ℕ) : ℝ) ≤ M * L / (2 * η) + 1 := by
    rcases max_cases 1 ⌈M * L / (2 * η)⌉₊ with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; push_cast; linarith
    · rw [h]; exact (Nat.ceil_lt_add_one ht).le
  have e : M * L / η = 2 * (M * L / (2 * η)) := by
    field_simp
  have h2 : 0 ≤ M * L / η := by positivity
  refine ⟨?_, by linarith⟩
  push_cast at h1 ⊢
  rw [e]
  linarith

/-- **Approximation of a one-dimensional Lipschitz function by a ReLU network**, in the form
of the paper: a network of width at most `3 * (1 + M * L / η)`. -/
@[blueprint "lem:tm-relu-interp-paper"
  (statement := /-- Let $M\ge0$, $L\ge0$, $\eta>0$ and let $F:[-M,M]\to\mathbb R$ be
  $L$-Lipschitz with $F(0)=0$. There is a one-dimensional ReLU network $\rho_F$ with one
  hidden layer of width $H(\rho_F)$ such that
  \[
    \|F-\rho_F\|_{L^\infty([-M,M])}\le\eta,\quad\rho_F(0)=0,\quad
    {\rm Lip}_{\mathbb R}(\rho_F)\le L,\quad\|\rho_F\|_{L^\infty(\mathbb R)}\le ML,\quad
    H(\rho_F)\le3(1+ML\eta^{-1}).
  \]
  \emph{Formalization.} The paper does not define the size $H(\rho)$ and cites the bound with
  an unspecified universal constant $C$; here the size is the width of the hidden layer and
  $C=3$. The Lipschitz bound holds on $\mathbb R$, not only on $[-M,M]$, and $\eta<1$ is not
  needed. -/)]
theorem exists_approx_width_le {M η : ℝ} {L : ℝ≥0} {F : ℝ → ℝ} (hM : 0 ≤ M) (hη : 0 < η)
    (hF0 : F 0 = 0) (hF : LipschitzOnWith L F (Set.Icc (-M) M)) :
    ∃ (K : ℕ) (N : ShallowReLU K),
      (K : ℝ) ≤ 3 * (1 + M * L / η) ∧
      N.eval 0 = 0 ∧
      (∀ x ∈ Set.Icc (-M) M, |F x - N.eval x| ≤ η) ∧
      LipschitzWith L N.eval ∧
      (∀ x, |N.eval x| ≤ M * L) ∧
      ∀ x, N.eval x = N.eval (max (-M) (min x M)) := by
  /-- The network of \texttt{lem:tm-relu-interp-approx}, with the width bound
  \texttt{lem:tm-relu-interp-width}. -/
  obtain ⟨N, h0, herr, hlip, hbdd, hproj, -⟩ := exists_approx hM hη hF0 hF
  have hw := approx_width_le hM L.coe_nonneg hη
  exact ⟨_, N, hw.1.trans hw.2, h0, herr, hlip, hbdd, hproj⟩

end ShallowReLU
