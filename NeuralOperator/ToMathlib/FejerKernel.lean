import Mathlib
import Architect
import NeuralOperator.ToMathlib.TorusHeatKernel

/-!
# The tensor-product Fejér cutoff on `C(𝕋^d)` for the unit torus

General material (a candidate for Mathlib, which has no Fejér kernel) on the tensor-product
Fejér mean on the space `C(UnitAddTorus ι, ℝ)` of real continuous functions on the unit torus
`(ℝ / ℤ)^ι`, with the sup norm. It imports Mathlib and the heat-semigroup module (for the real
characters `mFourierRe`, `mFourierIm` and for the commutation with the heat semigroup).

## Normalization

The paper works on `ℝ^d / (2πℤ)^d` with the characters `e_ξ(x) = (2π)^{-d/2} e^{i ξ·x}`,
`ξ ∈ ℤ^d`, and defines the Fejér operator (`Fejer_proj`) by
`P_N f = ∑_{ξ ∈ Λ_N} 𝔪_N(ξ) f̂(ξ) e_ξ`, `𝔪_N(ξ) = ∏_r (1 - |ξ_r| / (N + 1))_+`,
`Λ_N = {ξ : |ξ_r| ≤ N}`. In the coordinates `y = x / (2π)` of the unit torus the character
`e_ξ` is a constant multiple of `mFourier ξ (y) = e^{2πi ξ·y}`, and `f̂(ξ) e_ξ` does not depend
on the normalization of the characters, so `P_N` is the same Fourier multiplier `𝔪_N(ξ)` on the
characters `mFourier ξ`. It is the Cesàro mean of the rectangular partial sums
`S_n f = ∑_{|ξ_r| ≤ n} f̂(ξ) e_ξ` in each variable (`n = 0, …, N`): with this indexing the
multiplier is `(1 - |k| / (N + 1))_+` and the frequencies `|k| ≤ N` are kept (the convention of
the paper; other texts write `1 - |k| / N` for the mean of `S_0, …, S_{N-1}`).

## Encoding

* `fejerMultiplier N ξ = ∏ i, max (1 - |ξ i| / (N + 1)) 0` is the symbol `𝔪_N(ξ)`;
  `fejerBox ι N` is the finite set `Λ_N` of frequencies with `|ξ i| ≤ N` for all `i`; the
  symbol vanishes exactly outside `Λ_N` (`fejerMultiplier_eq_zero_iff`).
* `integralMulCLM g` is the continuous linear functional `f ↦ ∫ f g` on `C(UnitAddTorus ι, ℝ)`
  (the pairing with a continuous function `g`).
* `fejerCutoff ι N : C(UnitAddTorus ι, ℝ) →L[ℝ] C(UnitAddTorus ι, ℝ)` is `P_N`, defined as the
  finite-rank operator
  `P_N f = ∑_{ξ ∈ Λ_N} 𝔪_N(ξ) (⟨f, c_ξ⟩ c_ξ + ⟨f, s_ξ⟩ s_ξ)`, with the real characters
  `c_ξ = mFourierRe ξ = cos(2π ξ·x)`, `s_ξ = mFourierIm ξ = sin(2π ξ·x)` and
  `⟨f, g⟩ = ∫ f g`. This is the real form of the paper's sum: for real `f`,
  `Re (f̂(ξ) e_ξ) = ⟨f, c_ξ⟩ c_ξ + ⟨f, s_ξ⟩ s_ξ`, and the imaginary parts cancel in the sum over
  the symmetric set `Λ_N` because `𝔪_N` is even (`coe_fejerCutoff_apply` is the complex form).
  **The definition has no junk branch**: it is a finite sum of rank-one bounded operators.
* `circleFejerKernel N x = ∑_{|k| ≤ N} (1 - |k| / (N + 1)) cos(2π k x)` is the Fejér kernel on
  `ℝ / ℤ`; it equals `(N + 1)⁻¹ |∑_{j=0}^{N} e^{2πi j x}|²`, hence it is nonnegative.
  `fejerKernel N x = ∏ i, circleFejerKernel N (x i)` is the tensor-product kernel, and
  `P_N f = K_N * f` (`fejerCutoff_apply_eq_integral`).
* The measure on the torus is the Haar probability measure, as in the heat-semigroup module;
  the four local instances are repeated here.

## Main statements

* symbol: `fejerMultiplier_nonneg`, `fejerMultiplier_le_one`, `fejerMultiplier_eq_zero_iff`,
  `tendsto_fejerMultiplier` (`𝔪_N(ξ) → 1` as `N → ∞`);
* kernel: `circleFejerKernel_eq_normSq`, `circleFejerKernel_nonneg`,
  `integral_circleFejerKernel`, `fejerKernel_nonneg`, `integral_fejerKernel_sub`,
  `fejerKernel_eq_sum`;
* operator: `fejerCutoff_apply`, `fejerCutoff_apply_eq_integral` (convolution form),
  `norm_fejerCutoff_le` (`‖P_N‖ ≤ 1`: positive kernel of mass one), `fejerCutoff_mFourierRe`,
  `fejerCutoff_mFourierIm`, `mFourierCoeff_fejerCutoff`, `coe_fejerCutoff_apply` (multiplier
  form, finitely many nonzero multipliers), `fejerCutoff_nonneg`, `fejerCutoff_const`;
* convergence: `tendsto_fejerCutoff_apply` (`P_N f → f` uniformly for every continuous `f`),
  `eventually_forall_norm_fejerCutoff_sub_le`, `tendstoUniformlyOn_fejerCutoff` (uniformly on
  compact sets of functions), from the general
  `ContinuousLinearMap.eventually_forall_norm_sub_le_of_isCompact`;
* heat semigroup: `fejerCutoff_comp_heatSemigroup` (commutation),
  `fejerCutoff_heatSemigroup_mFourierRe`, `fejerCutoff_heatSemigroup_mFourierIm`.
-/

open MeasureTheory Set Filter
open scoped NNReal Topology

noncomputable section

/-- In this file the measure on `ℝ / ℤ` is normalised to have total mass 1, as in
`Mathlib.Analysis.Fourier.AddCircleMulti`. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The measure on `ℝ / ℤ` is a Haar measure. -/
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- The measure on `ℝ / ℤ` is a probability measure. -/
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The measure on `ℝ / ℤ` is invariant under negation (it is a regular Haar measure on an
abelian group). Used for the substitution `y ↦ x - y` in the convolution. -/
local instance : Measure.IsNegInvariant (volume : Measure UnitAddCircle) :=
  haveI : Measure.Regular (AddCircle.haarAddCircle (T := 1)) :=
    inferInstanceAs (Measure.Regular (Measure.addHaarMeasure ⊤))
  inferInstanceAs (Measure.IsNegInvariant (AddCircle.haarAddCircle (T := 1)))

/-! ### Strong convergence of bounded operators is uniform on compact sets -/

/-- A uniformly bounded sequence of operators that converges strongly to the identity
converges uniformly on every compact set. -/
@[blueprint "lem:tm-strong-uniform-compact"
  (title := /-- Strong convergence is uniform on compact sets -/)
  (statement := /-- Let $E$ be a real normed space and $(A_N)_{N\in\mathbb N}$ bounded linear
    operators on $E$ with $\sup_N\|A_N\|\le C$ and $A_Nf\to f$ for every $f\in E$. Then for
    every compact $\mathcal K\subset E$,
    \[
      \sup_{f\in\mathcal K}\|A_Nf-f\|\to0\qquad(N\to\infty):
    \]
    for every $\varepsilon>0$ there is $N_0$ with $\|A_Nf-f\|\le\varepsilon$ for all
    $N\ge N_0$ and $f\in\mathcal K$. (This is the ``standard compactness argument'' of
    \texttt{eq:F:uniform-fejer-on-compact}.) -/)]
theorem ContinuousLinearMap.eventually_forall_norm_sub_le_of_isCompact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : ℕ → E →L[ℝ] E} {C : ℝ}
    (hA : ∀ N, ‖A N‖ ≤ C) (hlim : ∀ f, Tendsto (fun N => A N f) atTop (𝓝 f)) {K : Set E}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ f ∈ K, ‖A N f - f‖ ≤ ε := by
  /-- Step 1. $C\ge\|A_0\|\ge0$. Put $r:=\varepsilon/(2(C+1))>0$ and cover $\mathcal K$ by
  finitely many balls $B(f_k,r)$ with $f_k\in\mathcal K$. -/
  have hC : 0 ≤ C := (norm_nonneg _).trans (hA 0)
  set r : ℝ := ε / (2 * (C + 1)) with hr
  have hrpos : 0 < r := by positivity
  obtain ⟨t, -, htfin, htcov⟩ := hK.finite_cover_balls hrpos
  /-- Step 2. For $N$ large, $\|A_Nf_k-f_k\|\le\varepsilon/2$ for all the finitely many
  centers. -/
  have hev : ∀ᶠ N in atTop, ∀ g ∈ t, ‖A N g - g‖ ≤ ε / 2 := by
    rw [eventually_all_finite htfin]
    intro g _
    have h1 : Tendsto (fun N => ‖A N g - g‖) atTop (𝓝 0) := by
      have h2 := ((hlim g).sub_const g).norm
      rwa [sub_self, norm_zero] at h2
    exact h1.eventually_le_const (half_pos hε)
  /-- Step 3. For $f\in\mathcal K\cap B(f_k,r)$,
  $\|A_Nf-f\|\le\|A_N(f-f_k)\|+\|A_Nf_k-f_k\|+\|f_k-f\|
    \le Cr+\varepsilon/2+r\le\varepsilon$. -/
  filter_upwards [hev] with N hN f hf
  obtain ⟨g, hg, hfg⟩ := mem_iUnion₂.1 (htcov hf)
  have hfg' : ‖f - g‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hfg
  have h1 : ‖A N (f - g)‖ ≤ C * ‖f - g‖ := (A N).le_of_opNorm_le (hA N) _
  have h2 : A N f - f = A N (f - g) + (A N g - g) - (f - g) := by
    rw [map_sub]
    abel
  have h3 : (C + 1) * r = ε / 2 := by
    rw [hr]
    field_simp
  calc ‖A N f - f‖ = ‖A N (f - g) + (A N g - g) - (f - g)‖ := by rw [h2]
    _ ≤ ‖A N (f - g)‖ + ‖A N g - g‖ + ‖f - g‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ C * ‖f - g‖ + ε / 2 + ‖f - g‖ := by gcongr; exact hN g hg
    _ = (C + 1) * ‖f - g‖ + ε / 2 := by ring
    _ ≤ (C + 1) * r + ε / 2 := by gcongr
    _ = ε := by rw [h3]; ring

/-! ### Two finite sums over integer intervals -/

/-- A sum over the symmetric integer interval `[-N, N]`, split into the term of `0` and the pairs
`±(k + 1)`. -/
@[blueprint "lem:tm-sum-symmetric-interval"
  (statement := /-- For $h:\mathbb Z\to M$ ($M$ a commutative monoid, written additively) and
    $N\in\mathbb N$,
    $\sum_{|k|\le N}h(k)=h(0)+\sum_{k=0}^{N-1}\bigl(h(k+1)+h(-(k+1))\bigr)$. -/)]
theorem Finset.sum_Icc_neg_eq_add_sum_range {M : Type*} [AddCommMonoid M] (h : ℤ → M) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, h k =
      h 0 + ∑ k ∈ Finset.range N, (h ((k : ℤ) + 1) + h (-((k : ℤ) + 1))) := by
  /-- Induction on $N$: $[-(N+1),N+1]=\{N+1\}\cup\{-(N+1)\}\cup[-N,N]$, a disjoint union. -/
  induction N with
  | zero => simp
  | succ N ih =>
    have hset : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N : ℤ) + 1) (insert (-((N : ℤ) + 1)) (Finset.Icc (-(N : ℤ)) N)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    rw [hset, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ]
    · abel
    · simp only [Finset.mem_Icc]
      omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]
      omega

/-- The double sum `∑_{j,l=0}^{N} g(j - l)` counts the difference `k` exactly `N + 1 - |k|`
times. -/
@[blueprint "lem:tm-sum-differences"
  (title := /-- Counting differences -/)
  (statement := /-- For $g:\mathbb Z\to\mathbb R$ and $N\in\mathbb N$,
    \[
      \sum_{j=0}^{N}\sum_{l=0}^{N}g(j-l)
      =(N+1)g(0)+\sum_{k=0}^{N-1}(N-k)\bigl(g(k+1)+g(-(k+1))\bigr)
      =\sum_{|k|\le N}(N+1-|k|)g(k).
    \] -/)]
theorem Finset.sum_range_sum_range_sub_eq (g : ℤ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1), g ((j : ℤ) - l) =
      ((N : ℝ) + 1) * g 0 +
        ∑ k ∈ Finset.range N, ((N : ℝ) - k) * (g ((k : ℤ) + 1) + g (-((k : ℤ) + 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    /-- Induction on $N$. Step 1: the square $[0,N+1]^2$ is the square $[0,N]^2$, the column
    $l=N+1$, the row $j=N+1$ and the corner. -/
    have hA : ∑ j ∈ Finset.range (N + 1 + 1), ∑ l ∈ Finset.range (N + 1 + 1), g ((j : ℤ) - l) =
        (∑ j ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1), g ((j : ℤ) - l)) +
          ∑ j ∈ Finset.range (N + 1), g ((j : ℤ) - ((N + 1 : ℕ) : ℤ)) +
          ∑ l ∈ Finset.range (N + 1), g (((N + 1 : ℕ) : ℤ) - l) + g 0 := by
      rw [Finset.sum_range_succ _ (N + 1)]
      simp only [Finset.sum_range_succ _ (N + 1)]
      rw [Finset.sum_add_distrib, sub_self]
      ring
    /-- Step 2: the column gives $\sum_{k=0}^{N}g(-(k+1))$ and the row gives
    $\sum_{k=0}^{N}g(k+1)$ (`Finset.sum\_range\_reflect`). -/
    have h1 : ∑ j ∈ Finset.range (N + 1), g ((j : ℤ) - ((N + 1 : ℕ) : ℤ)) =
        ∑ k ∈ Finset.range (N + 1), g (-((k : ℤ) + 1)) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ N := by have := Finset.mem_range.1 hk; omega
      congr 1
      rw [show N + 1 - 1 - k = N - k by omega, Nat.cast_sub hk']
      push_cast
      ring
    have h2 : ∑ l ∈ Finset.range (N + 1), g (((N + 1 : ℕ) : ℤ) - l) =
        ∑ k ∈ Finset.range (N + 1), g ((k : ℤ) + 1) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ N := by have := Finset.mem_range.1 hk; omega
      congr 1
      rw [show N + 1 - 1 - k = N - k by omega, Nat.cast_sub hk']
      push_cast
      ring
    /-- Step 3: on the right-hand side every weight grows by one. -/
    have hB : ∑ k ∈ Finset.range (N + 1),
        (((N + 1 : ℕ) : ℝ) - k) * (g ((k : ℤ) + 1) + g (-((k : ℤ) + 1))) =
        ∑ k ∈ Finset.range N, ((N : ℝ) - k) * (g ((k : ℤ) + 1) + g (-((k : ℤ) + 1))) +
          ∑ k ∈ Finset.range (N + 1), (g ((k : ℤ) + 1) + g (-((k : ℤ) + 1))) := by
      have h : ∀ k : ℕ, (((N + 1 : ℕ) : ℝ) - k) * (g ((k : ℤ) + 1) + g (-((k : ℤ) + 1))) =
          ((N : ℝ) - k) * (g ((k : ℤ) + 1) + g (-((k : ℤ) + 1))) +
            (g ((k : ℤ) + 1) + g (-((k : ℤ) + 1))) := by
        intro k
        push_cast
        ring
      simp_rw [h]
      rw [Finset.sum_add_distrib, Finset.sum_range_succ _ N, sub_self, zero_mul, add_zero]
    rw [hA, ih, h1, h2, hB, Finset.sum_add_distrib]
    push_cast
    ring

namespace UnitAddTorus

variable {ι : Type*} [Fintype ι]

/-! ### The symbol -/

/-- The symbol `𝔪_N(ξ) = ∏ i, (1 - |ξ i| / (N + 1))_+` of the tensor-product Fejér cutoff. -/
@[blueprint "def:tm-fejer-multiplier"
  (title := /-- Fejér multiplier -/)
  (statement := /-- For $N\in\mathbb N$, define
    \[
      \mathfrak m_N(\xi):=\prod_{r=1}^d\left(1-\frac{|\xi_r|}{N+1}\right)_+,
      \quad\xi=(\xi_1,\cdots,\xi_d)\in\mathbb Z^d .
    \]
    The symbol $\mathfrak m_N$ is fixed and non-trainable. -/)]
def fejerMultiplier (N : ℕ) (ξ : ι → ℤ) : ℝ :=
  ∏ i, max (1 - |(ξ i : ℝ)| / ((N : ℝ) + 1)) 0

@[blueprint "def:tm-fejer-multiplier"
  (statement := /-- (Nonnegativity.) $\mathfrak m_N(\xi)\ge0$. -/)]
theorem fejerMultiplier_nonneg (N : ℕ) (ξ : ι → ℤ) : 0 ≤ fejerMultiplier N ξ :=
  Finset.prod_nonneg fun _ _ => le_max_right _ _

@[blueprint "def:tm-fejer-multiplier"
  (statement := /-- (Bound.) $\mathfrak m_N(\xi)\le1$. -/)]
theorem fejerMultiplier_le_one (N : ℕ) (ξ : ι → ℤ) : fejerMultiplier N ξ ≤ 1 := by
  refine Finset.prod_le_one₀ (fun _ _ => le_max_right _ _) fun i _ => max_le ?_ zero_le_one
  have h : 0 ≤ |(ξ i : ℝ)| / ((N : ℝ) + 1) := by positivity
  linarith

@[simp, blueprint "def:tm-fejer-multiplier"
  (statement := /-- (Frequency $0$.) $\mathfrak m_N(0)=1$. -/)]
theorem fejerMultiplier_zero_right (N : ℕ) : fejerMultiplier N (0 : ι → ℤ) = 1 := by
  simp [fejerMultiplier]

@[simp, blueprint "def:tm-fejer-multiplier"
  (statement := /-- (Evenness.) $\mathfrak m_N(-\xi)=\mathfrak m_N(\xi)$. -/)]
theorem fejerMultiplier_neg (N : ℕ) (ξ : ι → ℤ) :
    fejerMultiplier N (-ξ) = fejerMultiplier N ξ := by
  simp [fejerMultiplier]

/-- The finite set `Λ_N = {ξ ∈ ℤ^ι : |ξ i| ≤ N for all i}` of frequencies kept by the Fejér
cutoff. -/
@[blueprint "def:tm-fejer-box"
  (statement := /-- Let
    $\Lambda_N:=\{\xi\in\mathbb Z^d:|\xi_r|\le N,\ r=1,\cdots,d\}$, a finite set with
    $(2N+1)^d$ elements. -/)]
def fejerBox (ι : Type*) [Fintype ι] (N : ℕ) : Finset (ι → ℤ) :=
  open Classical in Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N

@[blueprint "def:tm-fejer-box"
  (statement := /-- (Membership.) $\xi\in\Lambda_N$ if and only if $|\xi_r|\le N$ for all $r$. -/)]
theorem mem_fejerBox {N : ℕ} {ξ : ι → ℤ} : ξ ∈ fejerBox ι N ↔ ∀ i, |ξ i| ≤ N := by
  classical
  simp only [fejerBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

@[blueprint "def:tm-fejer-box"
  (statement := /-- (Symmetry.) $\xi\in\Lambda_N$ if and only if $-\xi\in\Lambda_N$. -/)]
theorem neg_mem_fejerBox {N : ℕ} {ξ : ι → ℤ} : -ξ ∈ fejerBox ι N ↔ ξ ∈ fejerBox ι N := by
  simp only [mem_fejerBox, Pi.neg_apply, abs_neg]

/-- The symbol vanishes exactly outside `Λ_N`: the Fejér cutoff has finitely many nonzero
multipliers. -/
@[blueprint "lem:tm-fejer-multiplier-support"
  (title := /-- Support of the Fejér multiplier -/)
  (statement := /-- $\mathfrak m_N(\xi)=0$ if and only if $\xi\notin\Lambda_N$; for
    $\xi\in\Lambda_N$, $\mathfrak m_N(\xi)=\prod_r(1-|\xi_r|/(N+1))>0$. In particular only
    finitely many multipliers are nonzero. -/)]
theorem fejerMultiplier_eq_zero_iff {N : ℕ} {ξ : ι → ℤ} :
    fejerMultiplier N ξ = 0 ↔ ξ ∉ fejerBox ι N := by
  /-- A finite product vanishes iff a factor does; the factor
  $\max(1-|\xi_r|/(N+1),0)$ vanishes iff $|\xi_r|\ge N+1$, i.e. iff $|\xi_r|>N$ (integers). -/
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [fejerMultiplier, Finset.prod_eq_zero_iff, mem_fejerBox, not_forall]
  refine exists_congr fun i => ?_
  simp only [Finset.mem_univ, true_and, max_eq_right_iff, not_le, sub_nonpos]
  rw [one_le_div hN]
  constructor
  · intro h
    have h1 : ((N + 1 : ℤ) : ℝ) ≤ ((|ξ i| : ℤ) : ℝ) := by push_cast; exact h
    have h2 : (N : ℤ) + 1 ≤ |ξ i| := by exact_mod_cast h1
    omega
  · intro h
    have h2 : (N : ℤ) + 1 ≤ |ξ i| := by omega
    have h1 : ((N + 1 : ℤ) : ℝ) ≤ ((|ξ i| : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at h1
    exact h1

@[blueprint "lem:tm-fejer-multiplier-support"
  (statement := /-- (Outside the box.) If $\xi\notin\Lambda_N$ then $\mathfrak m_N(\xi)=0$. -/)]
theorem fejerMultiplier_of_not_mem {N : ℕ} {ξ : ι → ℤ} (hξ : ξ ∉ fejerBox ι N) :
    fejerMultiplier N ξ = 0 :=
  fejerMultiplier_eq_zero_iff.2 hξ

@[blueprint "lem:tm-fejer-multiplier-support"
  (statement := /-- (Inside the box.) If $\xi\in\Lambda_N$ then $\mathfrak m_N(\xi)>0$. -/)]
theorem fejerMultiplier_pos {N : ℕ} {ξ : ι → ℤ} (hξ : ξ ∈ fejerBox ι N) :
    0 < fejerMultiplier N ξ :=
  lt_of_le_of_ne (fejerMultiplier_nonneg N ξ)
    fun h => (fejerMultiplier_eq_zero_iff.1 h.symm) hξ

/-- `𝔪_N(ξ) → 1` as `N → ∞`, for every frequency `ξ`. -/
@[blueprint "lem:tm-fejer-multiplier-tendsto"
  (statement := /-- For every $\xi\in\mathbb Z^d$, $\mathfrak m_N(\xi)\to1$ as
    $N\to\infty$. -/)]
theorem tendsto_fejerMultiplier (ξ : ι → ℤ) :
    Tendsto (fun N : ℕ => fejerMultiplier N ξ) atTop (𝓝 1) := by
  /-- Each factor $\max(1-|\xi_r|/(N+1),0)$ tends to $\max(1-0,0)=1$, and the product is
  finite (`tendsto\_finset\_prod`). -/
  have h1 : ∀ i, Tendsto (fun N : ℕ => max (1 - |(ξ i : ℝ)| / ((N : ℝ) + 1)) 0) atTop (𝓝 1) := by
    intro i
    have h2 : Tendsto (fun N : ℕ => |(ξ i : ℝ)| / ((N : ℝ) + 1)) atTop (𝓝 0) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat |(ξ i : ℝ)|).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using h
    have h3 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h2).max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using h3
  have h4 := tendsto_finsetProd (Finset.univ : Finset ι) fun i _ => h1 i
  simpa [fejerMultiplier] using h4

/-! ### The pairing with a continuous function -/

/-- A continuous function on the torus is integrable (for the Haar probability measure). -/
@[blueprint "lem:tm-continuous-integrable"
  (statement := /-- Every $f\in C(\mathbb T^d,\mathbb R)$ is integrable for the Haar
    probability measure of the torus. -/)]
theorem integrable_continuousMap (f : C(UnitAddTorus ι, ℝ)) :
    Integrable f (volume : Measure (UnitAddTorus ι)) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The continuous linear functional `f ↦ ∫ f g` on `C(UnitAddTorus ι, ℝ)`, for a continuous
function `g`. -/
@[blueprint "def:tm-integral-mul-clm"
  (statement := /-- For $g\in C(\mathbb T^d,\mathbb R)$ the pairing
    $\langle f,g\rangle:=\int_{\mathbb T^d}f(x)g(x)\,dx$ is a bounded linear functional of
    $f\in C(\mathbb T^d,\mathbb R)$ (the integral is with respect to the Haar probability
    measure of the unit torus). -/)]
def integralMulCLM (g : C(UnitAddTorus ι, ℝ)) : C(UnitAddTorus ι, ℝ) →L[ℝ] ℝ :=
  (L1.integralCLM (μ := (volume : Measure (UnitAddTorus ι))) (E := ℝ)).comp
    ((ContinuousMap.toLp 1 (volume : Measure (UnitAddTorus ι)) ℝ).comp
      ((ContinuousLinearMap.mul ℝ C(UnitAddTorus ι, ℝ)).flip g))

@[blueprint "def:tm-integral-mul-clm"
  (statement := /-- (Formula.) $\langle f,g\rangle=\int_{\mathbb T^d}f(x)g(x)\,dx$. -/)]
theorem integralMulCLM_apply (g f : C(UnitAddTorus ι, ℝ)) :
    integralMulCLM g f = ∫ x, f x * g x := by
  have h : integralMulCLM g f =
      L1.integral (ContinuousMap.toLp 1 (volume : Measure (UnitAddTorus ι)) ℝ (f * g)) := rfl
  rw [h, L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp _ _)

/-! ### The Fejér cutoff -/

/-- The tensor-product Fejér cutoff `P_N` on `C(UnitAddTorus ι, ℝ)`:
`P_N f = ∑_{ξ ∈ Λ_N} 𝔪_N(ξ) (⟨f, c_ξ⟩ c_ξ + ⟨f, s_ξ⟩ s_ξ)`, the real form of
`∑_{ξ ∈ Λ_N} 𝔪_N(ξ) f̂(ξ) e_ξ`. A finite-rank bounded operator; no junk value. -/
@[blueprint "Fejer_proj"
  (title := /-- Fejér operator -/)
  (statement := /-- The tensor-product Fej\'er operator is
    \[
      P_N f:=\sum_{\xi\in\Lambda_N}\mathfrak m_N(\xi)\widehat f(\xi)e_\xi .
    \]
    Equivalently, $P_N$ is the tensor-product Fej\'er mean, i.e. the Ces\`aro mean of
    rectangular Fourier partial sums.

    \emph{Formalization.} On the unit torus $(\mathbb R/\mathbb Z)^d$, for real continuous
    $f$, with $c_\xi(x)=\cos(2\pi\xi\cdot x)$, $s_\xi(x)=\sin(2\pi\xi\cdot x)$ and
    $\langle f,g\rangle=\int_{\mathbb T^d}fg$,
    \[
      P_Nf:=\sum_{\xi\in\Lambda_N}\mathfrak m_N(\xi)
        \bigl(\langle f,c_\xi\rangle c_\xi+\langle f,s_\xi\rangle s_\xi\bigr),
    \]
    a bounded linear operator of finite rank on $C(\mathbb T^d,\mathbb R)$. Since
    $\operatorname{Re}(\widehat f(\xi)e_\xi)
      =\langle f,c_\xi\rangle c_\xi+\langle f,s_\xi\rangle s_\xi$ and $\mathfrak m_N$ is even,
    this is the sum of the paper. -/)]
def fejerCutoff (ι : Type*) [Fintype ι] (N : ℕ) :
    C(UnitAddTorus ι, ℝ) →L[ℝ] C(UnitAddTorus ι, ℝ) :=
  ∑ ξ ∈ fejerBox ι N, fejerMultiplier N ξ •
    ((integralMulCLM (mFourierRe ξ)).smulRight (mFourierRe ξ) +
      (integralMulCLM (mFourierIm ξ)).smulRight (mFourierIm ξ))

/-- The Fejér cutoff as a finite sum of real characters. -/
@[blueprint "Fejer_proj"
  (statement := /-- (Formula.) $P_Nf=\sum_{\xi\in\Lambda_N}\mathfrak m_N(\xi)
    \bigl(\langle f,c_\xi\rangle c_\xi+\langle f,s_\xi\rangle s_\xi\bigr)$ in
    $C(\mathbb T^d,\mathbb R)$. -/)]
theorem fejerCutoff_apply (N : ℕ) (f : C(UnitAddTorus ι, ℝ)) :
    fejerCutoff ι N f = ∑ ξ ∈ fejerBox ι N, fejerMultiplier N ξ •
      ((∫ y, f y * mFourierRe ξ y) • mFourierRe ξ +
        (∫ y, f y * mFourierIm ξ y) • mFourierIm ξ) := by
  simp only [fejerCutoff, sum_apply, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    integralMulCLM_apply]

/-- The Fejér cutoff at a point. -/
@[blueprint "Fejer_proj"
  (statement := /-- (Pointwise formula.) $P_Nf(x)=\sum_{\xi\in\Lambda_N}\mathfrak m_N(\xi)
    \bigl(\langle f,c_\xi\rangle c_\xi(x)+\langle f,s_\xi\rangle s_\xi(x)\bigr)$. -/)]
theorem fejerCutoff_apply_apply (N : ℕ) (f : C(UnitAddTorus ι, ℝ)) (x : UnitAddTorus ι) :
    fejerCutoff ι N f x = ∑ ξ ∈ fejerBox ι N, fejerMultiplier N ξ *
      ((∫ y, f y * (mFourier ξ y).re) * (mFourier ξ x).re +
        (∫ y, f y * (mFourier ξ y).im) * (mFourier ξ x).im) := by
  rw [fejerCutoff_apply, FunLike.coe_sum, Finset.sum_apply]
  rfl

/-! ### The Fejér kernel -/

/-- The Fejér kernel on the unit circle `ℝ / ℤ`:
`F_N(x) = ∑_{|k| ≤ N} (1 - |k| / (N + 1)) cos(2π k x)`. -/
@[blueprint "def:tm-circle-fejer-kernel"
  (title := /-- Fejér kernel on the circle -/)
  (statement := /-- The Fej\'er kernel on the unit circle $\mathbb R/\mathbb Z$ is
    \[
      F_N(x):=\sum_{|k|\le N}\Bigl(1-\frac{|k|}{N+1}\Bigr)e^{2\pi ikx}
      =\sum_{|k|\le N}\Bigl(1-\frac{|k|}{N+1}\Bigr)\cos(2\pi kx)
      =\frac1{N+1}\Bigl|\sum_{j=0}^{N}e^{2\pi ijx}\Bigr|^2 .
    \]
    (In Lean the real finite sum is the definition.) -/)]
def circleFejerKernel (N : ℕ) (x : UnitAddCircle) : ℝ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (1 - |(k : ℝ)| / ((N : ℝ) + 1)) * (AddCircle.fourier k x).re

/-- The Fejér kernel is a normalized squared modulus. -/
@[blueprint "lem:tm-circle-fejer-kernel-sq"
  (title := /-- The Fejér kernel is a square -/)
  (statement := /-- For $N\in\mathbb N$ and $x\in\mathbb R/\mathbb Z$,
    $F_N(x)=\frac1{N+1}\bigl|\sum_{j=0}^{N}e^{2\pi ijx}\bigr|^2$. -/)]
theorem circleFejerKernel_eq_normSq (N : ℕ) (x : UnitAddCircle) :
    circleFejerKernel N x =
      ((N : ℝ) + 1)⁻¹ * ‖∑ j ∈ Finset.range (N + 1), AddCircle.fourier (j : ℤ) x‖ ^ 2 := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  /-- Step 1. With $e_j(x)=e^{2\pi ijx}$ and $\bar e_l=e_{-l}$,
  $\bigl|\sum_{j=0}^Ne_j(x)\bigr|^2=\operatorname{Re}\sum_{j,l=0}^Ne_{j-l}(x)$
  (`Complex.mul\_conj`, `Finset.sum\_mul\_sum`, `AddCircle.fourier\_add`,
  `AddCircle.fourier\_neg`). -/
  have h1 : ‖∑ j ∈ Finset.range (N + 1), AddCircle.fourier (j : ℤ) x‖ ^ 2 =
      ∑ j ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        (AddCircle.fourier ((j : ℤ) - l) x).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj,
      map_sum, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [sub_eq_add_neg, AddCircle.fourier_add, AddCircle.fourier_neg]
  /-- Step 2. Group the pairs $(j,l)$ by $k=j-l$: there are $N+1-|k|$ pairs with $j-l=k$
  (Lemma \ref{lem:tm-sum-differences}), so the double sum is
  $\sum_{|k|\le N}(N+1-|k|)\cos(2\pi kx)$. -/
  rw [h1, Finset.sum_range_sum_range_sub_eq (fun k => (AddCircle.fourier k x).re) N]
  /-- Step 3. Write the kernel in the same form
  (Lemma \ref{lem:tm-sum-symmetric-interval}) and divide by $N+1$. -/
  unfold circleFejerKernel
  rw [Finset.sum_Icc_neg_eq_add_sum_range, mul_add, Finset.mul_sum]
  congr 1
  · simp only [Int.cast_zero, abs_zero, zero_div, sub_zero, one_mul]
    field_simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hk : |(((k : ℤ) + 1 : ℤ) : ℝ)| = (k : ℝ) + 1 := by
      push_cast
      exact abs_of_nonneg (by positivity)
    have hk' : |((-((k : ℤ) + 1) : ℤ) : ℝ)| = (k : ℝ) + 1 := by
      push_cast
      rw [abs_neg]
      exact abs_of_nonneg (by positivity)
    rw [hk, hk']
    field_simp
    ring

/-- The Fejér kernel on the circle is nonnegative. -/
@[blueprint "lem:tm-circle-fejer-kernel-nonneg"
  (statement := /-- For $N\in\mathbb N$ and $x\in\mathbb R/\mathbb Z$, $F_N(x)\ge0$. -/)]
theorem circleFejerKernel_nonneg (N : ℕ) (x : UnitAddCircle) : 0 ≤ circleFejerKernel N x := by
  /-- It is $(N+1)^{-1}$ times a square. -/
  rw [circleFejerKernel_eq_normSq]
  positivity

/-- The Fejér kernel on the circle is continuous. -/
@[blueprint "lem:tm-circle-fejer-kernel-continuous"
  (statement := /-- $F_N$ is continuous on $\mathbb R/\mathbb Z$. -/)]
theorem continuous_circleFejerKernel (N : ℕ) : Continuous (circleFejerKernel N) := by
  /-- A finite sum of continuous functions. -/
  unfold circleFejerKernel
  exact continuous_finsetSum _ fun k _ =>
    continuous_const.mul (Complex.continuous_re.comp (AddCircle.fourier k).continuous)

/-- The Fejér kernel on the circle is even. -/
@[blueprint "lem:tm-circle-fejer-kernel-even"
  (statement := /-- $F_N(-x)=F_N(x)$. -/)]
theorem circleFejerKernel_neg (N : ℕ) (x : UnitAddCircle) :
    circleFejerKernel N (-x) = circleFejerKernel N x := by
  /-- Termwise: $e^{2\pi ik(-x)}$ is the conjugate of $e^{2\pi ikx}$, with the same real
  part. -/
  unfold circleFejerKernel
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [AddCircle.fourier_apply, AddCircle.fourier_apply, smul_neg, AddCircle.toCircle_neg,
    Circle.coe_inv_eq_conj, Complex.conj_re]

/-- The Fejér kernel on the circle as a complex trigonometric polynomial. -/
@[blueprint "lem:tm-circle-fejer-kernel-complex"
  (statement := /-- For $x\in\mathbb R/\mathbb Z$,
    $F_N(x)=\sum_{|k|\le N}\bigl(1-\frac{|k|}{N+1}\bigr)e^{2\pi ikx}$ in $\mathbb C$: the
    imaginary parts of the terms of $k$ and $-k$ cancel. -/)]
theorem coe_circleFejerKernel (N : ℕ) (x : UnitAddCircle) :
    (circleFejerKernel N x : ℂ) = ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      ((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) * AddCircle.fourier k x := by
  apply Complex.ext
  · /-- The real parts agree by definition. -/
    rw [Complex.ofReal_re, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => (Complex.re_ofReal_mul _ _).symm
  · /-- The imaginary part of the right-hand side vanishes: pair $k+1$ with $-(k+1)$
    (Lemma \ref{lem:tm-sum-symmetric-interval}); the coefficients agree and
    $e_{-k}=\bar e_k$. -/
    rw [Complex.ofReal_im, Complex.im_sum]
    simp only [Complex.im_ofReal_mul]
    rw [Finset.sum_Icc_neg_eq_add_sum_range, Finset.sum_eq_zero]
    · simp
    · intro k _
      rw [AddCircle.fourier_neg, Complex.conj_im]
      push_cast
      rw [abs_neg]
      ring

/-- `1 - |k| / (N + 1) ≥ 0` for `|k| ≤ N`. -/
@[blueprint "def:tm-fejer-multiplier"
  (statement := /-- (Sign.) For $k\in\mathbb Z$ with $|k|\le N$, $1-\frac{|k|}{N+1}\ge0$. -/)]
theorem one_sub_abs_div_nonneg {N : ℕ} {k : ℤ} (hk : |k| ≤ N) :
    0 ≤ 1 - |(k : ℝ)| / ((N : ℝ) + 1) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have habs : |(k : ℝ)| = ((|k| : ℤ) : ℝ) := by push_cast; rfl
  have hk' : |(k : ℝ)| ≤ N := by rw [habs]; exact_mod_cast hk
  rw [sub_nonneg, div_le_one hN]
  linarith

/-- The Fourier coefficients of the Fejér kernel on the circle are `(1 - |n| / (N + 1))_+`. -/
@[blueprint "lem:tm-circle-fejer-kernel-coeff"
  (statement := /-- For $n\in\mathbb Z$,
    $\widehat{F_N}(n)=\int_{\mathbb R/\mathbb Z}F_N(x)e^{-2\pi inx}\,dx
      =\bigl(1-\frac{|n|}{N+1}\bigr)_+$. -/)]
theorem fourierCoeff_circleFejerKernel (N : ℕ) (n : ℤ) :
    AddCircle.fourierCoeff (fun x : UnitAddCircle => (circleFejerKernel N x : ℂ)) n =
      ((max (1 - |(n : ℝ)| / ((N : ℝ) + 1)) 0 : ℝ) : ℂ) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  /-- Step 1. $F_N=\sum_kc_ke_k$ with the finitely supported coefficients
  $c_k=1-|k|/(N+1)$ for $|k|\le N$ and $c_k=0$ otherwise
  (Lemma \ref{lem:tm-circle-fejer-kernel-complex}), so the Fourier coefficients of $F_N$ are
  the $c_k$ (Mathlib: `AddCircle.fourierCoeff\_eq\_of\_hasSum\_of\_summable\_norm`,
  `hasSum\_sum\_of\_ne\_finset\_zero`). -/
  have h := AddCircle.fourierCoeff_eq_of_hasSum_of_summable_norm
    (f := fun x : UnitAddCircle => (circleFejerKernel N x : ℂ))
    (c := fun k : ℤ => if k ∈ Finset.Icc (-(N : ℤ)) N then
      ((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) else 0) (fun x => ?_) ?_
  · /-- Step 2. $c_n=(1-|n|/(N+1))_+$: for $|n|\le N$ the bracket is nonnegative, and for
    $|n|\ge N+1$ it is nonpositive. -/
    rw [congrFun h n]
    have habs : |(n : ℝ)| = ((|n| : ℤ) : ℝ) := by push_cast; rfl
    split_ifs with hn
    · rw [Finset.mem_Icc, ← abs_le] at hn
      rw [max_eq_left (one_sub_abs_div_nonneg hn)]
    · rw [Finset.mem_Icc, ← abs_le, not_le] at hn
      have hn' : (N : ℝ) + 1 ≤ |(n : ℝ)| := by rw [habs]; exact_mod_cast hn
      rw [max_eq_right, Complex.ofReal_zero]
      rw [sub_nonpos, one_le_div hN]
      exact hn'
  · rw [coe_circleFejerKernel]
    have h2 : HasSum (fun k : ℤ => (if k ∈ Finset.Icc (-(N : ℤ)) N then
        ((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) else 0) * AddCircle.fourier k x)
        (∑ k ∈ Finset.Icc (-(N : ℤ)) N, (if k ∈ Finset.Icc (-(N : ℤ)) N then
          ((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) else 0) * AddCircle.fourier k x) :=
      hasSum_sum_of_ne_finset_zero fun k hk => by rw [ite_eq_right hk, zero_mul]
    have h3 : ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (if k ∈ Finset.Icc (-(N : ℤ)) N then
          ((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) else 0) * AddCircle.fourier k x =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          ((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) * AddCircle.fourier k x :=
      Finset.sum_congr rfl fun k hk => by rw [ite_eq_left hk]
    rw [h3] at h2
    refine h2.congr_fun fun k => ?_
    rw [smul_eq_mul, mul_comm]
  · exact summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N)
      (fun k hk => by rw [ite_eq_right hk, norm_zero])

/-- The Fejér kernel on the circle has integral `1`. -/
@[blueprint "lem:tm-circle-fejer-kernel-integral"
  (statement := /-- $\int_{\mathbb R/\mathbb Z}F_N(x)\,dx=1$. -/)]
theorem integral_circleFejerKernel (N : ℕ) : ∫ x : UnitAddCircle, circleFejerKernel N x = 1 := by
  /-- This is the Fourier coefficient of $F_N$ at the frequency $0$, which is
  $(1-0)_+=1$; the integral of the complex-valued function is the image of the real integral
  (`integral\_complex\_ofReal`). -/
  have h := fourierCoeff_circleFejerKernel N 0
  rw [AddCircle.fourierCoeff] at h
  simp only [neg_zero, AddCircle.fourier_zero, one_smul, Int.cast_zero, abs_zero, zero_div,
    sub_zero] at h
  have h' : ∫ x : UnitAddCircle, (circleFejerKernel N x : ℂ) = 1 := by
    rw [show (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle from rfl, h]
    simp
  rw [integral_complex_ofReal] at h'
  exact_mod_cast h'

/-- The tensor-product Fejér kernel on the unit torus. -/
@[blueprint "def:tm-fejer-kernel"
  (title := /-- Fejér kernel on the torus -/)
  (statement := /-- The tensor-product Fej\'er kernel on the unit torus
    $(\mathbb R/\mathbb Z)^d$ is
    $K_N(x):=\prod_{i=1}^dF_N(x_i)
      =\sum_{\xi\in\Lambda_N}\mathfrak m_N(\xi)e^{2\pi i\xi\cdot x}$. -/)]
def fejerKernel (N : ℕ) (x : UnitAddTorus ι) : ℝ :=
  ∏ i, circleFejerKernel N (x i)

/-- The torus Fejér kernel is continuous. -/
@[blueprint "lem:tm-fejer-kernel-continuous"
  (statement := /-- $K_N$ is continuous on $\mathbb T^d$. -/)]
theorem continuous_fejerKernel (N : ℕ) : Continuous (fejerKernel (ι := ι) N) := by
  /-- A finite product of continuous functions of the coordinates. -/
  unfold fejerKernel
  exact continuous_finsetProd _ fun i _ =>
    (continuous_circleFejerKernel N).comp (continuous_apply i)

/-- The torus Fejér kernel is nonnegative. -/
@[blueprint "lem:tm-fejer-kernel-nonneg"
  (statement := /-- $K_N(x)\ge0$ for all $x\in\mathbb T^d$. -/)]
theorem fejerKernel_nonneg (N : ℕ) (x : UnitAddTorus ι) : 0 ≤ fejerKernel N x :=
  Finset.prod_nonneg fun i _ => circleFejerKernel_nonneg N (x i)

/-- The torus Fejér kernel is even. -/
@[blueprint "lem:tm-fejer-kernel-even"
  (statement := /-- $K_N(-x)=K_N(x)$. -/)]
theorem fejerKernel_neg (N : ℕ) (x : UnitAddTorus ι) : fejerKernel N (-x) = fejerKernel N x := by
  unfold fejerKernel
  exact Finset.prod_congr rfl fun i _ => circleFejerKernel_neg N (x i)

/-- The torus Fejér kernel has integral `1`. -/
@[blueprint "lem:tm-fejer-kernel-integral"
  (statement := /-- $\int_{\mathbb T^d}K_N(x)\,dx=1$. -/)]
theorem integral_fejerKernel (N : ℕ) : ∫ x : UnitAddTorus ι, fejerKernel N x = 1 := by
  /-- The integral of a product of functions of the separate coordinates against the product
  measure is the product of the integrals (Mathlib:
  `MeasureTheory.integral\_fintype\_prod\_volume\_eq\_prod`), each equal to $1$. -/
  unfold fejerKernel
  rw [integral_fintype_prod_volume_eq_prod
    (fun (_ : ι) (y : UnitAddCircle) => circleFejerKernel N y)]
  simp [integral_circleFejerKernel]

/-- For every `x`, `y ↦ K_N(x - y)` has integral `1`. -/
@[blueprint "lem:tm-fejer-kernel-integral"
  (statement := /-- (Translated form.) For every $x\in\mathbb T^d$,
    $\int_{\mathbb T^d}K_N(x-y)\,dy=1$. -/)]
theorem integral_fejerKernel_sub (N : ℕ) (x : UnitAddTorus ι) :
    ∫ y : UnitAddTorus ι, fejerKernel N (x - y) = 1 := by
  /-- The Haar measure is invariant under $y\mapsto x-y$
  (Mathlib: `MeasureTheory.integral\_sub\_left\_eq\_self`). -/
  rw [integral_sub_left_eq_self (fun z => fejerKernel N z) volume x]
  exact integral_fejerKernel N

/-- The torus Fejér kernel as a complex trigonometric polynomial. -/
@[blueprint "lem:tm-fejer-kernel-sum"
  (statement := /-- (Complex form.) For $x\in\mathbb T^d$,
    $K_N(x)=\sum_{\xi\in\Lambda_N}\mathfrak m_N(\xi)e^{2\pi i\xi\cdot x}$ in $\mathbb C$. -/)]
theorem coe_fejerKernel (N : ℕ) (x : UnitAddTorus ι) :
    (fejerKernel N x : ℂ) = ∑ ξ ∈ fejerBox ι N, (fejerMultiplier N ξ : ℂ) * mFourier ξ x := by
  classical
  /-- Step 1. Expand the product of the $d$ one-dimensional sums
  $F_N(x_i)=\sum_{|k|\le N}a_ke^{2\pi ikx_i}$, $a_k=1-|k|/(N+1)$
  (`Finset.prod\_univ\_sum`): the terms are indexed by $\xi\in\Lambda_N$
  (`Fintype.piFinset`). -/
  unfold fejerKernel
  rw [Complex.ofReal_prod]
  simp_rw [coe_circleFejerKernel]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  /-- Step 2. The term of $\xi$ is
  $\prod_ia_{\xi_i}e^{2\pi i\xi_ix_i}=\mathfrak m_N(\xi)e^{2\pi i\xi\cdot x}$, since
  $a_{\xi_i}=\max(a_{\xi_i},0)$ for $|\xi_i|\le N$. -/
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [fejerMultiplier, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [max_eq_left (one_sub_abs_div_nonneg (mem_fejerBox.1 hξ i))]

/-- The torus Fejér kernel is the trigonometric polynomial with coefficients `𝔪_N(ξ)`. -/
@[blueprint "lem:tm-fejer-kernel-sum"
  (title := /-- The Fejér kernel as a trigonometric polynomial -/)
  (statement := /-- For $x\in\mathbb T^d$,
    $K_N(x)=\sum_{\xi\in\Lambda_N}\mathfrak m_N(\xi)e^{2\pi i\xi\cdot x}
      =\sum_{\xi\in\Lambda_N}\mathfrak m_N(\xi)\cos(2\pi\xi\cdot x)$. -/)]
theorem fejerKernel_eq_sum (N : ℕ) (x : UnitAddTorus ι) :
    fejerKernel N x = ∑ ξ ∈ fejerBox ι N, fejerMultiplier N ξ * (mFourier ξ x).re := by
  /-- Take real parts in the complex form (the left-hand side is real, and
  $\mathfrak m_N(\xi)$ is real). -/
  have h := congrArg Complex.re (coe_fejerKernel N x)
  rw [Complex.ofReal_re, Complex.re_sum] at h
  rw [h]
  exact Finset.sum_congr rfl fun ξ _ => Complex.re_ofReal_mul _ _

/-- The Fourier coefficients of the torus Fejér kernel are the multipliers `𝔪_N(ξ)`. -/
@[blueprint "lem:tm-fejer-kernel-coeff"
  (statement := /-- For $\xi\in\mathbb Z^d$,
    $\widehat{K_N}(\xi)=\int_{\mathbb T^d}K_N(x)e^{-2\pi i\xi\cdot x}\,dx
      =\mathfrak m_N(\xi)$. -/)]
theorem mFourierCoeff_fejerKernel (N : ℕ) (ξ : ι → ℤ) :
    mFourierCoeff (fun x : UnitAddTorus ι => (fejerKernel N x : ℂ)) ξ =
      (fejerMultiplier N ξ : ℂ) := by
  /-- The integrand is $\prod_ie^{-2\pi i\xi_ix_i}F_N(x_i)$; by
  `MeasureTheory.integral\_fintype\_prod\_volume\_eq\_prod` the integral is
  $\prod_i\widehat{F_N}(\xi_i)=\prod_i(1-|\xi_i|/(N+1))_+=\mathfrak m_N(\xi)$. -/
  have h : ∀ x : UnitAddTorus ι, mFourier (-ξ) x • (fejerKernel N x : ℂ) =
      ∏ i, (AddCircle.fourier (-ξ i) (x i) • (circleFejerKernel N (x i) : ℂ)) := by
    intro x
    simp [mFourier, fejerKernel, Finset.prod_mul_distrib]
  rw [mFourierCoeff]
  simp_rw [h]
  rw [integral_fintype_prod_volume_eq_prod
    (fun (i : ι) (y : UnitAddCircle) => AddCircle.fourier (-ξ i) y • (circleFejerKernel N y : ℂ))]
  rw [fejerMultiplier, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact fourierCoeff_circleFejerKernel N (ξ i)

/-- Convolution of the Fejér kernel with a complex character:
`∫ K_N(x - y) e_ξ(y) dy = 𝔪_N(ξ) e_ξ(x)`. -/
@[blueprint "lem:tm-fejer-kernel-conv-character"
  (title := /-- Convolution of the Fejér kernel with a character -/)
  (statement := /-- For $\xi\in\mathbb Z^d$ and $x\in\mathbb T^d$,
    $\int_{\mathbb T^d}K_N(x-y)e_\xi(y)\,dy=\mathfrak m_N(\xi)e_\xi(x)$, where
    $e_\xi(y)=e^{2\pi i\xi\cdot y}$. -/)]
theorem integral_fejerKernel_sub_mul_mFourier (N : ℕ) (ξ : ι → ℤ) (x : UnitAddTorus ι) :
    ∫ y, (fejerKernel N (x - y) : ℂ) * mFourier ξ y =
      (fejerMultiplier N ξ : ℂ) * mFourier ξ x := by
  /-- Step 1. Substitute $z=x-y$ (`MeasureTheory.integral\_sub\_left\_eq\_self`): the integral
  is $\int K_N(z)e_\xi(x-z)\,dz$. -/
  have h := integral_sub_left_eq_self
    (fun z : UnitAddTorus ι => (fejerKernel N z : ℂ) * mFourier ξ (x - z)) volume x
  simp only [sub_sub_cancel] at h
  rw [h]
  /-- Step 2. Since $e_\xi(x-z)=e_\xi(x)e_{-\xi}(z)$, this is
  $e_\xi(x)\widehat{K_N}(\xi)=\mathfrak m_N(\xi)e_\xi(x)$. -/
  have h2 : ∀ z : UnitAddTorus ι, (fejerKernel N z : ℂ) * mFourier ξ (x - z) =
      mFourier ξ x * (mFourier (-ξ) z • (fejerKernel N z : ℂ)) := by
    intro z
    rw [mFourier_apply_sub, smul_eq_mul]
    ring
  have h3 := mFourierCoeff_fejerKernel (ι := ι) N ξ
  rw [mFourierCoeff] at h3
  simp_rw [h2]
  rw [integral_const_mul, h3, mul_comm]

/-! ### The Fejér cutoff is the convolution with the Fejér kernel -/

/-- **Convolution form of the Fejér cutoff**: `P_N f (x) = ∫ K_N(x - y) f(y) dy`. -/
@[blueprint "lem:tm-fejer-cutoff-convolution"
  (title := /-- The Fejér cutoff is a convolution -/)
  (statement := /-- For $f\in C(\mathbb T^d,\mathbb R)$ and $x\in\mathbb T^d$,
    $(P_Nf)(x)=\int_{\mathbb T^d}K_N(x-y)f(y)\,dy$. -/)]
theorem fejerCutoff_apply_eq_integral (N : ℕ) (f : C(UnitAddTorus ι, ℝ)) (x : UnitAddTorus ι) :
    fejerCutoff ι N f x = ∫ y, fejerKernel N (x - y) * f y := by
  /-- Step 1. By the trigonometric form of the kernel and
  $e^{2\pi i\xi\cdot(x-y)}=e^{2\pi i\xi\cdot x}\overline{e^{2\pi i\xi\cdot y}}$
  (`mFourier\_apply\_sub`, `mFourier\_neg`),
  $K_N(x-y)=\sum_{\xi\in\Lambda_N}\mathfrak m_N(\xi)
    \bigl(c_\xi(x)c_\xi(y)+s_\xi(x)s_\xi(y)\bigr)$. -/
  have hK : ∀ y, fejerKernel N (x - y) * f y = ∑ ξ ∈ fejerBox ι N, fejerMultiplier N ξ *
      ((f y * (mFourier ξ y).re) * (mFourier ξ x).re +
        (f y * (mFourier ξ y).im) * (mFourier ξ x).im) := by
    intro y
    rw [fejerKernel_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [mFourier_apply_sub, mFourier_neg, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  /-- Step 2. Multiply by $f(y)$ and integrate termwise (`integral\_finsetSum`,
  `integral\_const\_mul`; all integrands are continuous on the compact torus, hence
  integrable); compare with the pointwise formula for $P_Nf(x)$. -/
  have hc : ∀ ξ : ι → ℤ, Integrable fun y : UnitAddTorus ι =>
      (f y * (mFourier ξ y).re) * (mFourier ξ x).re := fun ξ =>
    integrable_of_continuous ((f.continuous.mul
      (Complex.continuous_re.comp (mFourier ξ).continuous)).mul continuous_const)
  have hs : ∀ ξ : ι → ℤ, Integrable fun y : UnitAddTorus ι =>
      (f y * (mFourier ξ y).im) * (mFourier ξ x).im := fun ξ =>
    integrable_of_continuous ((f.continuous.mul
      (Complex.continuous_im.comp (mFourier ξ).continuous)).mul continuous_const)
  have hint : ∀ ξ ∈ fejerBox ι N, Integrable fun y : UnitAddTorus ι => fejerMultiplier N ξ *
      ((f y * (mFourier ξ y).re) * (mFourier ξ x).re +
        (f y * (mFourier ξ y).im) * (mFourier ξ x).im) :=
    fun ξ _ => ((hc ξ).add (hs ξ)).const_mul _
  simp_rw [hK]
  rw [integral_finsetSum _ hint, fejerCutoff_apply_apply]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [integral_const_mul, integral_add (hc ξ) (hs ξ), integral_mul_const, integral_mul_const]

/-- `|P_N f (x)| ≤ ‖f‖` pointwise. -/
@[blueprint "lem:tm-fejer-cutoff-bound"
  (statement := /-- For $f\in C(\mathbb T^d,\mathbb R)$ and $x\in\mathbb T^d$,
    $|(P_Nf)(x)|\le\|f\|_\infty$. -/)]
theorem abs_fejerCutoff_apply_le (N : ℕ) (f : C(UnitAddTorus ι, ℝ)) (x : UnitAddTorus ι) :
    |fejerCutoff ι N f x| ≤ ‖f‖ := by
  /-- Since $K_N\ge0$ and $\int K_N(x-y)\,dy=1$,
  $|\int K_N(x-y)f(y)\,dy|\le\int K_N(x-y)|f(y)|\,dy\le\|f\|_\infty$
  (`MeasureTheory.norm\_integral\_le\_integral\_norm`, `integral\_mono\_of\_nonneg`,
  `ContinuousMap.norm\_coe\_le\_norm`, `integral\_mul\_const`). -/
  rw [fejerCutoff_apply_eq_integral]
  have hint : Integrable fun y : UnitAddTorus ι => fejerKernel N (x - y) :=
    integrable_of_continuous ((continuous_fejerKernel N).comp (continuous_const.sub continuous_id))
  calc |∫ y, fejerKernel N (x - y) * f y| = ‖∫ y, fejerKernel N (x - y) * f y‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖fejerKernel N (x - y) * f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, fejerKernel N (x - y) * ‖f‖ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) (hint.mul_const _)
          (ae_of_all _ fun y => ?_)
        simp only
        rw [norm_mul, Real.norm_of_nonneg (fejerKernel_nonneg N _)]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm y) (fejerKernel_nonneg N _)
    _ = ‖f‖ := by rw [integral_mul_const, integral_fejerKernel_sub N, one_mul]

/-- **`L^∞` stability of the Fejér cutoff**: `‖P_N‖ ≤ 1` (positive kernel of mass one). -/
@[blueprint "lem:tm-fejer-cutoff-contraction"
  (title := /-- The Fejér cutoff is a contraction for the sup norm -/)
  (statement := /-- For every $N$,
    \[
      \|P_Nf\|_{L^\infty(\mathbb T^d)}\le\|f\|_{L^\infty(\mathbb T^d)}
      \qquad(f\in C(\mathbb T^d)),
    \]
    that is $\|P_N\|_{C(\mathbb T^d)\to C(\mathbb T^d)}\le1$: the Fej\'er kernel is
    nonnegative with integral $1$. -/)]
theorem norm_fejerCutoff_le (N : ℕ) : ‖fejerCutoff ι N‖ ≤ 1 := by
  /-- `ContinuousLinearMap.opNorm\_le\_bound` with the pointwise bound
  $|(P_Nf)(x)|\le\|f\|_\infty$ (`ContinuousMap.norm\_le`). -/
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
  exact fun x => abs_fejerCutoff_apply_le N f x

/-- `‖P_N f‖ ≤ ‖f‖`. -/
@[blueprint "lem:tm-fejer-cutoff-contraction"
  (statement := /-- (Pointwise form.) $\|P_Nf\|_\infty\le\|f\|_\infty$. -/)]
theorem norm_fejerCutoff_apply_le (N : ℕ) (f : C(UnitAddTorus ι, ℝ)) :
    ‖fejerCutoff ι N f‖ ≤ ‖f‖ := by
  have h := (fejerCutoff ι N).le_of_opNorm_le (norm_fejerCutoff_le N) f
  rwa [one_mul] at h

/-- **Positivity**: `P_N` maps nonnegative functions to nonnegative functions. -/
@[blueprint "lem:tm-fejer-cutoff-positive"
  (statement := /-- If $f\ge0$ then $P_Nf\ge0$. -/)]
theorem fejerCutoff_nonneg (N : ℕ) {f : C(UnitAddTorus ι, ℝ)} (hf : ∀ x, 0 ≤ f x)
    (x : UnitAddTorus ι) : 0 ≤ fejerCutoff ι N f x := by
  /-- The integrand $K_N(x-y)f(y)$ of the convolution form is nonnegative
  (`integral\_nonneg`). -/
  rw [fejerCutoff_apply_eq_integral]
  exact integral_nonneg fun y => mul_nonneg (fejerKernel_nonneg N _) (hf y)

/-! ### The Fejér cutoff is a Fourier multiplier -/

/-- Action on the real characters: `P_N c_ξ = 𝔪_N(ξ) c_ξ`. -/
@[blueprint "lem:tm-fejer-cutoff-characters"
  (title := /-- Action of the Fejér cutoff on the characters -/)
  (statement := /-- For every $\xi\in\mathbb Z^d$,
    $P_Nc_\xi=\mathfrak m_N(\xi)c_\xi$ and $P_Ns_\xi=\mathfrak m_N(\xi)s_\xi$; equivalently
    $P_Ne_\xi=\mathfrak m_N(\xi)e_\xi$ for the complex characters. In particular
    $P_Ne_\xi=0$ for $\xi\notin\Lambda_N$: $P_N$ is a Fourier multiplier with finitely many
    nonzero multipliers. -/)]
theorem fejerCutoff_mFourierRe (N : ℕ) (η : ι → ℤ) :
    fejerCutoff ι N (mFourierRe η) = fejerMultiplier N η • mFourierRe η := by
  /-- For $x\in\mathbb T^d$, taking real parts commutes with the integral
  (`ContinuousLinearMap.integral\_comp\_comm` for `Complex.reCLM`; the integrand is continuous,
  hence integrable), so by the convolution form
  $P_Nc_\eta(x)=\operatorname{Re}\int K_N(x-y)e_\eta(y)\,dy
    =\operatorname{Re}\bigl(\mathfrak m_N(\eta)e_\eta(x)\bigr)=\mathfrak m_N(\eta)c_\eta(x)$
  (Lemma \ref{lem:tm-fejer-kernel-conv-character}); the multiplier is real. -/
  ext x
  have hint : Integrable fun y : UnitAddTorus ι => (fejerKernel N (x - y) : ℂ) * mFourier η y :=
    integrable_of_continuous ((Complex.continuous_ofReal.comp
      ((continuous_fejerKernel N).comp (continuous_const.sub continuous_id))).mul
      (mFourier η).continuous)
  have h1 : ∫ y, fejerKernel N (x - y) * mFourierRe η y =
      (∫ y, (fejerKernel N (x - y) : ℂ) * mFourier η y).re := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul, mFourierRe_apply]
  rw [fejerCutoff_apply_eq_integral, h1, integral_fejerKernel_sub_mul_mFourier,
    Complex.re_ofReal_mul]
  rfl

/-- Action on the real characters: `P_N s_ξ = 𝔪_N(ξ) s_ξ`. -/
@[blueprint "lem:tm-fejer-cutoff-characters"
  (statement := /-- (The sine characters.) $P_Ns_\xi=\mathfrak m_N(\xi)s_\xi$. -/)]
theorem fejerCutoff_mFourierIm (N : ℕ) (η : ι → ℤ) :
    fejerCutoff ι N (mFourierIm η) = fejerMultiplier N η • mFourierIm η := by
  /-- As for $c_\eta$, taking imaginary parts (`Complex.imCLM`):
  $P_Ns_\eta(x)=\operatorname{Im}\bigl(\mathfrak m_N(\eta)e_\eta(x)\bigr)
    =\mathfrak m_N(\eta)s_\eta(x)$. -/
  ext x
  have hint : Integrable fun y : UnitAddTorus ι => (fejerKernel N (x - y) : ℂ) * mFourier η y :=
    integrable_of_continuous ((Complex.continuous_ofReal.comp
      ((continuous_fejerKernel N).comp (continuous_const.sub continuous_id))).mul
      (mFourier η).continuous)
  have h1 : ∫ y, fejerKernel N (x - y) * mFourierIm η y =
      (∫ y, (fejerKernel N (x - y) : ℂ) * mFourier η y).im := by
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
    simp only [Complex.imCLM_apply, Complex.im_ofReal_mul, mFourierIm_apply]
  rw [fejerCutoff_apply_eq_integral, h1, integral_fejerKernel_sub_mul_mFourier,
    Complex.im_ofReal_mul]
  rfl

/-- **The multiplier form of the Fejér cutoff**: the Fourier coefficients of `P_N f` are
`𝔪_N(ξ)` times those of `f`. -/
@[blueprint "lem:tm-fejer-cutoff-multiplier"
  (title := /-- The Fejér cutoff is a Fourier multiplier -/)
  (statement := /-- For $f\in C(\mathbb T^d,\mathbb R)$ and $\xi\in\mathbb Z^d$,
    $\widehat{P_Nf}(\xi)=\mathfrak m_N(\xi)\widehat f(\xi)$, which vanishes for
    $\xi\notin\Lambda_N$. -/)]
theorem mFourierCoeff_fejerCutoff (N : ℕ) (f : C(UnitAddTorus ι, ℝ)) (ξ : ι → ℤ) :
    mFourierCoeff (fun x : UnitAddTorus ι => (fejerCutoff ι N f x : ℂ)) ξ =
      (fejerMultiplier N ξ : ℂ) * mFourierCoeff (fun x : UnitAddTorus ι => (f x : ℂ)) ξ := by
  rw [mFourierCoeff, mFourierCoeff]
  /-- Step 1. By Fubini (`MeasureTheory.integral\_integral\_swap`; the integrand is
  continuous on the compact space $\mathbb T^d\times\mathbb T^d$) and the convolution form,
  $\int e_{-\xi}(x)\int K_N(x-y)f(y)\,dy\,dx
    =\int\int e_{-\xi}(x)K_N(x-y)f(y)\,dx\,dy$. -/
  have h1 : ∀ x : UnitAddTorus ι, mFourier (-ξ) x • ((fejerCutoff ι N f x : ℝ) : ℂ) =
      ∫ y, mFourier (-ξ) x * ((fejerKernel N (x - y) : ℂ) * (f y : ℂ)) := by
    intro x
    rw [fejerCutoff_apply_eq_integral, ← integral_complex_ofReal, smul_eq_mul,
      ← integral_const_mul]
    simp only [Complex.ofReal_mul]
  have hcont : Continuous (Function.uncurry fun x y : UnitAddTorus ι =>
      mFourier (-ξ) x * ((fejerKernel N (x - y) : ℂ) * (f y : ℂ))) :=
    ((mFourier (-ξ)).continuous.comp continuous_fst).mul
      ((Complex.continuous_ofReal.comp
        ((continuous_fejerKernel N).comp (continuous_fst.sub continuous_snd))).mul
        (Complex.continuous_ofReal.comp (f.continuous.comp continuous_snd)))
  have hint : Integrable (Function.uncurry fun x y : UnitAddTorus ι =>
      mFourier (-ξ) x * ((fejerKernel N (x - y) : ℂ) * (f y : ℂ))) (volume.prod volume) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  /-- Step 2. For fixed $y$, using $e_{-\xi}(x)=e_{-\xi}(x-y)e_{-\xi}(y)$ and the translation
  invariance of the measure (`MeasureTheory.integral\_sub\_right\_eq\_self`), the inner
  integral is $e_{-\xi}(y)f(y)\widehat{K_N}(\xi)=\mathfrak m_N(\xi)e_{-\xi}(y)f(y)$
  (Lemma \ref{lem:tm-fejer-kernel-coeff}). Integrate in $y$. -/
  have h3 := mFourierCoeff_fejerKernel (ι := ι) N ξ
  rw [mFourierCoeff] at h3
  have h2 : ∀ y : UnitAddTorus ι,
      ∫ x, mFourier (-ξ) x * ((fejerKernel N (x - y) : ℂ) * (f y : ℂ)) =
        (fejerMultiplier N ξ : ℂ) * (mFourier (-ξ) y • (f y : ℂ)) := by
    intro y
    have h4 := integral_sub_right_eq_self (μ := volume) (fun z : UnitAddTorus ι =>
      (mFourier (-ξ) y * (f y : ℂ)) * (mFourier (-ξ) z • (fejerKernel N z : ℂ))) y
    have h6 : ∫ z : UnitAddTorus ι,
        (mFourier (-ξ) y * (f y : ℂ)) * (mFourier (-ξ) z • (fejerKernel N z : ℂ)) =
        (mFourier (-ξ) y * (f y : ℂ)) * (fejerMultiplier N ξ : ℂ) := by
      rw [integral_const_mul, h3]
    rw [smul_eq_mul, mul_comm, ← h6, ← h4]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h5 : mFourier (-ξ) x = mFourier (-ξ) (x - y) * mFourier (-ξ) y := by
      rw [← mFourier_apply_add, sub_add_cancel]
    simp only [smul_eq_mul]
    rw [h5]
    ring
  simp_rw [h1]
  rw [integral_integral_swap hint]
  simp_rw [h2]
  rw [integral_const_mul]

/-- **The Fejér cutoff in the form of the paper**:
`P_N f = ∑_{ξ ∈ Λ_N} 𝔪_N(ξ) f̂(ξ) e_ξ` (complex characters). -/
@[blueprint "lem:tm-fejer-cutoff-complex"
  (title := /-- Complex form of the Fejér cutoff -/)
  (statement := /-- For $f\in C(\mathbb T^d,\mathbb R)$ and $x\in\mathbb T^d$,
    \[
      (P_Nf)(x)=\sum_{\xi\in\Lambda_N}\mathfrak m_N(\xi)\widehat f(\xi)e^{2\pi i\xi\cdot x},
      \qquad\widehat f(\xi)=\int_{\mathbb T^d}f(y)e^{-2\pi i\xi\cdot y}\,dy ,
    \]
    the sum on the right being real: $P_N$ preserves real-valued functions. -/)]
theorem coe_fejerCutoff_apply (N : ℕ) (f : C(UnitAddTorus ι, ℝ)) (x : UnitAddTorus ι) :
    ((fejerCutoff ι N f x : ℝ) : ℂ) = ∑ ξ ∈ fejerBox ι N, (fejerMultiplier N ξ : ℂ) *
      mFourierCoeff (fun y : UnitAddTorus ι => (f y : ℂ)) ξ * mFourier ξ x := by
  /-- Step 1. By the convolution form and the complex form of the kernel
  (Lemma \ref{lem:tm-fejer-kernel-sum}),
  $(P_Nf)(x)=\int\sum_{\xi\in\Lambda_N}\mathfrak m_N(\xi)e_\xi(x)e_{-\xi}(y)f(y)\,dy$. -/
  rw [fejerCutoff_apply_eq_integral, ← integral_complex_ofReal]
  have h : ∀ y, ((fejerKernel N (x - y) * f y : ℝ) : ℂ) = ∑ ξ ∈ fejerBox ι N,
      ((fejerMultiplier N ξ : ℂ) * mFourier ξ x) * (mFourier (-ξ) y • (f y : ℂ)) := by
    intro y
    rw [Complex.ofReal_mul, coe_fejerKernel, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [mFourier_apply_sub, smul_eq_mul]
    ring
  /-- Step 2. Integrate termwise (`integral\_finsetSum`):
  $\int e_{-\xi}(y)f(y)\,dy=\widehat f(\xi)$. -/
  have hint : ∀ ξ ∈ fejerBox ι N, Integrable fun y : UnitAddTorus ι =>
      ((fejerMultiplier N ξ : ℂ) * mFourier ξ x) * (mFourier (-ξ) y • (f y : ℂ)) :=
    fun ξ _ => (integrable_of_continuous ((mFourier (-ξ)).continuous.smul
      (Complex.continuous_ofReal.comp f.continuous))).const_mul _
  simp_rw [h]
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [integral_const_mul, mFourierCoeff]
  ring

/-- `P_N` fixes the constants. -/
@[blueprint "lem:tm-fejer-cutoff-const"
  (statement := /-- For every $c\in\mathbb R$, $P_Nc=c$. -/)]
theorem fejerCutoff_const (N : ℕ) (c : ℝ) :
    fejerCutoff ι N (ContinuousMap.const _ c) = ContinuousMap.const _ c := by
  /-- $\int K_N(x-y)c\,dy=c$ because the kernel has integral $1$
  (`integral\_mul\_const`). -/
  ext x
  rw [fejerCutoff_apply_eq_integral]
  simp only [ContinuousMap.const_apply]
  rw [integral_mul_const, integral_fejerKernel_sub N, one_mul]

/-! ### Convergence -/

/-- **Fejér's theorem on the torus**: `P_N f → f` uniformly, for every continuous `f`. -/
@[blueprint "lem:tm-fejer-cutoff-tendsto"
  (title := /-- Fejér's theorem -/)
  (statement := /-- For every $f\in C(\mathbb T^d)$,
    \[
      P_Nf\to f\quad\text{in }C(\mathbb T^d)\qquad(N\to\infty),
    \]
    that is $\|P_Nf-f\|_{L^\infty(\mathbb T^d)}\to0$. -/)]
theorem tendsto_fejerCutoff_apply (f : C(UnitAddTorus ι, ℝ)) :
    Tendsto (fun N : ℕ => fejerCutoff ι N f) atTop (𝓝 f) := by
  /-- Step 1 (trigonometric polynomials). For a real character $e\in\{c_\xi,s_\xi\}$,
  $P_Ne=\mathfrak m_N(\xi)e\to e$ since $\mathfrak m_N(\xi)\to1$. By linearity
  $P_Np\to p$ for every $p$ in the real span of the characters
  (`Submodule.span\_induction`). -/
  have hspan : ∀ p ∈ Submodule.span ℝ (Set.range (mFourierRe (ι := ι)) ∪ Set.range mFourierIm),
      Tendsto (fun N : ℕ => fejerCutoff ι N p) atTop (𝓝 p) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      rcases hp with ⟨ξ, rfl⟩ | ⟨ξ, rfl⟩
      · simp_rw [fejerCutoff_mFourierRe]
        have h := (tendsto_fejerMultiplier ξ).smul_const (mFourierRe ξ)
        rwa [one_smul] at h
      · simp_rw [fejerCutoff_mFourierIm]
        have h := (tendsto_fejerMultiplier ξ).smul_const (mFourierIm ξ)
        rwa [one_smul] at h
    | zero =>
      simp_rw [map_zero]
      exact tendsto_const_nhds
    | add p q _ _ hp hq =>
      simp_rw [map_add]
      exact hp.add hq
    | smul c p _ hp =>
      simp_rw [map_smul]
      exact hp.const_smul c
  /-- Step 2 (density). The span is dense (`dense\_span\_mFourierRe\_mFourierIm`)
  and $\|P_N\|\le1$: given $\varepsilon>0$ choose $p$ in the span with
  $\|f-p\|<\varepsilon/3$; then
  $\|P_Nf-f\|\le\|P_N(f-p)\|+\|P_Np-p\|+\|p-f\|<\varepsilon$ for $N$ large
  (`Metric.tendsto\_atTop`). -/
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨p, hp, hfp⟩ := Metric.mem_closure_iff.1 (dense_span_mFourierRe_mFourierIm f) (ε / 3)
    (by positivity)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (hspan p hp) (ε / 3) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 : dist (fejerCutoff ι N f) (fejerCutoff ι N p) ≤ dist f p := by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact norm_fejerCutoff_apply_le N _
  have h2 := hN₀ N hN
  have h3 := dist_triangle4 (fejerCutoff ι N f) (fejerCutoff ι N p) p f
  rw [dist_comm p f] at h3
  linarith

/-- **Uniform convergence of the Fejér cutoff on compact sets of functions**
(`eq:F:uniform-fejer-on-compact`). -/
@[blueprint "eq:F:uniform-fejer-on-compact"
  (title := /-- Uniform convergence of the Fejér cutoff on compact sets -/)
  (statement := /-- Since $P_Nf\to f$ in $C(\mathbb T^d)$ for each $f\in C(\mathbb T^d)$ and
    $\|P_N\|\le1$, by the standard compactness argument
    \[
      \sup_{f\in\mathcal K}\|P_Nf-f\|_{L^\infty(\mathbb T^d)}\to0
      \quad\text{for every compact }\mathcal K\subset C(\mathbb T^d).
    \]
    \emph{Formalization.} For every $\varepsilon>0$ there is $N_0$ such that
    $\|P_Nf-f\|_\infty\le\varepsilon$ for all $N\ge N_0$ and $f\in\mathcal K$. -/)]
theorem eventually_forall_norm_fejerCutoff_sub_le {K : Set C(UnitAddTorus ι, ℝ)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ f ∈ K, ‖fejerCutoff ι N f - f‖ ≤ ε :=
  ContinuousLinearMap.eventually_forall_norm_sub_le_of_isCompact
    (fun N => norm_fejerCutoff_le N) tendsto_fejerCutoff_apply hK hε

/-- Uniform convergence of the Fejér cutoff on compact sets, in the form of
`TendstoUniformlyOn`. -/
@[blueprint "eq:F:uniform-fejer-on-compact"
  (statement := /-- (Uniform convergence.) On every compact $\mathcal K\subset C(\mathbb T^d)$
    the maps $f\mapsto P_Nf$ converge to the identity uniformly. -/)]
theorem tendstoUniformlyOn_fejerCutoff {K : Set C(UnitAddTorus ι, ℝ)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun (N : ℕ) (f : C(UnitAddTorus ι, ℝ)) => fejerCutoff ι N f)
      (fun f => f) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_forall_norm_fejerCutoff_sub_le hK (half_pos hε)] with N hN f hf
  rw [dist_comm, dist_eq_norm]
  exact (hN f hf).trans_lt (half_lt_self hε)

/-! ### The Fejér cutoff and the heat semigroup -/

/-- The truncated heat semigroup on the real characters:
`P_N S(t) c_ξ = 𝔪_N(ξ) e^{-t|ξ|²} c_ξ` for `t ≥ 0`. -/
@[blueprint "lem:tm-fejer-heat-characters"
  (title := /-- The truncated heat semigroup on the characters -/)
  (statement := /-- For $t\ge0$ and $\xi\in\mathbb Z^d$,
    $P_NS(t)c_\xi=\mathfrak m_N(\xi)e^{-t|\xi|^2}c_\xi$ and
    $P_NS(t)s_\xi=\mathfrak m_N(\xi)e^{-t|\xi|^2}s_\xi$: the truncated heat semigroup
    $S_N(t)=P_Ne^{t\Delta}$ is the Fourier multiplier
    $\mathfrak m_N(\xi)e^{-t|\xi|^2}$, supported in $\Lambda_N$. -/)]
theorem fejerCutoff_heatSemigroup_mFourierRe (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (ξ : ι → ℤ) :
    fejerCutoff ι N (heatSemigroup ι t (mFourierRe ξ)) =
      (fejerMultiplier N ξ * heatMultiplier t ξ) • mFourierRe ξ := by
  rw [heatSemigroup_mFourierRe ht, map_smul, fejerCutoff_mFourierRe, smul_smul, mul_comm]

@[blueprint "lem:tm-fejer-heat-characters"
  (statement := /-- (The sine characters.) For $t\ge0$,
    $P_NS(t)s_\xi=\mathfrak m_N(\xi)e^{-t|\xi|^2}s_\xi$. -/)]
theorem fejerCutoff_heatSemigroup_mFourierIm (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (ξ : ι → ℤ) :
    fejerCutoff ι N (heatSemigroup ι t (mFourierIm ξ)) =
      (fejerMultiplier N ξ * heatMultiplier t ξ) • mFourierIm ξ := by
  rw [heatSemigroup_mFourierIm ht, map_smul, fejerCutoff_mFourierIm, smul_smul, mul_comm]

/-- **The Fejér cutoff commutes with the heat semigroup**: `P_N S(t) = S(t) P_N` for every real
`t` (for `t ≤ 0`, `S(t)` is the identity). -/
@[blueprint "lem:tm-fejer-heat-commute"
  (title := /-- The Fejér cutoff commutes with the heat semigroup -/)
  (statement := /-- For every $N$ and $t\ge0$, $P_Ne^{t\Delta}=e^{t\Delta}P_N$ on
    $C(\mathbb T^d)$: both are the Fourier multiplier $\mathfrak m_N(\xi)e^{-t|\xi|^2}$.
    (In Lean, for every real $t$, with $S(t)=\mathrm{id}$ for $t\le0$.) -/)]
theorem fejerCutoff_comp_heatSemigroup (N : ℕ) (t : ℝ) :
    (fejerCutoff ι N).comp (heatSemigroup ι t) = (heatSemigroup ι t).comp (fejerCutoff ι N) := by
  /-- Step 1. For $t\le0$, $S(t)=\mathrm{id}$ (`heatSemigroup\_of\_nonpos`). -/
  rcases le_or_gt t 0 with ht | ht
  · rw [heatSemigroup_of_nonpos ht]
    rfl
  /-- Step 2. For $t>0$ both sides are continuous linear maps that agree on the real
  characters, where they act by $\mathfrak m_N(\xi)e^{-t|\xi|^2}$; the characters span a
  dense subspace (`ContinuousLinearMap.ext\_on` with
  `dense\_span\_mFourierRe\_mFourierIm`). -/
  · refine ContinuousLinearMap.ext_on dense_span_mFourierRe_mFourierIm ?_
    rintro p (⟨ξ, rfl⟩ | ⟨ξ, rfl⟩)
    · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        heatSemigroup_mFourierRe ht.le, map_smul, fejerCutoff_mFourierRe, map_smul,
        heatSemigroup_mFourierRe ht.le, smul_smul, smul_smul, mul_comm]
    · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        heatSemigroup_mFourierIm ht.le, map_smul, fejerCutoff_mFourierIm, map_smul,
        heatSemigroup_mFourierIm ht.le, smul_smul, smul_smul, mul_comm]

/-- `P_N S(t) f = S(t) P_N f`. -/
@[blueprint "lem:tm-fejer-heat-commute"
  (statement := /-- (Pointwise form.) $P_NS(t)f=S(t)P_Nf$ for every
    $f\in C(\mathbb T^d,\mathbb R)$. -/)]
theorem fejerCutoff_heatSemigroup_apply (N : ℕ) (t : ℝ) (f : C(UnitAddTorus ι, ℝ)) :
    fejerCutoff ι N (heatSemigroup ι t f) = heatSemigroup ι t (fejerCutoff ι N f) :=
  congrArg (fun A : C(UnitAddTorus ι, ℝ) →L[ℝ] C(UnitAddTorus ι, ℝ) => A f)
    (fejerCutoff_comp_heatSemigroup N t)

end UnitAddTorus
