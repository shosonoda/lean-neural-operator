import LongTime.PicardGrid.Contract

/-!
# Dependence of the Picard-type grid model on its reaction

The reaction part of `lem:picard-stability` of the draft (dependence on the model), for the
Picard-type grid model: two models with the same pair `(S_τ, 𝓑_τ)` and two reactions `ρ`,
`ρ'` that differ by at most `ε` on an interval containing the stage values satisfy
`‖Φ_ρ(u₀) - Φ_{ρ'}(u₀)‖ ≤ Q ε` with `Q = T e^{L T}`, `T = M τ`, where `L` is a Lipschitz
bound of `ρ` on the interval. This is the estimate that the draft's `cor:picard-risk` uses
for a fixed linear part.

## Contents

* `picardStage_zero_congr`: the stages of the iteration `0` do not depend on the reaction.
* `picardStabilityConst_le`: the constants,
  `τ ∑_{j<i} (1 + τ L)^j ≤ i τ (1 + τ L)^i ≤ i τ e^{L i τ}`.
* `picardStage_sub_le_of_seminorm`: the stage estimate
  `N(u_i^{(k)} - \tilde u_i^{(k)}) ≤ τ ∑_{j<i} (1 + τ L)^j ε` for a functional `N` on grid
  functions with the properties of a monotone seminorm with `N(𝟏) ≤ 1`.
* `norm_le_of_abs_le_add`, `picardStage_sub_le_geom_of_reaction`,
  `picardStage_sub_le_pow_of_reaction`, `picardStage_sub_le_of_reaction`: the stage estimate
  in the maximum norm, with the three constants.
* `picardMap_sub_le_of_reaction`: the bound for the time map, with `Q = M τ e^{L M τ}`.
* `GridPair.norm_mulVec_le`, `GridPair.tau_nonneg`,
  `GridPair.picardMap_sub_le_of_reaction`, `picardMap_sub_le_of_reaction_box`: the same
  bound under the entrywise hypotheses `GridPair`, and on a box that is invariant by
  `lem:stage-box` (there the hypotheses on the stages hold by that lemma).
* `gridNorm_eq_mul_rpow`, `gridNorm_zero`, `gridNorm_add_le`, `gridNorm_le_of_abs_le_add`:
  the properties of the normalized grid norms `‖·‖_{p,h}`, `1 ≤ p ≤ ∞`, used here.
* `picardStage_gridNorm_sub_le_geom_of_reaction`, `picardStage_gridNorm_sub_le_of_reaction`,
  `picardMap_gridNorm_sub_le_of_reaction`, `GridPair.gridNorm_mulVec_le`,
  `GridPair.picardMap_gridNorm_sub_le_of_reaction`: the same bounds in the grid norms
  (`p = 2` is the normalized Euclidean norm).

## Encoding and deviations from the draft

* **Same linear part.** Only the reaction term of `lem:picard-stability` is proved: the two
  models have the same pair `(S, B)`. The term with `‖A - \tilde A‖` is not formalized.
* **Hypotheses on `(S, B)`.** The draft assumes `‖S_A(t)‖ ≤ 1` for `0 ≤ t ≤ T`, which gives
  `‖S_τ v‖ ≤ ‖v‖` and `‖𝓑_τ v‖ ≤ τ ‖v‖` for `𝓑_τ = ∫₀^τ S_A(s) ds`. These two operator
  bounds, with `τ ≥ 0`, are the hypotheses; nothing else is used. They follow from
  `GridPair` in the maximum norm (`GridPair.norm_mulVec_le`), and in every grid norm when the
  column sums of `S` and `B` are `1` and `τ` as well (`GridPair.gridNorm_mulVec_le`).
* **Which reaction is Lipschitz.** Only `ρ` is assumed to be `L`-Lipschitz on the interval;
  nothing but the distance to `ρ` is assumed on `ρ'`.
* **Distance of the reactions.** `‖ρ - ρ'‖_{L^∞(I)}` is not formed: `ε ≥ 0` is any number
  with `|ρ s - ρ' s| ≤ ε` for `s ∈ I`. The hypothesis `ε ≥ 0` is explicit: it follows from
  the others when the grid is nonempty and `K, M ≥ 1` (then `I` is nonempty), but not on
  the empty grid or for `K = 0`, where the interval may be empty.
* **Stage range.** The draft assumes that "all input and stage values lie in `I`". The
  proof evaluates the reactions at the stages `u_i^{(k)}` with `k < K` and `i < M` only, for
  both models; these are the hypotheses. The outputs `u_M^{(k)}` need not lie in `I`.
* **Indices.** The stage estimates hold for all `k ≤ K` and `i ≤ M` and do not depend on
  `k`. The bound for the time map holds for all `M, K ≥ 0`.
* **Constants.** The induction gives `τ ∑_{j<i} (1 + τ L)^j ε`, which is
  `((1 + τ L)^i - 1) ε / L` when `τ L > 0`. It is at most `i τ (1 + τ L)^i ε`, and this is at
  most `i τ e^{L i τ} ε`; with `i = M` and `T = M τ` the last one is the draft's
  `Q ε = T e^{L T} ε`.
* **Norms.** The draft allows the maximum norm and the normalized Euclidean norm. The
  estimate is proved once for a functional `N` on grid functions with `N(0) = 0`,
  `N(f + g) ≤ N(f) + N(g)` and `N(f) ≤ L N(u) + ε` whenever `|f| ≤ L |u| + ε` pointwise, and
  then stated for the maximum norm and for `gridNorm p`, `1 ≤ p ≤ ∞`.
-/

open Set
open scoped Matrix NNReal ENNReal

namespace LongTime

variable {ι : Type*} [Fintype ι]

/-! ### The iteration `0` and the constants -/

/-- The stages of the iteration `0` do not depend on the reaction. -/
@[blueprint "claim:lt-picard-stage-zero-congr"
  (statement := /-- The stages of the iteration $k=0$ of the Picard-type model,
  $u_i^{(0)}=S_\tau^iu_0$, are the same for any two reactions $\rho$,
  $\widetilde\rho$. -/)]
theorem picardStage_zero_congr (S B : Matrix ι ι ℝ) (ρ ρ' : ℝ → ℝ) (u₀ : ι → ℝ) (i : ℕ) :
    picardStage S B ρ u₀ 0 i = picardStage S B ρ' u₀ 0 i := by
  induction i with
  | zero => rw [picardStage_zero_right, picardStage_zero_right]
  | succ i ih => rw [picardStage, picardStage, ih]

/-- The constants of the stability estimate:
`τ ∑_{j<i} (1 + τ L)^j ≤ i τ (1 + τ L)^i ≤ i τ e^{L i τ}` for `τ ≥ 0`. -/
@[blueprint "claim:lt-picard-stability-const"
  (statement := /-- For $\tau\ge0$, $L\ge0$ and every integer $i\ge0$,
  \[
   \tau\sum_{j=0}^{i-1}(1+\tau L)^j\le i\tau(1+\tau L)^i\le i\tau e^{Li\tau} .
  \]
  With $i=M$ and $T=M\tau$ the right-hand side is the constant $Q=Te^{LT}$ of
  \texttt{lem:picard-stability}. -/)]
theorem picardStabilityConst_le {τ : ℝ} (hτ : 0 ≤ τ) (L : ℝ≥0) (i : ℕ) :
    τ * ∑ j ∈ Finset.range i, (1 + τ * L) ^ j ≤ i * τ * (1 + τ * L) ^ i ∧
      i * τ * (1 + τ * L) ^ i ≤ i * τ * Real.exp (L * (i * τ)) := by
  have hx : 0 ≤ τ * L := mul_nonneg hτ L.coe_nonneg
  have h1 : (1 : ℝ) ≤ 1 + τ * L := by linarith
  constructor
  · /-- Each of the $i$ terms of the sum is at most $(1+\tau L)^i$, because
    $1+\tau L\ge1$. -/
    have hsum : ∑ j ∈ Finset.range i, (1 + τ * (L : ℝ)) ^ j ≤ i * (1 + τ * L) ^ i := by
      calc ∑ j ∈ Finset.range i, (1 + τ * (L : ℝ)) ^ j
          ≤ ∑ _j ∈ Finset.range i, (1 + τ * (L : ℝ)) ^ i :=
            Finset.sum_le_sum fun j hj => pow_le_pow_right₀ h1 (Finset.mem_range.mp hj).le
        _ = i * (1 + τ * L) ^ i := by simp
    calc τ * ∑ j ∈ Finset.range i, (1 + τ * (L : ℝ)) ^ j ≤ τ * (i * (1 + τ * L) ^ i) :=
          mul_le_mul_of_nonneg_left hsum hτ
      _ = i * τ * (1 + τ * L) ^ i := by ring
  · /-- $1+\tau L\le e^{\tau L}$, hence $(1+\tau L)^i\le e^{i\tau L}$. -/
    have hexp : (1 + τ * (L : ℝ)) ^ i ≤ Real.exp (L * (i * τ)) := by
      calc (1 + τ * (L : ℝ)) ^ i ≤ Real.exp (τ * L) ^ i :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (τ * L)]) i
        _ = Real.exp (L * (i * τ)) := by
            rw [← Real.exp_natCast_mul]
            congr 1
            ring
    exact mul_le_mul_of_nonneg_left hexp (mul_nonneg (Nat.cast_nonneg i) hτ)

/-! ### The stage estimate -/

/-- The stage estimate of the stability in the reaction, for a functional `N` on grid
functions: if `N(0) = 0`, `N` is subadditive, `N(f) ≤ L N(u) + ε` whenever
`|f| ≤ L |u| + ε` pointwise, `N(S v) ≤ N(v)` and `N(B v) ≤ τ N(v)`, then the stages of two
models with the same `(S, B)` and reactions `ρ`, `ρ'` with `|ρ - ρ'| ≤ ε` on an interval
containing the stage values satisfy
`N(u_i^{(k)} - \tilde u_i^{(k)}) ≤ τ ∑_{j<i} (1 + τ L)^j ε`. -/
@[blueprint "claim:lt-picard-stability-seminorm"
  (title := /-- The stage estimate for a monotone seminorm -/)
  (statement := /-- Let $N$ be a real functional on grid functions with $N(0)=0$,
  $N(f+g)\le N(f)+N(g)$ and
  \[
   |f|\le L|u|+\varepsilon\mathbf 1\ \text{pointwise}
   \quad\Longrightarrow\quad N(f)\le L\,N(u)+\varepsilon
  \]
  (the maximum norm and the normalized grid norms $\|\cdot\|_{p,h}$, $1\le p\le\infty$, have
  these properties). Let $N(S_\tau v)\le N(v)$ and $N(\mathcal B_\tau v)\le\tau N(v)$ for
  all $v$, with $\tau\ge0$. Let $\rho$ be $L$-Lipschitz on an interval $I=[a,b]$ and let
  $\widetilde\rho$ satisfy $|\rho(s)-\widetilde\rho(s)|\le\varepsilon$ for $s\in I$, with
  $\varepsilon\ge0$. Let $u_i^{(k)}$ and $\widetilde u_i^{(k)}$ be the stages of the
  Picard-type model with the same $S_\tau$, $\mathcal B_\tau$ and $u_0$ and with the
  reactions $\rho$ and $\widetilde\rho$, and assume that
  $u_i^{(k)}(x),\widetilde u_i^{(k)}(x)\in I$ for all $k<K$, $i<M$ and all grid points $x$.
  Then for $0\le k\le K$ and $0\le i\le M$
  \[
   N\big(u_i^{(k)}-\widetilde u_i^{(k)}\big)
   \le\tau\sum_{j=0}^{i-1}(1+\tau L)^j\,\varepsilon .
  \]
  -/)]
theorem picardStage_sub_le_of_seminorm {S B : Matrix ι ι ℝ} {τ ε lo hi : ℝ} {L : ℝ≥0}
    {ρ ρ' : ℝ → ℝ} {N : (ι → ℝ) → ℝ} (hN0 : N 0 = 0)
    (hNadd : ∀ f g : ι → ℝ, N (f + g) ≤ N f + N g)
    (hNdom : ∀ f u : ι → ℝ, (∀ x, |f x| ≤ L * |u x| + ε) → N f ≤ L * N u + ε)
    (hS : ∀ v : ι → ℝ, N (S *ᵥ v) ≤ N v) (hB : ∀ v : ι → ℝ, N (B *ᵥ v) ≤ τ * N v)
    (hτ : 0 ≤ τ) (hε0 : 0 ≤ ε) (hρ : LipschitzOnWith L ρ (Icc lo hi))
    (hε : ∀ s ∈ Icc lo hi, |ρ s - ρ' s| ≤ ε) (u₀ : ι → ℝ) {K M : ℕ}
    (hst : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ u₀ k i x ∈ Icc lo hi)
    (hst' : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ' u₀ k i x ∈ Icc lo hi)
    {k i : ℕ} (hk : k ≤ K) (hi : i ≤ M) :
    N (picardStage S B ρ u₀ k i - picardStage S B ρ' u₀ k i) ≤
      τ * (∑ j ∈ Finset.range i, (1 + τ * L) ^ j) * ε := by
  have hx : 0 ≤ τ * L := mul_nonneg hτ L.coe_nonneg
  have hg : ∀ i : ℕ, 0 ≤ τ * (∑ j ∈ Finset.range i, (1 + τ * (L : ℝ)) ^ j) * ε := fun i =>
    mul_nonneg (mul_nonneg hτ (Finset.sum_nonneg fun j _ => pow_nonneg (by linarith) j)) hε0
  induction k generalizing i with
  | zero =>
    /-- Step 1. At $k=0$ the stages do not depend on the reaction
    (\texttt{claim:lt-picard-stage-zero-congr}), so the difference is $0$. -/
    rw [picardStage_zero_congr S B ρ ρ' u₀ i, sub_self, hN0]
    exact hg i
  | succ k ihk =>
    induction i with
    | zero =>
      /-- Step 2. Suppose the bound holds at $k$ for all $j\le M$. At $k+1$ argue by
      induction on the time index $i$; at $i=0$ both stages are $u_0$. -/
      rw [picardStage_zero_right, picardStage_zero_right, sub_self, hN0]
      exact hg 0
    | succ i ih =>
      have hk' : k < K := hk
      have hi' : i < M := hi
      /-- Step 3. For $i+1\le M$ and $k+1\le K$ the values $u_i^{(k)}(x)$ and
      $\widetilde u_i^{(k)}(x)$ lie in $I$, so pointwise
      \[
       \big|\rho(u_i^{(k)})-\widetilde\rho(\widetilde u_i^{(k)})\big|
       \le\big|\rho(u_i^{(k)})-\rho(\widetilde u_i^{(k)})\big|
        +\big|\rho(\widetilde u_i^{(k)})-\widetilde\rho(\widetilde u_i^{(k)})\big|
       \le L\,\big|u_i^{(k)}-\widetilde u_i^{(k)}\big|+\varepsilon ,
      \]
      hence $N\big(\rho(u_i^{(k)})-\widetilde\rho(\widetilde u_i^{(k)})\big)
      \le L\,N\big(u_i^{(k)}-\widetilde u_i^{(k)}\big)+\varepsilon$. -/
      have hr : N ((fun x => ρ (picardStage S B ρ u₀ k i x)) -
          fun x => ρ' (picardStage S B ρ' u₀ k i x)) ≤
            L * N (picardStage S B ρ u₀ k i - picardStage S B ρ' u₀ k i) + ε := by
        refine hNdom _ _ fun x => ?_
        have hu := hst k hk' i hi' x
        have hu' := hst' k hk' i hi' x
        have h1 := hρ.dist_le_mul _ hu _ hu'
        rw [Real.dist_eq, Real.dist_eq] at h1
        have h2 := hε _ hu'
        have h3 := abs_sub_le (ρ (picardStage S B ρ u₀ k i x))
          (ρ (picardStage S B ρ' u₀ k i x)) (ρ' (picardStage S B ρ' u₀ k i x))
        simp only [Pi.sub_apply]
        linarith
      /-- Step 4. The recursion gives
      $u_{i+1}^{(k+1)}-\widetilde u_{i+1}^{(k+1)}
      =S_\tau\big(u_i^{(k+1)}-\widetilde u_i^{(k+1)}\big)
      +\mathcal B_\tau\big(\rho(u_i^{(k)})-\widetilde\rho(\widetilde u_i^{(k)})\big)$. With
      $d_k(i)=N\big(u_i^{(k)}-\widetilde u_i^{(k)}\big)$, $g_i=\sum_{j<i}(1+\tau L)^j$, the
      bounds on $S_\tau$ and $\mathcal B_\tau$, Step 3 and the two induction hypotheses,
      \[
       d_{k+1}(i+1)\le d_{k+1}(i)+\tau\big(L\,d_k(i)+\varepsilon\big)
       \le\tau\varepsilon\big[(1+\tau L)g_i+1\big]=\tau\varepsilon\,g_{i+1} .
      \]
      -/
      have hdecomp : picardStage S B ρ u₀ (k + 1) (i + 1) -
          picardStage S B ρ' u₀ (k + 1) (i + 1) =
          S *ᵥ (picardStage S B ρ u₀ (k + 1) i - picardStage S B ρ' u₀ (k + 1) i) +
            B *ᵥ ((fun x => ρ (picardStage S B ρ u₀ k i x)) -
              fun x => ρ' (picardStage S B ρ' u₀ k i x)) := by
        rw [picardStage, picardStage, Matrix.mulVec_sub, Matrix.mulVec_sub]
        abel
      have h1 := ih hi'.le
      have h2 := ihk hk'.le hi'.le
      have h3 := mul_le_mul_of_nonneg_left
        (hr.trans (add_le_add (mul_le_mul_of_nonneg_left h2 L.coe_nonneg) le_rfl)) hτ
      rw [hdecomp, geom_sum_succ]
      calc N (S *ᵥ (picardStage S B ρ u₀ (k + 1) i - picardStage S B ρ' u₀ (k + 1) i) +
            B *ᵥ ((fun x => ρ (picardStage S B ρ u₀ k i x)) -
              fun x => ρ' (picardStage S B ρ' u₀ k i x)))
          ≤ N (S *ᵥ (picardStage S B ρ u₀ (k + 1) i - picardStage S B ρ' u₀ (k + 1) i)) +
            N (B *ᵥ ((fun x => ρ (picardStage S B ρ u₀ k i x)) -
              fun x => ρ' (picardStage S B ρ' u₀ k i x))) := hNadd _ _
        _ ≤ N (picardStage S B ρ u₀ (k + 1) i - picardStage S B ρ' u₀ (k + 1) i) +
            τ * N ((fun x => ρ (picardStage S B ρ u₀ k i x)) -
              fun x => ρ' (picardStage S B ρ' u₀ k i x)) := add_le_add (hS _) (hB _)
        _ ≤ τ * (∑ j ∈ Finset.range i, (1 + τ * (L : ℝ)) ^ j) * ε +
            τ * (L * (τ * (∑ j ∈ Finset.range i, (1 + τ * (L : ℝ)) ^ j) * ε) + ε) :=
          add_le_add h1 h3
        _ = τ * ((1 + τ * L) * ∑ j ∈ Finset.range i, (1 + τ * (L : ℝ)) ^ j + 1) * ε := by
          ring

/-! ### The maximum norm -/

/-- The maximum norm: a pointwise bound `|f| ≤ L |u| + ε` gives `‖f‖_∞ ≤ L ‖u‖_∞ + ε`. -/
@[blueprint "claim:lt-sup-norm-le-add"
  (statement := /-- Let $L\ge0$ and $\varepsilon\ge0$. If $|f(x)|\le L|u(x)|+\varepsilon$
  for all grid points $x$, then $\|f\|_\infty\le L\|u\|_\infty+\varepsilon$. -/)]
theorem norm_le_of_abs_le_add {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) {f u : ι → ℝ}
    (h : ∀ x, |f x| ≤ L * |u x| + ε) : ‖f‖ ≤ L * ‖u‖ + ε := by
  have hr : 0 ≤ L * ‖u‖ + ε := add_nonneg (mul_nonneg hL (norm_nonneg u)) hε
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun x => ?_
  have h1 := norm_le_pi_norm u x
  rw [Real.norm_eq_abs] at h1 ⊢
  have h2 := mul_le_mul_of_nonneg_left h1 hL
  linarith [h x]

/-- The stage estimate in the maximum norm, with the constant of the induction:
`‖u_i^{(k)} - \tilde u_i^{(k)}‖ ≤ τ ∑_{j<i} (1 + τ L)^j ε`. -/
@[blueprint "claim:lt-picard-stability-stage-geom"
  (title := /-- The stage estimate in the maximum norm, sharp constant -/)
  (statement := /-- Let $\|S_\tau v\|_\infty\le\|v\|_\infty$ and
  $\|\mathcal B_\tau v\|_\infty\le\tau\|v\|_\infty$ for all grid functions $v$, with
  $\tau\ge0$. Let $\rho$ be $L$-Lipschitz on $I=[a,b]$ and
  $|\rho(s)-\widetilde\rho(s)|\le\varepsilon$ for $s\in I$, with $\varepsilon\ge0$. Let
  $u_i^{(k)}$, $\widetilde u_i^{(k)}$ be the stages of the Picard-type model with the same
  $S_\tau$, $\mathcal B_\tau$, $u_0$ and the reactions $\rho$, $\widetilde\rho$, and assume
  $u_i^{(k)}(x),\widetilde u_i^{(k)}(x)\in I$ for all $k<K$, $i<M$ and all grid points $x$.
  Then for $0\le k\le K$ and $0\le i\le M$
  \[
   \big\|u_i^{(k)}-\widetilde u_i^{(k)}\big\|_\infty
   \le\tau\sum_{j=0}^{i-1}(1+\tau L)^j\,\varepsilon
   \quad\Big(=\frac{(1+\tau L)^i-1}{L}\,\varepsilon\ \text{if }\tau L>0\Big).
  \]
  -/)]
theorem picardStage_sub_le_geom_of_reaction {S B : Matrix ι ι ℝ} {τ ε lo hi : ℝ} {L : ℝ≥0}
    {ρ ρ' : ℝ → ℝ} (hS : ∀ v : ι → ℝ, ‖S *ᵥ v‖ ≤ ‖v‖) (hB : ∀ v : ι → ℝ, ‖B *ᵥ v‖ ≤ τ * ‖v‖)
    (hτ : 0 ≤ τ) (hε0 : 0 ≤ ε) (hρ : LipschitzOnWith L ρ (Icc lo hi))
    (hε : ∀ s ∈ Icc lo hi, |ρ s - ρ' s| ≤ ε) (u₀ : ι → ℝ) {K M : ℕ}
    (hst : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ u₀ k i x ∈ Icc lo hi)
    (hst' : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ' u₀ k i x ∈ Icc lo hi)
    {k i : ℕ} (hk : k ≤ K) (hi : i ≤ M) :
    ‖picardStage S B ρ u₀ k i - picardStage S B ρ' u₀ k i‖ ≤
      τ * (∑ j ∈ Finset.range i, (1 + τ * L) ^ j) * ε := by
  /-- The maximum norm satisfies the hypotheses of
  \texttt{claim:lt-picard-stability-seminorm}: it is a norm, and its third property is
  \texttt{claim:lt-sup-norm-le-add}. -/
  exact picardStage_sub_le_of_seminorm (N := norm) norm_zero norm_add_le
    (fun _ _ h => norm_le_of_abs_le_add L.coe_nonneg hε0 h) hS hB hτ hε0 hρ hε u₀ hst hst' hk hi

/-- The stage estimate in the maximum norm with the constant `i τ (1 + τ L)^i`. -/
@[blueprint "claim:lt-picard-stability-stage-pow"
  (title := /-- The stage estimate in the maximum norm, intermediate constant -/)
  (statement := /-- Under the hypotheses of \texttt{claim:lt-picard-stability-stage-geom},
  for $0\le k\le K$ and $0\le i\le M$
  \[
   \big\|u_i^{(k)}-\widetilde u_i^{(k)}\big\|_\infty\le i\tau(1+\tau L)^i\,\varepsilon .
  \]
  -/)]
theorem picardStage_sub_le_pow_of_reaction {S B : Matrix ι ι ℝ} {τ ε lo hi : ℝ} {L : ℝ≥0}
    {ρ ρ' : ℝ → ℝ} (hS : ∀ v : ι → ℝ, ‖S *ᵥ v‖ ≤ ‖v‖) (hB : ∀ v : ι → ℝ, ‖B *ᵥ v‖ ≤ τ * ‖v‖)
    (hτ : 0 ≤ τ) (hε0 : 0 ≤ ε) (hρ : LipschitzOnWith L ρ (Icc lo hi))
    (hε : ∀ s ∈ Icc lo hi, |ρ s - ρ' s| ≤ ε) (u₀ : ι → ℝ) {K M : ℕ}
    (hst : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ u₀ k i x ∈ Icc lo hi)
    (hst' : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ' u₀ k i x ∈ Icc lo hi)
    {k i : ℕ} (hk : k ≤ K) (hi : i ≤ M) :
    ‖picardStage S B ρ u₀ k i - picardStage S B ρ' u₀ k i‖ ≤
      i * τ * (1 + τ * L) ^ i * ε := by
  /-- \texttt{claim:lt-picard-stability-stage-geom} and the first inequality of
  \texttt{claim:lt-picard-stability-const}, multiplied by $\varepsilon\ge0$. -/
  exact (picardStage_sub_le_geom_of_reaction hS hB hτ hε0 hρ hε u₀ hst hst' hk hi).trans
    (mul_le_mul_of_nonneg_right (picardStabilityConst_le hτ L i).1 hε0)

/-- The stage estimate of the reaction part of `lem:picard-stability` in the maximum norm:
`‖u_i^{(k)} - \tilde u_i^{(k)}‖ ≤ i τ e^{L i τ} ε`. -/
@[blueprint "claim:lt-picard-stability-stage"
  (title := /-- The stage estimate in the maximum norm -/)
  (statement := /-- Under the hypotheses of \texttt{claim:lt-picard-stability-stage-geom},
  for $0\le k\le K$ and $0\le i\le M$, with $t=i\tau$,
  \[
   \big\|u_i^{(k)}-\widetilde u_i^{(k)}\big\|_\infty\le t\,e^{Lt}\,\varepsilon .
  \]
  This is the bound $d_k(t)\le te^{L_ft}\Delta$ in the proof of
  \texttt{lem:picard-stability}, for two models with the same linear part. -/)]
theorem picardStage_sub_le_of_reaction {S B : Matrix ι ι ℝ} {τ ε lo hi : ℝ} {L : ℝ≥0}
    {ρ ρ' : ℝ → ℝ} (hS : ∀ v : ι → ℝ, ‖S *ᵥ v‖ ≤ ‖v‖) (hB : ∀ v : ι → ℝ, ‖B *ᵥ v‖ ≤ τ * ‖v‖)
    (hτ : 0 ≤ τ) (hε0 : 0 ≤ ε) (hρ : LipschitzOnWith L ρ (Icc lo hi))
    (hε : ∀ s ∈ Icc lo hi, |ρ s - ρ' s| ≤ ε) (u₀ : ι → ℝ) {K M : ℕ}
    (hst : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ u₀ k i x ∈ Icc lo hi)
    (hst' : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ' u₀ k i x ∈ Icc lo hi)
    {k i : ℕ} (hk : k ≤ K) (hi : i ≤ M) :
    ‖picardStage S B ρ u₀ k i - picardStage S B ρ' u₀ k i‖ ≤
      i * τ * Real.exp (L * (i * τ)) * ε := by
  /-- \texttt{claim:lt-picard-stability-stage-pow} and the second inequality of
  \texttt{claim:lt-picard-stability-const}, multiplied by $\varepsilon\ge0$. -/
  exact (picardStage_sub_le_pow_of_reaction hS hB hτ hε0 hρ hε u₀ hst hst' hk hi).trans
    (mul_le_mul_of_nonneg_right (picardStabilityConst_le hτ L i).2 hε0)

/-- The reaction part of `lem:picard-stability` of the draft for the Picard-type grid model,
in the maximum norm: two models with the same `(S, B)` whose reactions differ by at most `ε`
on an interval containing the stage values satisfy
`‖Φ_ρ(u₀) - Φ_{ρ'}(u₀)‖ ≤ Q ε` with `Q = M τ e^{L M τ}`. -/
@[blueprint "claim:lt-picard-stability-reaction"
  (title := /-- Dependence of the Picard-type grid model on its reaction -/)
  (statement := /-- Let $\|S_\tau v\|_\infty\le\|v\|_\infty$ and
  $\|\mathcal B_\tau v\|_\infty\le\tau\|v\|_\infty$ for all grid functions $v$, with
  $\tau\ge0$. Let $\rho$ be $L$-Lipschitz on $I=[a,b]$ and
  $|\rho(s)-\widetilde\rho(s)|\le\varepsilon$ for $s\in I$, with $\varepsilon\ge0$. Let $u_0$
  be an input such that the stages $u_i^{(k)}$ and $\widetilde u_i^{(k)}$ of the two models
  with the reactions $\rho$ and $\widetilde\rho$ take values in $I$ for all $k<K$ and $i<M$.
  Then, with $T=M\tau$,
  \[
   \|\Phi_{\rho}(u_0)-\Phi_{\widetilde\rho}(u_0)\|_\infty\le Q\,\varepsilon,
   \qquad Q=Te^{LT} .
  \]
  This is \texttt{lem:picard-stability} for two model pairs with the same linear part
  ($A=\widetilde A$), with $\varepsilon\ge\|\rho-\widetilde\rho\|_{L^\infty(I)}$. Only
  $\rho$ has to be Lipschitz, and the outputs $u_M^{(k)}$ need not lie in $I$. -/)]
theorem picardMap_sub_le_of_reaction {S B : Matrix ι ι ℝ} {τ ε lo hi : ℝ} {L : ℝ≥0}
    {ρ ρ' : ℝ → ℝ} (hS : ∀ v : ι → ℝ, ‖S *ᵥ v‖ ≤ ‖v‖) (hB : ∀ v : ι → ℝ, ‖B *ᵥ v‖ ≤ τ * ‖v‖)
    (hτ : 0 ≤ τ) (hε0 : 0 ≤ ε) (hρ : LipschitzOnWith L ρ (Icc lo hi))
    (hε : ∀ s ∈ Icc lo hi, |ρ s - ρ' s| ≤ ε) (u₀ : ι → ℝ) {K M : ℕ}
    (hst : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ u₀ k i x ∈ Icc lo hi)
    (hst' : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ' u₀ k i x ∈ Icc lo hi) :
    ‖picardMap S B ρ M K u₀ - picardMap S B ρ' M K u₀‖ ≤
      M * τ * Real.exp (L * (M * τ)) * ε := by
  /-- $\Phi_\rho(u_0)=u_M^{(K)}$: this is \texttt{claim:lt-picard-stability-stage} at
  $k=K$, $i=M$. In its proof, $d_k(i)=\|u_i^{(k)}-\widetilde u_i^{(k)}\|_\infty$ satisfies
  $d_0(i)=0$, $d_k(0)=0$ and
  $d_{k+1}(i+1)\le d_{k+1}(i)+\tau\big(L\,d_k(i)+\varepsilon\big)$, which gives
  $d_k(i)\le\tau\sum_{j<i}(1+\tau L)^j\varepsilon\le i\tau e^{Li\tau}\varepsilon$ by
  induction on $k$ and $i$. -/
  exact picardStage_sub_le_of_reaction hS hB hτ hε0 hρ hε u₀ hst hst' le_rfl le_rfl

/-! ### Hypotheses on the pair: `GridPair` -/

/-- Under `GridPair`, `S` is a contraction of the maximum norm and `B` has norm at most
`τ`. -/
@[blueprint "claim:lt-grid-pair-norm"
  (statement := /-- If $S_\tau,\mathcal B_\tau\ge0$ entrywise, $S_\tau\mathbf 1=\mathbf 1$
  and $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$, then for every grid function $v$
  \[
   \|S_\tau v\|_\infty\le\|v\|_\infty,\qquad
   \|\mathcal B_\tau v\|_\infty\le\tau\|v\|_\infty .
  \]
  -/)]
theorem GridPair.norm_mulVec_le {S B : Matrix ι ι ℝ} {τ γ : ℝ} (h : GridPair S B τ γ)
    (v : ι → ℝ) : ‖S *ᵥ v‖ ≤ ‖v‖ ∧ ‖B *ᵥ v‖ ≤ τ * ‖v‖ := by
  /-- $|S_\tau v|\le S_\tau|v|$ and $|\mathcal B_\tau v|\le\mathcal B_\tau|v|$
  componentwise; conclude with the row sums (\texttt{claim:lt-sup-norm-le}). -/
  constructor
  · have h1 := norm_le_of_abs_le_mulVec h.S_nonneg h.S_one (f := S *ᵥ v) (z := v)
      (abs_mulVec_le_of_entry_nonneg h.S_nonneg fun _ => le_rfl)
    rwa [one_mul] at h1
  · exact norm_le_of_abs_le_mulVec h.B_nonneg h.B_one
      (abs_mulVec_le_of_entry_nonneg h.B_nonneg fun _ => le_rfl)

/-- Under `GridPair` on a nonempty grid, `τ ≥ 0`. -/
@[blueprint "claim:lt-grid-pair-tau"
  (statement := /-- If $\mathcal B_\tau\ge0$ entrywise and
  $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$ on a nonempty grid, then $\tau\ge0$. -/)]
theorem GridPair.tau_nonneg [Nonempty ι] {S B : Matrix ι ι ℝ} {τ γ : ℝ}
    (h : GridPair S B τ γ) : 0 ≤ τ := by
  obtain ⟨x₀⟩ := ‹Nonempty ι›
  have hB1 : ∑ y, B x₀ y = τ := by
    simpa [Matrix.mulVec, dotProduct] using congrFun h.B_one x₀
  exact hB1 ▸ Finset.sum_nonneg fun y _ => h.B_nonneg x₀ y

/-- The reaction part of `lem:picard-stability` in the maximum norm under the entrywise
hypotheses `GridPair` on `(S, B)`. -/
@[blueprint "claim:lt-picard-stability-grid-pair"
  (title := /-- Dependence on the reaction under the entrywise hypotheses -/)
  (statement := /-- Let $S_\tau,\mathcal B_\tau\ge0$ entrywise,
  $S_\tau\mathbf 1=\mathbf 1$ and $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$ with $\tau\ge0$
  (on a nonempty grid $\tau\ge0$ follows). Let $\rho$ be $L$-Lipschitz on $I=[a,b]$ and
  $|\rho(s)-\widetilde\rho(s)|\le\varepsilon$ for $s\in I$, with $\varepsilon\ge0$. Let
  $u_0$ be an input such that the stages $u_i^{(k)}$ and $\widetilde u_i^{(k)}$ of the two
  models take values in $I$ for all $k<K$ and $i<M$. Then, with $T=M\tau$,
  \[
   \|\Phi_{\rho}(u_0)-\Phi_{\widetilde\rho}(u_0)\|_\infty\le Te^{LT}\,\varepsilon .
  \]
  -/)]
theorem GridPair.picardMap_sub_le_of_reaction {S B : Matrix ι ι ℝ} {τ γ ε lo hi : ℝ}
    {L : ℝ≥0} {ρ ρ' : ℝ → ℝ} (h : GridPair S B τ γ) (hτ : 0 ≤ τ) (hε0 : 0 ≤ ε)
    (hρ : LipschitzOnWith L ρ (Icc lo hi)) (hε : ∀ s ∈ Icc lo hi, |ρ s - ρ' s| ≤ ε)
    (u₀ : ι → ℝ) {K M : ℕ}
    (hst : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ u₀ k i x ∈ Icc lo hi)
    (hst' : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ' u₀ k i x ∈ Icc lo hi) :
    ‖picardMap S B ρ M K u₀ - picardMap S B ρ' M K u₀‖ ≤
      M * τ * Real.exp (L * (M * τ)) * ε := by
  /-- The two operator bounds hold by \texttt{claim:lt-grid-pair-norm}; apply
  \texttt{claim:lt-picard-stability-reaction}. -/
  exact LongTime.picardMap_sub_le_of_reaction (fun v => (h.norm_mulVec_le v).1)
    (fun v => (h.norm_mulVec_le v).2) hτ hε0 hρ hε u₀ hst hst'

/-- The reaction part of `lem:picard-stability` on a box that is invariant by
`lem:stage-box`: if both reactions point inward at the endpoints of `[a, b]`, are
`L`-Lipschitz there and the matrix test `2 M L B ≤ S` holds, then for every input in the box
`‖Φ_ρ(u₀) - Φ_{ρ'}(u₀)‖ ≤ M τ e^{L M τ} ε`, with no hypothesis on the stages. -/
@[blueprint "claim:lt-picard-stability-box"
  (title := /-- Dependence on the reaction on an invariant box -/)
  (statement := /-- Let $S_\tau,\mathcal B_\tau\ge0$ entrywise,
  $S_\tau\mathbf 1=\mathbf 1$ and $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$ with $\tau\ge0$.
  Let $a\le b$ and let $\rho$, $\widetilde\rho$ both satisfy the hypotheses of
  \texttt{lem:stage-box} with the same constant $L$: $\rho(a)\ge0\ge\rho(b)$,
  $\widetilde\rho(a)\ge0\ge\widetilde\rho(b)$, both are $L$-Lipschitz on $[a,b]$, and
  $2ML\mathcal B_\tau\le S_\tau$ entrywise.
  If $|\rho(s)-\widetilde\rho(s)|\le\varepsilon$ for $s\in[a,b]$, then for every input
  $a\mathbf 1\le u_0\le b\mathbf 1$ and all $K\ge0$, with $T=M\tau$,
  \[
   \|\Phi_{\rho}(u_0)-\Phi_{\widetilde\rho}(u_0)\|_\infty\le Te^{LT}\,\varepsilon .
  \]
  -/)]
theorem picardMap_sub_le_of_reaction_box {S B : Matrix ι ι ℝ} {τ γ ε a b : ℝ} {L : ℝ≥0}
    {ρ ρ' : ℝ → ℝ} {M : ℕ} (h : GridPair S B τ γ) (hτ : 0 ≤ τ) (hab : a ≤ b)
    (hρa : 0 ≤ ρ a) (hρb : ρ b ≤ 0) (hρ : LipschitzOnWith L ρ (Icc a b))
    (hρ'a : 0 ≤ ρ' a) (hρ'b : ρ' b ≤ 0) (hρ' : LipschitzOnWith L ρ' (Icc a b))
    (hdom : ∀ x y, 2 * (M : ℝ) * L * B x y ≤ S x y)
    (hε : ∀ s ∈ Icc a b, |ρ s - ρ' s| ≤ ε) {u₀ : ι → ℝ}
    (hu₀ : u₀ ∈ Icc (fun _ : ι => a) (fun _ => b)) (K : ℕ) :
    ‖picardMap S B ρ M K u₀ - picardMap S B ρ' M K u₀‖ ≤
      M * τ * Real.exp (L * (M * τ)) * ε := by
  /-- Step 1. $\varepsilon\ge|\rho(a)-\widetilde\rho(a)|\ge0$. -/
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε a (left_mem_Icc.mpr hab))
  /-- Step 2. By \texttt{lem:stage-box}, applied to $\rho$ and to $\widetilde\rho$, all
  stages $(k,i)$, $i\le M$, of both models lie in the box; apply
  \texttt{claim:lt-picard-stability-grid-pair}. -/
  have hbox : ∀ {σ : ℝ → ℝ}, 0 ≤ σ a → σ b ≤ 0 → LipschitzOnWith L σ (Icc a b) →
      ∀ k < K, ∀ i < M, ∀ x, picardStage S B σ u₀ k i x ∈ Icc a b :=
    fun hσa hσb hσ k _ i hi x =>
      have hmem := lem_stage_box h.S_nonneg h.B_nonneg h.S_one h.B_one hab hσa hσb hσ hdom
        hu₀ k hi.le
      ⟨hmem.1 x, hmem.2 x⟩
  exact h.picardMap_sub_le_of_reaction hτ hε0 hρ hε u₀ (hbox hρa hρb hρ)
    (hbox hρ'a hρ'b hρ')

/-! ### The normalized grid norms -/

/-- For `p < ∞`, `‖u‖_{p,h} = m_h^{-1/p} (∑_x |u(x)|^p)^{1/p}`. -/
@[blueprint "claim:lt-grid-norm-eq"
  (statement := /-- For $p<\infty$ and a grid with $m_h$ points,
  $\|u\|_{p,h}=m_h^{-1/p}\big(\sum_x|u(x)|^p\big)^{1/p}$. -/)]
theorem gridNorm_eq_mul_rpow {p : ℝ≥0∞} (hp : p ≠ ⊤) (u : ι → ℝ) :
    gridNorm p u = (Fintype.card ι : ℝ)⁻¹ ^ (1 / p.toReal) *
      (∑ x, |u x| ^ p.toReal) ^ (1 / p.toReal) := by
  simp only [gridNorm, hp, ite_false]
  rw [one_div, Real.mul_rpow (by positivity)
    (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _)]

/-- `‖0‖_{p,h} = 0` for `1 ≤ p ≤ ∞`. -/
@[blueprint "claim:lt-grid-norm-zero"
  (statement := /-- For $1\le p\le\infty$, $\|0\|_{p,h}=0$. -/)]
theorem gridNorm_zero {p : ℝ≥0∞} (hp : 1 ≤ p) : gridNorm p (0 : ι → ℝ) = 0 := by
  by_cases hptop : p = ⊤
  · simp [gridNorm, hptop]
  · have hp1 : 1 ≤ p.toReal := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).mpr hp
    have hp0 : p.toReal ≠ 0 := by linarith
    simp [gridNorm, hptop, hp0]

/-- The triangle inequality of the grid norms `‖·‖_{p,h}`, `1 ≤ p ≤ ∞`. -/
@[blueprint "claim:lt-grid-norm-add"
  (statement := /-- For $1\le p\le\infty$ and grid functions $f,g$,
  $\|f+g\|_{p,h}\le\|f\|_{p,h}+\|g\|_{p,h}$ (Minkowski's inequality). -/)]
theorem gridNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) (f g : ι → ℝ) :
    gridNorm p (f + g) ≤ gridNorm p f + gridNorm p g := by
  by_cases hptop : p = ⊤
  · simp only [gridNorm, hptop, ite_true]
    exact norm_add_le f g
  · have hp1 : 1 ≤ p.toReal := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).mpr hp
    rw [gridNorm_eq_mul_rpow hptop, gridNorm_eq_mul_rpow hptop, gridNorm_eq_mul_rpow hptop,
      ← mul_add]
    exact mul_le_mul_of_nonneg_left (Real.Lp_add_le Finset.univ f g hp1)
      (Real.rpow_nonneg (by positivity) _)

/-- The grid norms: a pointwise bound `|f| ≤ L |u| + ε` gives
`‖f‖_{p,h} ≤ L ‖u‖_{p,h} + ε` for `1 ≤ p ≤ ∞` (the norms are monotone, and normalized so
that `‖𝟏‖_{p,h} ≤ 1`). -/
@[blueprint "claim:lt-grid-norm-le-add"
  (statement := /-- Let $1\le p\le\infty$, $L\ge0$ and $\varepsilon\ge0$. If
  $|f(x)|\le L|u(x)|+\varepsilon$ for all grid points $x$, then
  \[
   \|f\|_{p,h}\le L\,\|u\|_{p,h}+\varepsilon .
  \]
  -/)]
theorem gridNorm_le_of_abs_le_add {p : ℝ≥0∞} (hp : 1 ≤ p) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    {f u : ι → ℝ} (h : ∀ x, |f x| ≤ L * |u x| + ε) : gridNorm p f ≤ L * gridNorm p u + ε := by
  by_cases hptop : p = ⊤
  · /-- Step 1. For $p=\infty$ this is \texttt{claim:lt-sup-norm-le-add}. -/
    simp only [gridNorm, hptop, ite_true]
    exact norm_le_of_abs_le_add hL hε h
  · have hp1 : 1 ≤ p.toReal := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).mpr hp
    have hp0 : 0 < p.toReal := by linarith
    have hc : 0 ≤ (Fintype.card ι : ℝ)⁻¹ ^ (1 / p.toReal) :=
      Real.rpow_nonneg (by positivity) _
    /-- Step 2. For $p<\infty$, monotonicity of $t\mapsto t^p$ on $[0,\infty)$ and
    Minkowski's inequality give
    \[
     \Big(\sum_x|f(x)|^p\Big)^{1/p}\le\Big(\sum_x\big(L|u(x)|+\varepsilon\big)^p\Big)^{1/p}
     \le L\Big(\sum_x|u(x)|^p\Big)^{1/p}+m_h^{1/p}\varepsilon .
    \]
    -/
    have hmono : (∑ x, |f x| ^ p.toReal) ^ (1 / p.toReal) ≤
        (∑ x, |L * |u x| + ε| ^ p.toReal) ^ (1 / p.toReal) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _)
        (Finset.sum_le_sum fun x _ =>
          Real.rpow_le_rpow (abs_nonneg _) ((h x).trans (le_abs_self _)) hp0.le)
        (by positivity)
    have hmink := Real.Lp_add_le Finset.univ (fun x => L * |u x|) (fun _ => ε) hp1
    have ha : (∑ x, |L * (|u x|)| ^ p.toReal) ^ (1 / p.toReal) =
        L * (∑ x, |u x| ^ p.toReal) ^ (1 / p.toReal) := by
      have hterm : ∀ x, |L * (|u x|)| ^ p.toReal = L ^ p.toReal * |u x| ^ p.toReal :=
        fun x => by rw [abs_mul, abs_abs, abs_of_nonneg hL, Real.mul_rpow hL (abs_nonneg _)]
      simp only [hterm]
      rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg hL _)
        (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul hL,
        mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hb : (∑ _x : ι, |ε| ^ p.toReal) ^ (1 / p.toReal) =
        (Fintype.card ι : ℝ) ^ (1 / p.toReal) * ε := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, abs_of_nonneg hε,
        Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hε _), ← Real.rpow_mul hε,
        mul_one_div_cancel hp0.ne', Real.rpow_one]
    rw [ha, hb] at hmink
    /-- Step 3. Multiply by $m_h^{-1/p}$; $m_h^{-1/p}m_h^{1/p}\le1$ (it is $1$ on a nonempty
    grid and $0$ on the empty grid). -/
    have hcard : (Fintype.card ι : ℝ)⁻¹ ^ (1 / p.toReal) *
        (Fintype.card ι : ℝ) ^ (1 / p.toReal) ≤ 1 := by
      rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
      refine Real.rpow_le_one (by positivity) ?_ (by positivity)
      rcases eq_or_ne (Fintype.card ι : ℝ) 0 with h0 | h0
      · simp [h0]
      · rw [inv_mul_cancel₀ h0]
    calc gridNorm p f
        = (Fintype.card ι : ℝ)⁻¹ ^ (1 / p.toReal) * (∑ x, |f x| ^ p.toReal) ^ (1 / p.toReal) :=
          gridNorm_eq_mul_rpow hptop f
      _ ≤ (Fintype.card ι : ℝ)⁻¹ ^ (1 / p.toReal) *
            (L * (∑ x, |u x| ^ p.toReal) ^ (1 / p.toReal) +
              (Fintype.card ι : ℝ) ^ (1 / p.toReal) * ε) :=
          mul_le_mul_of_nonneg_left (hmono.trans hmink) hc
      _ = L * gridNorm p u + (Fintype.card ι : ℝ)⁻¹ ^ (1 / p.toReal) *
            (Fintype.card ι : ℝ) ^ (1 / p.toReal) * ε := by
          rw [gridNorm_eq_mul_rpow hptop u]
          ring
      _ ≤ L * gridNorm p u + ε := by
          have := mul_le_mul_of_nonneg_right hcard hε
          linarith

/-- The stage estimate in the grid norms `‖·‖_{p,h}`, `1 ≤ p ≤ ∞`, with the constant of the
induction: `‖u_i^{(k)} - \tilde u_i^{(k)}‖_{p,h} ≤ τ ∑_{j<i} (1 + τ L)^j ε`. -/
@[blueprint "claim:lt-picard-stability-grid-norm-geom"
  (title := /-- The stage estimate in the grid norms, sharp constant -/)
  (statement := /-- Let $1\le p\le\infty$, and let
  $\|S_\tau v\|_{p,h}\le\|v\|_{p,h}$ and
  $\|\mathcal B_\tau v\|_{p,h}\le\tau\|v\|_{p,h}$ for all grid functions $v$, with
  $\tau\ge0$. Let $\rho$ be $L$-Lipschitz on $I=[a,b]$ and
  $|\rho(s)-\widetilde\rho(s)|\le\varepsilon$ for $s\in I$, with $\varepsilon\ge0$. Let
  $u_i^{(k)}$, $\widetilde u_i^{(k)}$ be the stages of the Picard-type model with the same
  $S_\tau$, $\mathcal B_\tau$, $u_0$ and the reactions $\rho$, $\widetilde\rho$, and assume
  $u_i^{(k)}(x),\widetilde u_i^{(k)}(x)\in I$ for all $k<K$, $i<M$ and all grid points $x$.
  Then for $0\le k\le K$ and $0\le i\le M$
  \[
   \big\|u_i^{(k)}-\widetilde u_i^{(k)}\big\|_{p,h}
   \le\tau\sum_{j=0}^{i-1}(1+\tau L)^j\,\varepsilon .
  \]
  -/)]
theorem picardStage_gridNorm_sub_le_geom_of_reaction {S B : Matrix ι ι ℝ} {τ ε lo hi : ℝ}
    {L : ℝ≥0} {ρ ρ' : ℝ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hS : ∀ v : ι → ℝ, gridNorm p (S *ᵥ v) ≤ gridNorm p v)
    (hB : ∀ v : ι → ℝ, gridNorm p (B *ᵥ v) ≤ τ * gridNorm p v)
    (hτ : 0 ≤ τ) (hε0 : 0 ≤ ε) (hρ : LipschitzOnWith L ρ (Icc lo hi))
    (hε : ∀ s ∈ Icc lo hi, |ρ s - ρ' s| ≤ ε) (u₀ : ι → ℝ) {K M : ℕ}
    (hst : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ u₀ k i x ∈ Icc lo hi)
    (hst' : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ' u₀ k i x ∈ Icc lo hi)
    {k i : ℕ} (hk : k ≤ K) (hi : i ≤ M) :
    gridNorm p (picardStage S B ρ u₀ k i - picardStage S B ρ' u₀ k i) ≤
      τ * (∑ j ∈ Finset.range i, (1 + τ * L) ^ j) * ε := by
  /-- The grid norm $\|\cdot\|_{p,h}$ satisfies the hypotheses of
  \texttt{claim:lt-picard-stability-seminorm}, by \texttt{claim:lt-grid-norm-zero},
  \texttt{claim:lt-grid-norm-add} and \texttt{claim:lt-grid-norm-le-add}. -/
  exact picardStage_sub_le_of_seminorm (N := gridNorm p) (gridNorm_zero hp)
    (gridNorm_add_le hp) (fun _ _ h => gridNorm_le_of_abs_le_add hp L.coe_nonneg hε0 h) hS hB
    hτ hε0 hρ hε u₀ hst hst' hk hi

/-- The stage estimate of the reaction part of `lem:picard-stability` in the grid norms:
`‖u_i^{(k)} - \tilde u_i^{(k)}‖_{p,h} ≤ i τ e^{L i τ} ε` for `1 ≤ p ≤ ∞`. -/
@[blueprint "claim:lt-picard-stability-grid-norm-stage"
  (title := /-- The stage estimate in the grid norms -/)
  (statement := /-- Under the hypotheses of
  \texttt{claim:lt-picard-stability-grid-norm-geom}, for $0\le k\le K$ and $0\le i\le M$,
  with $t=i\tau$,
  \[
   \big\|u_i^{(k)}-\widetilde u_i^{(k)}\big\|_{p,h}\le t\,e^{Lt}\,\varepsilon .
  \]
  -/)]
theorem picardStage_gridNorm_sub_le_of_reaction {S B : Matrix ι ι ℝ} {τ ε lo hi : ℝ}
    {L : ℝ≥0} {ρ ρ' : ℝ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hS : ∀ v : ι → ℝ, gridNorm p (S *ᵥ v) ≤ gridNorm p v)
    (hB : ∀ v : ι → ℝ, gridNorm p (B *ᵥ v) ≤ τ * gridNorm p v)
    (hτ : 0 ≤ τ) (hε0 : 0 ≤ ε) (hρ : LipschitzOnWith L ρ (Icc lo hi))
    (hε : ∀ s ∈ Icc lo hi, |ρ s - ρ' s| ≤ ε) (u₀ : ι → ℝ) {K M : ℕ}
    (hst : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ u₀ k i x ∈ Icc lo hi)
    (hst' : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ' u₀ k i x ∈ Icc lo hi)
    {k i : ℕ} (hk : k ≤ K) (hi : i ≤ M) :
    gridNorm p (picardStage S B ρ u₀ k i - picardStage S B ρ' u₀ k i) ≤
      i * τ * Real.exp (L * (i * τ)) * ε := by
  /-- \texttt{claim:lt-picard-stability-grid-norm-geom} and the two inequalities of
  \texttt{claim:lt-picard-stability-const}, multiplied by $\varepsilon\ge0$. -/
  have hc := picardStabilityConst_le hτ L i
  exact (picardStage_gridNorm_sub_le_geom_of_reaction hp hS hB hτ hε0 hρ hε u₀ hst hst' hk
    hi).trans (mul_le_mul_of_nonneg_right (hc.1.trans hc.2) hε0)

/-- The reaction part of `lem:picard-stability` of the draft for the Picard-type grid model,
in the grid norms `‖·‖_{p,h}`, `1 ≤ p ≤ ∞` (`p = 2` is the normalized Euclidean norm):
`‖Φ_ρ(u₀) - Φ_{ρ'}(u₀)‖_{p,h} ≤ Q ε` with `Q = M τ e^{L M τ}`. -/
@[blueprint "claim:lt-picard-stability-grid-norm"
  (title := /-- Dependence on the reaction in the grid norms -/)
  (statement := /-- Let $1\le p\le\infty$, and let
  $\|S_\tau v\|_{p,h}\le\|v\|_{p,h}$ and
  $\|\mathcal B_\tau v\|_{p,h}\le\tau\|v\|_{p,h}$ for all grid functions $v$, with
  $\tau\ge0$. Let $\rho$ be $L$-Lipschitz on $I=[a,b]$ and
  $|\rho(s)-\widetilde\rho(s)|\le\varepsilon$ for $s\in I$, with $\varepsilon\ge0$. Let $u_0$
  be an input such that the stages $u_i^{(k)}$ and $\widetilde u_i^{(k)}$ of the two models
  with the reactions $\rho$ and $\widetilde\rho$ take values in $I$ for all $k<K$ and $i<M$.
  Then, with $T=M\tau$,
  \[
   \|\Phi_{\rho}(u_0)-\Phi_{\widetilde\rho}(u_0)\|_{p,h}\le Te^{LT}\,\varepsilon .
  \]
  For $p=2$ this is the reaction part of \texttt{lem:picard-stability} in the normalized
  Euclidean norm. -/)]
theorem picardMap_gridNorm_sub_le_of_reaction {S B : Matrix ι ι ℝ} {τ ε lo hi : ℝ}
    {L : ℝ≥0} {ρ ρ' : ℝ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hS : ∀ v : ι → ℝ, gridNorm p (S *ᵥ v) ≤ gridNorm p v)
    (hB : ∀ v : ι → ℝ, gridNorm p (B *ᵥ v) ≤ τ * gridNorm p v)
    (hτ : 0 ≤ τ) (hε0 : 0 ≤ ε) (hρ : LipschitzOnWith L ρ (Icc lo hi))
    (hε : ∀ s ∈ Icc lo hi, |ρ s - ρ' s| ≤ ε) (u₀ : ι → ℝ) {K M : ℕ}
    (hst : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ u₀ k i x ∈ Icc lo hi)
    (hst' : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ' u₀ k i x ∈ Icc lo hi) :
    gridNorm p (picardMap S B ρ M K u₀ - picardMap S B ρ' M K u₀) ≤
      M * τ * Real.exp (L * (M * τ)) * ε := by
  /-- $\Phi_\rho(u_0)=u_M^{(K)}$: this is
  \texttt{claim:lt-picard-stability-grid-norm-stage} at $k=K$, $i=M$. -/
  exact picardStage_gridNorm_sub_le_of_reaction hp hS hB hτ hε0 hρ hε u₀ hst hst' le_rfl
    le_rfl

/-- Under `GridPair` and the column sums `𝟏ᵀ S = 𝟏ᵀ`, `𝟏ᵀ B = τ 𝟏ᵀ`, `S` is a contraction of
every grid norm `‖·‖_{p,h}`, `1 ≤ p ≤ ∞`, and `B` has norm at most `τ`. -/
@[blueprint "claim:lt-grid-pair-grid-norm"
  (statement := /-- Let $S_\tau,\mathcal B_\tau\ge0$ entrywise,
  $S_\tau\mathbf 1=\mathbf 1$, $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$,
  $\mathbf 1^\top S_\tau=\mathbf 1^\top$ and
  $\mathbf 1^\top\mathcal B_\tau=\tau\mathbf 1^\top$ (the last two hold for symmetric
  $S_\tau$ and $\mathcal B_\tau$). Then for $1\le p\le\infty$ and every grid function $v$
  \[
   \|S_\tau v\|_{p,h}\le\|v\|_{p,h},\qquad
   \|\mathcal B_\tau v\|_{p,h}\le\tau\|v\|_{p,h} .
  \]
  -/)]
theorem GridPair.gridNorm_mulVec_le {S B : Matrix ι ι ℝ} {τ γ : ℝ} (h : GridPair S B τ γ)
    (hS1 : (fun _ => (1 : ℝ)) ᵥ* S = fun _ => 1) (hB1 : (fun _ => (1 : ℝ)) ᵥ* B = fun _ => τ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (v : ι → ℝ) :
    gridNorm p (S *ᵥ v) ≤ gridNorm p v ∧ gridNorm p (B *ᵥ v) ≤ τ * gridNorm p v := by
  /-- $|S_\tau v|\le S_\tau|v|$ and $|\mathcal B_\tau v|\le\mathcal B_\tau|v|$
  componentwise; conclude with the row and column sums
  (\texttt{claim:lt-grid-norm-le}). -/
  constructor
  · have h1 := gridNorm_le_of_abs_le_mulVec h.S_nonneg h.S_one hS1 (f := S *ᵥ v) (z := v)
      (abs_mulVec_le_of_entry_nonneg h.S_nonneg fun _ => le_rfl) hp
    rwa [one_mul] at h1
  · exact gridNorm_le_of_abs_le_mulVec h.B_nonneg h.B_one hB1
      (abs_mulVec_le_of_entry_nonneg h.B_nonneg fun _ => le_rfl) hp

/-- The reaction part of `lem:picard-stability` in the grid norms `‖·‖_{p,h}`,
`1 ≤ p ≤ ∞`, under the entrywise hypotheses `GridPair` and the column sums `𝟏ᵀ S = 𝟏ᵀ`,
`𝟏ᵀ B = τ 𝟏ᵀ`. -/
@[blueprint "claim:lt-picard-stability-grid-pair-grid-norm"
  (title := /-- Dependence on the reaction in the grid norms, entrywise hypotheses -/)
  (statement := /-- Let $S_\tau,\mathcal B_\tau\ge0$ entrywise,
  $S_\tau\mathbf 1=\mathbf 1$, $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$,
  $\mathbf 1^\top S_\tau=\mathbf 1^\top$ and
  $\mathbf 1^\top\mathcal B_\tau=\tau\mathbf 1^\top$, with $\tau\ge0$. Let $\rho$ be
  $L$-Lipschitz on $I=[a,b]$ and $|\rho(s)-\widetilde\rho(s)|\le\varepsilon$ for $s\in I$,
  with $\varepsilon\ge0$. Let $u_0$ be an input such that the stages $u_i^{(k)}$ and
  $\widetilde u_i^{(k)}$ of the two models take values in $I$ for all $k<K$ and $i<M$.
  Then for $1\le p\le\infty$, with $T=M\tau$,
  \[
   \|\Phi_{\rho}(u_0)-\Phi_{\widetilde\rho}(u_0)\|_{p,h}\le Te^{LT}\,\varepsilon .
  \]
  -/)]
theorem GridPair.picardMap_gridNorm_sub_le_of_reaction {S B : Matrix ι ι ℝ}
    {τ γ ε lo hi : ℝ} {L : ℝ≥0} {ρ ρ' : ℝ → ℝ} (h : GridPair S B τ γ)
    (hS1 : (fun _ => (1 : ℝ)) ᵥ* S = fun _ => 1) (hB1 : (fun _ => (1 : ℝ)) ᵥ* B = fun _ => τ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hτ : 0 ≤ τ) (hε0 : 0 ≤ ε)
    (hρ : LipschitzOnWith L ρ (Icc lo hi)) (hε : ∀ s ∈ Icc lo hi, |ρ s - ρ' s| ≤ ε)
    (u₀ : ι → ℝ) {K M : ℕ}
    (hst : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ u₀ k i x ∈ Icc lo hi)
    (hst' : ∀ k < K, ∀ i < M, ∀ x, picardStage S B ρ' u₀ k i x ∈ Icc lo hi) :
    gridNorm p (picardMap S B ρ M K u₀ - picardMap S B ρ' M K u₀) ≤
      M * τ * Real.exp (L * (M * τ)) * ε := by
  /-- The two operator bounds hold by \texttt{claim:lt-grid-pair-grid-norm}; apply
  \texttt{claim:lt-picard-stability-grid-norm}. -/
  exact LongTime.picardMap_gridNorm_sub_le_of_reaction hp
    (fun v => (h.gridNorm_mulVec_le hS1 hB1 hp v).1)
    (fun v => (h.gridNorm_mulVec_le hS1 hB1 hp v).2) hτ hε0 hρ hε u₀ hst hst'

end LongTime
