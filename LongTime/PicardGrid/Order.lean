import LongTime.Setting.Rollout
import LongTime.PicardGrid.Defs

/-!
# Order preservation and invariance of the Picard-type grid model

Statements and proofs of `prop:rd-order`, `lem:rd-sign`, the scalar Lipschitz claim and
`lem:stage-box` of the draft, and of the consequence drawn from them right after
`lem:stage-box` (order and sign on the input interval). `picardStage_const_of_zero` is the
observation of the appendix on known and estimated equilibria that a zero `c` of the reaction
makes `c 𝟏` a fixed point of both grid models, so that `rem:known` applies to them.

## Encoding and deviations from the draft

* **Globally Lipschitz `ρ` first.** The draft states `prop:rd-order` and `lem:rd-sign` for a
  Lipschitz bound of `ρ` "on an interval containing all input and internal values". The
  internal (stage) values depend on `ρ`, so this hypothesis is circular as a statement.
  Here both are stated for a globally Lipschitz `ρ` (`LipschitzWith L ρ`); `lem:stage-box`
  removes the global assumption (its proof extends `ρ` from `[a, b]` by the clamp
  `ρ ∘ Set.projIcc`), and `claim_box_order_sign` transfers order and sign to the box.
* **Hypotheses on `(S, B)`.** Each statement lists what it uses: `prop:rd-order` uses
  nonnegative entries and `B ≤ γ S` entrywise with `2 M L γ ≤ 1` (no commutation, no
  `S 𝟏 = 𝟏`); `lem:rd-sign` uses `S 𝟏 = 𝟏` and `B 𝟏 = τ 𝟏` only; `lem:stage-box` uses
  nonnegative entries, `S 𝟏 = 𝟏`, `B 𝟏 = τ 𝟏` and the draft's matrix test
  `2 M L B ≤ S` entrywise. `GridPair.matrix_test` derives the matrix test from a comparison
  constant: `B ≤ γ S` and `2 M L γ ≤ 1`.
* **Comparison constant.** `γ` is any constant with `B ≤ γ S` entrywise and `γ ≥ 0`, not
  the least one (`γ_τ` of the draft); the bounds of `prop:rd-order` hold with any such `γ`.
* **One estimate for both tests.** The induction of `prop:rd-order` is proved once, in
  `picardStage_sub_abs_le`, for a constant `θ ≥ 0` with `L B ≤ θ S` entrywise and
  `2 M θ ≤ 1`: `|D_i^{(k)} - S^i z| ≤ 2 i θ S^i z`. With `θ = L γ` this is `eq:rd-internal`;
  with `θ = 1 / (2 M)` it applies under the matrix test `2 M L B ≤ S` alone, also when
  `L = 0` or when no comparison constant exists (`picardStage_mono_of_matrix_test`).
* **Indices.** The stage array is defined for all `k`, `i`; the statements hold for all
  `k ≥ 0` and `i ≤ M` (the draft restricts to `k ≤ K`).
* **`lem:rd-sign`.** The horizon is `T = M τ` (hypothesis `hT`). The displacement bound
  needs `K ≥ 1` (for `K = 0` the map is `S^M`, and the bound fails unless `ρ(c) = 0`); the
  draft has `K ≥ 1` as a standing assumption. The sign statement also needs `T > 0`, i.e.
  `M ≥ 1` and `τ > 0`. "Same sign, including zero" is
  `SignType.sign (\hat Y_T(c) - c) = SignType.sign (ρ c)`.
* **A known constant equilibrium.** `picardStage_const_of_zero` uses `S 𝟏 = 𝟏` and
  `ρ(c) = 0` only: no Lipschitz bound, no hypothesis on `B`, and all `M, K ≥ 0`. The draft's
  first step (for the exact solution map, `F(p) = A p` gives `Φ(p) = p` by uniqueness) and
  its warning about nonconstant equilibria concern the differential equation and are not
  formalized.
* **`lem:stage-box`** is stated with `a ≤ b` (the draft has `a < b`) and
  `L = Lip_{[a,b]}(ρ) < ∞` as `LipschitzOnWith L ρ (Set.Icc a b)` with `L : ℝ≥0`.
* Matrix powers `S ^ i` need `[DecidableEq ι]`.
-/

open Function Set
open scoped Matrix NNReal

namespace LongTime

variable {ι : Type*} [Fintype ι]

/-! ### Matrices with nonnegative entries, and the recursions -/

/-- A matrix with nonnegative entries maps a vector bounded in absolute value by `w`
(componentwise) to a vector bounded in absolute value by the image of `w`. -/
theorem abs_mulVec_le_of_entry_nonneg {A : Matrix ι ι ℝ} (hA : ∀ x y, 0 ≤ A x y)
    {v w : ι → ℝ} (h : ∀ y, |v y| ≤ w y) (x : ι) : |(A *ᵥ v) x| ≤ (A *ᵥ w) x := by
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_of_nonneg (hA x y)]
  exact mul_le_mul_of_nonneg_left (h y) (hA x y)

/-- `S ^ (i + 1) v = S (S ^ i v)`. -/
theorem pow_succ_mulVec [DecidableEq ι] (S : Matrix ι ι ℝ) (i : ℕ) (v : ι → ℝ) :
    (S ^ (i + 1)) *ᵥ v = S *ᵥ ((S ^ i) *ᵥ v) := by
  rw [pow_succ', Matrix.mulVec_mulVec]

/-- The powers of a matrix with nonnegative entries map nonnegative vectors to nonnegative
vectors. -/
theorem pow_mulVec_nonneg_of_entry_nonneg [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : ∀ x y, 0 ≤ S x y) {v : ι → ℝ} (hv : 0 ≤ v) (i : ℕ) : 0 ≤ (S ^ i) *ᵥ v := by
  induction i with
  | zero => simpa using hv
  | succ i ih =>
    rw [pow_succ_mulVec]
    intro x
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hS x y) (ih y)

/-- A matrix that maps `𝟏` to `t 𝟏` maps `y 𝟏` to `t y 𝟏`. -/
theorem mulVec_const_of_mulVec_one {A : Matrix ι ι ℝ} {t : ℝ}
    (hA : A *ᵥ (fun _ => (1 : ℝ)) = fun _ => t) (y : ℝ) :
    A *ᵥ (fun _ => y) = fun _ => t * y := by
  have h : (fun _ : ι => y) = y • (fun _ : ι => (1 : ℝ)) := by
    ext
    simp
  rw [h, Matrix.mulVec_smul, hA]
  ext
  simp [mul_comm]

/-- At the time index `0` every Picard stage is the initial state. -/
theorem picardStage_zero_right (S B : Matrix ι ι ℝ) (ρ : ℝ → ℝ) (u₀ : ι → ℝ) (k : ℕ) :
    picardStage S B ρ u₀ k 0 = u₀ := by
  cases k <;> simp [picardStage]

/-- The stages of the iteration `0` are `S ^ i u₀`. -/
theorem picardStage_zero_left [DecidableEq ι] (S B : Matrix ι ι ℝ) (ρ : ℝ → ℝ) (u₀ : ι → ℝ)
    (i : ℕ) : picardStage S B ρ u₀ 0 i = (S ^ i) *ᵥ u₀ := by
  induction i with
  | zero => simp [picardStage]
  | succ i ih => rw [picardStage, ih, pow_succ_mulVec]

/-- At the time index `0` every scalar stage is the initial value. -/
theorem scalarPicardStage_zero_right (τ : ℝ) (ρ : ℝ → ℝ) (c : ℝ) (k : ℕ) :
    scalarPicardStage τ ρ c k 0 = c := by
  cases k <;> simp [scalarPicardStage]

/-- The scalar stages of the iteration `0` are constant in time. -/
theorem scalarPicardStage_zero_left (τ : ℝ) (ρ : ℝ → ℝ) (c : ℝ) (i : ℕ) :
    scalarPicardStage τ ρ c 0 i = c := by
  induction i with
  | zero => simp [scalarPicardStage]
  | succ i ih => rw [scalarPicardStage, ih]

/-- Summed form of the scalar recursion: `y_i^{(k+1)} = c + τ ∑_{j<i} ρ(y_j^{(k)})`. -/
theorem scalarPicardStage_succ_eq_sum (τ : ℝ) (ρ : ℝ → ℝ) (c : ℝ) (k i : ℕ) :
    scalarPicardStage τ ρ c (k + 1) i =
      c + τ * ∑ j ∈ Finset.range i, ρ (scalarPicardStage τ ρ c k j) := by
  induction i with
  | zero => simp [scalarPicardStage]
  | succ i ih =>
    rw [scalarPicardStage, ih, Finset.sum_range_succ]
    ring

/-- `∑_{j<M} j = M (M - 1) / 2` in the reals. -/
theorem sum_range_cast_id (M : ℕ) : ∑ j ∈ Finset.range M, (j : ℝ) = M * (M - 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-! ### Order at every iteration (`prop:rd-order`) -/

/-- One step of the induction in time of `prop:rd-order`, as a statement of linear algebra:
if `S, B ≥ 0` entrywise, `L B ≤ θ S` entrywise, `v ≥ 0`, `|E| ≤ c v` and `|r| ≤ 2 L v`
componentwise, then `|S E + B r| ≤ (c + 2 θ) S v` componentwise. -/
theorem abs_mulVec_add_mulVec_le {S B : Matrix ι ι ℝ} {θ c : ℝ} {L : ℝ≥0}
    (hS : ∀ x y, 0 ≤ S x y) (hB : ∀ x y, 0 ≤ B x y)
    (hdom : ∀ x y, L * B x y ≤ θ * S x y) {v E r : ι → ℝ} (hv : 0 ≤ v)
    (hE : ∀ y, |E y| ≤ c * v y) (hr : ∀ y, |r y| ≤ L * (2 * v y)) (x : ι) :
    |(S *ᵥ E + B *ᵥ r) x| ≤ (c + 2 * θ) * (S *ᵥ v) x := by
  have h1 : |(S *ᵥ E) x| ≤ (S *ᵥ fun y => c * v y) x :=
    abs_mulVec_le_of_entry_nonneg hS hE x
  have h2 : |(B *ᵥ r) x| ≤ (B *ᵥ fun y => L * (2 * v y)) x :=
    abs_mulVec_le_of_entry_nonneg hB hr x
  have h3 : (S *ᵥ fun y => c * v y) x = c * (S *ᵥ v) x := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h4 : (B *ᵥ fun y => L * (2 * v y)) x ≤ 2 * θ * (S *ᵥ v) x := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have h := mul_le_mul_of_nonneg_right (hdom x y) (hv y)
    nlinarith [h]
  calc |(S *ᵥ E + B *ᵥ r) x| = |(S *ᵥ E) x + (B *ᵥ r) x| := rfl
    _ ≤ |(S *ᵥ E) x| + |(B *ᵥ r) x| := abs_add_le _ _
    _ ≤ c * (S *ᵥ v) x + 2 * θ * (S *ᵥ v) x := by linarith
    _ = (c + 2 * θ) * (S *ᵥ v) x := by ring

/-- The estimate behind `eq:rd-internal`, with a constant `θ` such that `L B ≤ θ S`
entrywise and `2 M θ ≤ 1`: the difference of the Picard stages of two ordered inputs stays
within `2 i θ S^i z` of `S^i z`. -/
@[blueprint "claim:lt-rd-internal-abs"
  (statement := /-- Let $S_\tau,\mathcal B_\tau\ge0$ entrywise, let $\rho$ be globally
  $L_\rho$-Lipschitz, and let $\theta\ge0$ satisfy
  $L_\rho\mathcal B_\tau\le\theta S_\tau$ entrywise and $2M\theta\le1$. For $u_0\le w_0$,
  $z=w_0-u_0$ and $D_i^{(k)}=u_i^{(k)}(w_0)-u_i^{(k)}(u_0)$,
  \[
   |D_i^{(k)}-S_\tau^i z|\le 2i\theta\,S_\tau^i z
   \quad(0\le i\le M,\ k\ge0),
  \]
  with componentwise absolute values. With $\theta=L_\rho\gamma$ this is
  \texttt{eq:rd-internal}; with $\theta=1/(2M)$ the hypotheses are the matrix test
  $2ML_\rho\mathcal B_\tau\le S_\tau$. -/)]
theorem picardStage_sub_abs_le [DecidableEq ι] {S B : Matrix ι ι ℝ} {ρ : ℝ → ℝ} {θ : ℝ}
    {L : ℝ≥0} {M : ℕ} (hS : ∀ x y, 0 ≤ S x y) (hB : ∀ x y, 0 ≤ B x y) (hθ : 0 ≤ θ)
    (hdom : ∀ x y, L * B x y ≤ θ * S x y) (hρ : LipschitzWith L ρ)
    (hstep : 2 * (M : ℝ) * θ ≤ 1) {u₀ w₀ : ι → ℝ} (huw : u₀ ≤ w₀) (k : ℕ) {i : ℕ}
    (hi : i ≤ M) (x : ι) :
    |picardStage S B ρ w₀ k i x - picardStage S B ρ u₀ k i x - ((S ^ i) *ᵥ (w₀ - u₀)) x| ≤
      2 * (i : ℝ) * θ * ((S ^ i) *ᵥ (w₀ - u₀)) x := by
  have hz : ∀ j : ℕ, 0 ≤ (S ^ j) *ᵥ (w₀ - u₀) :=
    pow_mulVec_nonneg_of_entry_nonneg hS (sub_nonneg.mpr huw)
  induction k generalizing i x with
  | zero =>
    /-- Step 1. At $k=0$, $u_i^{(0)}=S_\tau^iu_0$, so $D_i^{(0)}=S_\tau^i z$, and
    $S_\tau^iz\ge0$ because $S_\tau\ge0$ entrywise and $z\ge0$. -/
    have h0 : picardStage S B ρ w₀ 0 i x - picardStage S B ρ u₀ 0 i x -
        ((S ^ i) *ᵥ (w₀ - u₀)) x = 0 := by
      rw [picardStage_zero_left, picardStage_zero_left, Matrix.mulVec_sub, Pi.sub_apply]
      ring
    rw [h0, abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hθ) (hz i x)
  | succ k ih =>
    induction i generalizing x with
    | zero =>
      /-- Step 2. Suppose the bound holds at $k$ for all $j\le M$. At $k+1$ argue by
      induction on the time index $i$; at $i=0$ both stages are the inputs and
      $D_0^{(k+1)}=z$. -/
      simp [picardStage_zero_right]
    | succ i ihi =>
      have hi' : i ≤ M := Nat.le_of_succ_le hi
      have hv0 : 0 ≤ (S ^ i) *ᵥ (w₀ - u₀) := hz i
      /-- Step 3. For $i+1\le M$: by the bound at $k$ and $2i\theta\le2M\theta\le1$,
      $0\le D_i^{(k)}\le2S_\tau^iz$, so
      $r_i=\rho(u_i^{(k)}(w_0))-\rho(u_i^{(k)}(u_0))$ satisfies
      $|r_i|\le2L_\rho S_\tau^iz$. -/
      have hiθ : 2 * (i : ℝ) * θ ≤ 1 := by
        have hiM : (i : ℝ) ≤ M := Nat.cast_le.mpr hi'
        nlinarith
      have hr : ∀ y, |((fun y => ρ (picardStage S B ρ w₀ k i y)) -
          fun y => ρ (picardStage S B ρ u₀ k i y)) y| ≤
            L * (2 * ((S ^ i) *ᵥ (w₀ - u₀)) y) := by
        intro y
        have h := abs_le.mp (ih hi' y)
        have h' : 2 * (i : ℝ) * θ * ((S ^ i) *ᵥ (w₀ - u₀)) y ≤
            1 * ((S ^ i) *ᵥ (w₀ - u₀)) y := mul_le_mul_of_nonneg_right hiθ (hv0 y)
        have hD : |picardStage S B ρ w₀ k i y - picardStage S B ρ u₀ k i y| ≤
            2 * ((S ^ i) *ᵥ (w₀ - u₀)) y := by
          have hv0y : 0 ≤ ((S ^ i) *ᵥ (w₀ - u₀)) y := hv0 y
          rw [abs_le]
          constructor <;> linarith [h.1, h.2]
        have h1 := hρ.dist_le_mul (picardStage S B ρ w₀ k i y) (picardStage S B ρ u₀ k i y)
        rw [Real.dist_eq, Real.dist_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hD L.coe_nonneg)
      /-- Step 4. The recursion gives
      $D_{i+1}^{(k+1)}-S_\tau^{i+1}z=S_\tau(D_i^{(k+1)}-S_\tau^iz)+\mathcal B_\tau r_i$.
      With componentwise absolute values, the induction hypothesis in $i$,
      $S_\tau,\mathcal B_\tau\ge0$ and $L_\rho\mathcal B_\tau v\le\theta S_\tau v$ for
      $v\ge0$ (no commutation is needed),
      \[
       |D_{i+1}^{(k+1)}-S_\tau^{i+1}z|
       \le 2i\theta S_\tau S_\tau^iz+2L_\rho\mathcal B_\tau S_\tau^iz
       \le 2(i+1)\theta S_\tau^{i+1}z .
      \]
      -/
      have key := abs_mulVec_add_mulVec_le hS hB hdom hv0
        (E := picardStage S B ρ w₀ (k + 1) i - picardStage S B ρ u₀ (k + 1) i -
          (S ^ i) *ᵥ (w₀ - u₀))
        (fun y => ihi hi' y) hr x
      have hdecomp : picardStage S B ρ w₀ (k + 1) (i + 1) x -
          picardStage S B ρ u₀ (k + 1) (i + 1) x - ((S ^ (i + 1)) *ᵥ (w₀ - u₀)) x =
          (S *ᵥ (picardStage S B ρ w₀ (k + 1) i - picardStage S B ρ u₀ (k + 1) i -
              (S ^ i) *ᵥ (w₀ - u₀)) +
            B *ᵥ ((fun y => ρ (picardStage S B ρ w₀ k i y)) -
              fun y => ρ (picardStage S B ρ u₀ k i y))) x := by
        rw [picardStage, picardStage, pow_succ_mulVec]
        simp only [Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]
        ring
      rw [hdecomp, pow_succ_mulVec]
      refine key.trans (le_of_eq ?_)
      push_cast
      ring

/-- The two-sided bound `eq:rd-internal` of `prop:rd-order` on the difference of the Picard
stages of two ordered inputs, for a globally Lipschitz reaction. -/
@[blueprint "eq:rd-internal"
  (statement := /-- Let $S_\tau,\mathcal B_\tau\ge0$ entrywise,
  $\mathcal B_\tau\le\gamma S_\tau$ entrywise with $\gamma\ge0$, let $\rho$ be globally
  $L_\rho$-Lipschitz and assume $2ML_\rho\gamma\le1$. For $u_0\le w_0$, set $z=w_0-u_0$ and
  $D_i^{(k)}=u_i^{(k)}(w_0)-u_i^{(k)}(u_0)$, where the argument specifies the initial state.
  For $0\le i\le M$ and $k\ge0$,
  \[
   (1-2iL_\rho\gamma)S_\tau^i z
   \le D_i^{(k)}\le(1+2iL_\rho\gamma)S_\tau^i z .
  \]
  -/)]
theorem eq_rd_internal [DecidableEq ι] {S B : Matrix ι ι ℝ} {ρ : ℝ → ℝ} {γ : ℝ} {L : ℝ≥0}
    {M : ℕ} (hS : ∀ x y, 0 ≤ S x y) (hB : ∀ x y, 0 ≤ B x y) (hγ : 0 ≤ γ)
    (hdom : ∀ x y, B x y ≤ γ * S x y) (hρ : LipschitzWith L ρ)
    (hstep : 2 * (M : ℝ) * L * γ ≤ 1) {u₀ w₀ : ι → ℝ} (huw : u₀ ≤ w₀) (k : ℕ) {i : ℕ}
    (hi : i ≤ M) :
    (1 - 2 * (i : ℝ) * L * γ) • ((S ^ i) *ᵥ (w₀ - u₀)) ≤
        picardStage S B ρ w₀ k i - picardStage S B ρ u₀ k i ∧
      picardStage S B ρ w₀ k i - picardStage S B ρ u₀ k i ≤
        (1 + 2 * (i : ℝ) * L * γ) • ((S ^ i) *ᵥ (w₀ - u₀)) := by
  /-- Step 1. Put $\theta=L_\rho\gamma$. Then $\theta\ge0$,
  $L_\rho\mathcal B_\tau\le\theta S_\tau$ entrywise and $2M\theta\le1$, so
  \texttt{claim:lt-rd-internal-abs} applies: its proof is the induction on $k$ (at $k=0$,
  $D_i^{(0)}=S_\tau^iz$; in the step, $0\le D_j^{(k)}\le2S_\tau^jz$ for $j\le M$ and the
  recursion is expanded in the time index, without commuting $S_\tau$ and
  $\mathcal B_\tau$), and it gives
  $|D_i^{(k)}-S_\tau^iz|\le2iL_\rho\gamma S_\tau^iz$ componentwise. -/
  have hθ : 0 ≤ (L : ℝ) * γ := mul_nonneg L.coe_nonneg hγ
  have hdom' : ∀ x y, (L : ℝ) * B x y ≤ L * γ * S x y := fun x y => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hdom x y) L.coe_nonneg
  have hstep' : 2 * (M : ℝ) * (L * γ) ≤ 1 := by
    rw [← mul_assoc]
    exact hstep
  have key := fun x => abs_le.mp (picardStage_sub_abs_le hS hB hθ hdom' hρ hstep' huw k hi x)
  /-- Step 2. Componentwise, $|D-v|\le cv$ is $(1-c)v\le D\le(1+c)v$. -/
  constructor
  · intro x
    have h := (key x).1
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linarith
  · intro x
    have h := (key x).2
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linarith

/-- `prop:rd-order` of the draft (order at every iteration), for a globally Lipschitz
reaction: the bound `eq:rd-internal` on the stage differences of ordered inputs, and order
preservation of the time map `Φ_ρ`. -/
@[blueprint "prop:rd-order"
  (statement := /-- Consider all grid inputs in a box of componentwise intervals. On an
  interval containing all input and internal values, let
  $\operatorname{Lip}(\rho)\le L_\rho$ and assume $2ML_\rho\mathcal B_\tau\le S_\tau$.
  For $u_0\le w_0$ in this box, set $z=w_0-u_0$ and
  $D_i^{(k)}=u_i^{(k)}(w_0)-u_i^{(k)}(u_0)$, where the argument specifies the initial state.
  For $0\le i\le M$ and $0\le k\le K$,
  \[
   (1-2iL_\rho\gamma_\tau)S_\tau^i z
   \le D_i^{(k)}\le(1+2iL_\rho\gamma_\tau)S_\tau^i z .
  \]
  In particular, $\Phi_\rho$ preserves order on the box.

  In Lean: $\rho$ is globally $L_\rho$-Lipschitz (so the box is the whole space),
  $S_\tau,\mathcal B_\tau\ge0$ entrywise, and $\gamma_\tau$ is replaced by any $\gamma\ge0$
  with $\mathcal B_\tau\le\gamma S_\tau$ entrywise and $2ML_\rho\gamma\le1$. -/)]
theorem prop_rd_order [DecidableEq ι] {S B : Matrix ι ι ℝ} {ρ : ℝ → ℝ} {γ : ℝ} {L : ℝ≥0}
    {M : ℕ} (hS : ∀ x y, 0 ≤ S x y) (hB : ∀ x y, 0 ≤ B x y) (hγ : 0 ≤ γ)
    (hdom : ∀ x y, B x y ≤ γ * S x y) (hρ : LipschitzWith L ρ)
    (hstep : 2 * (M : ℝ) * L * γ ≤ 1) :
    (∀ u₀ w₀ : ι → ℝ, u₀ ≤ w₀ → ∀ k i : ℕ, i ≤ M →
      (1 - 2 * (i : ℝ) * L * γ) • ((S ^ i) *ᵥ (w₀ - u₀)) ≤
          picardStage S B ρ w₀ k i - picardStage S B ρ u₀ k i ∧
        picardStage S B ρ w₀ k i - picardStage S B ρ u₀ k i ≤
          (1 + 2 * (i : ℝ) * L * γ) • ((S ^ i) *ᵥ (w₀ - u₀))) ∧
    ∀ K : ℕ, Monotone (picardMap S B ρ M K) := by
  /-- Step 1. The bounds are \texttt{eq:rd-internal}. -/
  refine ⟨fun u₀ w₀ huw k i hi => eq_rd_internal hS hB hγ hdom hρ hstep huw k hi,
    fun K u₀ w₀ huw => ?_⟩
  /-- Step 2. At $i=M$ and $k=K$ the lower bound is $(1-2ML_\rho\gamma)S_\tau^Mz\ge0$,
  because $S_\tau^M\ge0$ entrywise and $z\ge0$; so $\Phi_\rho(u_0)\le\Phi_\rho(w_0)$. -/
  have h := (eq_rd_internal hS hB hγ hdom hρ hstep huw K (le_refl M)).1
  have hv := pow_mulVec_nonneg_of_entry_nonneg hS (sub_nonneg.mpr huw) M
  intro x
  have hx := h x
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hx
  have hvx : 0 ≤ ((S ^ M) *ᵥ (w₀ - u₀)) x := hv x
  have h0 : 0 ≤ (1 - 2 * (M : ℝ) * L * γ) * ((S ^ M) *ᵥ (w₀ - u₀)) x :=
    mul_nonneg (by linarith) hvx
  change picardStage S B ρ u₀ K M x ≤ picardStage S B ρ w₀ K M x
  linarith

/-- Order at every stage under the matrix test of the draft alone: for a globally
`L`-Lipschitz reaction and `2 M L B ≤ S` entrywise, the map from the input to the stage
`(k, i)`, `i ≤ M`, preserves order. No comparison constant is needed, and `L = 0` or `M = 0`
is allowed. -/
@[blueprint "claim:lt-stage-mono"
  (statement := /-- Let $S_\tau,\mathcal B_\tau\ge0$ entrywise, let $\rho$ be globally
  $L_\rho$-Lipschitz and assume the matrix test $2ML_\rho\mathcal B_\tau\le S_\tau$
  entrywise. Then $u_0\le w_0$ implies $u_i^{(k)}(u_0)\le u_i^{(k)}(w_0)$ for
  $0\le i\le M$ and $k\ge0$. -/)]
theorem picardStage_mono_of_matrix_test {S B : Matrix ι ι ℝ} {ρ : ℝ → ℝ} {L : ℝ≥0} {M : ℕ}
    (hS : ∀ x y, 0 ≤ S x y) (hB : ∀ x y, 0 ≤ B x y) (hρ : LipschitzWith L ρ)
    (hdom : ∀ x y, 2 * (M : ℝ) * L * B x y ≤ S x y) {u₀ w₀ : ι → ℝ} (huw : u₀ ≤ w₀) (k : ℕ)
    {i : ℕ} (hi : i ≤ M) : picardStage S B ρ u₀ k i ≤ picardStage S B ρ w₀ k i := by
  classical
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · /-- Step 1. If $M=0$ then $i=0$ and the stages are the inputs. -/
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rw [picardStage_zero_right, picardStage_zero_right]
    exact huw
  · /-- Step 2. If $M\ge1$, the matrix test is $L_\rho\mathcal B_\tau\le\theta S_\tau$ with
    $\theta=1/(2M)$, and $2M\theta=1$. By \texttt{claim:lt-rd-internal-abs},
    $|D_i^{(k)}-S_\tau^iz|\le(i/M)S_\tau^iz\le S_\tau^iz$, hence $D_i^{(k)}\ge0$. -/
    have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hdom' : ∀ x y, (L : ℝ) * B x y ≤ 1 / (2 * M) * S x y := fun x y => by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith [hdom x y]
    have hstep : 2 * (M : ℝ) * (1 / (2 * M)) ≤ 1 := le_of_eq (by field_simp)
    intro x
    have h := (abs_le.mp
      (picardStage_sub_abs_le hS hB (by positivity) hdom' hρ hstep huw k hi x)).1
    have hv : 0 ≤ ((S ^ i) *ᵥ (w₀ - u₀)) x :=
      pow_mulVec_nonneg_of_entry_nonneg hS (sub_nonneg.mpr huw) i x
    have hiM : 2 * (i : ℝ) * (1 / (2 * M)) ≤ 1 := by
      have hi' : (i : ℝ) ≤ M := Nat.cast_le.mpr hi
      rw [show 2 * (i : ℝ) * (1 / (2 * M)) = i / M by field_simp]
      exact div_le_one_of_le₀ hi' hM'.le
    have h' := mul_le_mul_of_nonneg_right hiM hv
    linarith

/-! ### Scalar displacement (`lem:rd-sign`) and the scalar Lipschitz bound -/

/-- First part of `lem:rd-sign`: for a constant initial state all Picard stages are constant
and follow the scalar recursion. -/
@[blueprint "claim:lt-const-stage"
  (statement := /-- Since $S_\tau\mathbf 1=\mathbf 1$ and
  $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$, for a constant initial state $c\mathbf 1$ all
  stages are constant, $u_i^{(k)}=y_i^{(k)}\mathbf 1$, with values
  $y_i^{(0)}=c$ and $y_i^{(k+1)}=c+\tau\sum_{j<i}\rho(y_j^{(k)})$. In particular
  $\Phi_\rho(c\mathbf 1)=\widehat Y_T(c)\mathbf 1$. -/)]
theorem picardStage_const {S B : Matrix ι ι ℝ} {τ : ℝ}
    (hS1 : S *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hB1 : B *ᵥ (fun _ => (1 : ℝ)) = fun _ => τ)
    (ρ : ℝ → ℝ) (c : ℝ) (k i : ℕ) :
    picardStage S B ρ (fun _ => c) k i = fun _ => scalarPicardStage τ ρ c k i := by
  /-- Induction on $k$ and, inside, on $i$, using linearity:
  $S_\tau(y\mathbf 1)=y\mathbf 1$ and $\mathcal B_\tau(\rho(y)\mathbf 1)=\tau\rho(y)\mathbf 1$.
  The recursions of $u_i^{(k)}$ and of $y_i^{(k)}$ then agree term by term. -/
  induction k generalizing i with
  | zero =>
    induction i with
    | zero => simp [picardStage, scalarPicardStage]
    | succ i ih =>
      rw [picardStage, ih, scalarPicardStage, mulVec_const_of_mulVec_one hS1, one_mul]
  | succ k ihk =>
    induction i with
    | zero => simp [picardStage, scalarPicardStage]
    | succ i ih =>
      rw [picardStage, ih, scalarPicardStage, mulVec_const_of_mulVec_one hS1, one_mul]
      simp only [ihk i]
      rw [mulVec_const_of_mulVec_one hB1]
      rfl

/-- A known constant equilibrium (appendix on known and estimated equilibria of the draft):
if `S 𝟏 = 𝟏` and `ρ(c) = 0`, every Picard stage started at `c 𝟏` equals `c 𝟏`, and the
time maps of both grid models fix `c 𝟏`. No hypothesis on `B` is needed. -/
@[blueprint "claim:lt-known-constant"
  (title := /-- A zero of the reaction is a fixed point of both grid models -/)
  (statement := /-- A finite iteration or a numerical method must also preserve $p$ for
  \texttt{rem:known} to apply. If the heat semigroup preserves constants and
  $p=c\mathbf 1$, it is enough to impose $\rho(c)=0$. The initial Picard iterate is then $p$
  at every internal time, and the recursion of \texttt{def:fno-picard} gives the same value
  at every later stage by induction. The same argument applies to exponential Euler.

  \emph{Formalization.} Let $S_\tau\mathbf 1=\mathbf 1$ and $\rho(c)=0$ (no hypothesis on
  $\mathcal B_\tau$). Then $u_i^{(k)}=c\mathbf 1$ for all $k,i\ge0$ when $u_0=c\mathbf 1$,
  and for all $M,K\ge0$
  \[
   \Phi^{\rm P}_{h,M,K,\rho}(c\mathbf 1)=c\mathbf 1,\qquad
   \Phi^{\rm E}_{h,M,\rho}(c\mathbf 1)=c\mathbf 1 .
  \]
  -/)]
theorem picardStage_const_of_zero {S B : Matrix ι ι ℝ}
    (hS1 : S *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) {ρ : ℝ → ℝ} {c : ℝ} (hc : ρ c = 0) :
    (∀ k i : ℕ, picardStage S B ρ (fun _ => c) k i = fun _ => c) ∧
    (∀ M K : ℕ, picardMap S B ρ M K (fun _ => c) = fun _ => c) ∧
    (∀ M : ℕ, etdMap S B ρ M (fun _ => c) = fun _ => c) := by
  /-- Step 1. $S_\tau(c\mathbf 1)=c\mathbf 1$ by linearity, and
  $\mathcal B_\tau\rho(c\mathbf 1)=\mathcal B_\tau 0=0$. -/
  have hSc : S *ᵥ (fun _ : ι => c) = fun _ => c := by
    rw [mulVec_const_of_mulVec_one hS1, one_mul]
  have hB0 : (B *ᵥ fun _ : ι => ρ c) = 0 := by
    rw [hc]
    exact Matrix.mulVec_zero B
  /-- Step 2. Induction on $k$ and, inside, on $i$: $u_0^{(k)}=c\mathbf 1$,
  $u_{i+1}^{(0)}=S_\tau u_i^{(0)}=c\mathbf 1$ and
  $u_{i+1}^{(k+1)}=S_\tau u_i^{(k+1)}+\mathcal B_\tau\rho(u_i^{(k)})=c\mathbf 1+0$. -/
  have hstage : ∀ k i : ℕ, picardStage S B ρ (fun _ => c) k i = fun _ => c := by
    intro k
    induction k with
    | zero =>
      intro i
      induction i with
      | zero => simp [picardStage]
      | succ i ih => rw [picardStage, ih, hSc]
    | succ k ihk =>
      intro i
      induction i with
      | zero => simp [picardStage]
      | succ i ih =>
        rw [picardStage, ih, hSc]
        simp only [ihk i]
        rw [hB0, add_zero]
  /-- Step 3. One ETD1 step maps $c\mathbf 1$ to
  $S_\tau(c\mathbf 1)+\mathcal B_\tau\rho(c\mathbf 1)=c\mathbf 1$, hence so do $M$ steps. -/
  have hetd : etdStep S B ρ (fun _ => c) = fun _ => c := by
    rw [etdStep, hSc, hB0, add_zero]
  exact ⟨hstage, fun M K => hstage K M, fun M => Function.iterate_fixed hetd M⟩

/-- The a priori bound of `lem:rd-sign` on the scalar stages:
`|y_i^{(k)} - c| ≤ i τ |ρ(c)| / (1 - T L)` for `i ≤ M`, where `T = M τ` and `T L ≤ 1 / 2`. -/
@[blueprint "claim:lt-scalar-stage-bound"
  (statement := /-- Let $\rho$ be globally $L_\rho$-Lipschitz, $T=M\tau$ with $\tau\ge0$ and
  $TL_\rho\le1/2$. The scalar stages $y_i^{(0)}=c$,
  $y_i^{(k+1)}=c+\tau\sum_{j<i}\rho(y_j^{(k)})$ satisfy
  \[
   |y_i^{(k)}-c|\le\frac{i\tau|\rho(c)|}{1-TL_\rho}\quad(0\le i\le M,\ k\ge0).
  \]
  -/)]
theorem scalarPicardStage_sub_abs_le {τ T : ℝ} {ρ : ℝ → ℝ} {L : ℝ≥0} {M : ℕ} (hτ : 0 ≤ τ)
    (hT : T = M * τ) (hρ : LipschitzWith L ρ) (hTL : T * L ≤ 1 / 2) (c : ℝ) (k : ℕ) {i : ℕ}
    (hi : i ≤ M) :
    |scalarPicardStage τ ρ c k i - c| ≤ i * τ * (|ρ c| / (1 - T * L)) := by
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  have h1 : 0 < 1 - T * L := by linarith
  have hq0 : 0 ≤ |ρ c| / (1 - T * L) := div_nonneg (abs_nonneg _) h1.le
  have hqe : |ρ c| + T * L * (|ρ c| / (1 - T * L)) = |ρ c| / (1 - T * L) := by
    field_simp
    ring
  induction k generalizing i with
  | zero =>
    /-- Step 1. At $k=0$, $y_i^{(0)}=c$. -/
    rw [scalarPicardStage_zero_left, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg i) hτ) hq0
  | succ k ih =>
    /-- Step 2. Put $q=|\rho(c)|/(1-TL_\rho)$, so that $|\rho(c)|+TL_\rho q=q$. If the bound
    holds at $k$, then for $j<i\le M$,
    $|\rho(y_j^{(k)})|\le|\rho(c)|+L_\rho j\tau q\le|\rho(c)|+TL_\rho q=q$, hence
    $|y_i^{(k+1)}-c|=\tau|\sum_{j<i}\rho(y_j^{(k)})|\le i\tau q$. -/
    rw [scalarPicardStage_succ_eq_sum, add_sub_cancel_left, abs_mul, abs_of_nonneg hτ]
    have hsum : |∑ j ∈ Finset.range i, ρ (scalarPicardStage τ ρ c k j)| ≤
        ∑ _j ∈ Finset.range i, |ρ c| / (1 - T * L) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hj' : j ≤ M := (Finset.mem_range.mp hj).le.trans hi
      have hlip := hρ.dist_le_mul (scalarPicardStage τ ρ c k j) c
      rw [Real.dist_eq, Real.dist_eq] at hlip
      have hy := mul_le_mul_of_nonneg_left (ih hj') hL
      have hjT : (j : ℝ) * τ ≤ T := by
        rw [hT]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj') hτ
      have hjq : (L : ℝ) * (j * τ * (|ρ c| / (1 - T * L))) ≤
          T * L * (|ρ c| / (1 - T * L)) := by
        have := mul_le_mul_of_nonneg_right hjT (mul_nonneg hL hq0)
        linarith
      have htri : |ρ (scalarPicardStage τ ρ c k j)| ≤
          |ρ c| + |ρ (scalarPicardStage τ ρ c k j) - ρ c| := by
        have := abs_add_le (ρ c) (ρ (scalarPicardStage τ ρ c k j) - ρ c)
        rwa [add_sub_cancel] at this
      linarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    calc τ * |∑ j ∈ Finset.range i, ρ (scalarPicardStage τ ρ c k j)|
        ≤ τ * (i * (|ρ c| / (1 - T * L))) := mul_le_mul_of_nonneg_left hsum hτ
      _ = i * τ * (|ρ c| / (1 - T * L)) := by ring

/-- The displacement bound `eq:rd-sign` of `lem:rd-sign` for the scalar recursion, with a
globally Lipschitz reaction and `T = M τ`. -/
@[blueprint "eq:rd-sign"
  (statement := /-- Let $\rho$ be globally $L_\rho$-Lipschitz, $T=M\tau$ with $\tau\ge0$,
  $K\ge1$ and $TL_\rho\le1/2$. Then
  \[
   |\widehat Y_T(c)-c-T\rho(c)|
   \le T|\rho(c)|\frac{T L_\rho(1-1/M)}{2(1-T L_\rho)}
   \le \frac{1}{2} T|\rho(c)|.
  \]
  -/)]
theorem eq_rd_sign {τ T : ℝ} {ρ : ℝ → ℝ} {L : ℝ≥0} {M K : ℕ} (hτ : 0 ≤ τ) (hT : T = M * τ)
    (hρ : LipschitzWith L ρ) (hTL : T * L ≤ 1 / 2) (hK : 1 ≤ K) (c : ℝ) :
    |scalarPicardMap τ ρ M K c - c - T * ρ c| ≤
        T * |ρ c| * (T * L * (1 - 1 / (M : ℝ)) / (2 * (1 - T * L))) ∧
      T * |ρ c| * (T * L * (1 - 1 / (M : ℝ)) / (2 * (1 - T * L))) ≤ 1 / 2 * (T * |ρ c|) := by
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact mul_nonneg (Nat.cast_nonneg M) hτ
  have hTL0 : 0 ≤ T * L := mul_nonneg hT0 hL
  have h1 : 0 < 1 - T * L := by linarith
  constructor
  · /-- Step 1. The stages are $y_i^{(0)}=c$ and
    $y_i^{(k+1)}=c+\tau\sum_{j<i}\rho(y_j^{(k)})$, and by
    \texttt{claim:lt-scalar-stage-bound} (induction on $k$)
    $|y_i^{(k)}-c|\le i\tau|\rho(c)|/(1-TL_\rho)$ for $i\le M$. -/
    obtain ⟨K, rfl⟩ : ∃ K' : ℕ, K = K' + 1 := ⟨K - 1, by omega⟩
    rcases Nat.eq_zero_or_pos M with hM | hM
    · /-- Step 2. If $M=0$ then $T=0$, $\widehat Y_T(c)=c$ and both sides vanish. -/
      subst hM
      have hT' : T = 0 := by simpa using hT
      rw [hT', scalarPicardMap, scalarPicardStage_zero_right]
      simp
    · /-- Step 3. If $M\ge1$: in the last iteration (this needs $K\ge1$),
      $\widehat Y_T(c)-c-T\rho(c)=\tau\sum_{j<M}(\rho(y_j^{(K-1)})-\rho(c))$, so its
      absolute value is at most
      $\tau L_\rho\sum_{j<M}|y_j^{(K-1)}-c|
      \le\tau^2L_\rho|\rho(c)|(1-TL_\rho)^{-1}\sum_{j<M}j$.
      Summing the integers, $\sum_{j<M}j=M(M-1)/2$, gives the first inequality. -/
      have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      have hdiff : scalarPicardMap τ ρ M (K + 1) c - c - T * ρ c =
          τ * ∑ j ∈ Finset.range M, (ρ (scalarPicardStage τ ρ c K j) - ρ c) := by
        rw [scalarPicardMap, scalarPicardStage_succ_eq_sum, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, hT]
        ring
      have hsum : |∑ j ∈ Finset.range M, (ρ (scalarPicardStage τ ρ c K j) - ρ c)| ≤
          ∑ j ∈ Finset.range M, (L : ℝ) * (j * τ * (|ρ c| / (1 - T * L))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        have hj' : j ≤ M := (Finset.mem_range.mp hj).le
        have hlip := hρ.dist_le_mul (scalarPicardStage τ ρ c K j) c
        rw [Real.dist_eq, Real.dist_eq] at hlip
        exact hlip.trans
          (mul_le_mul_of_nonneg_left (scalarPicardStage_sub_abs_le hτ hT hρ hTL c K hj') hL)
      have hsum' : ∑ j ∈ Finset.range M, (L : ℝ) * (j * τ * (|ρ c| / (1 - T * L))) =
          L * τ * (|ρ c| / (1 - T * L)) * (M * (M - 1) / 2) := by
        rw [← sum_range_cast_id, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hdiff, abs_mul, abs_of_nonneg hτ]
      calc τ * |∑ j ∈ Finset.range M, (ρ (scalarPicardStage τ ρ c K j) - ρ c)|
          ≤ τ * (L * τ * (|ρ c| / (1 - T * L)) * (M * (M - 1) / 2)) :=
            mul_le_mul_of_nonneg_left (hsum.trans_eq hsum') hτ
        _ = T * |ρ c| * (T * L * (1 - 1 / (M : ℝ)) / (2 * (1 - T * L))) := by
            rw [hT] at h1 ⊢
            field_simp
  · /-- Step 4. $0\le TL_\rho\le1/2$ and $1-1/M\le1$ give
    $TL_\rho(1-1/M)\le TL_\rho\le1-TL_\rho$, hence the second inequality. -/
    have hfrac : T * L * (1 - 1 / (M : ℝ)) / (2 * (1 - T * L)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      have hM : 0 ≤ 1 / (M : ℝ) := by positivity
      nlinarith [mul_nonneg hTL0 hM]
    calc T * |ρ c| * (T * L * (1 - 1 / (M : ℝ)) / (2 * (1 - T * L)))
        ≤ T * |ρ c| * (1 / 2) :=
          mul_le_mul_of_nonneg_left hfrac (mul_nonneg hT0 (abs_nonneg _))
      _ = 1 / 2 * (T * |ρ c|) := by ring

/-- Last part of `lem:rd-sign`: the displacement `\hat Y_T(c) - c` of the scalar update and
`ρ(c)` have the same sign, including zero. -/
@[blueprint "claim:lt-rd-sign-sign"
  (statement := /-- Under the hypotheses of the displacement bound with $T=M\tau>0$,
  $\widehat Y_T(c)-c$ and $\rho(c)$ have the same sign, including zero. -/)]
theorem scalarPicardMap_sub_sign {τ : ℝ} {ρ : ℝ → ℝ} {L : ℝ≥0} {M K : ℕ} (hτ : 0 < τ)
    (hM : 1 ≤ M) (hρ : LipschitzWith L ρ) (hTL : M * τ * L ≤ 1 / 2) (hK : 1 ≤ K) (c : ℝ) :
    SignType.sign (scalarPicardMap τ ρ M K c - c) = SignType.sign (ρ c) := by
  /-- By the displacement bound, $\widehat Y_T(c)-c$ lies within $\frac12T|\rho(c)|$ of
  $T\rho(c)$, and $T>0$: if $\rho(c)>0$ then $\widehat Y_T(c)-c\ge\frac12T\rho(c)>0$, if
  $\rho(c)<0$ then $\widehat Y_T(c)-c\le\frac12T\rho(c)<0$, and if $\rho(c)=0$ then
  $\widehat Y_T(c)=c$. -/
  have h := eq_rd_sign (τ := τ) (T := M * τ) (M := M) (K := K) hτ.le rfl hρ hTL hK c
  have hb := abs_le.mp (h.1.trans h.2)
  have hT : 0 < (M : ℝ) * τ := mul_pos (Nat.cast_pos.mpr hM) hτ
  rcases lt_trichotomy (ρ c) 0 with hc | hc | hc
  · have h1 : (M : ℝ) * τ * ρ c < 0 := mul_neg_of_pos_of_neg hT hc
    rw [abs_of_neg hc] at hb
    have h2 : scalarPicardMap τ ρ M K c - c < 0 := by linarith [hb.2]
    rw [sign_neg h2, sign_neg hc]
  · rw [hc, abs_zero] at hb
    have h2 : scalarPicardMap τ ρ M K c - c = 0 := by linarith [hb.1, hb.2]
    rw [h2, hc]
  · have h1 : 0 < (M : ℝ) * τ * ρ c := mul_pos hT hc
    rw [abs_of_pos hc] at hb
    have h2 : 0 < scalarPicardMap τ ρ M K c - c := by linarith [hb.1]
    rw [sign_pos h2, sign_pos hc]

/-- `lem:rd-sign` of the draft (scalar displacement), for a globally Lipschitz reaction:
constants are mapped to constants through the scalar update `\hat Y_T`, the displacement
bound `eq:rd-sign` holds, and `\hat Y_T(c) - c` has the sign of `ρ(c)`. -/
@[blueprint "lem:rd-sign"
  (statement := /-- For a constant initial state $c\mathbf 1$, write
  $\Phi_\rho(c\mathbf 1)=\widehat Y_T(c)\mathbf 1$.
  If $T L_\rho\le 1/2$ on an interval containing the input and its internal values, then
  \[
   |\widehat Y_T(c)-c-T\rho(c)|
   \le T|\rho(c)|\frac{T L_\rho(1-1/M)}{2(1-T L_\rho)}
   \le \frac{1}{2} T|\rho(c)|.
  \]
  Thus $\widehat Y_T(c)-c$ and $\rho(c)$ have the same sign, including zero.

  In Lean: $S_\tau\mathbf 1=\mathbf 1$, $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$, $\tau>0$,
  $M,K\ge1$, $T=M\tau$ and $\rho$ globally $L_\rho$-Lipschitz. -/)]
theorem lem_rd_sign {S B : Matrix ι ι ℝ} {τ : ℝ} {ρ : ℝ → ℝ} {L : ℝ≥0} {M K : ℕ}
    (hS1 : S *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hB1 : B *ᵥ (fun _ => (1 : ℝ)) = fun _ => τ)
    (hτ : 0 < τ) (hM : 1 ≤ M) (hK : 1 ≤ K) (hρ : LipschitzWith L ρ)
    (hTL : M * τ * L ≤ 1 / 2) (c : ℝ) :
    picardMap S B ρ M K (fun _ => c) = (fun _ => scalarPicardMap τ ρ M K c) ∧
    |scalarPicardMap τ ρ M K c - c - M * τ * ρ c| ≤
        M * τ * |ρ c| * (M * τ * L * (1 - 1 / (M : ℝ)) / (2 * (1 - M * τ * L))) ∧
    M * τ * |ρ c| * (M * τ * L * (1 - 1 / (M : ℝ)) / (2 * (1 - M * τ * L))) ≤
        1 / 2 * (M * τ * |ρ c|) ∧
    SignType.sign (scalarPicardMap τ ρ M K c - c) = SignType.sign (ρ c) := by
  /-- Assemble \texttt{claim:lt-const-stage} (at the stage $(K,M)$), the displacement bound
  \texttt{eq:rd-sign} with $T=M\tau$ and \texttt{claim:lt-rd-sign-sign}. -/
  have h := eq_rd_sign (τ := τ) (T := M * τ) (M := M) (K := K) hτ.le rfl hρ hTL hK c
  exact ⟨picardStage_const hS1 hB1 ρ c K M, h.1, h.2,
    scalarPicardMap_sub_sign hτ hM hρ hTL hK c⟩

/-- The stage-level form of the scalar Lipschitz claim: at the time index `i` the difference
of the scalar stages of two inputs is at most `(1 + τ L)^i` times the initial difference. -/
theorem scalarPicardStage_sub_abs_le_pow {τ : ℝ} {ρ : ℝ → ℝ} {L : ℝ≥0} (hτ : 0 ≤ τ)
    (hρ : LipschitzWith L ρ) (c c' : ℝ) (k i : ℕ) :
    |scalarPicardStage τ ρ c k i - scalarPicardStage τ ρ c' k i| ≤
      (1 + τ * L) ^ i * |c - c'| := by
  have hτL : 0 ≤ τ * L := mul_nonneg hτ L.coe_nonneg
  have h1 : 1 ≤ 1 + τ * L := by linarith
  induction k generalizing i with
  | zero =>
    rw [scalarPicardStage_zero_left, scalarPicardStage_zero_left]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ h1)
  | succ k ihk =>
    induction i with
    | zero => simp [scalarPicardStage_zero_right]
    | succ i ih =>
      have hlip := hρ.dist_le_mul (scalarPicardStage τ ρ c k i) (scalarPicardStage τ ρ c' k i)
      rw [Real.dist_eq, Real.dist_eq] at hlip
      have h2 := mul_le_mul_of_nonneg_left (hlip.trans
        (mul_le_mul_of_nonneg_left (ihk i) L.coe_nonneg)) hτ
      have h3 : scalarPicardStage τ ρ c (k + 1) (i + 1) -
          scalarPicardStage τ ρ c' (k + 1) (i + 1) =
          (scalarPicardStage τ ρ c (k + 1) i - scalarPicardStage τ ρ c' (k + 1) i) +
            τ * (ρ (scalarPicardStage τ ρ c k i) - ρ (scalarPicardStage τ ρ c' k i)) := by
        rw [scalarPicardStage, scalarPicardStage]
        ring
      rw [h3]
      calc |(scalarPicardStage τ ρ c (k + 1) i - scalarPicardStage τ ρ c' (k + 1) i) +
            τ * (ρ (scalarPicardStage τ ρ c k i) - ρ (scalarPicardStage τ ρ c' k i))|
          ≤ |scalarPicardStage τ ρ c (k + 1) i - scalarPicardStage τ ρ c' (k + 1) i| +
            |τ * (ρ (scalarPicardStage τ ρ c k i) - ρ (scalarPicardStage τ ρ c' k i))| :=
            abs_add_le _ _
        _ = |scalarPicardStage τ ρ c (k + 1) i - scalarPicardStage τ ρ c' (k + 1) i| +
            τ * |ρ (scalarPicardStage τ ρ c k i) - ρ (scalarPicardStage τ ρ c' k i)| := by
            rw [abs_mul, abs_of_nonneg hτ]
        _ ≤ (1 + τ * L) ^ i * |c - c'| + τ * (L * ((1 + τ * L) ^ i * |c - c'|)) :=
            add_le_add ih h2
        _ = (1 + τ * L) ^ (i + 1) * |c - c'| := by ring

/-- The scalar Lipschitz claim of the draft: the learned scalar update is Lipschitz with
constant `(1 + τ L)^M ≤ exp (T L)`, for a globally `L`-Lipschitz reaction. -/
@[blueprint "claim:lt-scalar-lip"
  (statement := /-- On a common interval of scalar inputs and stages, the same recursion for
  two inputs gives
  $\operatorname{Lip}(\widehat Y_T)\le(1+\tau L_\rho)^M\le e^{T L_\rho}$.
  Indeed, at time $i\tau$ the difference is bounded by $(1+\tau L_\rho)^i$ times the initial
  difference, by induction on $k$ and summation over $j<i$. In Lean $\rho$ is globally
  $L_\rho$-Lipschitz and $T=M\tau$. -/)]
theorem claim_scalar_lip {τ : ℝ} {ρ : ℝ → ℝ} {L : ℝ≥0} (hτ : 0 ≤ τ) (hρ : LipschitzWith L ρ)
    (M K : ℕ) :
    (∀ c c' : ℝ, |scalarPicardMap τ ρ M K c - scalarPicardMap τ ρ M K c'| ≤
      (1 + τ * L) ^ M * |c - c'|) ∧
    (1 + τ * L) ^ M ≤ Real.exp (M * τ * L) := by
  /-- Step 1. Claim: $|y_i^{(k)}(c)-y_i^{(k)}(c')|\le(1+\tau L_\rho)^i|c-c'|$ for all
  $i,k$. It holds at $k=0$, where both stages are the inputs and $(1+\tau L_\rho)^i\ge1$.
  At $k+1$ argue by induction on $i$ with
  $y_{i+1}^{(k+1)}=y_i^{(k+1)}+\tau\rho(y_i^{(k)})$:
  $|y_{i+1}^{(k+1)}(c)-y_{i+1}^{(k+1)}(c')|
  \le(1+\tau L_\rho)^i|c-c'|+\tau L_\rho(1+\tau L_\rho)^i|c-c'|
  =(1+\tau L_\rho)^{i+1}|c-c'|$. -/
  refine ⟨fun c c' => scalarPicardStage_sub_abs_le_pow hτ hρ c c' K M, ?_⟩
  /-- Step 2. $1+x\le e^x$ with $x=\tau L_\rho\ge0$, raised to the power $M$. -/
  have hτL : 0 ≤ τ * L := mul_nonneg hτ L.coe_nonneg
  have h : 1 + τ * L ≤ Real.exp (τ * L) := by linarith [Real.add_one_le_exp (τ * L)]
  calc (1 + τ * L) ^ M ≤ Real.exp (τ * L) ^ M := pow_le_pow_left₀ (by linarith) h M
    _ = Real.exp (M * τ * L) := by rw [← Real.exp_natCast_mul, mul_assoc]

/-- The comparison constant gives the matrix test of the draft, and the matrix test gives
the scalar step condition: under `GridPair S B τ γ` and `2 M L γ ≤ 1`, one has
`2 M L B ≤ S` entrywise, and on a nonempty grid `τ ≤ γ` and `T L = M τ L ≤ 1 / 2`. -/
@[blueprint "claim:lt-order-step"
  (statement := /-- If $\mathcal B_\tau\le\gamma S_\tau$ entrywise and $2ML_\rho\gamma\le1$,
  then $2ML_\rho\mathcal B_\tau\le S_\tau$ entrywise. The lower bound $\tau\le\gamma$ follows
  from $S_\tau\mathbf 1=\mathbf 1$ and $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$. Since
  $\gamma\ge\tau$, the order condition implies $TL_\rho\le1/2$. -/)]
theorem GridPair.matrix_test [Nonempty ι] {S B : Matrix ι ι ℝ} {τ γ : ℝ}
    (h : GridPair S B τ γ) {L : ℝ≥0} {M : ℕ} (hstep : 2 * (M : ℝ) * L * γ ≤ 1) :
    (∀ x y, 2 * (M : ℝ) * L * B x y ≤ S x y) ∧ 0 ≤ τ ∧ τ ≤ γ ∧ M * τ * L ≤ 1 / 2 := by
  have hML : 0 ≤ 2 * (M : ℝ) * L := by positivity
  /-- Step 1. Apply $0\le\mathcal B_\tau\le\gamma S_\tau$ to $\mathbf 1$ on a nonempty grid:
  at a grid point $x$, $\tau=\sum_y\mathcal B_\tau(x,y)$ and $\sum_yS_\tau(x,y)=1$, so
  $0\le\tau\le\gamma$. -/
  obtain ⟨x₀⟩ := ‹Nonempty ι›
  have hB1 : ∑ y, B x₀ y = τ := by
    simpa [Matrix.mulVec, dotProduct] using congrFun h.B_one x₀
  have hS1 : ∑ y, S x₀ y = 1 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun h.S_one x₀
  have hτ0 : 0 ≤ τ := hB1 ▸ Finset.sum_nonneg fun y _ => h.B_nonneg x₀ y
  have hτγ : τ ≤ γ := by
    calc τ = ∑ y, B x₀ y := hB1.symm
      _ ≤ ∑ y, γ * S x₀ y := Finset.sum_le_sum fun y _ => h.B_le x₀ y
      _ = γ := by rw [← Finset.mul_sum, hS1, mul_one]
  refine ⟨fun x y => ?_, hτ0, hτγ, ?_⟩
  · /-- Step 2. $2ML_\rho\mathcal B_\tau\le2ML_\rho\gamma S_\tau\le S_\tau$ entrywise,
    because $S_\tau\ge0$. -/
    calc 2 * (M : ℝ) * L * B x y ≤ 2 * (M : ℝ) * L * (γ * S x y) :=
          mul_le_mul_of_nonneg_left (h.B_le x y) hML
      _ = 2 * (M : ℝ) * L * γ * S x y := by ring
      _ ≤ 1 * S x y := mul_le_mul_of_nonneg_right hstep (h.S_nonneg x y)
      _ = S x y := one_mul _
  · /-- Step 3. Hence $2M\tau L_\rho\le2ML_\rho\gamma\le1$. -/
    have := mul_le_mul_of_nonneg_left hτγ hML
    linarith

/-! ### Invariance at every Picard stage (`lem:stage-box`) -/

/-- The matrix test applied to `𝟏` on a nonempty grid: `τ ≥ 0` and `T L = M τ L ≤ 1 / 2`. -/
theorem step_of_matrix_test [Nonempty ι] {S B : Matrix ι ι ℝ} {τ : ℝ} {L : ℝ≥0} {M : ℕ}
    (hB : ∀ x y, 0 ≤ B x y) (hS1 : S *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1)
    (hB1 : B *ᵥ (fun _ => (1 : ℝ)) = fun _ => τ)
    (hdom : ∀ x y, 2 * (M : ℝ) * L * B x y ≤ S x y) : 0 ≤ τ ∧ M * τ * L ≤ 1 / 2 := by
  obtain ⟨x₀⟩ := ‹Nonempty ι›
  have hB1' : ∑ y, B x₀ y = τ := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hB1 x₀
  have hS1' : ∑ y, S x₀ y = 1 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hS1 x₀
  have hτ0 : 0 ≤ τ := hB1' ▸ Finset.sum_nonneg fun y _ => hB x₀ y
  refine ⟨hτ0, ?_⟩
  have h : 2 * (M : ℝ) * L * τ ≤ 1 := by
    calc 2 * (M : ℝ) * L * τ = ∑ y, 2 * (M : ℝ) * L * B x₀ y := by
          rw [← Finset.mul_sum, hB1']
      _ ≤ ∑ y, S x₀ y := Finset.sum_le_sum fun y _ => hdom x₀ y
      _ = 1 := hS1'
  linarith

/-- Consequence of the displacement bound at every scalar stage: if `i τ L ≤ 1 / 2`, the
scalar stage `y_i^{(k)}` lies above `c` when `ρ(c) ≥ 0` and below `c` when `ρ(c) ≤ 0`. -/
theorem scalarPicardStage_bounds_of_sign {τ : ℝ} {ρ : ℝ → ℝ} {L : ℝ≥0} (hτ : 0 ≤ τ)
    (hρ : LipschitzWith L ρ) (c : ℝ) (k : ℕ) {i : ℕ} (hTL : i * τ * L ≤ 1 / 2) :
    (0 ≤ ρ c → c ≤ scalarPicardStage τ ρ c k i) ∧
      (ρ c ≤ 0 → scalarPicardStage τ ρ c k i ≤ c) := by
  cases k with
  | zero =>
    rw [scalarPicardStage_zero_left]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  | succ k =>
    have h := eq_rd_sign (τ := τ) (T := i * τ) (M := i) (K := k + 1) hτ rfl hρ hTL
      (Nat.succ_le_succ (Nat.zero_le k)) c
    have hb := abs_le.mp (h.1.trans h.2)
    have hT : 0 ≤ (i : ℝ) * τ := mul_nonneg (Nat.cast_nonneg i) hτ
    have hY : scalarPicardMap τ ρ i (k + 1) c = scalarPicardStage τ ρ c (k + 1) i := rfl
    rw [hY] at hb
    constructor
    · intro hc
      rw [abs_of_nonneg hc] at hb
      have := mul_nonneg hT hc
      linarith [hb.1]
    · intro hc
      rw [abs_of_nonpos hc] at hb
      have := mul_nonneg hT (neg_nonneg.mpr hc)
      linarith [hb.2]

/-- `lem:stage-box` for a globally Lipschitz reaction (on a nonempty grid): the first three
steps of the draft's proof, applied there to the clamped reaction. -/
@[blueprint "claim:lt-stage-box-global"
  (statement := /-- Let $S_\tau,\mathcal B_\tau\ge0$ entrywise,
  $S_\tau\mathbf 1=\mathbf 1$, $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$ on a nonempty grid,
  let $\rho$ be globally $L$-Lipschitz with $\rho(a)\ge0\ge\rho(b)$, and assume
  $2ML\mathcal B_\tau\le S_\tau$ entrywise. Then for every
  $a\mathbf 1\le u_0\le b\mathbf 1$,
  \[
   a\mathbf 1\le u_i^{(k)}\le b\mathbf 1\quad(0\le i\le M,\ k\ge0).
  \]
  -/)]
theorem picardStage_mem_box_of_lipschitzWith [Nonempty ι] {S B : Matrix ι ι ℝ} {τ : ℝ}
    {ρ : ℝ → ℝ} {a b : ℝ} {L : ℝ≥0} {M : ℕ}
    (hS : ∀ x y, 0 ≤ S x y) (hB : ∀ x y, 0 ≤ B x y)
    (hS1 : S *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hB1 : B *ᵥ (fun _ => (1 : ℝ)) = fun _ => τ)
    (hρa : 0 ≤ ρ a) (hρb : ρ b ≤ 0) (hρ : LipschitzWith L ρ)
    (hdom : ∀ x y, 2 * (M : ℝ) * L * B x y ≤ S x y) {u₀ : ι → ℝ}
    (hu₀ : u₀ ∈ Icc (fun _ : ι => a) (fun _ => b)) (k : ℕ) {i : ℕ} (hi : i ≤ M) :
    picardStage S B ρ u₀ k i ∈ Icc (fun _ : ι => a) (fun _ => b) := by
  /-- Step 1. The matrix test applied to $\mathbf 1$ gives $\tau\ge0$ and $2M\tau L\le1$,
  hence $i\tau L\le1/2$ for $i\le M$. -/
  obtain ⟨hτ, hTL⟩ := step_of_matrix_test hB hS1 hB1 hdom
  have hiL : (i : ℝ) * τ * L ≤ 1 / 2 := by
    have hi' : (i : ℝ) ≤ M := Nat.cast_le.mpr hi
    have := mul_le_mul_of_nonneg_right hi' (mul_nonneg hτ L.coe_nonneg)
    linarith
  /-- Step 2. The stage $(k,i)$ of a constant input $c\mathbf 1$ is $y_i^{(k)}(c)\mathbf 1$
  (\texttt{claim:lt-const-stage}), the final value of the scalar scheme with $i$ steps of
  length $\tau$ and $k$ iterations. For $k=0$ it is $c$; for $k\ge1$ the displacement bound
  \texttt{eq:rd-sign} on the horizon $i\tau$ gives $y_i^{(k)}(a)\ge a$ from $\rho(a)\ge0$
  and $y_i^{(k)}(b)\le b$ from $\rho(b)\le0$. -/
  have hsa := (scalarPicardStage_bounds_of_sign hτ hρ a k hiL).1 hρa
  have hsb := (scalarPicardStage_bounds_of_sign hτ hρ b k hiL).2 hρb
  /-- Step 3. The stage maps preserve order under the matrix test
  (\texttt{claim:lt-stage-mono}), so
  $a\mathbf 1\le u_i^{(k)}(a\mathbf 1)\le u_i^{(k)}(u_0)\le u_i^{(k)}(b\mathbf 1)
  \le b\mathbf 1$. -/
  have hma := picardStage_mono_of_matrix_test hS hB hρ hdom hu₀.1 k hi
  have hmb := picardStage_mono_of_matrix_test hS hB hρ hdom hu₀.2 k hi
  rw [picardStage_const hS1 hB1] at hma hmb
  exact ⟨fun x => hsa.trans (hma x), fun x => (hmb x).trans hsb⟩

/-- If two reactions agree on a set that contains all stage values (up to the time index
`M`) of the second one, then the two stage arrays agree up to the time index `M`. -/
theorem picardStage_congr_of_eqOn {S B : Matrix ι ι ℝ} {ρ ρ' : ℝ → ℝ} {s : Set ℝ} {M : ℕ}
    {u₀ : ι → ℝ} (hρ : EqOn ρ ρ' s)
    (hmem : ∀ k i : ℕ, i ≤ M → ∀ x, picardStage S B ρ' u₀ k i x ∈ s) (k : ℕ) {i : ℕ}
    (hi : i ≤ M) : picardStage S B ρ u₀ k i = picardStage S B ρ' u₀ k i := by
  induction k generalizing i with
  | zero =>
    induction i with
    | zero => rw [picardStage_zero_right, picardStage_zero_right]
    | succ i ih => rw [picardStage, picardStage, ih (Nat.le_of_succ_le hi)]
  | succ k ihk =>
    induction i with
    | zero => rw [picardStage_zero_right, picardStage_zero_right]
    | succ i ih =>
      have hi' : i ≤ M := Nat.le_of_succ_le hi
      have h : (fun x => ρ (picardStage S B ρ' u₀ k i x)) =
          fun x => ρ' (picardStage S B ρ' u₀ k i x) :=
        funext fun x => hρ (hmem k i hi' x)
      rw [picardStage, picardStage, ih hi', ihk hi', h]

/-- The clamp of `lem:stage-box`: a reaction that is `L`-Lipschitz on `[a, b]`, composed
with the projection onto `[a, b]`, is globally `L`-Lipschitz. -/
theorem lipschitzWith_comp_projIcc {ρ : ℝ → ℝ} {a b : ℝ} {L : ℝ≥0} (hab : a ≤ b)
    (hρ : LipschitzOnWith L ρ (Icc a b)) :
    LipschitzWith L (fun c => ρ (projIcc a b hab c)) := by
  have h := (lipschitzOnWith_iff_restrict.mp hρ).comp (LipschitzWith.projIcc hab)
  rw [mul_one] at h
  exact h

/-- The clamped model of `lem:stage-box` (on a nonempty grid): under its hypotheses there is
a globally `L`-Lipschitz reaction `ρ'` that agrees with `ρ` on `[a, b]`, such that the
stages `(k, i)`, `i ≤ M`, of every input in the box are the same for `ρ` and for `ρ'`, and
lie in the box. -/
@[blueprint "claim:lt-clamp"
  (statement := /-- Under the hypotheses of \texttt{lem:stage-box} on a nonempty grid, let
  $P(c)=\min\{b,\max\{a,c\}\}$ and $\widetilde\rho=\rho\circ P$. Then $\widetilde\rho$ is
  globally $L$-Lipschitz and agrees with $\rho$ on $[a,b]$, and for every
  $a\mathbf 1\le u_0\le b\mathbf 1$, $0\le i\le M$ and $k\ge0$ the stage $u_i^{(k)}$
  computed with $\widetilde\rho$ lies in the box and equals the stage computed with
  $\rho$. -/)]
theorem exists_clamped_reaction [Nonempty ι] {S B : Matrix ι ι ℝ} {τ : ℝ} {ρ : ℝ → ℝ}
    {a b : ℝ} {L : ℝ≥0} {M : ℕ}
    (hS : ∀ x y, 0 ≤ S x y) (hB : ∀ x y, 0 ≤ B x y)
    (hS1 : S *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hB1 : B *ᵥ (fun _ => (1 : ℝ)) = fun _ => τ)
    (hab : a ≤ b) (hρa : 0 ≤ ρ a) (hρb : ρ b ≤ 0) (hρ : LipschitzOnWith L ρ (Icc a b))
    (hdom : ∀ x y, 2 * (M : ℝ) * L * B x y ≤ S x y) :
    ∃ ρ' : ℝ → ℝ, LipschitzWith L ρ' ∧ EqOn ρ ρ' (Icc a b) ∧
      ∀ u₀ ∈ Icc (fun _ : ι => a) (fun _ => b), ∀ k i : ℕ, i ≤ M →
        picardStage S B ρ u₀ k i = picardStage S B ρ' u₀ k i ∧
          picardStage S B ρ' u₀ k i ∈ Icc (fun _ : ι => a) (fun _ => b) := by
  /-- Step 1. $\widetilde\rho=\rho\circ P$ is globally $L$-Lipschitz, because $P$ is
  $1$-Lipschitz with values in $[a,b]$, and it agrees with $\rho$ on $[a,b]$, where $P$ is
  the identity. In particular $\widetilde\rho(a)\ge0\ge\widetilde\rho(b)$. -/
  have hL := lipschitzWith_comp_projIcc hab hρ
  have hEq : EqOn ρ (fun c => ρ (projIcc a b hab c)) (Icc a b) := fun c hc => by
    simp only [projIcc_of_mem hab hc]
  have ha : 0 ≤ (fun c => ρ (projIcc a b hab c)) a := by
    simpa [projIcc_left] using hρa
  have hb : (fun c => ρ (projIcc a b hab c)) b ≤ 0 := by
    simpa [projIcc_right] using hρb
  refine ⟨fun c => ρ (projIcc a b hab c), hL, hEq, fun u₀ hu₀ => ?_⟩
  /-- Step 2. By \texttt{claim:lt-stage-box-global} all stages for $\widetilde\rho$ lie in
  the box. -/
  have hbox : ∀ k i : ℕ, i ≤ M →
      picardStage S B (fun c => ρ (projIcc a b hab c)) u₀ k i ∈
        Icc (fun _ : ι => a) (fun _ => b) := fun k i hi =>
    picardStage_mem_box_of_lipschitzWith (ρ := fun c => ρ (projIcc a b hab c)) (a := a)
      (b := b) hS hB hS1 hB1 ha hb hL hdom hu₀ k hi
  /-- Step 3. Induction in the recursion (on $k$ and on $i$) shows that replacing
  $\widetilde\rho$ by $\rho$ leaves every stage unchanged, because $\rho$ and
  $\widetilde\rho$ are only evaluated at stage values, which lie in $[a,b]$. -/
  exact fun k i hi => ⟨picardStage_congr_of_eqOn hEq
    (fun k i hi x => ⟨(hbox k i hi).1 x, (hbox k i hi).2 x⟩) k hi, hbox k i hi⟩

/-- `lem:stage-box` of the draft (invariance at every Picard stage): if the reaction points
inward at the endpoints of `[a, b]`, is `L`-Lipschitz on `[a, b]` and the matrix test
`2 M L B ≤ S` holds entrywise, then every Picard stage `u_i^{(k)}`, `i ≤ M`, of an input in
the box `{a 𝟏 ≤ u ≤ b 𝟏}` lies in the box. -/
@[blueprint "lem:stage-box"
  (statement := /-- Let $a<b$ and $\rho:\mathbb R\to\mathbb R$. Suppose
  \[
   \rho(a)\ge0\ge\rho(b),\quad L=\operatorname{Lip}_{[a,b]}(\rho)<\infty,\quad
   2ML\mathcal B_\tau\le S_\tau\quad\text{entrywise}.
  \]
  For every $a\mathbf 1\le u_0\le b\mathbf 1$, the iterates of the Picard-type model satisfy
  \[
   a\mathbf 1\le u_i^{(k)}\le b\mathbf 1
   \quad (0\le i\le M,\ 0\le k\le K).
  \]
  In Lean: $S_\tau,\mathcal B_\tau\ge0$ entrywise, $S_\tau\mathbf 1=\mathbf 1$,
  $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$, and $L$ is any Lipschitz bound of $\rho$ on
  $[a,b]$. -/)]
theorem lem_stage_box {S B : Matrix ι ι ℝ} {τ : ℝ} {ρ : ℝ → ℝ} {a b : ℝ} {L : ℝ≥0} {M : ℕ}
    (hS : ∀ x y, 0 ≤ S x y) (hB : ∀ x y, 0 ≤ B x y)
    (hS1 : S *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hB1 : B *ᵥ (fun _ => (1 : ℝ)) = fun _ => τ)
    (hab : a ≤ b) (hρa : 0 ≤ ρ a) (hρb : ρ b ≤ 0) (hρ : LipschitzOnWith L ρ (Icc a b))
    (hdom : ∀ x y, 2 * (M : ℝ) * L * B x y ≤ S x y) {u₀ : ι → ℝ}
    (hu₀ : u₀ ∈ Icc (fun _ : ι => a) (fun _ => b)) (k : ℕ) {i : ℕ} (hi : i ≤ M) :
    picardStage S B ρ u₀ k i ∈ Icc (fun _ : ι => a) (fun _ => b) := by
  /-- Step 0. On an empty grid there is nothing to prove; let the grid be nonempty. -/
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  /-- Step 1. Set $P(c)=\min\{b,\max\{a,c\}\}$ and $\widetilde\rho=\rho\circ P$. This
  extension is globally $L$-Lipschitz and agrees with $\rho$ on $[a,b]$. Write
  $\widetilde W_{i,k}$ for the map from $u_0$ to stage $(i,k)$ with this extension. -/
  /-- Step 2. The order estimate applies to $\widetilde\rho$ without any prior bound on the
  stages: for $M\ge1$ the matrix test is $L\mathcal B_\tau\le\theta S_\tau$ with
  $\theta=1/(2M)$ (\texttt{claim:lt-rd-internal-abs}, \texttt{claim:lt-stage-mono}; no
  comparison constant is needed, and $L=0$ is allowed), and for $M=0$ only $i=0$ occurs.
  It yields
  $\widetilde W_{i,k}(a\mathbf 1)\le\widetilde W_{i,k}(u_0)\le\widetilde W_{i,k}(b\mathbf 1)$. -/
  /-- Step 3. For $k=0$ the two endpoint inputs remain unchanged. For $k\ge1$, the
  recurrence up to time $i\tau$ uses no later values, so $\widetilde W_{i,k}$ on constants
  is the final map of the scalar scheme with horizon $i\tau$, $i$ steps of length $\tau$ and
  $k$ Picard iterations. Applying $2ML\mathcal B_\tau\le S_\tau$ to $\mathbf 1$ gives
  $2TL\le1$. Hence $i\tau L\le1/2$ and \texttt{eq:rd-sign} on this shorter interval gives
  $\widetilde W_{i,k}(a\mathbf 1)\ge a\mathbf 1$ and
  $\widetilde W_{i,k}(b\mathbf 1)\le b\mathbf 1$
  (Steps 2 and 3 are \texttt{claim:lt-stage-box-global}). -/
  /-- Step 4. All stages for $\widetilde\rho$ therefore lie in the box. Induction in the
  recursion shows that replacing $\widetilde\rho$ by $\rho$ leaves every stage unchanged
  (\texttt{claim:lt-clamp}). -/
  obtain ⟨ρ', -, -, hst⟩ := exists_clamped_reaction hS hB hS1 hB1 hab hρa hρb hρ hdom
  obtain ⟨h1, h2⟩ := hst u₀ hu₀ k i hi
  rw [h1]
  exact h2

/-- Consequence of `lem:stage-box` stated after it in the draft: under its hypotheses,
`prop:rd-order` and `lem:rd-sign` apply on `[a, b]`. The time map `Φ_ρ` preserves order on
the box and maps constants to constants through `\hat Y_T`, which is a continuous self-map
of `[a, b]`; for `K ≥ 1`, `M ≥ 1` and `τ > 0` the displacement `\hat Y_T(c) - c` has the
sign of `ρ(c)` on `[a, b]`, so the fixed points of `\hat Y_T` in `[a, b]` are the zeros of
`ρ` there. -/
@[blueprint "claim:lt-box-order-sign"
  (statement := /-- Under the hypotheses of \texttt{lem:stage-box}, both
  \texttt{prop:rd-order} and \texttt{lem:rd-sign} apply on $[a,b]$: $\Phi_\rho$ preserves
  order on $\mathcal C=\{a\mathbf 1\le u\le b\mathbf 1\}$, and
  $\Phi_\rho(c\mathbf 1)=\widehat Y_T(c)\mathbf 1$ for $c\in[a,b]$, with
  $\widehat Y_T:[a,b]\to[a,b]$ continuous (on a nonempty grid). If moreover $K\ge1$,
  $M\ge1$ and $\tau>0$, then for every $c\in[a,b]$ the displacement $\widehat Y_T(c)-c$ and
  $\rho(c)$ have the same sign, including zero; in particular
  \[
   \widehat Y_T(c)=c\ \Longleftrightarrow\ \rho(c)=0
   \quad (c\in[a,b]).
  \]
  -/)]
theorem claim_box_order_sign [Nonempty ι] {S B : Matrix ι ι ℝ} {τ : ℝ} {ρ : ℝ → ℝ}
    {a b : ℝ} {L : ℝ≥0} {M : ℕ}
    (hS : ∀ x y, 0 ≤ S x y) (hB : ∀ x y, 0 ≤ B x y)
    (hS1 : S *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hB1 : B *ᵥ (fun _ => (1 : ℝ)) = fun _ => τ)
    (hab : a ≤ b) (hρa : 0 ≤ ρ a) (hρb : ρ b ≤ 0) (hρ : LipschitzOnWith L ρ (Icc a b))
    (hdom : ∀ x y, 2 * (M : ℝ) * L * B x y ≤ S x y) (K : ℕ) :
    OrderScalarMap (picardMap S B ρ M K) (scalarPicardMap τ ρ M K) a b ∧
    (0 < τ → 1 ≤ M → 1 ≤ K → ∀ c ∈ Icc a b,
      SignType.sign (scalarPicardMap τ ρ M K c - c) = SignType.sign (ρ c)) := by
  /-- Step 1. By \texttt{claim:lt-clamp} (the proof of \texttt{lem:stage-box}) all stages of
  inputs in the box lie in the box and coincide with the stages for the clamped reaction
  $\widetilde\rho=\rho\circ P$, which is globally $L$-Lipschitz. For constant inputs
  $c\mathbf 1$, $c\in[a,b]$, and a nonempty grid, \texttt{claim:lt-const-stage} turns this
  into: the scalar stages for $\rho$ and for $\widetilde\rho$ coincide and lie in
  $[a,b]$. -/
  obtain ⟨ρ', hρ'L, hEq, hst⟩ := exists_clamped_reaction hS hB hS1 hB1 hab hρa hρb hρ hdom
  obtain ⟨hτ, hTL⟩ := step_of_matrix_test hB hS1 hB1 hdom
  obtain ⟨x₀⟩ := ‹Nonempty ι›
  have hsc : ∀ c ∈ Icc a b, scalarPicardMap τ ρ M K c = scalarPicardMap τ ρ' M K c ∧
      scalarPicardMap τ ρ' M K c ∈ Icc a b := by
    intro c hc
    obtain ⟨h1, h2⟩ := hst (fun _ => c) ⟨fun _ => hc.1, fun _ => hc.2⟩ K M le_rfl
    rw [picardStage_const hS1 hB1, picardStage_const hS1 hB1] at h1
    rw [picardStage_const hS1 hB1] at h2
    exact ⟨congrFun h1 x₀, h2.1 x₀, h2.2 x₀⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · /-- Step 2. Order: the stage maps for $\widetilde\rho$ preserve order under the matrix
    test (\texttt{claim:lt-stage-mono}, the order estimate of \texttt{prop:rd-order}), and
    on the box they are the stage maps for $\rho$. -/
    intro u hu w hw huw
    change picardStage S B ρ u K M ≤ picardStage S B ρ w K M
    rw [(hst u hu K M le_rfl).1, (hst w hw K M le_rfl).1]
    exact picardStage_mono_of_matrix_test hS hB hρ'L hdom huw K le_rfl
  · /-- Step 3. \texttt{claim:lt-const-stage} gives
    $\Phi_\rho(c\mathbf 1)=\widehat Y_T(c)\mathbf 1$. -/
    intro c _
    exact picardStage_const hS1 hB1 ρ c K M
  · /-- Step 4. The box bounds for constant inputs give
    $\widehat Y_T([a,b])\subseteq[a,b]$. -/
    intro c hc
    rw [(hsc c hc).1]
    exact (hsc c hc).2
  · /-- Step 5. The scalar update for $\widetilde\rho$ is Lipschitz
    (\texttt{claim:lt-scalar-lip}, with $\tau\ge0$ from the matrix test applied to
    $\mathbf 1$) and equals $\widehat Y_T$ on $[a,b]$, hence $\widehat Y_T$ is continuous on
    $[a,b]$. -/
    have hlip : LipschitzWith (Real.toNNReal ((1 + τ * L) ^ M)) (scalarPicardMap τ ρ' M K) :=
      LipschitzWith.of_dist_le' fun c c' => by
        rw [Real.dist_eq, Real.dist_eq]
        exact (claim_scalar_lip hτ hρ'L M K).1 c c'
    exact hlip.continuous.continuousOn.congr fun c hc => (hsc c hc).1
  · /-- Step 6. For $c\in[a,b]$, \texttt{claim:lt-rd-sign-sign} for $\widetilde\rho$ (with
    $TL\le1/2$ from the matrix test applied to $\mathbf 1$) gives the sign of
    $\widehat Y_T(c)-c$, and $\widetilde\rho(c)=\rho(c)$. -/
    intro hτ' hM hK c hc
    rw [(hsc c hc).1, hEq hc]
    exact scalarPicardMap_sub_sign hτ' hM hρ'L hTL hK c

end LongTime
