import LongTime.PicardGrid.Defs

/-!
# Equivalence of the Picard-type and the ETD-type model on the time grid

Statement and proof of `prop:fno-equivalence` of the draft. The proof is short (a double
induction) and is given already at the statement stage, as a check of the recursion that
defines the stage array.

## Encoding and deviations from the draft

* The statement needs nothing from the pair `(S, B)` nor from `ρ`: it holds for arbitrary
  real matrices and an arbitrary function `ρ : ℝ → ℝ`.
* The stage array is defined for all indices, so the stage identity
  `u_i^{(k)} = u_i^E` is stated for all `i ≤ k` (the draft restricts to `k ≤ K` and
  `i ≤ min {k, M}`, which is the same statement).
* The equality of the interpolated paths `Γ^P = Γ^E` for `K ≥ M` is stated as the equality of
  their node values `u_i^{(K)} = u_i^E`, `i ≤ M` (the paths are not defined, see
  `LongTime/PicardGrid/Defs.lean`); it is the stage identity with `k = K`.
* The rollout identity is stated for every `J ≥ 0` as an equality of iterated maps; "for
  which the rollout is defined" is void because the maps are total.
-/

open Function

namespace LongTime

variable {ι : Type*} [Fintype ι]

/-- Stage-level part of `prop:fno-equivalence`: `k` Picard iterations reproduce the first `k`
ETD1 steps. -/
@[blueprint "claim:lt-stage-eq-etd"
  (statement := /-- Use the same $u_0$, $S_\tau$, $\mathcal B_\tau$ and $\rho$ in both
  models. Then $u_i^{(k)}=u_i^{\rm E}$ for all $k\ge0$ and $0\le i\le k$. -/)]
theorem picardStage_eq_iterate_etdStep (S B : Matrix ι ι ℝ) (ρ : ℝ → ℝ) (u₀ : ι → ℝ)
    {k i : ℕ} (hik : i ≤ k) :
    picardStage S B ρ u₀ k i = (etdStep S B ρ)^[i] u₀ := by
  induction k generalizing i with
  | zero =>
    /-- Step 1. At $k=0$ (so $i=0$) the two initial states agree. -/
    obtain rfl : i = 0 := Nat.le_zero.mp hik
    simp [picardStage]
  | succ k ih =>
    /-- Step 2. Suppose the claim holds at $k$. At $k+1$, start at $i=0$ and proceed in
    time. If $i\le k$ and $u_i^{(k+1)}=u_i^{\rm E}$, then $u_i^{(k)}=u_i^{\rm E}$ by the
    outer induction. Both terms in the Picard update therefore agree with the ETD1 update,
    giving $u_{i+1}^{(k+1)}=u_{i+1}^{\rm E}$. -/
    induction i with
    | zero => simp [picardStage]
    | succ i ihi =>
      have h1 := ihi (Nat.le_of_succ_le hik)
      have h2 := ih (Nat.le_of_succ_le_succ hik)
      rw [picardStage, h1, Function.iterate_succ_apply', etdStep, h2]

/-- `prop:fno-equivalence` of the draft (equivalence on the time grid): the Picard stages
agree with the ETD1 states up to the diagonal, and for `K ≥ M` the two models have the same
node values, the same time map and the same rollouts. -/
@[blueprint "prop:fno-equivalence"
  (statement := /-- Use the same $u_0$, $S_\tau$, $\mathcal B_\tau$, $M$ and $\rho$ in both
  models. Then $u_i^{(k)}=u_i^{\rm E}$ for $0\le k\le K$ and $0\le i\le\min\{k,M\}$.
  In particular, if $K\ge M$, then
  \[
   \Gamma^{\rm P}_{h,M,K,\rho}=\Gamma^{\rm E}_{h,M,\rho},\quad
   (\Phi^{\rm P}_{h,M,K,\rho})^J=(\Phi^{\rm E}_{h,M,\rho})^J
  \]
  for every integer $J\ge1$ for which the rollout is defined. In Lean the equality of the
  interpolated paths is the equality of their node values. -/)]
theorem prop_fno_equivalence (S B : Matrix ι ι ℝ) (ρ : ℝ → ℝ) :
    (∀ (u₀ : ι → ℝ) (k i : ℕ), i ≤ k →
      picardStage S B ρ u₀ k i = (etdStep S B ρ)^[i] u₀) ∧
    (∀ M K : ℕ, M ≤ K →
      (∀ (u₀ : ι → ℝ) (i : ℕ), i ≤ M →
        picardStage S B ρ u₀ K i = (etdStep S B ρ)^[i] u₀) ∧
      picardMap S B ρ M K = etdMap S B ρ M ∧
      ∀ J : ℕ, (picardMap S B ρ M K)^[J] = (etdMap S B ρ M)^[J]) := by
  /-- The stage identity is \texttt{claim:lt-stage-eq-etd}. For $K\ge M$ it gives equal node
  values, hence equal interpolated paths and equal endpoint maps; repeating the same endpoint
  map gives equal rollouts. -/
  refine ⟨fun u₀ k i hik => picardStage_eq_iterate_etdStep S B ρ u₀ hik, fun M K hMK => ?_⟩
  have hmap : picardMap S B ρ M K = etdMap S B ρ M :=
    funext fun u₀ => picardStage_eq_iterate_etdStep S B ρ u₀ hMK
  exact ⟨fun u₀ i hi => picardStage_eq_iterate_etdStep S B ρ u₀ (hi.trans hMK), hmap,
    fun J => by rw [hmap]⟩

end LongTime
