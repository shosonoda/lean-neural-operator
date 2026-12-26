import FoML.ToFoML.OneSidedDeviation
import NeuralOperator.ToFoML.VectorContraction

/-!
# Boolean signs, vector contraction and one function for FoML's deviation bounds

General lemmas that connect the Rademacher complexity of the library FoML (signs in
`{-1, 1} ⊂ ℤ`, `Signs n`) with averages over Boolean sign patterns (`Fin n → Bool`, the sign of
`s` is `if s then 1 else -1`), as used by `vector_contraction`, and two facts about i.i.d.
samples. Nothing here depends on the `Setting` modules of the project.

## Main results

* `BlockRademacher.signsEquiv`: the bijection `(Fin n → Bool) ≃ Signs n`, and
  `BlockRademacher.sum_signs_eq_sum_bool`: sums over `Signs n` are sums over `Fin n → Bool`.
* `BlockRademacher.empiricalRademacherComplexity_without_abs_eq_bool`: FoML's one-sided
  empirical Rademacher complexity as an average over Boolean sign patterns.
* `BlockRademacher.empiricalRademacherComplexity_without_abs_le_vector`: Maurer's vector
  contraction for FoML's one-sided empirical Rademacher complexity.
* `BlockRademacher.sum_iSup_nonneg_of_odd`: a sum over sign patterns of suprema of functions
  that are odd in the signs is nonnegative.
* `BlockRademacher.measurePreserving_prod_eval`: `(w, z⃗) ↦ (w, z⃗ j)` sends `ν ⊗ μ^{⊗q}` to
  `ν ⊗ μ`.
* `BlockRademacher.measureReal_empiricalMean_sub_ge_le`: Hoeffding's inequality for the
  empirical mean of one bounded function (from FoML's McDiarmid inequality).
-/

open MeasureTheory Finset

namespace BlockRademacher

variable {n : ℕ}

/-! ### Boolean signs and FoML's sign type -/

/-- The bijection between Booleans and FoML's sign type `{-1, 1} ⊂ ℤ`: `true ↦ 1`,
`false ↦ -1`. -/
def boolSignEquiv : Bool ≃ ({-1, 1} : Finset ℤ) where
  toFun s := if s then ⟨1, by simp⟩ else ⟨-1, by simp⟩
  invFun x := decide (x.val = 1)
  left_inv s := by cases s <;> simp
  right_inv x := by
    obtain ⟨x, hx⟩ := x
    simp only [Int.reduceNeg, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp

/-- The bijection between Boolean sign patterns and FoML's sign patterns `Signs n`. -/
@[blueprint "def:tf-signs-equiv"
  (title := /-- Boolean sign patterns and FoML's sign patterns -/)
  (statement := /-- The library FoML takes Rademacher signs in the set
  $\{-1,1\}\subset\mathbb Z$ (sign patterns \texttt{Signs n}); the vector contraction inequality
  is stated with Boolean sign patterns $\varepsilon\in\{\mathrm{true},\mathrm{false}\}^n$. The
  two are identified by the bijection $\mathrm{true}\mapsto1$, $\mathrm{false}\mapsto-1$ in
  every coordinate; sums over the two kinds of sign patterns correspond under it. -/)]
def signsEquiv (n : ℕ) : (Fin n → Bool) ≃ Signs n :=
  Equiv.piCongrRight fun _ => boolSignEquiv

theorem signsEquiv_apply_coe (ε : Fin n → Bool) (k : Fin n) :
    ((signsEquiv n ε k : ℤ) : ℝ) = if ε k then 1 else -1 := by
  have h : signsEquiv n ε k = boolSignEquiv (ε k) := rfl
  rw [h]
  cases ε k <;> simp [boolSignEquiv]

/-- A sum over FoML's sign patterns is a sum over Boolean sign patterns. -/
theorem sum_signs_eq_sum_bool {M : Type*} [AddCommMonoid M] (F : Signs n → M) :
    ∑ σ : Signs n, F σ = ∑ ε : Fin n → Bool, F (signsEquiv n ε) :=
  (Fintype.sum_equiv (signsEquiv n) _ _ fun _ => rfl).symm

/-! ### FoML's one-sided complexity with Boolean signs -/

section Complexity

variable {ι 𝒳 : Type*}

/-- FoML's one-sided empirical Rademacher complexity is the average over the Boolean sign
patterns of the suprema of the signed empirical means. -/
@[blueprint "lem:tf-rademacher-bool"
  (title := /-- FoML's one-sided Rademacher complexity with Boolean signs -/)
  (statement := /-- For a family $(f_i)_{i\in I}$ of real functions on a set $\mathcal X$ and
  a sample $S=(x_1,\dots,x_n)$, the one-sided empirical Rademacher complexity of the library
  FoML (\texttt{empiricalRademacherComplexity\_without\_abs}, an average over
  $\sigma\in\{-1,1\}^n\subset\mathbb Z^n$) is
  \[
    \widehat{\mathfrak R}_S(f)
      =\frac1{2^n}\sum_{\varepsilon\in\{\pm1\}^n}\sup_{i\in I}
        \frac1n\sum_{k=1}^n\varepsilon_kf_i(x_k),
  \]
  where the sum is over the Boolean sign patterns. -/)]
theorem empiricalRademacherComplexity_without_abs_eq_bool (f : ι → 𝒳 → ℝ) (S : Fin n → 𝒳) :
    empiricalRademacherComplexity_without_abs n f S =
      ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool,
        ⨆ i, (n : ℝ)⁻¹ * ∑ k, (if ε k then (1 : ℝ) else -1) * f i (S k) := by
  /-- Reindex the sum over FoML's sign patterns by the bijection with the Boolean sign
  patterns ($\mathrm{true}\mapsto1$, $\mathrm{false}\mapsto-1$); there are $2^n$ patterns. -/
  unfold empiricalRademacherComplexity_without_abs
  rw [Signs.card, sum_signs_eq_sum_bool]
  simp only [signsEquiv_apply_coe]
  push_cast
  rfl

/-- **Vector contraction for FoML's one-sided empirical Rademacher complexity.** If on the
sample `S` the functions `f t` are `L`-Lipschitz for the Euclidean norm of the vectors
`a t k ∈ ℝᵠ`, then `R̂_S(f) ≤ √3 L · (1/n) 𝔼_σ sup_t ∑ₖ ∑ⱼ σₖⱼ a t k j`. -/
@[blueprint "lem:tf-rademacher-vector-contraction"
  (title := /-- Vector contraction for FoML's one-sided Rademacher complexity -/)
  (statement := /-- Let $I\neq\emptyset$, $(f_i)_{i\in I}$ real functions on $\mathcal X$,
  $S=(x_1,\dots,x_n)$ a sample, $a:I\to\mathbb R^{n\times q}$ bounded and $L\ge0$ with
  \[
    |f_s(x_k)-f_t(x_k)|\le L\Bigl(\sum_{j=1}^q(a_{s,k,j}-a_{t,k,j})^2\Bigr)^{1/2}
    \qquad(1\le k\le n,\ s,t\in I).
  \]
  Then the one-sided empirical Rademacher complexity of FoML satisfies
  \[
    \widehat{\mathfrak R}_S(f)\le\sqrt3\,L\cdot\frac1n\,
      \mathbb E_\sigma\sup_{t\in I}\sum_{k=1}^n\sum_{j=1}^q\sigma_{k,j}a_{t,k,j},
  \]
  where $\mathbb E_\sigma$ is the average over the $2^{nq}$ sign patterns. -/)]
theorem empiricalRademacherComplexity_without_abs_le_vector [Nonempty ι] {q : ℕ}
    (f : ι → 𝒳 → ℝ) (S : Fin n → 𝒳) (a : ι → Fin n → Fin q → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ k s t, |f s (S k) - f t (S k)| ≤ L * √(∑ j, (a s k j - a t k j) ^ 2))
    (ha : ∃ B, ∀ t k j, |a t k j| ≤ B) :
    empiricalRademacherComplexity_without_abs n f S ≤
      √3 * L * ((n : ℝ)⁻¹ * (((2 : ℝ) ^ (n * q))⁻¹ * ∑ σ : Fin n → Fin q → Bool,
        ⨆ t, ∑ k, ∑ j, (if σ k j then (1 : ℝ) else -1) * a t k j)) := by
  /-- Step 1. Maurer's vector contraction inequality (\texttt{lem:tf-vector-contraction})
  for $\varphi_k(t)=f_t(x_k)$; the $\varphi_k$ are uniformly bounded by
  \texttt{lem:tf-vector-contraction-bounded}. -/
  have h := vector_contraction a (fun k t => f t (S k)) hL hf ha
    (VectorContraction.exists_abs_le_of_lipschitz a (fun k t => f t (S k)) hL hf ha)
  /-- Step 2. Write FoML's complexity with Boolean signs (\texttt{lem:tf-rademacher-bool})
  and pull the factor $1/n\ge0$ out of the suprema and of the average. -/
  have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  rw [empiricalRademacherComplexity_without_abs_eq_bool]
  simp only [← Real.mul_iSup_of_nonneg hn, ← Finset.mul_sum]
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left h hn).trans (le_of_eq ?_)
  ring

/-- The sum over a finite set of sign patterns of the suprema of a family of functions that
are odd under a bijection of the patterns is nonnegative. -/
@[blueprint "lem:tf-sum-sup-odd-nonneg"
  (title := /-- Rademacher averages of suprema are nonnegative -/)
  (statement := /-- Let $T$ be a finite set with a bijection $e:T\to T$, let
  $I\neq\emptyset$ and $g:T\times I\to\mathbb R$ with $g(e(\sigma),t)=-g(\sigma,t)$ and
  $\sup_tg(\sigma,t)<\infty$ for every $\sigma$. Then
  $\sum_{\sigma\in T}\sup_{t\in I}g(\sigma,t)\ge0$. In particular the empirical Rademacher
  complexity of a nonempty bounded class is nonnegative ($T$ the sign patterns,
  $e(\sigma)=-\sigma$). -/)]
theorem sum_iSup_nonneg_of_odd {T ι : Type*} [Fintype T] [Nonempty ι] (e : T ≃ T)
    (g : T → ι → ℝ) (hodd : ∀ σ t, g (e σ) t = -g σ t)
    (hbdd : ∀ σ, BddAbove (Set.range (g σ))) : 0 ≤ ∑ σ, ⨆ t, g σ t := by
  obtain ⟨t₀⟩ := ‹Nonempty ι›
  /-- Step 1. Fix $t_0\in I$. Reindexing by $e$ gives
  $\sum_\sigma g(\sigma,t_0)=\sum_\sigma g(e(\sigma),t_0)=-\sum_\sigma g(\sigma,t_0)$, so the
  sum vanishes. -/
  have h1 : ∑ σ, g σ t₀ = 0 := by
    have h := Equiv.sum_comp e fun σ => g σ t₀
    simp only [hodd, Finset.sum_neg_distrib] at h
    linarith
  /-- Step 2. $0=\sum_\sigma g(\sigma,t_0)\le\sum_\sigma\sup_tg(\sigma,t)$. -/
  calc 0 = ∑ σ, g σ t₀ := h1.symm
    _ ≤ ∑ σ, ⨆ t, g σ t := Finset.sum_le_sum fun σ _ => le_ciSup (hbdd σ) t₀

end Complexity

/-! ### One coordinate of a block -/

section Block

variable {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]

/-- The map `(w, z⃗) ↦ (w, z⃗ j)` sends `ν ⊗ μ^{⊗q}` to `ν ⊗ μ`. -/
@[blueprint "lem:tf-block-coordinate"
  (title := /-- One query point of a block -/)
  (statement := /-- Let $\nu$ be an s-finite measure on $W$ and $\mu$ a probability measure
  on $Z$. For $1\le j\le q$ the map $(w,z_1,\dots,z_q)\mapsto(w,z_j)$ sends
  $\nu\otimes\mu^{\otimes q}$ to $\nu\otimes\mu$. -/)]
theorem measurePreserving_prod_eval (ν : Measure W) [SFinite ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] {q : ℕ} (j : Fin q) :
    MeasurePreserving (fun p : W × (Fin q → Z) => (p.1, p.2 j))
      (ν.prod (Measure.pi fun _ : Fin q => μ)) (ν.prod μ) :=
  (MeasurePreserving.id ν).prod (measurePreserving_eval (fun _ : Fin q => μ) j)

/-- The integral over a block `(w, z⃗) ∼ ν ⊗ μ^{⊗q}` of a function of `(w, z⃗ j)` is its
integral for `ν ⊗ μ`. -/
theorem integral_prod_eval (ν : Measure W) [SFinite ν] (μ : Measure Z)
    [IsProbabilityMeasure μ] {q : ℕ} (j : Fin q) {g : W × Z → ℝ}
    (hg : AEStronglyMeasurable g (ν.prod μ)) :
    ∫ p : W × (Fin q → Z), g (p.1, p.2 j) ∂(ν.prod (Measure.pi fun _ : Fin q => μ)) =
      ∫ p, g p ∂(ν.prod μ) := by
  have h := measurePreserving_prod_eval ν μ j
  have h' := integral_map h.measurable.aemeasurable (f := g) (by rw [h.map_eq]; exact hg)
  rw [h.map_eq] at h'
  exact h'.symm

end Block

/-! ### Hoeffding's inequality for the empirical mean of one function -/

section Hoeffding

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The expectation of the empirical mean of a bounded measurable function over an i.i.d.
sample is its mean. -/
theorem integral_empiricalMean (μ : Measure Ω) [IsProbabilityMeasure μ] (hn : 0 < n)
    {g : Ω → ℝ} (hg : Measurable g) {b : ℝ} (hgb : ∀ x, |g x| ≤ b) :
    ∫ ω : Fin n → Ω, (n : ℝ)⁻¹ * ∑ k, g (ω k) ∂(Measure.pi fun _ : Fin n => μ) =
      ∫ x, g x ∂μ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hint : ∀ k : Fin n, Integrable (fun ω : Fin n → Ω => g (ω k))
      (Measure.pi fun _ : Fin n => μ) := fun k =>
    FoML.ToFoML.integrable_of_measurable_of_abs_le (hg.comp (measurable_pi_apply k))
      fun ω => hgb (ω k)
  have hk : ∀ k : Fin n, ∫ ω : Fin n → Ω, g (ω k) ∂(Measure.pi fun _ : Fin n => μ) =
      ∫ x, g x ∂μ := fun k =>
    integral_comp_eval (μ := fun _ : Fin n => μ) (i := k) hg.aestronglyMeasurable
  rw [integral_const_mul, integral_finsetSum _ fun k _ => hint k]
  simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **Hoeffding's inequality for the empirical mean of one function**, from FoML's McDiarmid
inequality for the one-sided deviation of a one-element class. -/
@[blueprint "lem:tf-hoeffding-empirical-mean"
  (title := /-- Hoeffding's inequality for an empirical mean -/)
  (statement := /-- Let $\mu$ be a probability measure on $\Omega$, $n\ge1$, $b>0$ and
  $g:\Omega\to[-b,b]$ measurable. For $X_1,\dots,X_n$ i.i.d. with law $\mu$ and every
  $\varepsilon\ge0$,
  \[
    \mathbb P\Bigl(\frac1n\sum_{k=1}^ng(X_k)-\mathbb E g(X)\ge\varepsilon\Bigr)
      \le\exp\Bigl(-\frac{n\varepsilon^2}{2b^2}\Bigr).
  \] -/)]
theorem measureReal_empiricalMean_sub_ge_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hn : 0 < n) {g : Ω → ℝ} (hg : Measurable g) {b : ℝ} (hb : 0 < b) (hgb : ∀ x, |g x| ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n => μ).real
        {ω : Fin n → Ω | ε ≤ (n : ℝ)⁻¹ * ∑ k, g (ω k) - ∫ x, g x ∂μ} ≤
      Real.exp (-ε ^ 2 * n / (2 * b ^ 2)) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  /-- Step 1. FoML's McDiarmid inequality for the one-sided deviation
  $\Delta(S)=\sup_i\bigl(\frac1n\sum_kf_i(x_k)-\mathbb Ef_i\bigr)$ of the one-element class
  $\{g\}$, with $t=1/(2b^2)$: $\mathbb P(\Delta-\mathbb E\Delta\ge\varepsilon)
  \le\exp(-\varepsilon^2tn)$. -/
  have ht : (1 / (2 * b ^ 2)) * b ^ 2 ≤ 1 / 2 := le_of_eq (by field_simp)
  have key := FoML.ToFoML.oneSidedDeviation_mcdiarmid_tail (μ := μ) (n := n)
    (f := fun _ : Unit => g) (X := id) measurable_id (fun _ => hg) (fun _ x => hgb x) ht hε
  /-- Step 2. For one function, $\Delta(S)=\frac1n\sum_kg(x_k)-\mathbb Eg$, and
  $\mathbb E\Delta=0$ because the expectation of the empirical mean is the mean. -/
  have hdev : ∀ S : Fin n → Ω, FoML.ToFoML.oneSidedDeviation n (fun _ : Unit => g) μ id S =
      (n : ℝ)⁻¹ * ∑ k, g (S k) - ∫ x, g x ∂μ := by
    intro S
    unfold FoML.ToFoML.oneSidedDeviation
    rw [ciSup_unique]
    rfl
  have hmean : ∫ ω : Fin n → Ω, (fun ω : Fin n → Ω =>
      FoML.ToFoML.oneSidedDeviation n (fun _ : Unit => g) μ id (id ∘ ω)) ω
        ∂(Measure.pi fun _ : Fin n => μ) = 0 := by
    simp only [hdev, Function.comp_apply, id_eq]
    rw [integral_sub, integral_empiricalMean μ hn hg hgb]
    · simp
    · exact (integrable_finsetSum _ fun k _ =>
        FoML.ToFoML.integrable_of_measurable_of_abs_le (hg.comp (measurable_pi_apply k))
          fun ω : Fin n → Ω => hgb (ω k)).const_mul _
    · exact integrable_const _
  rw [hmean] at key
  simp only [hdev, Function.comp_apply, id_eq, sub_zero, ge_iff_le] at key
  refine key.trans (le_of_eq ?_)
  congr 1
  ring

end Hoeffding

end BlockRademacher
