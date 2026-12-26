import Mathlib
import Architect
import NeuralOperator.ToMathlib.Khintchine

/-!
# Maurer's vector contraction inequality for Rademacher averages

A. Maurer, *A vector-contraction inequality for Rademacher complexities*, ALT 2016: for a class
`𝓕` of functions with values in `ℓ²` and losses `h_i` that are `L`-Lipschitz for the Euclidean
norm,

`𝔼_ε sup_{f ∈ 𝓕} ∑ᵢ εᵢ hᵢ(f(xᵢ)) ≤ c L · 𝔼_σ sup_{f ∈ 𝓕} ∑ᵢ ∑ⱼ σᵢⱼ fⱼ(xᵢ)`,

where `c` is the constant of the lower Khintchine inequality in `L¹`. Maurer's constant is
`c = √2`; this file uses the elementary constant `c = √3` of `khintchine_lower`.

## Encoding

The statement is finite and combinatorial; no measure theory is used.

* The class is indexed by `t : ι` (any nonempty type). The number `a t i j` is the `j`-th
  coordinate (`j : Fin q`) of the `t`-th function at the `i`-th sample point (`i : Fin n`), and
  `φ i t` is the `i`-th loss applied to the `t`-th function. The Lipschitz hypothesis is
  `|φ i s - φ i t| ≤ L * √(∑ j, (a s i j - a t i j) ^ 2)`: only the values on the sample occur.
* Signs are Booleans, the sign of `s` is `if s then 1 else -1`, and the expectations are the
  averages over the sign patterns `ε : Fin n → Bool` and `σ : Fin n → Fin q → Bool`.
* The suprema are real `⨆` over `ι`. The hypotheses `ha`, `hφb`, `hg` (uniform bounds) make
  all the families bounded above, so that the suprema are genuine. The bound `hφb` on the
  losses follows from the Lipschitz hypothesis and `ha`
  (`VectorContraction.exists_abs_le_of_lipschitz`).

## Main results

* `VectorContraction.pair_le`: the two-point inequality
  `g s + φ s + g t - φ t ≤ 2 𝔼_σ sup_u (g u + √3 L ∑ⱼ σⱼ a u j)`.
* `vector_contraction_one`: one coordinate,
  `½ (sup_t (g t + φ t) + sup_t (g t - φ t)) ≤ 𝔼_σ sup_t (g t + √3 L ∑ⱼ σⱼ a t j)`.
* `vector_contraction_offset`: the inequality with an offset `g` inside the suprema (the form
  that is proved by induction over the sample points).
* `vector_contraction`: Maurer's inequality.
-/

open Finset

/-- The sign `±1` of a Boolean. The notation unfolds syntactically to the `if`. -/
local notation "sgn(" b ")" => (if b then (1 : ℝ) else -1)

namespace VectorContraction

variable {ι : Type*}

/-! ### Uniformly bounded families -/

/-- A real family with a uniform bound on its absolute values is bounded above. -/
theorem bddAbove_of_abs_le {f : ι → ℝ} (h : ∃ B, ∀ t, |f t| ≤ B) : BddAbove (Set.range f) := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, by rintro _ ⟨t, rfl⟩; exact (le_abs_self _).trans (hB t)⟩

/-- The sum of two uniformly bounded families is uniformly bounded. -/
theorem exists_abs_add_le {f g : ι → ℝ} (hf : ∃ B, ∀ t, |f t| ≤ B) (hg : ∃ B, ∀ t, |g t| ≤ B) :
    ∃ B, ∀ t, |f t + g t| ≤ B := by
  obtain ⟨B₁, h₁⟩ := hf
  obtain ⟨B₂, h₂⟩ := hg
  exact ⟨B₁ + B₂, fun t => (abs_add_le _ _).trans (add_le_add (h₁ t) (h₂ t))⟩

/-- A constant multiple of a uniformly bounded family is uniformly bounded. -/
theorem exists_abs_const_mul_le (c : ℝ) {f : ι → ℝ} (hf : ∃ B, ∀ t, |f t| ≤ B) :
    ∃ B, ∀ t, |c * f t| ≤ B := by
  obtain ⟨B, h⟩ := hf
  exact ⟨|c| * B, fun t => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h t) (abs_nonneg c)⟩

/-- A signed sum of numbers bounded by `B` is bounded by the number of terms times `B`. -/
theorem abs_sum_sign_mul_le {κ : Type*} [Fintype κ] (σ : κ → Bool) (v : κ → ℝ) {B : ℝ}
    (hv : ∀ j, |v j| ≤ B) : |∑ j, sgn(σ j) * v j| ≤ Fintype.card κ * B :=
  calc |∑ j, sgn(σ j) * v j| ≤ ∑ j, |sgn(σ j) * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : κ, B := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        cases σ j <;> simpa using hv j
    _ = Fintype.card κ * B := by simp

/-- The Rademacher sums of a uniformly bounded family of vectors are uniformly bounded. -/
theorem exists_abs_sum_sign_mul_le {κ : Type*} [Fintype κ] (σ : κ → Bool) {a : ι → κ → ℝ}
    (ha : ∃ B, ∀ t j, |a t j| ≤ B) : ∃ B, ∀ t, |∑ j, sgn(σ j) * a t j| ≤ B := by
  obtain ⟨B, h⟩ := ha
  exact ⟨Fintype.card κ * B, fun t => abs_sum_sign_mul_le σ _ (h t)⟩

/-- Losses that are Lipschitz for the Euclidean norm in a uniformly bounded family of vectors
are uniformly bounded: the hypothesis `hφb` of `vector_contraction` follows from its other
hypotheses. -/
@[blueprint "lem:tf-vector-contraction-bounded"
  (statement := /-- Let $T\neq\emptyset$, $a:T\to\mathbb R^{n\times q}$ with
  $\sup_{t,i,j}|a_{t,i,j}|<\infty$, $L\ge0$ and $\varphi_1,\dots,\varphi_n:T\to\mathbb R$ with
  $|\varphi_i(s)-\varphi_i(t)|\le L\|a_{s,i}-a_{t,i}\|_2$ for all $i$, $s$, $t$. Then
  $\sup_{i,t}|\varphi_i(t)|<\infty$. -/)]
theorem exists_abs_le_of_lipschitz [Nonempty ι] {n q : ℕ} (a : ι → Fin n → Fin q → ℝ)
    (φ : Fin n → ι → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ i s t, |φ i s - φ i t| ≤ L * √(∑ j, (a s i j - a t i j) ^ 2))
    (ha : ∃ B, ∀ t i j, |a t i j| ≤ B) : ∃ B, ∀ i t, |φ i t| ≤ B := by
  obtain ⟨B, hB⟩ := ha
  obtain ⟨t₀⟩ := ‹Nonempty ι›
  /-- Fix $t_0\in T$. Then $|\varphi_i(t)|\le|\varphi_i(t_0)|+L\|a_{t,i}-a_{t_0,i}\|_2
  \le\sum_{i'}|\varphi_{i'}(t_0)|+L\sqrt{q(2B)^2}$ when $|a_{t,i,j}|\le B$. -/
  refine ⟨∑ i, |φ i t₀| + L * √(∑ _j : Fin q, (2 * B) ^ 2), fun i t => ?_⟩
  have h1 : |φ i t| ≤ |φ i t₀| + |φ i t - φ i t₀| := by
    have h := abs_add_le (φ i t₀) (φ i t - φ i t₀)
    rwa [add_sub_cancel] at h
  have h2 : |φ i t - φ i t₀| ≤ L * √(∑ _j : Fin q, (2 * B) ^ 2) := by
    refine (hφ i t t₀).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hL)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← sq_abs (a t i j - a t₀ i j)]
    have h3 : |a t i j - a t₀ i j| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith [hB t i j, hB t₀ i j])
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have h4 : |φ i t₀| ≤ ∑ i, |φ i t₀| :=
    Finset.single_le_sum (f := fun i => |φ i t₀|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  linarith

/-! ### The two-point inequality -/

/-- The two-point inequality behind the vector contraction, before the normalization by
`2 ^ q`: `2ᵠ (g s + φ s + g t - φ t) ≤ 2 ∑_σ sup_u (g u + √3 L ∑ⱼ σⱼ a u j)`. -/
@[blueprint "lem:tf-vector-contraction-pair"
  (statement := /-- Let $a:T\to\mathbb R^q$ and $g:T\to\mathbb R$ be bounded, $L\ge0$ and
  $\varphi:T\to\mathbb R$ with $|\varphi(s)-\varphi(t)|\le L\|a_s-a_t\|_2$ for all $s,t\in T$.
  Then for all $s,t\in T$,
  \[
    g(s)+\varphi(s)+g(t)-\varphi(t)
      \le2\,\mathbb E_\sigma\sup_{u\in T}\Bigl(g(u)+\sqrt3L\sum_{j=1}^q\sigma_ja_{u,j}\Bigr),
  \]
  where $\mathbb E_\sigma$ is the average over $\sigma\in\{\pm1\}^q$ (in the formal statement
  both sides are multiplied by $2^q$). -/)]
theorem pair_le {q : ℕ} (a : ι → Fin q → ℝ) (φ g : ι → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ s t, |φ s - φ t| ≤ L * √(∑ j, (a s j - a t j) ^ 2))
    (ha : ∃ B, ∀ t j, |a t j| ≤ B) (hg : ∃ B, ∀ t, |g t| ≤ B) (s t : ι) :
    2 ^ q * ((g s + φ s) + (g t - φ t)) ≤
      2 * ∑ σ : Fin q → Bool, ⨆ u, (g u + √3 * L * ∑ j, sgn(σ j) * a u j) := by
  have hbdd : ∀ σ : Fin q → Bool,
      BddAbove (Set.range fun u => g u + √3 * L * ∑ j, sgn(σ j) * a u j) := fun σ =>
    bddAbove_of_abs_le
      (exists_abs_add_le hg (exists_abs_const_mul_le _ (exists_abs_sum_sign_mul_le σ ha)))
  /-- Step 1 (Lipschitz and Khintchine). By the Lipschitz hypothesis and the lower Khintchine
  inequality (\texttt{lem:tm-khintchine-lower}),
  $\varphi(s)-\varphi(t)\le L\|a_s-a_t\|_2
  \le\sqrt3L\,\mathbb E_\sigma\bigl|\sum_j\sigma_j(a_{s,j}-a_{t,j})\bigr|$. -/
  have h1 : φ s - φ t ≤
      √3 * L * ((2 ^ q)⁻¹ * ∑ σ : Fin q → Bool, |∑ j, sgn(σ j) * (a s j - a t j)|) :=
    calc φ s - φ t ≤ |φ s - φ t| := le_abs_self _
      _ ≤ L * √(∑ j, (a s j - a t j) ^ 2) := hφ s t
      _ ≤ L * (√3 * ((2 ^ q)⁻¹ * ∑ σ : Fin q → Bool, |∑ j, sgn(σ j) * (a s j - a t j)|)) :=
        mul_le_mul_of_nonneg_left (khintchine_lower fun j => a s j - a t j) hL
      _ = _ := by ring
  /-- Step 2 (removing the absolute value). Write
  $F(\sigma)=\sup_u\bigl(g(u)+\sqrt3L\sum_j\sigma_ja_{u,j}\bigr)$. For every $\sigma$,
  $g(s)+g(t)+\sqrt3L\bigl|\sum_j\sigma_j(a_{s,j}-a_{t,j})\bigr|\le F(\sigma)+F(-\sigma)$: if
  the sum is nonnegative use $u=s$ in $F(\sigma)$ and $u=t$ in $F(-\sigma)$, otherwise
  exchange $s$ and $t$. -/
  have h2 : ∀ σ : Fin q → Bool,
      (g s + g t) + √3 * L * |∑ j, sgn(σ j) * (a s j - a t j)| ≤
        (⨆ u, (g u + √3 * L * ∑ j, sgn(σ j) * a u j)) +
          ⨆ u, (g u + √3 * L * ∑ j, sgn(!σ j) * a u j) := by
    intro σ
    have hnot : ∀ u, ∑ j, sgn(!σ j) * a u j = -∑ j, sgn(σ j) * a u j := by
      intro u
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases σ j <;> simp
    have e : ∑ j, sgn(σ j) * (a s j - a t j) =
        ∑ j, sgn(σ j) * a s j - ∑ j, sgn(σ j) * a t j := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    have hs1 := le_ciSup (hbdd σ) s
    have ht1 := le_ciSup (hbdd σ) t
    have hs2 := le_ciSup (hbdd fun j => !σ j) s
    have ht2 := le_ciSup (hbdd fun j => !σ j) t
    simp only [hnot] at hs1 ht1 hs2 ht2 ⊢
    rw [e]
    rcases abs_cases (∑ j, sgn(σ j) * a s j - ∑ j, sgn(σ j) * a t j) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rw [h] <;> linarith
  /-- Step 3 (symmetry of the average). Sum over $\sigma$ and use the invariance of the sum
  under $\sigma\mapsto-\sigma$ (\texttt{lem:tm-khintchine-sum-not}):
  $\sum_\sigma\bigl(F(\sigma)+F(-\sigma)\bigr)=2\sum_\sigma F(\sigma)$. -/
  have h3 : ∑ σ : Fin q → Bool, ((g s + g t) + √3 * L * |∑ j, sgn(σ j) * (a s j - a t j)|) ≤
      2 * ∑ σ : Fin q → Bool, ⨆ u, (g u + √3 * L * ∑ j, sgn(σ j) * a u j) :=
    calc ∑ σ : Fin q → Bool, ((g s + g t) + √3 * L * |∑ j, sgn(σ j) * (a s j - a t j)|)
        ≤ ∑ σ : Fin q → Bool, ((⨆ u, (g u + √3 * L * ∑ j, sgn(σ j) * a u j)) +
            ⨆ u, (g u + √3 * L * ∑ j, sgn(!σ j) * a u j)) :=
          Finset.sum_le_sum fun σ _ => h2 σ
      _ = 2 * ∑ σ : Fin q → Bool, ⨆ u, (g u + √3 * L * ∑ j, sgn(σ j) * a u j) := by
          rw [Finset.sum_add_distrib, Fintype.sum_pi_bool_not
            (fun σ : Fin q → Bool => ⨆ u, (g u + √3 * L * ∑ j, sgn(σ j) * a u j)), two_mul]
  rw [Finset.sum_add_distrib, Fintype.sum_pi_bool_fin_const, ← Finset.mul_sum] at h3
  /-- Step 4. Combine: $2^q\bigl(g(s)+g(t)+\varphi(s)-\varphi(t)\bigr)
  \le2^q\bigl(g(s)+g(t)\bigr)+\sqrt3L\sum_\sigma\bigl|\sum_j\sigma_j(a_{s,j}-a_{t,j})\bigr|
  \le2\sum_\sigma F(\sigma)$. -/
  have hN : (0 : ℝ) < 2 ^ q := by positivity
  calc 2 ^ q * ((g s + φ s) + (g t - φ t))
      = 2 ^ q * (g s + g t) + 2 ^ q * (φ s - φ t) := by ring
    _ ≤ 2 ^ q * (g s + g t) + 2 ^ q * (√3 * L *
          ((2 ^ q)⁻¹ * ∑ σ : Fin q → Bool, |∑ j, sgn(σ j) * (a s j - a t j)|)) := by
        gcongr
    _ = 2 ^ q * (g s + g t) +
          √3 * L * ∑ σ : Fin q → Bool, |∑ j, sgn(σ j) * (a s j - a t j)| := by
        field_simp
    _ ≤ _ := h3

end VectorContraction

open VectorContraction

/-! ### One coordinate -/

/-- **Vector contraction, one coordinate**: for a bounded offset `g`, a bounded family of
vectors `a t ∈ ℝᵠ` and a function `φ` with `|φ s - φ t| ≤ L ‖a s - a t‖₂`,
`𝔼_ε sup_t (g t + ε φ t) ≤ 𝔼_σ sup_t (g t + √3 L ∑ⱼ σⱼ a t j)`. -/
@[blueprint "lem:tf-vector-contraction-one"
  (title := /-- Vector contraction, one coordinate -/)
  (statement := /-- Let $T\neq\emptyset$, let $a:T\to\mathbb R^q$ and $g:T\to\mathbb R$ be
  bounded, $L\ge0$ and $\varphi:T\to\mathbb R$ with
  $|\varphi(s)-\varphi(t)|\le L\|a_s-a_t\|_2$ for all $s,t\in T$. Then
  \[
    \frac12\Bigl(\sup_{t\in T}\bigl(g(t)+\varphi(t)\bigr)
      +\sup_{t\in T}\bigl(g(t)-\varphi(t)\bigr)\Bigr)
    \le\mathbb E_\sigma\sup_{t\in T}\Bigl(g(t)+\sqrt3L\sum_{j=1}^q\sigma_ja_{t,j}\Bigr),
  \]
  where $\mathbb E_\sigma$ is the average over $\sigma\in\{\pm1\}^q$. The left-hand side is
  $\mathbb E_\varepsilon\sup_t\bigl(g(t)+\varepsilon\varphi(t)\bigr)$ for one Rademacher
  variable $\varepsilon$. -/)]
theorem vector_contraction_one {ι : Type*} [Nonempty ι] {q : ℕ} (a : ι → Fin q → ℝ)
    (φ g : ι → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ s t, |φ s - φ t| ≤ L * √(∑ j, (a s j - a t j) ^ 2))
    (ha : ∃ B, ∀ t j, |a t j| ≤ B) (hg : ∃ B, ∀ t, |g t| ≤ B) :
    2⁻¹ * ((⨆ t, (g t + φ t)) + ⨆ t, (g t - φ t)) ≤
      ((2 : ℝ) ^ q)⁻¹ * ∑ σ : Fin q → Bool,
        ⨆ t, (g t + √3 * L * ∑ j, (if σ j then (1 : ℝ) else -1) * a t j) := by
  /-- The sum of the two suprema is the supremum over pairs $(s,t)$ of
  $g(s)+\varphi(s)+g(t)-\varphi(t)$; apply the two-point inequality
  (\texttt{lem:tf-vector-contraction-pair}) to every pair. -/
  have hN : (0 : ℝ) < 2 ^ q := by positivity
  rw [inv_mul_le_iff₀ (by norm_num), mul_left_comm]
  refine ciSup_add_ciSup_le fun s t => ?_
  rw [le_inv_mul_iff₀ hN]
  exact pair_le a φ g hL hφ ha hg s t

/-! ### Induction over the sample points -/

/-- **Vector contraction inequality with an offset** (Maurer): the form of
`vector_contraction` with a bounded function `g` inside the suprema. -/
@[blueprint "lem:tf-vector-contraction-offset"
  (title := /-- Vector contraction with an offset -/)
  (statement := /-- Let $T\neq\emptyset$, $a:T\to\mathbb R^{n\times q}$ and $g:T\to\mathbb R$
  bounded, $L\ge0$ and $\varphi_1,\dots,\varphi_n:T\to\mathbb R$ uniformly bounded with
  $|\varphi_i(s)-\varphi_i(t)|\le L\|a_{s,i}-a_{t,i}\|_2$ for all $i$ and $s,t\in T$. Then
  \[
    \mathbb E_\varepsilon\sup_{t\in T}\Bigl(g(t)+\sum_{i=1}^n\varepsilon_i\varphi_i(t)\Bigr)
    \le\mathbb E_\sigma\sup_{t\in T}\Bigl(g(t)
      +\sqrt3L\sum_{i=1}^n\sum_{j=1}^q\sigma_{i,j}a_{t,i,j}\Bigr),
  \]
  where $\mathbb E_\varepsilon$ and $\mathbb E_\sigma$ are the averages over
  $\varepsilon\in\{\pm1\}^n$ and $\sigma\in\{\pm1\}^{n\times q}$. -/)]
theorem vector_contraction_offset {ι : Type*} [Nonempty ι] {n q : ℕ}
    (a : ι → Fin n → Fin q → ℝ) (φ : Fin n → ι → ℝ) (g : ι → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ i s t, |φ i s - φ i t| ≤ L * √(∑ j, (a s i j - a t i j) ^ 2))
    (ha : ∃ B, ∀ t i j, |a t i j| ≤ B) (hφb : ∃ B, ∀ i t, |φ i t| ≤ B)
    (hg : ∃ B, ∀ t, |g t| ≤ B) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool,
        ⨆ t, (g t + ∑ i, (if ε i then (1 : ℝ) else -1) * φ i t) ≤
      ((2 : ℝ) ^ (n * q))⁻¹ * ∑ σ : Fin n → Fin q → Bool,
        ⨆ t, (g t + √3 * L * ∑ i, ∑ j, (if σ i j then (1 : ℝ) else -1) * a t i j) := by
  /-- Step 0. Multiply by $2^n2^{nq}$: the claim is
  $2^{nq}\sum_\varepsilon\sup_t\bigl(g(t)+\sum_i\varepsilon_i\varphi_i(t)\bigr)
  \le2^n\sum_\sigma\sup_t\bigl(g(t)+\sqrt3L\sum_{i,j}\sigma_{i,j}a_{t,i,j}\bigr)$. It is
  proved by induction on $n$ for all bounded offsets $g$, peeling one sign at a time; for
  $n=0$ both sides are $\sup_tg(t)$. -/
  rw [inv_mul_le_iff₀ (by positivity), mul_left_comm, le_inv_mul_iff₀ (by positivity)]
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    obtain ⟨Ba, hBa⟩ := ha
    obtain ⟨Bφ, hBφ⟩ := hφb
    have ha0 : ∃ B, ∀ t j, |a t 0 j| ≤ B := ⟨Ba, fun t j => hBa t 0 j⟩
    -- the first sample point is split off on both sides
    have hsplitL : ∀ (b : Bool) (τ : Fin n → Bool) (t : ι),
        g t + ∑ i, sgn((Fin.cons b τ : Fin (n + 1) → Bool) i) * φ i t =
          (g t + ∑ i, sgn(τ i) * φ i.succ t) + sgn(b) * φ 0 t := by
      intro b τ t
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    have hsplitR : ∀ (σ₀ : Fin q → Bool) (σ' : Fin n → Fin q → Bool) (t : ι),
        g t + √3 * L * ∑ i, ∑ j, sgn((Fin.cons σ₀ σ' : Fin (n + 1) → Fin q → Bool) i j) * a t i j =
          (g t + √3 * L * ∑ j, sgn(σ₀ j) * a t 0 j) +
            √3 * L * ∑ i, ∑ j, sgn(σ' i j) * a t i.succ j := by
      intro σ₀ σ' t
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    /-- Step 1 (the first sign). For fixed signs $\tau=(\varepsilon_2,\dots,\varepsilon_{n+1})$
    put $g_\tau(t)=g(t)+\sum_{i\ge2}\varepsilon_i\varphi_i(t)$, a bounded offset. The
    one-coordinate inequality (\texttt{lem:tf-vector-contraction-one}) for $g_\tau$,
    $\varphi_1$ and $a_{\cdot,1}$ gives
    $2^q\bigl(\sup_t(g_\tau+\varphi_1)+\sup_t(g_\tau-\varphi_1)\bigr)
    \le2\sum_{\sigma_1\in\{\pm1\}^q}\sup_t\bigl(g_\tau(t)+\sqrt3L\sum_j\sigma_{1,j}a_{t,1,j}\bigr)$.
    -/
    have h1 : ∀ τ : Fin n → Bool,
        2 ^ q * ((⨆ t, (g t + ∑ i, sgn((Fin.cons true τ : Fin (n + 1) → Bool) i) * φ i t)) +
          ⨆ t, (g t + ∑ i, sgn((Fin.cons false τ : Fin (n + 1) → Bool) i) * φ i t)) ≤
        2 * ∑ σ₀ : Fin q → Bool, ⨆ t, ((g t + √3 * L * ∑ j, sgn(σ₀ j) * a t 0 j) +
          ∑ i, sgn(τ i) * φ i.succ t) := by
      intro τ
      have h := vector_contraction_one (fun t => a t 0) (φ 0)
        (fun t => g t + ∑ i, sgn(τ i) * φ i.succ t) hL (hφ 0) ha0
        (exists_abs_add_le hg (exists_abs_sum_sign_mul_le τ ⟨Bφ, fun t i => hBφ i.succ t⟩))
      rw [inv_mul_le_iff₀ (by norm_num), mul_left_comm, le_inv_mul_iff₀ (by positivity)] at h
      simp only [hsplitL, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul,
        ← sub_eq_add_neg]
      refine h.trans (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun σ₀ _ => ?_
      exact iSup_congr fun t => by ring
    /-- Step 2 (the remaining signs). For fixed $\sigma_1$ put
    $g_{\sigma_1}(t)=g(t)+\sqrt3L\sum_j\sigma_{1,j}a_{t,1,j}$, again a bounded offset, and
    apply the induction hypothesis to $g_{\sigma_1}$ and the remaining $n$ sample points.
    Summing over $\tau$ and over $\sigma_1$ and exchanging the two sums gives the claim. -/
    have h2 : ∀ σ₀ : Fin q → Bool,
        2 ^ (n * q) * ∑ τ : Fin n → Bool, ⨆ t, ((g t + √3 * L * ∑ j, sgn(σ₀ j) * a t 0 j) +
          ∑ i, sgn(τ i) * φ i.succ t) ≤
        2 ^ n * ∑ σ' : Fin n → Fin q → Bool, ⨆ t, ((g t + √3 * L * ∑ j, sgn(σ₀ j) * a t 0 j) +
          √3 * L * ∑ i, ∑ j, sgn(σ' i j) * a t i.succ j) := fun σ₀ =>
      ih (fun t i j => a t i.succ j) (fun i => φ i.succ)
        (fun t => g t + √3 * L * ∑ j, sgn(σ₀ j) * a t 0 j) (fun i => hφ i.succ)
        ⟨Ba, fun t i j => hBa t i.succ j⟩ ⟨Bφ, fun i t => hBφ i.succ t⟩
        (exists_abs_add_le hg (exists_abs_const_mul_le _ (exists_abs_sum_sign_mul_le σ₀ ha0)))
    have hpow : (2 : ℝ) ^ ((n + 1) * q) = 2 ^ (n * q) * 2 ^ q := by
      rw [Nat.succ_mul, pow_add]
    calc 2 ^ ((n + 1) * q) * ∑ ε : Fin (n + 1) → Bool, ⨆ t, (g t + ∑ i, sgn(ε i) * φ i t)
        = 2 ^ (n * q) * ∑ τ : Fin n → Bool, 2 ^ q *
            ((⨆ t, (g t + ∑ i, sgn((Fin.cons true τ : Fin (n + 1) → Bool) i) * φ i t)) +
              ⨆ t, (g t + ∑ i, sgn((Fin.cons false τ : Fin (n + 1) → Bool) i) * φ i t)) := by
          rw [Fintype.sum_pi_bool_fin_succ, hpow, mul_assoc, Finset.mul_sum _ _ ((2 : ℝ) ^ q)]
      _ ≤ 2 ^ (n * q) * ∑ τ : Fin n → Bool, 2 * ∑ σ₀ : Fin q → Bool,
            ⨆ t, ((g t + √3 * L * ∑ j, sgn(σ₀ j) * a t 0 j) + ∑ i, sgn(τ i) * φ i.succ t) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => h1 τ) (by positivity)
      _ = 2 * ∑ σ₀ : Fin q → Bool, 2 ^ (n * q) * ∑ τ : Fin n → Bool,
            ⨆ t, ((g t + √3 * L * ∑ j, sgn(σ₀ j) * a t 0 j) + ∑ i, sgn(τ i) * φ i.succ t) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
          ring
      _ ≤ 2 * ∑ σ₀ : Fin q → Bool, 2 ^ n * ∑ σ' : Fin n → Fin q → Bool,
            ⨆ t, ((g t + √3 * L * ∑ j, sgn(σ₀ j) * a t 0 j) +
              √3 * L * ∑ i, ∑ j, sgn(σ' i j) * a t i.succ j) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ₀ _ => h2 σ₀) (by norm_num)
      _ = 2 ^ (n + 1) * ∑ σ : Fin (n + 1) → Fin q → Bool,
            ⨆ t, (g t + √3 * L * ∑ i, ∑ j, sgn(σ i j) * a t i j) := by
          rw [Fintype.sum_pi_fin_succ, ← Finset.mul_sum, pow_succ]
          simp only [hsplitR]
          ring

/-! ### Maurer's inequality -/

/-- **Maurer's vector contraction inequality** for Rademacher averages, with the constant
`√3`: if the losses `φ i` are `L`-Lipschitz for the Euclidean norm of the vectors
`a t i ∈ ℝᵠ`, then
`𝔼_ε sup_t ∑ᵢ εᵢ φ i t ≤ √3 L · 𝔼_σ sup_t ∑ᵢ ∑ⱼ σᵢⱼ a t i j`. -/
@[blueprint "lem:tf-vector-contraction"
  (title := /-- Maurer's vector contraction inequality -/)
  (statement := /-- Let $T\neq\emptyset$ be an index set (a function class), let
  $a:T\to\mathbb R^{n\times q}$ be bounded ($a_{t,i,j}$ is the $j$-th coordinate of the
  $t$-th function at the $i$-th sample point), $L\ge0$, and let
  $\varphi_1,\dots,\varphi_n:T\to\mathbb R$ be uniformly bounded with
  \[
    |\varphi_i(s)-\varphi_i(t)|\le L\Bigl(\sum_{j=1}^q(a_{s,i,j}-a_{t,i,j})^2\Bigr)^{1/2}
    \qquad(1\le i\le n,\ s,t\in T).
  \]
  Then, for independent Rademacher variables $\varepsilon_i$ and $\sigma_{i,j}$,
  \[
    \mathbb E_\varepsilon\sup_{t\in T}\sum_{i=1}^n\varepsilon_i\varphi_i(t)
    \le\sqrt3\,L\,\mathbb E_\sigma\sup_{t\in T}\sum_{i=1}^n\sum_{j=1}^q\sigma_{i,j}a_{t,i,j}.
  \]
  \emph{Formalization.} The expectations are the averages over the $2^n$ and the $2^{nq}$
  sign patterns. Maurer's constant is $\sqrt2$; $\sqrt3$ comes from the elementary lower
  Khintchine inequality (\texttt{lem:tm-khintchine-lower}). The boundedness of the
  $\varphi_i$ follows from the other hypotheses
  (\texttt{lem:tf-vector-contraction-bounded}). -/)]
theorem vector_contraction {ι : Type*} [Nonempty ι] {n q : ℕ}
    (a : ι → Fin n → Fin q → ℝ) (φ : Fin n → ι → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ i s t, |φ i s - φ i t| ≤ L * √(∑ j, (a s i j - a t i j) ^ 2))
    (ha : ∃ B, ∀ t i j, |a t i j| ≤ B) (hφb : ∃ B, ∀ i t, |φ i t| ≤ B) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, ⨆ t, ∑ i, (if ε i then (1 : ℝ) else -1) * φ i t ≤
      √3 * L * (((2 : ℝ) ^ (n * q))⁻¹ * ∑ σ : Fin n → Fin q → Bool,
        ⨆ t, ∑ i, ∑ j, (if σ i j then (1 : ℝ) else -1) * a t i j) := by
  /-- Step 1. Apply the inequality with an offset (\texttt{lem:tf-vector-contraction-offset})
  to $g=0$. -/
  have h := vector_contraction_offset a φ (fun _ => 0) hL hφ ha hφb ⟨0, fun _ => by simp⟩
  simp only [zero_add] at h
  /-- Step 2. Pull the constant $\sqrt3L\ge0$ out of the suprema and of the average. -/
  refine h.trans (le_of_eq ?_)
  have hK : 0 ≤ √3 * L := by positivity
  simp only [← Real.mul_iSup_of_nonneg hK, ← Finset.mul_sum]
  ring
