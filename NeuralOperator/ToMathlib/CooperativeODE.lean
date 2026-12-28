import Mathlib
import Architect

/-!
# Autonomous differential equations on `[0, T]`: existence, uniqueness, comparison

General lemmas (candidates for Mathlib) on an autonomous equation `u' = f (u)` on a compact
interval. Throughout, a solution on `[0, T]` is a function `u : ℝ → E` with
`HasDerivWithinAt u (f (u t)) (Icc 0 T) t` for every `t ∈ Icc 0 T`: the derivative is one-sided
at the two ends, and the values of `u` outside `[0, T]` play no role.

* Derivatives on an interval: `HasDerivWithinAt.Ici_of_Icc` turns a derivative within
  `Icc a b` into a right derivative.
* Existence: `exists_hasDerivWithinAt_of_bounded_lipschitz`, a bounded and globally Lipschitz
  field on a complete normed space has a solution on `[0, T]` for every `T ≥ 0` (one
  application of the Picard-Lindelöf theorem, no continuation step).
* Uniqueness: `eqOn_Icc_of_hasDerivWithinAt_of_locallyLipschitzOn` and
  `eqOn_Icc_of_hasDerivWithinAt_of_locallyLipschitz`, two solutions of the equation with a
  locally Lipschitz field that start at the same point agree on `[0, T]`.
* Time shift, restriction, concatenation: `hasDerivWithinAt_Icc_comp_const_add`,
  `hasDerivWithinAt_Icc_of_le`, `hasDerivWithinAt_Icc_concat`.
* Positivity for cooperative systems of linear differential inequalities:
  `nonneg_of_deriv_add_ge` (right derivatives), `nonneg_of_hasDerivWithinAt_Icc_add_ge`
  (derivatives within `Icc 0 T`), and the comparison form
  `le_of_hasDerivWithinAt_Icc_sub_add_ge`. If every coordinate of `w : ℝ → ι → ℝ` satisfies
  `w_i' + C w_i ≥ -K ‖w⁻‖` then nonnegative initial values stay nonnegative. This replaces
  the Kamke comparison theorem for quasi-monotone systems, which Mathlib does not have. The
  coupling terms are bounded from below with `neg_norm_negPart_le_apply`: `w i ≥ -‖w⁻‖`.
* Clamping to a box of `ι → ℝ`: `boxClamp lo hi` is the coordinatewise clamp to `[lo, hi]`; it
  is `1`-Lipschitz in the sup norm, maps into the box and fixes it
  (`lipschitzWith_boxClamp`, `boxClamp_mem_Icc`, `boxClamp_of_mem`). A field that is bounded
  and Lipschitz on the box becomes bounded and Lipschitz everywhere after composition with
  the clamp, and is not changed on the box (`norm_comp_boxClamp_le`,
  `LipschitzOnWith.comp_boxClamp`, `eqOn_comp_boxClamp`), so that the clamped equation has
  global solutions (`exists_hasDerivWithinAt_comp_boxClamp`; the bound on the box is
  automatic for a Lipschitz field, the box being compact).

Together these give global existence for a field that is only locally Lipschitz but has an
invariant box: solve the clamped equation, show with the positivity lemma that the solution
stays in the box, and remove the clamp.
-/

open Set Filter Topology
open scoped NNReal

/-! ### Derivatives within an interval -/

section Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A derivative within `Icc a b` at a point of `Ico a b` is a right derivative. -/
@[blueprint "lem:tm-ode-ici-of-icc"
  (statement := /-- Let $u:\mathbb R\to E$ take values in a real normed space, let $a\le t<b$
  and let $u$ have the derivative $u'$ at $t$ within $[a,b]$. Then $u$ has the right
  derivative $u'$ at $t$ (the derivative within $[t,\infty)$). -/)]
theorem HasDerivWithinAt.Ici_of_Icc {u : ℝ → E} {u' : E} {a b t : ℝ}
    (h : HasDerivWithinAt u u' (Icc a b) t) (ht : t ∈ Ico a b) :
    HasDerivWithinAt u u' (Ici t) t :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

end Interval

/-! ### Existence for a bounded Lipschitz field -/

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global existence on `[0, T]` for a bounded, globally Lipschitz autonomous field on a
complete normed space. -/
@[blueprint "lem:tm-ode-exists-bounded-lipschitz"
  (statement := /-- Let $E$ be a real Banach space and let $f:E\to E$ satisfy
  $\|f(x)\|\le L$ for all $x$ and be $K$-Lipschitz. For every $x_0\in E$ and every $T\ge0$
  there is $\alpha:\mathbb R\to E$ with $\alpha(0)=x_0$ and
  \[
   \alpha'(t)=f(\alpha(t))\qquad(t\in[0,T]),
  \]
  the derivative being taken within $[0,T]$. -/)]
theorem exists_hasDerivWithinAt_of_bounded_lipschitz [CompleteSpace E] {f : E → E} {L K : ℝ≥0}
    (hb : ∀ x, ‖f x‖ ≤ L) (hl : LipschitzWith K f) (x₀ : E) {T : ℝ} (hT : 0 ≤ T) :
    ∃ α : ℝ → E, α 0 = x₀ ∧ ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt α (f (α t)) (Icc 0 T) t := by
  /-- The time-independent field $f$ is bounded by $L$ and $K$-Lipschitz everywhere, in
  particular on the closed ball of radius $LT$ about $x_0$, which a curve of speed at most $L$
  started at $x_0$ cannot leave before the time $T$. These are the hypotheses of the
  Picard--Lindel\"of theorem on $[0,T]$ with initial time $0$, which gives the solution. -/
  have h : IsPicardLindelof (fun _ : ℝ => f) (tmin := 0) (tmax := T) ⟨0, le_rfl, hT⟩ x₀
      (L * ⟨T, hT⟩) 0 L K :=
    IsPicardLindelof.of_time_independent (fun x _ => hb x) hl.lipschitzOnWith
      (by
        simp only [sub_zero, sub_self, max_eq_left hT, NNReal.coe_zero]
        exact le_rfl)
  simpa using h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

end Existence

/-! ### Uniqueness for a locally Lipschitz field -/

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniqueness on `[0, T]` for an autonomous field that is locally Lipschitz on a set `s`,
among the solutions with values in `s`. -/
@[blueprint "lem:tm-ode-unique-on"
  (statement := /-- Let $E$ be a real normed space, $s\subseteq E$, and let $f:E\to E$ be
  locally Lipschitz on $s$. Let $u,v:\mathbb R\to E$ satisfy $u'(t)=f(u(t))$ and
  $v'(t)=f(v(t))$ for $t\in[0,T]$ (derivatives within $[0,T]$), $u(t),v(t)\in s$ for
  $t\in[0,T]$, and $u(0)=v(0)$. Then $u=v$ on $[0,T]$. -/)]
theorem eqOn_Icc_of_hasDerivWithinAt_of_locallyLipschitzOn {f : E → E} {s : Set E}
    (hf : LocallyLipschitzOn s f) {u v : ℝ → E} {T : ℝ}
    (hu : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt u (f (u t)) (Icc 0 T) t)
    (hus : ∀ t ∈ Icc (0 : ℝ) T, u t ∈ s)
    (hv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt v (f (v t)) (Icc 0 T) t)
    (hvs : ∀ t ∈ Icc (0 : ℝ) T, v t ∈ s) (h0 : u 0 = v 0) : EqOn u v (Icc 0 T) := by
  /-- Step 1. Both $u$ and $v$ are continuous on $[0,T]$, so
  $k=u([0,T])\cup v([0,T])$ is a compact subset of $s$. -/
  have huc : ContinuousOn u (Icc 0 T) := HasDerivWithinAt.continuousOn hu
  have hvc : ContinuousOn v (Icc 0 T) := HasDerivWithinAt.continuousOn hv
  have hk : IsCompact (u '' Icc 0 T ∪ v '' Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn huc).union (isCompact_Icc.image_of_continuousOn hvc)
  have hks : u '' Icc 0 T ∪ v '' Icc 0 T ⊆ s :=
    union_subset (image_subset_iff.2 hus) (image_subset_iff.2 hvs)
  /-- Step 2. A locally Lipschitz function is Lipschitz on a compact set: $f$ is
  $K$-Lipschitz on $k$ for some $K$. -/
  obtain ⟨K, hK⟩ := (hf.mono hks).exists_lipschitzOnWith_of_compact hk
  /-- Step 3. Both solutions stay in $k$ and have right derivatives on $[0,T)$, so the
  uniqueness theorem for a field that is Lipschitz on a set (Gr\"onwall's inequality) applies. -/
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => f)
    (s := fun _ => u '' Icc 0 T ∪ v '' Icc 0 T) (fun _ _ => hK) huc
    (fun t ht => (hu t (Ico_subset_Icc_self ht)).Ici_of_Icc ht)
    (fun t ht => Or.inl (mem_image_of_mem u (Ico_subset_Icc_self ht))) hvc
    (fun t ht => (hv t (Ico_subset_Icc_self ht)).Ici_of_Icc ht)
    (fun t ht => Or.inr (mem_image_of_mem v (Ico_subset_Icc_self ht))) h0

/-- Uniqueness on `[0, T]` for a locally Lipschitz autonomous field. -/
@[blueprint "lem:tm-ode-unique"
  (statement := /-- Let $E$ be a real normed space and let $f:E\to E$ be locally Lipschitz.
  Let $u,v:\mathbb R\to E$ satisfy $u'(t)=f(u(t))$ and $v'(t)=f(v(t))$ for $t\in[0,T]$
  (derivatives within $[0,T]$) and $u(0)=v(0)$. Then $u=v$ on $[0,T]$. -/)]
theorem eqOn_Icc_of_hasDerivWithinAt_of_locallyLipschitz {f : E → E} (hf : LocallyLipschitz f)
    {u v : ℝ → E} {T : ℝ}
    (hu : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt u (f (u t)) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt v (f (v t)) (Icc 0 T) t)
    (h0 : u 0 = v 0) : EqOn u v (Icc 0 T) := by
  /-- The case $s=E$ of \texttt{lem:tm-ode-unique-on}. -/
  exact eqOn_Icc_of_hasDerivWithinAt_of_locallyLipschitzOn (s := univ) hf.locallyLipschitzOn hu
    (fun _ _ => mem_univ _) hv (fun _ _ => mem_univ _) h0

end Uniqueness

/-! ### Time shift, restriction and concatenation of solutions -/

section Shift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time shift: if `u` solves the autonomous equation on `[0, s + t]` then `r ↦ u (s + r)`
solves it on `[0, t]`. -/
@[blueprint "lem:tm-ode-shift"
  (statement := /-- Let $E$ be a real normed space, $f:E\to E$, $s\ge0$, and let
  $u:\mathbb R\to E$ satisfy $u'(r)=f(u(r))$ for $r\in[0,s+t]$ (derivatives within
  $[0,s+t]$). Then $\tilde u(r)=u(s+r)$ satisfies $\tilde u'(r)=f(\tilde u(r))$ for
  $r\in[0,t]$ (derivatives within $[0,t]$). -/)]
theorem hasDerivWithinAt_Icc_comp_const_add {f : E → E} {u : ℝ → E} {s t : ℝ} (hs : 0 ≤ s)
    (hu : ∀ r ∈ Icc (0 : ℝ) (s + t), HasDerivWithinAt u (f (u r)) (Icc 0 (s + t)) r) :
    ∀ r ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt (fun r => u (s + r)) (f (u (s + r))) (Icc 0 t) r := by
  intro r hr
  /-- The translation $r\mapsto s+r$ maps $[0,t]$ into $[0,s+t]$ and has derivative $1$; apply
  the chain rule at $s+r\in[0,s+t]$. -/
  have h1 : HasDerivWithinAt u (f (u (s + r))) (Icc 0 (s + t)) (s + r) :=
    hu (s + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h2 : HasDerivWithinAt (fun r : ℝ => s + r) 1 (Icc 0 t) r :=
    ((hasDerivAt_id r).const_add s).hasDerivWithinAt
  have hm : MapsTo (fun r : ℝ => s + r) (Icc 0 t) (Icc 0 (s + t)) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h3 := HasDerivWithinAt.scomp (h := fun r : ℝ => s + r) r h1 h2 hm
  simpa [Function.comp_def] using h3

/-- Restriction: a solution on `[0, T]` is a solution on `[0, T']` for `T' ≤ T`. -/
@[blueprint "lem:tm-ode-restrict"
  (statement := /-- Let $E$ be a real normed space, $f:E\to E$, $T'\le T$, and let
  $u:\mathbb R\to E$ satisfy $u'(t)=f(u(t))$ for $t\in[0,T]$ (derivatives within $[0,T]$).
  Then $u'(t)=f(u(t))$ for $t\in[0,T']$ (derivatives within $[0,T']$). -/)]
theorem hasDerivWithinAt_Icc_of_le {f : E → E} {u : ℝ → E} {T T' : ℝ} (hT : T' ≤ T)
    (hu : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt u (f (u t)) (Icc 0 T) t) :
    ∀ t ∈ Icc (0 : ℝ) T', HasDerivWithinAt u (f (u t)) (Icc 0 T') t :=
  fun t ht => (hu t ⟨ht.1, ht.2.trans hT⟩).mono (Icc_subset_Icc_right hT)

/-- Concatenation: a solution `u` on `[0, s]` followed by a solution `v` on `[0, t]` that
starts at `u s` is a solution on `[0, s + t]`. -/
@[blueprint "lem:tm-ode-concat"
  (statement := /-- Let $E$ be a real normed space, $f:E\to E$, and let
  $u,v:\mathbb R\to E$ satisfy $u'(r)=f(u(r))$ for $r\in[0,s]$ (derivatives within $[0,s]$),
  $v'(r)=f(v(r))$ for $r\in[0,t]$ (derivatives within $[0,t]$) and $v(0)=u(s)$. Then
  \[
   w(r)=\begin{cases}u(r)&r\le s,\\ v(r-s)&r>s\end{cases}
  \]
  satisfies $w'(r)=f(w(r))$ for $r\in[0,s+t]$ (derivatives within $[0,s+t]$). -/)]
theorem hasDerivWithinAt_Icc_concat {f : E → E} {u v : ℝ → E} {s t : ℝ}
    (hu : ∀ r ∈ Icc (0 : ℝ) s, HasDerivWithinAt u (f (u r)) (Icc 0 s) r)
    (hv : ∀ r ∈ Icc (0 : ℝ) t, HasDerivWithinAt v (f (v r)) (Icc 0 t) r) (huv : v 0 = u s) :
    ∀ r ∈ Icc (0 : ℝ) (s + t),
      HasDerivWithinAt (fun r => if r ≤ s then u r else v (r - s))
        (f (if r ≤ s then u r else v (r - s))) (Icc 0 (s + t)) r := by
  intro r hr
  set w : ℝ → E := fun r => if r ≤ s then u r else v (r - s)
  /-- Step 1. The concatenation $w$ equals $u$ on $[0,s]$ and $r\mapsto v(r-s)$ on
  $[s,s+t]$ (at $r=s$ because $v(0)=u(s)$), and $[0,s+t]\subseteq[0,s]\cup[s,s+t]$. It is
  therefore enough to show that $w$ has the derivative $f(w(r))$ at $r$ within each of the
  two intervals. -/
  have hwu : ∀ x ∈ Icc (0 : ℝ) s, w x = u x := fun x hx => ite_eq_left hx.2
  have hwv : ∀ x ∈ Icc s (s + t), w x = v (x - s) := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · rw [← h, sub_self, huv]
      exact ite_eq_left le_rfl
    · exact ite_eq_right (not_le.2 h)
  have hsub : Icc (0 : ℝ) (s + t) ⊆ Icc 0 s ∪ Icc s (s + t) := fun x hx => by
    rcases le_total x s with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2⟩
  refine HasDerivWithinAt.mono (HasDerivWithinAt.union ?_ ?_) hsub
  · /-- Step 2. Within $[0,s]$: if $r\le s$ this is the equation of $u$; if $r>s$ then $r$
    is not in the closure of $[0,s]$ and there is nothing to prove. -/
    rcases le_or_gt r s with hrs | hrs
    · have hr' : r ∈ Icc (0 : ℝ) s := ⟨hr.1, hrs⟩
      change HasDerivWithinAt w (f (w r)) (Icc 0 s) r
      rw [hwu r hr']
      exact (hu r hr').congr hwu (hwu r hr')
    · refine hasDerivWithinAt_iff_hasFDerivWithinAt.2 (HasFDerivWithinAt.of_notMem_closure ?_)
      rw [isClosed_Icc.closure_eq]
      exact fun h => absurd h.2 (not_le.2 hrs)
  · /-- Step 3. Within $[s,s+t]$: if $r\ge s$ this is the equation of $v$ at $r-s\in[0,t]$
    and the chain rule for the translation $r\mapsto r-s$; if $r<s$ then $r$ is not in the
    closure of $[s,s+t]$. -/
    rcases le_or_gt s r with hrs | hrs
    · have hr' : r ∈ Icc s (s + t) := ⟨hrs, hr.2⟩
      have h1 : HasDerivWithinAt v (f (v (r - s))) (Icc 0 t) (r - s) :=
        hv (r - s) ⟨by linarith, by linarith [hr.2]⟩
      have h2 : HasDerivWithinAt (fun r : ℝ => r - s) 1 (Icc s (s + t)) r :=
        ((hasDerivAt_id r).sub_const s).hasDerivWithinAt
      have hm : MapsTo (fun r : ℝ => r - s) (Icc s (s + t)) (Icc 0 t) :=
        fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h3 := HasDerivWithinAt.scomp (h := fun r : ℝ => r - s) r h1 h2 hm
      have h4 : HasDerivWithinAt (fun r => v (r - s)) (f (v (r - s))) (Icc s (s + t)) r := by
        simpa [Function.comp_def] using h3
      change HasDerivWithinAt w (f (w r)) (Icc s (s + t)) r
      rw [hwv r hr']
      exact h4.congr hwv (hwv r hr')
    · refine hasDerivWithinAt_iff_hasFDerivWithinAt.2 (HasFDerivWithinAt.of_notMem_closure ?_)
      rw [isClosed_Icc.closure_eq]
      exact fun h => absurd h.1 (not_le.2 hrs)

end Shift

/-! ### Positivity and comparison for cooperative systems -/

section Positivity

variable {ι : Type*} [Fintype ι]

/-- Every coordinate of `w : ι → ℝ` is at least `-‖w⁻‖`, the sup norm of the negative part.
This is how the coupling terms of a cooperative system are bounded from below. -/
@[blueprint "lem:tm-ode-neg-norm-negpart-le"
  (statement := /-- Let $\iota$ be a finite set and $w\in\mathbb R^\iota$, with the
  coordinatewise negative part $w^-=\max(-w,0)$ and the maximum norm. Then
  $w_i\ge-\|w^-\|$ for every $i\in\iota$. -/)]
theorem neg_norm_negPart_le_apply (w : ι → ℝ) (i : ι) : -‖w⁻‖ ≤ w i := by
  have h1 : ‖(w⁻) i‖ ≤ ‖w⁻‖ := norm_le_pi_norm (w⁻) i
  rw [Pi.negPart_apply, Real.norm_eq_abs, abs_of_nonneg (negPart_nonneg _)] at h1
  have h2 : -(w i) ≤ (w i)⁻ := neg_le_negPart (w i)
  linarith

/-- Positivity for a system of linear differential inequalities with cooperative coupling: if
every coordinate of `w` satisfies `w_i' + C w_i ≥ -K ‖w⁻‖` on `[0, T)` (right derivatives)
and `w 0 ≥ 0`, then `w ≥ 0` on `[0, T]`. -/
@[blueprint "lem:tm-ode-nonneg"
  (statement := /-- Let $\iota$ be a finite set, $C\in\mathbb R$, $K\ge0$, and let
  $w:\mathbb R\to\mathbb R^\iota$ be continuous on $[0,T]$ with a right derivative $w'(t)$
  at every $t\in[0,T)$. Write $w^-=\max(-w,0)$ for the coordinatewise negative part and
  $\|\cdot\|$ for the maximum norm. If
  \[
   w_i'(t)+C\,w_i(t)\ge-K\,\|w(t)^-\|\qquad(t\in[0,T),\ i\in\iota)
  \]
  and $w(0)\ge0$ coordinatewise, then $w(t)\ge0$ coordinatewise for all $t\in[0,T]$. -/)]
theorem nonneg_of_deriv_add_ge {w w' : ℝ → ι → ℝ} {T C K : ℝ}
    (hw : ContinuousOn w (Icc 0 T))
    (hw' : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt w (w' t) (Ici t) t)
    (hK : 0 ≤ K)
    (hineq : ∀ t ∈ Ico (0 : ℝ) T, ∀ i, -(K * ‖(w t)⁻‖) ≤ w' t i + C * w t i)
    (h0 : 0 ≤ w 0) : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ w t := by
  intro t ht
  have hT : (0 : ℝ) ≤ T := ht.1.trans ht.2
  /-- Step 1. Put $G(s)=e^{Cs}\|w(s)^-\|\ge0$, a continuous function on $[0,T]$, extend it
  to a continuous function $\tilde G\ge0$ on $\mathbb R$ (constant outside $[0,T]$) and let
  $\psi(s)=\int_0^s\tilde G(r)\,dr$. Then $\psi'=\tilde G$, $\psi(0)=0$ and $\psi\ge0$ on
  $[0,\infty)$. -/
  set G : ℝ → ℝ := fun s => Real.exp (C * s) * ‖(w s)⁻‖ with hG
  have hGc : ContinuousOn G (Icc 0 T) := by
    have h1 : ContinuousOn (fun s => (w s)⁻) (Icc 0 T) := by
      have : (fun s => (w s)⁻) = fun s => -(w s) ⊔ 0 := by
        funext s; exact negPart_def _
      rw [this]
      exact (hw.neg).sup continuousOn_const
    exact (Continuous.continuousOn (by fun_prop)).mul h1.norm
  have hG0 : ∀ s, 0 ≤ G s := fun s => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  set Gt : ℝ → ℝ := IccExtend hT (fun s : Icc (0 : ℝ) T => G s) with hGt
  have hGtc : Continuous Gt := (continuousOn_iff_continuous_domRestrict.1 hGc).Icc_extend'
  have hGt_eq : ∀ s ∈ Icc (0 : ℝ) T, Gt s = G s := fun s hs => by
    rw [hGt, IccExtend_of_mem _ _ hs]
  have hGt0 : ∀ s, 0 ≤ Gt s := fun s => by
    rw [hGt, IccExtend_apply]; exact hG0 _
  set psi : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, Gt r with hpsi
  have hpsid : ∀ s, HasDerivAt psi (Gt s) s := fun s =>
    (hGtc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hpsi0 : psi 0 = 0 := by simp [hpsi]
  have hpsinn : ∀ s, 0 ≤ s → 0 ≤ psi s := fun s hs =>
    intervalIntegral.integral_nonneg hs fun r _ => hGt0 r
  /-- Step 2. For every coordinate $i$, $-e^{Cs}w_i(s)\le K\psi(s)$ on $[0,T]$. Indeed both
  sides are continuous, the inequality holds at $s=0$ because $w_i(0)\ge0=\psi(0)$, and the
  right derivative of the left-hand side is
  $-e^{Cs}\big(w_i'(s)+Cw_i(s)\big)\le Ke^{Cs}\|w(s)^-\|=K\psi'(s)$ on $[0,T)$; a function
  whose right derivative is bounded by the derivative of a bound stays below the bound. -/
  have hcoord : ∀ i, ∀ s ∈ Icc (0 : ℝ) T, -(Real.exp (C * s) * w s i) ≤ K * psi s := by
    intro i
    have hwi : ContinuousOn (fun s => w s i) (Icc 0 T) :=
      (continuous_apply i).comp_continuousOn hw
    refine image_le_of_deriv_right_le_deriv_boundary
      (f := fun s => -(Real.exp (C * s) * w s i))
      (f' := fun s => -(Real.exp (C * s) * C * w s i + Real.exp (C * s) * w' s i))
      (B := fun s => K * psi s) (B' := fun s => K * Gt s) ?_ ?_ ?_ ?_ ?_ ?_
    · exact ((Continuous.continuousOn (by fun_prop)).mul hwi).neg
    · intro s hs
      have h1 : HasDerivWithinAt (fun s => w s i) (w' s i) (Ici s) s :=
        hasDerivWithinAt_pi.1 (hw' s hs) i
      have h2 : HasDerivWithinAt (fun s => Real.exp (C * s)) (Real.exp (C * s) * C) (Ici s) s := by
        have := ((hasDerivAt_id s).const_mul C).exp
        simpa using this.hasDerivWithinAt
      exact (h2.mul h1).neg
    · simpa [hpsi0] using h0 i
    · exact (continuous_const.mul
        (continuous_iff_continuousAt.2 fun s => (hpsid s).continuousAt)).continuousOn
    · intro s _
      exact ((hpsid s).const_mul K).hasDerivWithinAt
    · intro s hs
      have h1 := hineq s hs i
      have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.le⟩
      rw [hGt_eq s hs']
      have he := (Real.exp_pos (C * s)).le
      have : Real.exp (C * s) * -(K * ‖(w s)⁻‖) ≤ Real.exp (C * s) * (w' s i + C * w s i) :=
        mul_le_mul_of_nonneg_left h1 he
      simp only [hG]
      nlinarith
  /-- Step 3. Taking the maximum over $i$ of the negative parts (and using $K\psi\ge0$) gives
  $G(s)=e^{Cs}\|w(s)^-\|\le K\psi(s)$ on $[0,T]$, that is $0\le\psi'\le K\psi$. -/
  have hGle : ∀ s ∈ Icc (0 : ℝ) T, G s ≤ K * psi s := by
    intro s hs
    have hKpsi : 0 ≤ K * psi s := mul_nonneg hK (hpsinn s hs.1)
    have he := Real.exp_pos (C * s)
    have hnorm : ‖(w s)⁻‖ ≤ K * psi s / Real.exp (C * s) := by
      rw [pi_norm_le_iff_of_nonneg (div_nonneg hKpsi he.le)]
      intro i
      rw [Pi.negPart_apply, Real.norm_eq_abs, abs_of_nonneg (negPart_nonneg _), le_div_iff₀ he,
        negPart_def]
      rcases le_total (-(w s i)) 0 with h | h
      · rw [sup_eq_right.2 h]; simpa using hKpsi
      · rw [sup_eq_left.2 h]
        have := hcoord i s hs
        linarith
    calc G s = Real.exp (C * s) * ‖(w s)⁻‖ := rfl
      _ ≤ Real.exp (C * s) * (K * psi s / Real.exp (C * s)) :=
        mul_le_mul_of_nonneg_left hnorm he.le
      _ = K * psi s := by field_simp
  /-- Step 4. Gr\"onwall's inequality with $\psi(0)=0$ and $|\psi'|\le K|\psi|$ gives $\psi=0$
  on $[0,T]$. -/
  have hpsizero : ∀ s ∈ Icc (0 : ℝ) T, psi s = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := Gt) (K := K)
      (continuous_iff_continuousAt.2 fun s => (hpsid s).continuousAt).continuousOn
      (fun s _ => (hpsid s).hasDerivWithinAt) hpsi0 fun s hs => ?_
    have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.le⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hGt0 s),
      abs_of_nonneg (hpsinn s hs.1), hGt_eq s hs']
    exact hGle s hs'
  /-- Step 5. Hence $e^{Ct}\|w(t)^-\|\le K\psi(t)=0$, so $w(t)^-=0$, that is $w(t)\ge0$. -/
  have hGz : G t ≤ 0 := by simpa [hpsizero t ht] using hGle t ht
  have hnz : ‖(w t)⁻‖ = 0 := by
    have he := Real.exp_pos (C * t)
    have : Real.exp (C * t) * ‖(w t)⁻‖ ≤ 0 := hGz
    nlinarith [norm_nonneg ((w t)⁻)]
  have : (w t)⁻ = 0 := norm_eq_zero.1 hnz
  exact negPart_eq_zero.1 this

/-- The positivity lemma for a function with a derivative within `Icc 0 T` at every point of
`Icc 0 T` (the form in which solutions of differential equations on `[0, T]` are given). -/
@[blueprint "lem:tm-ode-nonneg-icc"
  (statement := /-- Let $\iota$ be a finite set, $C\in\mathbb R$, $K\ge0$, and let
  $w:\mathbb R\to\mathbb R^\iota$ have the derivative $w'(t)$ within $[0,T]$ at every
  $t\in[0,T]$. If
  \[
   w_i'(t)+C\,w_i(t)\ge-K\,\|w(t)^-\|\qquad(t\in[0,T],\ i\in\iota)
  \]
  (maximum norm of the coordinatewise negative part) and $w(0)\ge0$ coordinatewise, then
  $w(t)\ge0$ coordinatewise for all $t\in[0,T]$. -/)]
theorem nonneg_of_hasDerivWithinAt_Icc_add_ge {w w' : ℝ → ι → ℝ} {T C K : ℝ}
    (hw : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt w (w' t) (Icc 0 T) t) (hK : 0 ≤ K)
    (hineq : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, -(K * ‖(w t)⁻‖) ≤ w' t i + C * w t i)
    (h0 : 0 ≤ w 0) : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ w t := by
  /-- A function with derivatives within $[0,T]$ at all points of $[0,T]$ is continuous on
  $[0,T]$ and has right derivatives on $[0,T)$ (\texttt{lem:tm-ode-ici-of-icc}); apply
  \texttt{lem:tm-ode-nonneg}. -/
  exact nonneg_of_deriv_add_ge (HasDerivWithinAt.continuousOn hw)
    (fun t ht => (hw t (Ico_subset_Icc_self ht)).Ici_of_Icc ht) hK
    (fun t ht => hineq t (Ico_subset_Icc_self ht)) h0

/-- Comparison for cooperative systems: if the difference `v - u` satisfies the differential
inequality of the positivity lemma and `u 0 ≤ v 0`, then `u ≤ v` on `[0, T]`. -/
@[blueprint "lem:tm-ode-le"
  (statement := /-- Let $\iota$ be a finite set, $C\in\mathbb R$, $K\ge0$, and let
  $u,v:\mathbb R\to\mathbb R^\iota$ have the derivatives $u'(t)$, $v'(t)$ within $[0,T]$ at
  every $t\in[0,T]$. If
  \[
   v_i'(t)-u_i'(t)+C\,\big(v_i(t)-u_i(t)\big)\ge-K\,\|(v(t)-u(t))^-\|
   \qquad(t\in[0,T],\ i\in\iota)
  \]
  (maximum norm of the coordinatewise negative part) and $u(0)\le v(0)$ coordinatewise, then
  $u(t)\le v(t)$ coordinatewise for all $t\in[0,T]$. -/)]
theorem le_of_hasDerivWithinAt_Icc_sub_add_ge {u v u' v' : ℝ → ι → ℝ} {T C K : ℝ}
    (hu : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt u (u' t) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt v (v' t) (Icc 0 T) t) (hK : 0 ≤ K)
    (hineq : ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      -(K * ‖(v t - u t)⁻‖) ≤ v' t i - u' t i + C * (v t i - u t i))
    (h0 : u 0 ≤ v 0) : ∀ t ∈ Icc (0 : ℝ) T, u t ≤ v t := by
  intro t ht
  /-- Apply \texttt{lem:tm-ode-nonneg-icc} to $w=v-u$, whose derivative is $v'-u'$. -/
  have h := nonneg_of_hasDerivWithinAt_Icc_add_ge (w := fun t => v t - u t)
    (w' := fun t => v' t - u' t) (fun t ht => (hv t ht).sub (hu t ht)) hK
    (fun t ht i => hineq t ht i) (sub_nonneg.2 h0) t ht
  exact sub_nonneg.1 h

end Positivity

/-! ### Clamping to a box -/

section Clamp

variable {ι : Type*}

/-- The coordinatewise clamp of `u : ι → ℝ` to the interval `[lo, hi]`. -/
@[blueprint "def:tm-ode-box-clamp"
  (statement := /-- For real numbers $a,b$ and $u\in\mathbb R^\iota$ the
  \emph{coordinatewise clamp} of $u$ to $[a,b]$ is
  \[
   \operatorname{clamp}_{[a,b]}u=\big(\max\{a,\min\{b,u_i\}\}\big)_{i\in\iota}.
  \]
  -/)]
def boxClamp (lo hi : ℝ) (u : ι → ℝ) : ι → ℝ := fun i => max lo (min hi (u i))

/-- The coordinates of the clamp. -/
@[blueprint "lem:tm-ode-box-clamp-apply"
  (statement := /-- The $i$-th coordinate of $\operatorname{clamp}_{[a,b]}u$ is
  $\max\{a,\min\{b,u_i\}\}$. -/)]
theorem boxClamp_apply (lo hi : ℝ) (u : ι → ℝ) (i : ι) :
    boxClamp lo hi u i = max lo (min hi (u i)) := rfl

/-- The clamp maps into the box `[lo, hi]^ι`. -/
@[blueprint "lem:tm-ode-box-clamp-mem"
  (statement := /-- If $a\le b$ then $\operatorname{clamp}_{[a,b]}u$ lies in the box
  $[a,b]^\iota$ for every $u\in\mathbb R^\iota$. -/)]
theorem boxClamp_mem_Icc {lo hi : ℝ} (h : lo ≤ hi) (u : ι → ℝ) :
    boxClamp lo hi u ∈ Icc (fun _ : ι => lo) (fun _ => hi) :=
  ⟨fun _ => le_max_left _ _, fun _ => max_le h (min_le_left _ _)⟩

/-- The clamp is the identity on the box `[lo, hi]^ι`. -/
@[blueprint "lem:tm-ode-box-clamp-of-mem"
  (statement := /-- If $u\in[a,b]^\iota$ then $\operatorname{clamp}_{[a,b]}u=u$. -/)]
theorem boxClamp_of_mem {lo hi : ℝ} {u : ι → ℝ}
    (hu : u ∈ Icc (fun _ : ι => lo) (fun _ => hi)) : boxClamp lo hi u = u := by
  funext i
  rw [boxClamp_apply, min_eq_right (hu.2 i), max_eq_right (hu.1 i)]

/-- A function bounded by `L` on the box is bounded by `L` everywhere after composition with
the clamp. -/
@[blueprint "lem:tm-ode-comp-box-clamp-bound"
  (statement := /-- Let $a\le b$ and let $G$ be a map from $\mathbb R^\iota$ to a normed
  space with $\|G(u)\|\le L$ for all $u\in[a,b]^\iota$. Then
  $\|G(\operatorname{clamp}_{[a,b]}u)\|\le L$ for all $u\in\mathbb R^\iota$. -/)]
theorem norm_comp_boxClamp_le {E : Type*} [Norm E] {G : (ι → ℝ) → E} {L lo hi : ℝ}
    (h : lo ≤ hi) (hG : ∀ u ∈ Icc (fun _ : ι => lo) (fun _ => hi), ‖G u‖ ≤ L) (u : ι → ℝ) :
    ‖G (boxClamp lo hi u)‖ ≤ L :=
  hG _ (boxClamp_mem_Icc h u)

/-- Composition with the clamp does not change a function on the box. -/
@[blueprint "lem:tm-ode-comp-box-clamp-eq"
  (statement := /-- For every map $G$ defined on $\mathbb R^\iota$ and all real $a,b$,
  $G(\operatorname{clamp}_{[a,b]}u)=G(u)$ for all $u\in[a,b]^\iota$. -/)]
theorem eqOn_comp_boxClamp {E : Type*} (G : (ι → ℝ) → E) (lo hi : ℝ) :
    EqOn (G ∘ boxClamp lo hi) G (Icc (fun _ : ι => lo) (fun _ => hi)) :=
  fun _ hu => congrArg G (boxClamp_of_mem hu)

variable [Fintype ι]

/-- The clamp is `1`-Lipschitz in the sup norm. -/
@[blueprint "lem:tm-ode-box-clamp-lipschitz"
  (statement := /-- For a finite set $\iota$ and real numbers $a,b$ the coordinatewise
  clamp $\operatorname{clamp}_{[a,b]}$ is $1$-Lipschitz on $\mathbb R^\iota$ with the maximum
  norm. -/)]
theorem lipschitzWith_boxClamp (lo hi : ℝ) : LipschitzWith 1 (boxClamp (ι := ι) lo hi) := by
  /-- The scalar map $x\mapsto\max\{a,\min\{b,x\}\}$ is $1$-Lipschitz, and the distance of
  $\mathbb R^\iota$ is the maximum of the distances of the coordinates. -/
  have h1 : LipschitzWith 1 fun x : ℝ => max lo (min hi x) :=
    (LipschitzWith.id.const_min hi).const_max lo
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  have h2 := h1.dist_le_mul (u i) (v i)
  rw [NNReal.coe_one, one_mul] at h2
  exact h2.trans (dist_le_pi_dist u v i)

/-- A function that is `K`-Lipschitz on the box is `K`-Lipschitz everywhere after composition
with the clamp. -/
@[blueprint "lem:tm-ode-comp-box-clamp-lipschitz"
  (statement := /-- Let $\iota$ be a finite set, $a\le b$, and let $G$ be a map from
  $\mathbb R^\iota$ (maximum norm) to a metric space that is $K$-Lipschitz on the box
  $[a,b]^\iota$. Then $G\circ\operatorname{clamp}_{[a,b]}$ is $K$-Lipschitz on
  $\mathbb R^\iota$. -/)]
theorem LipschitzOnWith.comp_boxClamp {E : Type*} [PseudoEMetricSpace E] {G : (ι → ℝ) → E}
    {K : ℝ≥0} {lo hi : ℝ} (hG : LipschitzOnWith K G (Icc (fun _ : ι => lo) (fun _ => hi)))
    (h : lo ≤ hi) : LipschitzWith K (G ∘ boxClamp lo hi) := by
  /-- The clamp maps into the box (\texttt{lem:tm-ode-box-clamp-mem}), where $G$ is
  $K$-Lipschitz, and is $1$-Lipschitz (\texttt{lem:tm-ode-box-clamp-lipschitz}). -/
  intro u v
  calc edist (G (boxClamp lo hi u)) (G (boxClamp lo hi v))
      ≤ K * edist (boxClamp lo hi u) (boxClamp lo hi v) :=
        hG (boxClamp_mem_Icc h u) (boxClamp_mem_Icc h v)
    _ ≤ K * edist u v := by
        gcongr
        simpa using lipschitzWith_boxClamp lo hi u v

/-- Global existence for the clamped equation: if `G` is Lipschitz on the box `[lo, hi]^ι`,
the equation `α' = G (boxClamp lo hi α)` has a solution on `[0, T]` for every initial value.
A solution that stays in the box solves `α' = G α` (`boxClamp_of_mem`). -/
@[blueprint "lem:tm-ode-exists-clamped"
  (statement := /-- Let $\iota$ be a finite set, $a\le b$, and let
  $G:\mathbb R^\iota\to\mathbb R^\iota$ be $K$-Lipschitz on the box $[a,b]^\iota$ (maximum
  norm). For every $x_0\in\mathbb R^\iota$ and every $T\ge0$ there is
  $\alpha:\mathbb R\to\mathbb R^\iota$ with $\alpha(0)=x_0$ and
  \[
   \alpha'(t)=G\big(\operatorname{clamp}_{[a,b]}\alpha(t)\big)\qquad(t\in[0,T]),
  \]
  the derivative being taken within $[0,T]$. -/)]
theorem exists_hasDerivWithinAt_comp_boxClamp {G : (ι → ℝ) → ι → ℝ} {K : ℝ≥0} {lo hi : ℝ}
    (h : lo ≤ hi) (hl : LipschitzOnWith K G (Icc (fun _ : ι => lo) (fun _ => hi)))
    (x₀ : ι → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ α : ℝ → ι → ℝ, α 0 = x₀ ∧
      ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt α (G (boxClamp lo hi (α t))) (Icc 0 T) t := by
  /-- Step 1. The box is compact and $G$ is continuous on it, so $\|G\|\le L$ on the box for
  some $L\ge0$. -/
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hl.continuousOn
  /-- Step 2. The clamped field $G\circ\operatorname{clamp}_{[a,b]}$ is bounded by $L$ and
  $K$-Lipschitz on the whole space (\texttt{lem:tm-ode-comp-box-clamp-bound},
  \texttt{lem:tm-ode-comp-box-clamp-lipschitz}); apply
  \texttt{lem:tm-ode-exists-bounded-lipschitz}. -/
  exact exists_hasDerivWithinAt_of_bounded_lipschitz (f := G ∘ boxClamp lo hi)
    (L := ⟨max C 0, le_max_right _ _⟩)
    (fun u => norm_comp_boxClamp_le h (fun u hu => (hC u hu).trans (le_max_left _ _)) u)
    (hl.comp_boxClamp h) x₀ hT

end Clamp
