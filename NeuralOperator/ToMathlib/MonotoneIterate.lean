import Mathlib
import Architect

/-!
# Endpoint orbits of a monotone self-map of an interval

General lemmas (candidates for Mathlib) about a self-map `f` of an order interval
`Set.Icc a b` that is monotone there:

* `MonotoneOn.monotone_iterate_left`, `MonotoneOn.antitone_iterate_right`: the orbit of the
  left endpoint is nondecreasing and the orbit of the right endpoint is nonincreasing;
* `MonotoneOn.iterate_left_le_of_isFixedPt`, `MonotoneOn.le_iterate_right_of_isFixedPt`:
  every fixed point in the interval lies between the two orbits;
* `MonotoneOn.exists_isLeast_fixedPoint_tendsto_iterate`,
  `MonotoneOn.exists_isGreatest_fixedPoint_tendsto_iterate`: if moreover `f` is continuous on
  the interval (in a conditionally complete linear order with the order topology), the orbit
  of `a` converges to the least fixed point in the interval and the orbit of `b` to the
  greatest one.

Mathlib has the lattice-theoretic `OrderHom.lfp` / `OrderHom.gfp` (Knaster–Tarski) and
`Monotone.iterate`, `monotone_iterate_of_le_map` for globally monotone maps; the statements
here are for a map that is monotone on the interval only and identify the limits of the two
endpoint orbits.

The map is a function on the whole type; only its values on `Set.Icc a b` matter
(`MonotoneOn`, `Set.MapsTo`, `ContinuousOn`).
-/

open Function Filter Topology Set

namespace MonotoneOn

variable {α : Type*}

section Preorder

variable [Preorder α] {f : α → α} {a b : α}

/-- The iterates of a map that is monotone on an invariant set are monotone on that set. -/
@[blueprint "lem:tm-monotone-on-iterate"
  (statement := /-- Let $f$ map a set $s$ into itself and be nondecreasing on $s$. Then every
  iterate $f^n$ is nondecreasing on $s$. -/)]
theorem iterate_of_mapsTo {s : Set α} (hf : MonotoneOn f s) (hmaps : MapsTo f s s) (n : ℕ) :
    MonotoneOn f^[n] s := by
  /-- Induction on $n$: for $x\le y$ in $s$, the points $f^n(x)\le f^n(y)$ lie in $s$, so
  $f^{n+1}(x)=f(f^n(x))\le f(f^n(y))=f^{n+1}(y)$. -/
  induction n with
  | zero => exact fun x _ y _ hxy => hxy
  | succ n ih =>
    intro x hx y hy hxy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hf (hmaps.iterate n hx) (hmaps.iterate n hy) (ih hx hy hxy)

/-- The orbit of the left endpoint under a monotone self-map of `Icc a b` is
nondecreasing. -/
@[blueprint "lem:tm-monotone-orbit-left"
  (statement := /-- Let $f$ map $[a,b]$ into itself and be nondecreasing there, with $a\le b$.
  Then $n\mapsto f^n(a)$ is nondecreasing. -/)]
theorem monotone_iterate_left (hf : MonotoneOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hab : a ≤ b) : Monotone fun n : ℕ => f^[n] a := by
  /-- $a\le f(a)$ because $f(a)\in[a,b]$; apply $f^n$, which is nondecreasing on $[a,b]$
  (\texttt{lem:tm-monotone-on-iterate}): $f^n(a)\le f^n(f(a))=f^{n+1}(a)$. -/
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  refine monotone_nat_of_le_succ fun n => ?_
  show f^[n] a ≤ f^[n + 1] a
  rw [Function.iterate_succ_apply]
  exact iterate_of_mapsTo hf hmaps n ha (hmaps ha) (hmaps ha).1

/-- The orbit of the right endpoint under a monotone self-map of `Icc a b` is
nonincreasing. -/
@[blueprint "lem:tm-monotone-orbit-right"
  (statement := /-- Let $f$ map $[a,b]$ into itself and be nondecreasing there, with $a\le b$.
  Then $n\mapsto f^n(b)$ is nonincreasing. -/)]
theorem antitone_iterate_right (hf : MonotoneOn f (Icc a b))
    (hmaps : MapsTo f (Icc a b) (Icc a b)) (hab : a ≤ b) : Antitone fun n : ℕ => f^[n] b := by
  /-- $f(b)\le b$ because $f(b)\in[a,b]$; apply $f^n$, which is nondecreasing on $[a,b]$:
  $f^{n+1}(b)=f^n(f(b))\le f^n(b)$. -/
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  refine antitone_nat_of_succ_le fun n => ?_
  show f^[n + 1] b ≤ f^[n] b
  rw [Function.iterate_succ_apply]
  exact iterate_of_mapsTo hf hmaps n (hmaps hb) hb (hmaps hb).2

/-- Every fixed point in the interval lies above the orbit of the left endpoint. -/
@[blueprint "lem:tm-monotone-orbit-left-fixed"
  (statement := /-- Let $f$ map $[a,b]$ into itself and be nondecreasing there. If
  $c\in[a,b]$ and $f(c)=c$, then $f^n(a)\le c$ for every $n\ge0$. -/)]
theorem iterate_left_le_of_isFixedPt (hf : MonotoneOn f (Icc a b))
    (hmaps : MapsTo f (Icc a b) (Icc a b)) {c : α} (hc : c ∈ Icc a b) (hfc : IsFixedPt f c)
    (n : ℕ) : f^[n] a ≤ c := by
  /-- $a\le c$ and $f^n$ is nondecreasing on $[a,b]$, so $f^n(a)\le f^n(c)=c$. -/
  have hab : a ≤ b := hc.1.trans hc.2
  exact (iterate_of_mapsTo hf hmaps n (left_mem_Icc.2 hab) hc hc.1).trans_eq (hfc.iterate n).eq

/-- Every fixed point in the interval lies below the orbit of the right endpoint. -/
@[blueprint "lem:tm-monotone-orbit-right-fixed"
  (statement := /-- Let $f$ map $[a,b]$ into itself and be nondecreasing there. If
  $c\in[a,b]$ and $f(c)=c$, then $c\le f^n(b)$ for every $n\ge0$. -/)]
theorem le_iterate_right_of_isFixedPt (hf : MonotoneOn f (Icc a b))
    (hmaps : MapsTo f (Icc a b) (Icc a b)) {c : α} (hc : c ∈ Icc a b) (hfc : IsFixedPt f c)
    (n : ℕ) : c ≤ f^[n] b := by
  /-- $c\le b$ and $f^n$ is nondecreasing on $[a,b]$, so $c=f^n(c)\le f^n(b)$. -/
  have hab : a ≤ b := hc.1.trans hc.2
  exact (hfc.iterate n).eq.symm.trans_le
    (iterate_of_mapsTo hf hmaps n hc (right_mem_Icc.2 hab) hc.2)

end Preorder

section Topology

variable [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
  {f : α → α} {a b : α}

/-- The orbit of the left endpoint under a continuous monotone self-map of `Icc a b`
converges to the least fixed point in the interval. -/
@[blueprint "lem:tm-monotone-orbit-least"
  (statement := /-- Let $f:[a,b]\to[a,b]$ be continuous and nondecreasing, with $a\le b$. Then
  $f$ has a least fixed point $c_-$ in $[a,b]$ and $f^n(a)\uparrow c_-$. -/)]
theorem exists_isLeast_fixedPoint_tendsto_iterate (hf : MonotoneOn f (Icc a b))
    (hmaps : MapsTo f (Icc a b) (Icc a b)) (hcont : ContinuousOn f (Icc a b)) (hab : a ≤ b) :
    ∃ c, IsLeast {c | c ∈ Icc a b ∧ IsFixedPt f c} c ∧
      Tendsto (fun n : ℕ => f^[n] a) atTop (𝓝 c) := by
  /-- Step 1. The orbit is nondecreasing and bounded by $b$, so it converges to its supremum
  $c_-\in[a,b]$. -/
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hmem : ∀ n : ℕ, f^[n] a ∈ Icc a b := fun n => hmaps.iterate n ha
  have hmono : Monotone fun n : ℕ => f^[n] a := monotone_iterate_left hf hmaps hab
  have hbdd : BddAbove (range fun n : ℕ => f^[n] a) :=
    ⟨b, by rintro _ ⟨n, rfl⟩; exact (hmem n).2⟩
  have hlim : Tendsto (fun n : ℕ => f^[n] a) atTop (𝓝 (⨆ n : ℕ, f^[n] a)) :=
    tendsto_atTop_ciSup hmono hbdd
  have hcmem : (⨆ n : ℕ, f^[n] a) ∈ Icc a b :=
    ⟨le_ciSup hbdd 0, ciSup_le fun n => (hmem n).2⟩
  /-- Step 2. By continuity $f(c_-)=\lim f(f^{n}(a))=\lim f^{n+1}(a)=c_-$. -/
  have hfix : IsFixedPt f (⨆ n : ℕ, f^[n] a) := by
    have h1 : Tendsto (fun n : ℕ => f^[n] a) atTop (𝓝[Icc a b] (⨆ n : ℕ, f^[n] a)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (Eventually.of_forall hmem)
    have h2 : Tendsto (fun n : ℕ => f (f^[n] a)) atTop (𝓝 (f (⨆ n : ℕ, f^[n] a))) :=
      (hcont _ hcmem).tendsto.comp h1
    have h3 : Tendsto (fun n : ℕ => f (f^[n] a)) atTop (𝓝 (⨆ n : ℕ, f^[n] a)) := by
      refine (hlim.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
      simp only [Function.comp_apply, Function.iterate_succ_apply']
    exact tendsto_nhds_unique h2 h3
  /-- Step 3. Every fixed point in $[a,b]$ lies above the orbit
  (\texttt{lem:tm-monotone-orbit-left-fixed}), hence above its supremum $c_-$. -/
  exact ⟨_, ⟨⟨hcmem, hfix⟩, fun c' hc' =>
    ciSup_le fun n => iterate_left_le_of_isFixedPt hf hmaps hc'.1 hc'.2 n⟩, hlim⟩

/-- The orbit of the right endpoint under a continuous monotone self-map of `Icc a b`
converges to the greatest fixed point in the interval. -/
@[blueprint "lem:tm-monotone-orbit-greatest"
  (statement := /-- Let $f:[a,b]\to[a,b]$ be continuous and nondecreasing, with $a\le b$. Then
  $f$ has a greatest fixed point $c_+$ in $[a,b]$ and $f^n(b)\downarrow c_+$. -/)]
theorem exists_isGreatest_fixedPoint_tendsto_iterate (hf : MonotoneOn f (Icc a b))
    (hmaps : MapsTo f (Icc a b) (Icc a b)) (hcont : ContinuousOn f (Icc a b)) (hab : a ≤ b) :
    ∃ c, IsGreatest {c | c ∈ Icc a b ∧ IsFixedPt f c} c ∧
      Tendsto (fun n : ℕ => f^[n] b) atTop (𝓝 c) := by
  /-- Step 1. The orbit is nonincreasing and bounded below by $a$, so it converges to its
  infimum $c_+\in[a,b]$. -/
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  have hmem : ∀ n : ℕ, f^[n] b ∈ Icc a b := fun n => hmaps.iterate n hb
  have hanti : Antitone fun n : ℕ => f^[n] b := antitone_iterate_right hf hmaps hab
  have hbdd : BddBelow (range fun n : ℕ => f^[n] b) :=
    ⟨a, by rintro _ ⟨n, rfl⟩; exact (hmem n).1⟩
  have hlim : Tendsto (fun n : ℕ => f^[n] b) atTop (𝓝 (⨅ n : ℕ, f^[n] b)) :=
    tendsto_atTop_ciInf hanti hbdd
  have hcmem : (⨅ n : ℕ, f^[n] b) ∈ Icc a b :=
    ⟨le_ciInf fun n => (hmem n).1, ciInf_le hbdd 0⟩
  /-- Step 2. By continuity $f(c_+)=\lim f(f^{n}(b))=\lim f^{n+1}(b)=c_+$. -/
  have hfix : IsFixedPt f (⨅ n : ℕ, f^[n] b) := by
    have h1 : Tendsto (fun n : ℕ => f^[n] b) atTop (𝓝[Icc a b] (⨅ n : ℕ, f^[n] b)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (Eventually.of_forall hmem)
    have h2 : Tendsto (fun n : ℕ => f (f^[n] b)) atTop (𝓝 (f (⨅ n : ℕ, f^[n] b))) :=
      (hcont _ hcmem).tendsto.comp h1
    have h3 : Tendsto (fun n : ℕ => f (f^[n] b)) atTop (𝓝 (⨅ n : ℕ, f^[n] b)) := by
      refine (hlim.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
      simp only [Function.comp_apply, Function.iterate_succ_apply']
    exact tendsto_nhds_unique h2 h3
  /-- Step 3. Every fixed point in $[a,b]$ lies below the orbit
  (\texttt{lem:tm-monotone-orbit-right-fixed}), hence below its infimum $c_+$. -/
  exact ⟨_, ⟨⟨hcmem, hfix⟩, fun c' hc' =>
    le_ciInf fun n => le_iterate_right_of_isFixedPt hf hmaps hc'.1 hc'.2 n⟩, hlim⟩

end Topology

end MonotoneOn
