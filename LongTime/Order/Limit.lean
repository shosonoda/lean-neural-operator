import LongTime.Setting.Rollout
import NeuralOperator.ToMathlib.MonotoneIterate

/-!
# Order and the limiting error (abstract form)

Abstract forms of `thm:order-limit` and `cor:ac-tail` of the draft, of the display
`eq:rd-envelope` of `prop:rd-true` on which they rest, and of the two displays on finite
times and on forecasts with an estimated equilibrium (`eq:ac-finite-gap`, and
`eq:pilot-shift`, `eq:pilot-gap` of the appendix on known and estimated equilibria).

## Encoding and deviations from the draft

* **No differential equation.** The draft states `thm:order-limit` under `ass:rd` for the
  flow of a scalar reaction–diffusion equation (on the torus or on the grid), but its proof
  uses the true flow only through the comparison bounds of `prop:rd-true`. Here the true map
  `Φstar` is an abstract map with `OrderScalarMap Φstar Y a b` (order preserving on the box,
  constants are mapped to constants through a continuous scalar map `Y : [a, b] → [a, b]`)
  such that `z_*` is the only fixed point of `Y` in `[a, b]`. For the scalar flow `Y = Y_T`
  of `y' = F(y)` under `ass:rd` these properties are part of `prop:rd-true` (proved for
  the grid in `LongTime/Grid/Flow.lean`); `eq_rd_envelope` then recovers
  `R_C(JT) = max_{c ∈ {a, b}} |Y_{JT}(c) - z_*| → 0` from them.
* **State space.** Grid functions `ι → ℝ` with `ι` finite and nonempty, the maximum norm
  (the `Pi` metric) and the pointwise order; the class is the order interval
  `Set.Icc (fun _ => a) (fun _ => b)`. The draft's `U₀ = {‖u‖ ≤ R_in}` plays no role: the
  maps are only evaluated on the box.
* **Radii.** `\hat R_C(J)` is `endpointRadius Yhat a b zstar J`; the true radius `R_C(JT)`
  is `endpointRadius Y a b zstar J` (equal to `trueRadius` by `eq_rd_envelope`).
* **`eq:rd-bracket`** `|E_J - \hat R_C(J)| ≤ R_C(JT)` is written as two inequalities in
  `ℝ≥0∞` (no subtraction, no `toReal`).
* **`eq:order-limit`.** The maximum over the fixed points of `\hat Y_T` is expressed with
  `IsGreatest`: there is `m` that is the greatest element of
  `{|c - z_*| : c ∈ [a, b], \hat Y_T(c) = c}` and `E_J → m` in `ℝ≥0∞`.
* **Hypotheses on the constants.** `a < z_* < b` of `ass:rd` is weakened to
  `z_* ∈ [a, b]`. The entry criterion is stated for every real `R` (the draft has `R > 0`).
* **`cor:ac-tail`** is stated in the unsigned abstract setting (the sign `σ` of the
  Allen–Cahn case is handled when the theorem is instantiated) and for an arbitrary centre
  `z`: neither the uniqueness of the fixed point of `Y` nor `Y(z) = z` is needed. The bound
  `B_J` is `tailBound Y Yhat a b z J`, and `sup_{k ≥ J} E_k` is the supremum
  `⨆ k ≥ J, supRolloutError ..` in `ℝ≥0∞`. The two halves of `eq:ac-tail` are first proved
  without subtraction: `ac_tail_upper` (`e_k ≤ B_J` and `E_k ≤ B_J` for every `k ≥ J`, and
  the strict comparison; this is the corollary as it stood before the two-sided bound was
  added) and `ac_tail_lower` (`B_J ≤ E_J + 2 R_C(JT)` in `ℝ≥0∞`, with the single error `E_J`
  in place of the supremum). `cor_ac_tail` then states the draft's display
  `0 ≤ B_J - sup_{k ≥ J} E_k ≤ 2 R_C(JT)` in real numbers; its first part says that the
  supremum is at most `B_J`, hence finite, so that `ENNReal.toReal` is not a junk value. In
  the strict comparison the hypothesis `j < J` of the draft is dropped (it is not needed).
* **The interval `[1/2, 2]`.** The sentence "for `[a, b] = [1/2, 2]` the gap is at most
  `3 e^{-2JT}`" uses the explicit scalar Allen–Cahn flow (`eq:ac-entry`:
  `R_C(JT) ≤ (3/2) e^{-2JT}`). `cor_ac_tail` contains the abstract step: if `R_C(JT) ≤ r`, the
  gap is at most `2 r`; the sentence itself is `cor_ac_tail_gap` in
  `LongTime/AllenCahn/Scalar.lean`.
* **Finite times and estimated equilibria.** `order_finite_gap` is `eq:ac-finite-gap` for
  arbitrary reals `z` (the true constant) and `c` (the learned constant): the inequality needs
  neither uniqueness nor a fixed point. `order_finite_gap_apply` is the same bound at each
  grid point, and `order_finite_gap_tendsto_zero` adds that the right-hand side tends to
  zero when `z` and `c` are the only fixed points of `Y` and `Yhat`. `pilot_shift` and
  `order_pilot_gap` are `eq:pilot-shift` and `eq:pilot-gap` with an arbitrary real `p` for
  the estimated equilibrium (in the unsigned setting; the draft's `\tilde p_σ` enters as
  `p = σ \tilde p_σ`). The estimator `\tilde p_σ` itself (linear interpolation of observed
  displacements), the spatial RMS error and the medians of the draft are not formalized.
-/

open MeasureTheory Filter Topology Metric Function Set
open scoped ENNReal NNReal

namespace LongTime

variable {ι : Type*} [Nonempty ι] {Φ Φstar Φhat : (ι → ℝ) → (ι → ℝ)}
  {y Y Yhat : ℝ → ℝ} {a b z zstar : ℝ}

/-! ### One order-preserving map -/

/-- An order-preserving map that sends constants to constants maps the box into itself. -/
@[blueprint "claim:lt-order-invariant"
  (statement := /-- Suppose $\widehat\Phi$ preserves order on
  $\mathcal C=\{a\mathbf 1\le u\le b\mathbf 1\}$ and
  $\widehat\Phi(c\mathbf 1)=\widehat Y_T(c)\mathbf 1$ for a continuous
  $\widehat Y_T:[a,b]\to[a,b]$. Then $\widehat\Phi(\mathcal C)\subseteq\mathcal C$, the map
  $\widehat Y_T$ is nondecreasing, and for $u_0\in\mathcal C$ and $J\ge0$,
  \[
   \widehat Y_T^{\,J}(a)\mathbf 1\le\widehat\Phi^J(u_0)\le \widehat Y_T^{\,J}(b)\mathbf 1 .
  \]
  -/)]
theorem OrderScalarMap.iterate_mem_Icc (h : OrderScalarMap Φ y a b) :
    MapsTo Φ (Icc (fun _ => a) (fun _ => b)) (Icc (fun _ => a) (fun _ => b)) ∧
    MonotoneOn y (Icc a b) ∧
    ∀ u ∈ Icc (fun _ : ι => a) (fun _ => b), ∀ J : ℕ,
      Φ^[J] u ∈ Icc (fun _ : ι => y^[J] a) (fun _ => y^[J] b) := by
  have hconst : ∀ c ∈ Icc a b, (fun _ : ι => c) ∈ Icc (fun _ : ι => a) (fun _ => b) :=
    fun c hc => ⟨fun _ => hc.1, fun _ => hc.2⟩
  /-- Step 1. Order preservation makes $\widehat Y_T$ nondecreasing: for $c\le c'$ in
  $[a,b]$, $\widehat Y_T(c)\mathbf 1=\widehat\Phi(c\mathbf 1)\le\widehat\Phi(c'\mathbf 1)
  =\widehat Y_T(c')\mathbf 1$ (the grid is nonempty). -/
  have hymono : MonotoneOn y (Icc a b) := by
    intro c hc c' hc' hcc'
    have hle := h.monotoneOn (hconst c hc) (hconst c' hc') (fun _ => hcc')
    rw [h.map_const c hc, h.map_const c' hc'] at hle
    exact hle (Classical.arbitrary ι)
  /-- Step 2. For $u_0\in\mathcal C$,
  $a\mathbf 1\le \widehat Y_T(a)\mathbf 1\le\widehat\Phi(u_0)\le \widehat Y_T(b)\mathbf 1
  \le b\mathbf 1$. Thus $\mathcal C$ is invariant. -/
  have hmaps : MapsTo Φ (Icc (fun _ => a) (fun _ => b)) (Icc (fun _ => a) (fun _ => b)) := by
    intro u hu
    have hab : a ≤ b := (hu.1 (Classical.arbitrary ι)).trans (hu.2 (Classical.arbitrary ι))
    have ha : a ∈ Icc a b := left_mem_Icc.2 hab
    have hb : b ∈ Icc a b := right_mem_Icc.2 hab
    have h1 := h.monotoneOn (hconst a ha) hu hu.1
    have h2 := h.monotoneOn hu (hconst b hb) hu.2
    rw [h.map_const a ha] at h1
    rw [h.map_const b hb] at h2
    exact ⟨fun i => (h.mapsTo ha).1.trans (h1 i), fun i => (h2 i).trans (h.mapsTo hb).2⟩
  /-- Step 3. Iteration yields
  $\widehat Y_T^{\,J}(a)\mathbf 1\le\widehat\Phi^J(u_0)\le \widehat Y_T^{\,J}(b)\mathbf 1$:
  if the bound holds at step $J$, apply $\widehat\Phi$, which preserves order on
  $\mathcal C$, and use $\widehat\Phi(\widehat Y_T^{\,J}(c)\mathbf 1)
  =\widehat Y_T^{\,J+1}(c)\mathbf 1$ for $c\in\{a,b\}$. -/
  refine ⟨hmaps, hymono, fun u hu J => ?_⟩
  have hab : a ≤ b := (hu.1 (Classical.arbitrary ι)).trans (hu.2 (Classical.arbitrary ι))
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  induction J with
  | zero => exact hu
  | succ J ih =>
    have hya : y^[J] a ∈ Icc a b := h.mapsTo.iterate J ha
    have hyb : y^[J] b ∈ Icc a b := h.mapsTo.iterate J hb
    have huJ : Φ^[J] u ∈ Icc (fun _ : ι => a) (fun _ => b) := hmaps.iterate J hu
    have h1 := h.monotoneOn (hconst _ hya) huJ ih.1
    have h2 := h.monotoneOn huJ (hconst _ hyb) ih.2
    rw [h.map_const _ hya] at h1
    rw [h.map_const _ hyb] at h2
    simp only [Function.iterate_succ_apply']
    exact ⟨h1, h2⟩

omit [Nonempty ι] in
/-- The iterates of a constant state are the constant states of the scalar orbit. -/
@[blueprint "claim:lt-order-const"
  (statement := /-- Under the hypotheses of \texttt{claim:lt-order-invariant}, for
  $c\in[a,b]$ and $J\ge0$, $\widehat\Phi^J(c\mathbf 1)=\widehat Y_T^{\,J}(c)\mathbf 1$. -/)]
theorem OrderScalarMap.iterate_const (h : OrderScalarMap Φ y a b) {c : ℝ} (hc : c ∈ Icc a b)
    (J : ℕ) : Φ^[J] (fun _ => c) = fun _ => y^[J] c := by
  /-- Induction on $J$, since $\widehat Y_T^{\,J}(c)\in[a,b]$. -/
  induction J with
  | zero => rfl
  | succ J ih =>
    simp only [Function.iterate_succ_apply', ih, h.map_const _ (h.mapsTo.iterate J hc)]

/-- The distance of the `J`-th iterate of a state of the box to a constant state is at most
the endpoint radius. -/
@[blueprint "claim:lt-order-dist"
  (statement := /-- Under the hypotheses of \texttt{claim:lt-order-invariant}, for
  $u_0\in\mathcal C$, every real $z$ and $J\ge0$,
  \[
   \|\widehat\Phi^J(u_0)-z\mathbf 1\|_X\le\max_{c\in\{a,b\}}|\widehat Y_T^{\,J}(c)-z| .
  \]
  -/)]
theorem OrderScalarMap.dist_iterate_le [Fintype ι] (h : OrderScalarMap Φ y a b) {u : ι → ℝ}
    (hu : u ∈ Icc (fun _ : ι => a) (fun _ => b)) (z : ℝ) (J : ℕ) :
    dist (Φ^[J] u) (fun _ => z) ≤ endpointRadius y a b z J := by
  /-- By the sandwich bound each value of $\widehat\Phi^J(u_0)$ lies in
  $[\widehat Y_T^{\,J}(a),\widehat Y_T^{\,J}(b)]$, and the distance to $z$ on an interval is
  largest at an endpoint. -/
  have hJ := h.iterate_mem_Icc.2.2 u hu J
  have hr : 0 ≤ endpointRadius y a b z J := le_max_of_le_left (abs_nonneg _)
  refine (dist_pi_le_iff hr).2 fun i => ?_
  rw [Real.dist_eq]
  exact abs_le_max_abs_abs (sub_le_sub_right (hJ.1 i) z) (sub_le_sub_right (hJ.2 i) z)

/-- The distance between the `J`-th iterate of a constant state and a constant state. -/
theorem OrderScalarMap.dist_iterate_const [Fintype ι] (h : OrderScalarMap Φ y a b) {c : ℝ}
    (hc : c ∈ Icc a b) (z : ℝ) (J : ℕ) :
    dist (Φ^[J] (fun _ : ι => c)) (fun _ => z) = |y^[J] c - z| := by
  rw [h.iterate_const hc, dist_pi_const, Real.dist_eq]

/-- The bound `claim:lt-order-dist` for the extended distance. -/
theorem OrderScalarMap.edist_iterate_le [Fintype ι] (h : OrderScalarMap Φ y a b) {u : ι → ℝ}
    (hu : u ∈ Icc (fun _ : ι => a) (fun _ => b)) (z : ℝ) (J : ℕ) :
    edist (Φ^[J] u) (fun _ => z) ≤ ENNReal.ofReal (endpointRadius y a b z J) := by
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (h.dist_iterate_le hu z J)

/-- The largest distance to a constant state among the `J`-th iterates from the box is the
endpoint radius: both endpoints are attained by constant inputs. -/
@[blueprint "claim:lt-order-radius"
  (statement := /-- Under the hypotheses of \texttt{claim:lt-order-invariant} with $a\le b$,
  for every real $z$ and $J\ge0$,
  \[
   \sup_{u_0\in\mathcal C}\|\widehat\Phi^J(u_0)-z\mathbf 1\|_X
   =\max_{c\in\{a,b\}}|\widehat Y_T^{\,J}(c)-z| .
  \]
  With $z=z_\ast$ the right-hand side is $\widehat R_{\mathcal C}(J)$. -/)]
theorem OrderScalarMap.iSup_edist_iterate [Fintype ι] (h : OrderScalarMap Φ y a b)
    (hab : a ≤ b) (z : ℝ) (J : ℕ) :
    ⨆ u ∈ Icc (fun _ : ι => a) (fun _ => b), edist (Φ^[J] u) (fun _ => z) =
      ENNReal.ofReal (endpointRadius y a b z J) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  apply le_antisymm
  · /-- Step 1. By the sandwich bound each value of $\widehat\Phi^J(u_0)$ lies in
    $[\widehat Y_T^{\,J}(a),\widehat Y_T^{\,J}(b)]$, and the distance to $z$ on an interval
    is largest at an endpoint (\texttt{claim:lt-order-dist}). -/
    exact iSup₂_le fun u hu => h.edist_iterate_le hu z J
  · /-- Step 2. Both endpoints are attained by the constant inputs $a\mathbf 1$ and
    $b\mathbf 1$, because $\widehat\Phi^J(c\mathbf 1)=\widehat Y_T^{\,J}(c)\mathbf 1$
    (\texttt{claim:lt-order-const}). -/
    have hc : ∀ c ∈ Icc a b, ENNReal.ofReal |y^[J] c - z| ≤
        ⨆ u ∈ Icc (fun _ : ι => a) (fun _ => b), edist (Φ^[J] u) (fun _ => z) := by
      intro c hc
      rw [← h.dist_iterate_const hc z J, ← edist_dist]
      exact le_iSup₂ (f := fun (u : ι → ℝ) (_ : u ∈ Icc (fun _ : ι => a) (fun _ => b)) =>
        edist (Φ^[J] u) (fun _ => z)) (fun _ => c) ⟨fun _ => hc.1, fun _ => hc.2⟩
    rw [endpointRadius]
    rcases max_choice |y^[J] a - z| |y^[J] b - z| with hm | hm
    · rw [hm]
      exact hc a ha
    · rw [hm]
      exact hc b hb

/-- The endpoint radius of an order-preserving map is nonincreasing in the number of
steps. -/
@[blueprint "claim:lt-radius-antitone"
  (statement := /-- Under the hypotheses of \texttt{claim:lt-order-invariant} with $a\le b$,
  the sequence $\widehat Y_T^{\,J}(a)$ is nondecreasing and $\widehat Y_T^{\,J}(b)$ is
  nonincreasing, and the intervals they bound are nested. Thus, for every real $z$,
  $J\mapsto\max_{c\in\{a,b\}}|\widehat Y_T^{\,J}(c)-z|$ is nonincreasing; in particular
  $\widehat R_{\mathcal C}(J)$ is nonincreasing. -/)]
theorem OrderScalarMap.endpointRadius_antitone (h : OrderScalarMap Φ y a b) (hab : a ≤ b)
    (z : ℝ) : Antitone (endpointRadius y a b z) := by
  /-- Step 1. $\widehat Y_T$ is a nondecreasing self-map of $[a,b]$, so the orbit of $a$
  increases and the orbit of $b$ decreases (\texttt{lem:tm-monotone-orbit-left},
  \texttt{lem:tm-monotone-orbit-right}), and $\widehat Y_T^{\,K}(a)\le\widehat Y_T^{\,K}(b)$:
  for $J\le K$ the interval $[\widehat Y_T^{\,K}(a),\widehat Y_T^{\,K}(b)]$ lies in
  $[\widehat Y_T^{\,J}(a),\widehat Y_T^{\,J}(b)]$. -/
  have hymono : MonotoneOn y (Icc a b) := h.iterate_mem_Icc.2.1
  intro J K hJK
  have hlo : y^[J] a ≤ y^[K] a := hymono.monotone_iterate_left h.mapsTo hab hJK
  have hhi : y^[K] b ≤ y^[J] b := hymono.antitone_iterate_right h.mapsTo hab hJK
  have hmid : y^[K] a ≤ y^[K] b :=
    hymono.iterate_of_mapsTo h.mapsTo K (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  /-- Step 2. The distance from $z$ to a point of an interval is at most the larger of the
  distances from $z$ to its endpoints. Apply this to the two endpoints at step $K$. -/
  exact max_le
    (abs_le_max_abs_abs (sub_le_sub_right hlo z) (sub_le_sub_right (hmid.trans hhi) z))
    (abs_le_max_abs_abs (sub_le_sub_right (hlo.trans hmid) z) (sub_le_sub_right hhi z))

/-- The endpoint radius converges to the larger of the distances from `z` to the least and to
the greatest fixed point of the scalar map. -/
@[blueprint "claim:lt-radius-limit"
  (statement := /-- Under the hypotheses of \texttt{claim:lt-order-invariant} with $a\le b$,
  the map $\widehat Y_T$ has a least fixed point $c_-$ and a greatest fixed point $c_+$ in
  $[a,b]$, and for every real $z$,
  \[
   \lim_{J\to\infty}\max_{c\in\{a,b\}}|\widehat Y_T^{\,J}(c)-z|=\max\{|c_--z|,|c_+-z|\} .
  \]
  -/)]
theorem OrderScalarMap.exists_tendsto_endpointRadius (h : OrderScalarMap Φ y a b)
    (hab : a ≤ b) (z : ℝ) :
    ∃ cm cp : ℝ, IsLeast {c | c ∈ Icc a b ∧ IsFixedPt y c} cm ∧
      IsGreatest {c | c ∈ Icc a b ∧ IsFixedPt y c} cp ∧
      Tendsto (endpointRadius y a b z) atTop (𝓝 (max |cm - z| |cp - z|)) := by
  /-- $\widehat Y_T$ is a continuous nondecreasing self-map of $[a,b]$, so
  $\widehat Y_T^{\,J}(a)\uparrow c_-$ and $\widehat Y_T^{\,J}(b)\downarrow c_+$
  (\texttt{lem:tm-monotone-orbit-least}, \texttt{lem:tm-monotone-orbit-greatest}); the
  absolute value and the maximum are continuous. -/
  have hymono : MonotoneOn y (Icc a b) := h.iterate_mem_Icc.2.1
  obtain ⟨cm, hcm, htm⟩ :=
    hymono.exists_isLeast_fixedPoint_tendsto_iterate h.mapsTo h.continuousOn hab
  obtain ⟨cp, hcp, htp⟩ :=
    hymono.exists_isGreatest_fixedPoint_tendsto_iterate h.mapsTo h.continuousOn hab
  exact ⟨cm, cp, hcm, hcp, ((htm.sub_const z).abs).max ((htp.sub_const z).abs)⟩

/-- If the scalar map has at most one fixed point `c` in `[a, b]`, the endpoint radius about
`c` tends to zero. -/
@[blueprint "claim:lt-radius-unique"
  (statement := /-- Under the hypotheses of \texttt{claim:lt-order-invariant} with $a\le b$,
  if every fixed point of $\widehat Y_T$ in $[a,b]$ equals $c$, then
  $\max_{c'\in\{a,b\}}|\widehat Y_T^{\,J}(c')-c|\to0$ as $J\to\infty$. -/)]
theorem OrderScalarMap.tendsto_endpointRadius_of_unique (h : OrderScalarMap Φ y a b)
    (hab : a ≤ b) {c : ℝ} (hc : ∀ c' ∈ Icc a b, y c' = c' → c' = c) :
    Tendsto (endpointRadius y a b c) atTop (𝓝 0) := by
  /-- The least and the greatest fixed point in $[a,b]$ exist
  (\texttt{claim:lt-radius-limit}) and both equal $c$. -/
  obtain ⟨cm, cp, hcm, hcp, ht⟩ := h.exists_tendsto_endpointRadius hab c
  have h1 : cm = c := hc cm hcm.1.1 hcm.1.2
  have h2 : cp = c := hc cp hcp.1.1 hcp.1.2
  simpa [h1, h2] using ht

/-- All `J`-th iterates from the box lie in the closed ball of radius `R` about a constant
state if and only if the endpoint radius is at most `R`. -/
@[blueprint "claim:lt-order-entry-one"
  (statement := /-- Under the hypotheses of \texttt{claim:lt-order-invariant} with $a\le b$,
  for real $z$, $R$ and $J\ge0$: $\widehat\Phi^J(u_0)\in\overline B_R(z\mathbf 1)$ for every
  $u_0\in\mathcal C$ if and only if $\max_{c\in\{a,b\}}|\widehat Y_T^{\,J}(c)-z|\le R$. -/)]
theorem OrderScalarMap.forall_iterate_mem_closedBall_iff [Fintype ι]
    (h : OrderScalarMap Φ y a b) (hab : a ≤ b) (z R : ℝ) (J : ℕ) :
    (∀ u ∈ Icc (fun _ : ι => a) (fun _ => b), Φ^[J] u ∈ closedBall (fun _ => z) R) ↔
      endpointRadius y a b z J ≤ R := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  constructor
  · /-- Necessity: the constant inputs $a\mathbf 1$ and $b\mathbf 1$ give
    $|\widehat Y_T^{\,J}(a)-z|\le R$ and $|\widehat Y_T^{\,J}(b)-z|\le R$
    (\texttt{claim:lt-order-const}). -/
    intro H
    have h1 := H (fun _ => a) ⟨fun _ => ha.1, fun _ => ha.2⟩
    have h2 := H (fun _ => b) ⟨fun _ => hb.1, fun _ => hb.2⟩
    rw [mem_closedBall, h.dist_iterate_const ha] at h1
    rw [mem_closedBall, h.dist_iterate_const hb] at h2
    exact max_le h1 h2
  · /-- Sufficiency: \texttt{claim:lt-order-dist}. -/
    intro H u hu
    exact mem_closedBall.2 ((h.dist_iterate_le hu z J).trans H)

/-! ### The true map: `eq:rd-envelope` in abstract form -/

variable [Fintype ι]

/-- Abstract form of `eq:rd-envelope` (in `prop:rd-true`): for an order-preserving true map
whose scalar map has the single fixed point `z_*` in `[a, b]`, the true radius is the
endpoint radius of the scalar map and tends to zero. -/
@[blueprint "eq:rd-envelope"
  (statement := /-- Let $\Phi_\ast$ preserve order on
  $\mathcal C=\{a\mathbf 1\le u\le b\mathbf 1\}$ with
  $\Phi_\ast(c\mathbf 1)=Y_T(c)\mathbf 1$ for a continuous $Y_T:[a,b]\to[a,b]$ whose only
  fixed point in $[a,b]$ is $z_\ast$, and put $u_\ast=z_\ast\mathbf 1$. Then
  \[
   R_{\mathcal C}(JT)=\sup_{u_0\in\mathcal C}\|u(JT;u_0)-u_\ast\|_X
   =\max_{c\in\{a,b\}}|Y_{JT}(c)-z_\ast|\longrightarrow0 .
  \]
  In the draft this is part of \texttt{prop:rd-true}, for the flow of a scalar
  reaction--diffusion equation under \texttt{ass:rd}. -/)]
theorem eq_rd_envelope (hstar : OrderScalarMap Φstar Y a b) (hz : zstar ∈ Icc a b)
    (hY : ∀ c ∈ Icc a b, Y c = c → c = zstar) :
    (∀ J : ℕ, trueRadius Φstar (Icc (fun _ => a) (fun _ => b)) (fun _ => zstar) J =
      ENNReal.ofReal (endpointRadius Y a b zstar J)) ∧
    Tendsto (endpointRadius Y a b zstar) atTop (𝓝 0) := by
  have hab : a ≤ b := hz.1.trans hz.2
  /-- Step 1. The identity is \texttt{claim:lt-order-radius} for the true map. -/
  refine ⟨fun J => hstar.iSup_edist_iterate hab zstar J, ?_⟩
  /-- Step 2. $Y_T^{\,J}(a)$ increases to the least fixed point of $Y_T$ in $[a,b]$ and
  $Y_T^{\,J}(b)$ decreases to the greatest one
  (\texttt{lem:tm-monotone-orbit-least}, \texttt{lem:tm-monotone-orbit-greatest}); both are
  $z_\ast$ by uniqueness (\texttt{claim:lt-radius-unique}). -/
  exact hstar.tendsto_endpointRadius_of_unique hab hY

/-! ### `thm:order-limit` -/

/-- `eq:rd-bracket` of the draft: the worst-case error differs from the predicted radius by
at most the true radius. -/
@[blueprint "eq:rd-bracket"
  (statement := /-- Under the hypotheses of \texttt{thm:order-limit}, for every $J\ge0$,
  \[
   |E_J[\widehat\Phi,\mathcal C]-\widehat R_{\mathcal C}(J)|\le R_{\mathcal C}(JT).
  \]
  -/)]
theorem eq_rd_bracket (hstar : OrderScalarMap Φstar Y a b) (hhat : OrderScalarMap Φhat Yhat a b)
    (hab : a ≤ b) (z : ℝ) (J : ℕ) :
    supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) J ≤
        ENNReal.ofReal (endpointRadius Yhat a b z J) +
          ENNReal.ofReal (endpointRadius Y a b z J) ∧
    ENNReal.ofReal (endpointRadius Yhat a b z J) ≤
        supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) J +
          ENNReal.ofReal (endpointRadius Y a b z J) := by
  unfold supRolloutError
  constructor
  · /-- Step 1. For each input, the triangle inequality gives
    $e_J(\widehat\Phi;u_0)\le\|\widehat\Phi^J(u_0)-u_\ast\|_X+\|\Phi_\ast^J(u_0)-u_\ast\|_X
    \le\widehat R_{\mathcal C}(J)+R_{\mathcal C}(JT)$ (\texttt{claim:lt-order-dist} for both
    maps). Take the supremum over $u_0\in\mathcal C$. -/
    refine iSup₂_le fun u hu => ?_
    exact (edist_triangle_right _ _ (fun _ : ι => z)).trans
      (add_le_add (hhat.edist_iterate_le hu z J) (hstar.edist_iterate_le hu z J))
  · /-- Step 2. By \texttt{claim:lt-order-radius}, $\widehat R_{\mathcal C}(J)$ is the
    supremum of $\|\widehat\Phi^J(u_0)-u_\ast\|_X$, and for each input
    $\|\widehat\Phi^J(u_0)-u_\ast\|_X\le e_J(\widehat\Phi;u_0)+\|\Phi_\ast^J(u_0)-u_\ast\|_X
    \le E_J[\widehat\Phi,\mathcal C]+R_{\mathcal C}(JT)$. -/
    rw [← hhat.iSup_edist_iterate hab z J]
    refine iSup₂_le fun u hu => ?_
    exact (edist_triangle _ (Φstar^[J] u) _).trans
      (add_le_add
        (le_iSup₂ (f := fun (u : ι → ℝ) (_ : u ∈ Icc (fun _ : ι => a) (fun _ => b)) =>
          edist (Φhat^[J] u) (Φstar^[J] u)) u hu)
        (hstar.edist_iterate_le hu z J))

/-- `eq:order-limit` of the draft: the worst-case error converges to the largest distance
between `z_*` and a fixed point of the learned scalar map. -/
@[blueprint "eq:order-limit"
  (statement := /-- Under the hypotheses of \texttt{thm:order-limit},
  \[
   \lim_{J\to\infty} E_J[\widehat\Phi,\mathcal C]
   =\max_{\substack{c\in[a,b]\\\widehat Y_T(c)=c}}|c-z_\ast| .
  \]
  The maximum is attained at the least or at the greatest fixed point of $\widehat Y_T$ in
  $[a,b]$. -/)]
theorem eq_order_limit (hstar : OrderScalarMap Φstar Y a b) (hhat : OrderScalarMap Φhat Yhat a b)
    (hz : zstar ∈ Icc a b) (hY : ∀ c ∈ Icc a b, Y c = c → c = zstar) :
    ∃ m : ℝ, IsGreatest ((fun c => |c - zstar|) '' {c | c ∈ Icc a b ∧ Yhat c = c}) m ∧
      Tendsto (fun J => supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) J) atTop
        (𝓝 (ENNReal.ofReal m)) := by
  have hab : a ≤ b := hz.1.trans hz.2
  /-- Step 1. The sequence $\widehat Y_T^{\,J}(a)$ is nondecreasing and
  $\widehat Y_T^{\,J}(b)$ is nonincreasing. Both are bounded; their limits $c_-\le c_+$ are
  fixed points by continuity. Every fixed point of $\widehat Y_T$ lies between the two
  iterates for every $J$, so the limits are the least and the greatest fixed points
  (\texttt{lem:tm-monotone-orbit-least}, \texttt{lem:tm-monotone-orbit-greatest}). Hence
  $\widehat R_{\mathcal C}(J)\to\max\{|c_--z_\ast|,|c_+-z_\ast|\}=m$
  (\texttt{claim:lt-radius-limit}). -/
  obtain ⟨cm, cp, hcm, hcp, hthat⟩ := hhat.exists_tendsto_endpointRadius hab zstar
  have ht0 : Tendsto (endpointRadius Y a b zstar) atTop (𝓝 0) :=
    (eq_rd_envelope hstar hz hY).2
  refine ⟨max |cm - zstar| |cp - zstar|, ⟨?_, ?_⟩, ?_⟩
  · /-- Step 2. The maximum of $|c-z_\ast|$ over the fixed points is $m$: the value $m$ is
    attained at $c_-$ or at $c_+$, and every fixed point lies in $[c_-,c_+]$, where the
    distance to $z_\ast$ is largest at an endpoint. -/
    rcases max_choice |cm - zstar| |cp - zstar| with hm | hm
    · rw [hm]
      exact ⟨cm, hcm.1, rfl⟩
    · rw [hm]
      exact ⟨cp, hcp.1, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact abs_le_max_abs_abs (sub_le_sub_right (hcm.2 hc) zstar)
      (sub_le_sub_right (hcp.2 hc) zstar)
  · /-- Step 3. Let $J\to\infty$ in \texttt{eq:rd-bracket}, using $R_{\mathcal C}(JT)\to0$
    (\texttt{eq:rd-envelope}): $E_J$ lies between
    $\widehat R_{\mathcal C}(J)-R_{\mathcal C}(JT)$ and
    $\widehat R_{\mathcal C}(J)+R_{\mathcal C}(JT)$, which both converge to $m$. -/
    have hRnn : ∀ J, 0 ≤ endpointRadius Y a b zstar J :=
      fun J => le_max_of_le_left (abs_nonneg _)
    have hRhatnn : ∀ J, 0 ≤ endpointRadius Yhat a b zstar J :=
      fun J => le_max_of_le_left (abs_nonneg _)
    have hup : Tendsto (fun J => ENNReal.ofReal
        (endpointRadius Yhat a b zstar J + endpointRadius Y a b zstar J)) atTop
        (𝓝 (ENNReal.ofReal (max |cm - zstar| |cp - zstar|))) := by
      simpa using ENNReal.tendsto_ofReal (hthat.add ht0)
    have hlo : Tendsto (fun J => ENNReal.ofReal
        (endpointRadius Yhat a b zstar J - endpointRadius Y a b zstar J)) atTop
        (𝓝 (ENNReal.ofReal (max |cm - zstar| |cp - zstar|))) := by
      simpa using ENNReal.tendsto_ofReal (hthat.sub ht0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup (fun J => ?_) (fun J => ?_)
    · change ENNReal.ofReal (endpointRadius Yhat a b zstar J - endpointRadius Y a b zstar J) ≤
        supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) J
      rw [ENNReal.ofReal_sub _ (hRnn J)]
      exact tsub_le_iff_right.2 (eq_rd_bracket hstar hhat hab zstar J).2
    · change supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) J ≤
        ENNReal.ofReal (endpointRadius Yhat a b zstar J + endpointRadius Y a b zstar J)
      rw [ENNReal.ofReal_add (hRhatnn J) (hRnn J)]
      exact (eq_rd_bracket hstar hhat hab zstar J).1

/-- Entry criterion of `thm:order-limit`: the true and the predicted states of all inputs of
the box lie in the closed ball of radius `R` about `z 𝟏` at step `J` if and only if both
endpoint radii are at most `R`. -/
@[blueprint "claim:lt-order-entry"
  (statement := /-- Under the hypotheses of \texttt{thm:order-limit}, for $R>0$ and
  $J\ge0$, both trajectories lie in $\overline B_R(u_\ast)$ at step $J$ for every
  $u_0\in\mathcal C$ if and only if
  $\max\{R_{\mathcal C}(JT),\widehat R_{\mathcal C}(J)\}\le R$. -/)]
theorem order_entry_iff (hstar : OrderScalarMap Φstar Y a b)
    (hhat : OrderScalarMap Φhat Yhat a b) (hab : a ≤ b) (z R : ℝ) (J : ℕ) :
    (∀ u ∈ Icc (fun _ : ι => a) (fun _ => b),
      Φstar^[J] u ∈ closedBall (fun _ => z) R ∧ Φhat^[J] u ∈ closedBall (fun _ => z) R) ↔
    max (endpointRadius Y a b z J) (endpointRadius Yhat a b z J) ≤ R := by
  /-- For each of the two maps, all states at step $J$ lie in $\overline B_R(z\mathbf 1)$
  if and only if its endpoint radius is at most $R$ (\texttt{claim:lt-order-entry-one}): the
  distance to $z\mathbf 1$ is at most the endpoint radius on $\mathcal C$, and both endpoint
  values are attained at constant inputs. Combine the two equivalences. -/
  rw [max_le_iff, ← hstar.forall_iterate_mem_closedBall_iff hab z R J,
    ← hhat.forall_iterate_mem_closedBall_iff hab z R J]
  exact ⟨fun H => ⟨fun u hu => (H u hu).1, fun u hu => (H u hu).2⟩,
    fun H u hu => ⟨H.1 u hu, H.2 u hu⟩⟩

/-- `thm:order-limit` of the draft (two constant inputs), in abstract form. For an
order-preserving true map `Φstar` with scalar map `Y` whose only fixed point in `[a, b]` is
`z_*`, and an order-preserving model `Φhat` with scalar map `Yhat`:

1. the model maps the box into itself;
2. for every `R` and `J`, the true and the predicted states of all inputs of the box lie in
   the closed ball of radius `R` about `z_* 𝟏` at step `J` if and only if
   `max {R_C(JT), \hat R_C(J)} ≤ R`;
3. `|E_J - \hat R_C(J)| ≤ R_C(JT)` (`eq:rd-bracket`);
4. `E_J` converges to `max {|c - z_*| : c ∈ [a, b], \hat Y_T(c) = c}` (`eq:order-limit`). -/
@[blueprint "thm:order-limit"
  (statement := /-- Let \texttt{ass:rd} hold. Suppose $\widehat\Phi$ preserves order on
  $\mathcal C$ and $\widehat\Phi(c\mathbf 1)=\widehat Y_T(c)\mathbf 1$ for a continuous
  $\widehat Y_T:[a,b]\to[a,b]$. Then $\widehat\Phi(\mathcal C)\subseteq\mathcal C$.
  For $J\ge0$, put
  \[
   \widehat R_{\mathcal C}(J)=\max_{c\in\{a,b\}}|\widehat Y_T^{\,J}(c)-z_\ast| .
  \]
  For $R>0$, both trajectories lie in $\overline B_R(u_\ast)$ at step $J$ for every
  $u_0\in\mathcal C$ if and only if
  $\max\{R_{\mathcal C}(JT),\widehat R_{\mathcal C}(J)\}\le R$. Moreover,
  \begin{align*}
   |E_J[\widehat\Phi,\mathcal C]-\widehat R_{\mathcal C}(J)|
   &\le R_{\mathcal C}(JT),\\
   \lim_{J\to\infty} E_J[\widehat\Phi,\mathcal C]
   &=\max_{\substack{c\in[a,b]\\\widehat Y_T(c)=c}}|c-z_\ast|.
  \end{align*}
  In Lean \texttt{ass:rd} is replaced by its consequences for the true time map: it
  preserves order on $\mathcal C$, maps $c\mathbf 1$ to $Y_T(c)\mathbf 1$ with
  $Y_T:[a,b]\to[a,b]$ continuous, and $z_\ast$ is the only fixed point of $Y_T$ in
  $[a,b]$; then $R_{\mathcal C}(JT)=\max_{c\in\{a,b\}}|Y_T^{\,J}(c)-z_\ast|$. -/)]
theorem thm_order_limit (hstar : OrderScalarMap Φstar Y a b)
    (hhat : OrderScalarMap Φhat Yhat a b) (hz : zstar ∈ Icc a b)
    (hY : ∀ c ∈ Icc a b, Y c = c → c = zstar) :
    MapsTo Φhat (Icc (fun _ => a) (fun _ => b)) (Icc (fun _ => a) (fun _ => b)) ∧
    (∀ (R : ℝ) (J : ℕ),
      (∀ u ∈ Icc (fun _ : ι => a) (fun _ => b),
        Φstar^[J] u ∈ closedBall (fun _ => zstar) R ∧
          Φhat^[J] u ∈ closedBall (fun _ => zstar) R) ↔
      max (endpointRadius Y a b zstar J) (endpointRadius Yhat a b zstar J) ≤ R) ∧
    (∀ J : ℕ,
      supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) J ≤
          ENNReal.ofReal (endpointRadius Yhat a b zstar J) +
            ENNReal.ofReal (endpointRadius Y a b zstar J) ∧
      ENNReal.ofReal (endpointRadius Yhat a b zstar J) ≤
          supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) J +
            ENNReal.ofReal (endpointRadius Y a b zstar J)) ∧
    ∃ m : ℝ, IsGreatest ((fun c => |c - zstar|) '' {c | c ∈ Icc a b ∧ Yhat c = c}) m ∧
      Tendsto (fun J => supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) J) atTop
        (𝓝 (ENNReal.ofReal m)) := by
  /-- Step 1. Order preservation makes $\widehat Y_T$ nondecreasing, the class is invariant
  and $\widehat Y_T^{\,J}(a)\mathbf 1\le\widehat\Phi^J(u_0)\le\widehat Y_T^{\,J}(b)\mathbf 1$;
  hence $\sup_{\mathcal C}\|\widehat\Phi^J(u_0)-u_\ast\|=\widehat R_{\mathcal C}(J)$, attained
  at constants (\texttt{claim:lt-order-invariant}, \texttt{claim:lt-order-radius}). The same
  holds for the true map, which gives the stated equivalence for joint entry
  (\texttt{claim:lt-order-entry}). -/
  /-- Step 2. Reverse triangle inequality: \texttt{eq:rd-bracket}. -/
  /-- Step 3. Monotone bounded endpoint orbits converge to the least and the greatest fixed
  points: \texttt{eq:order-limit}. -/
  have hab : a ≤ b := hz.1.trans hz.2
  exact ⟨hhat.iterate_mem_Icc.1, fun R J => order_entry_iff hstar hhat hab zstar R J,
    fun J => eq_rd_bracket hstar hhat hab zstar J, eq_order_limit hstar hhat hz hY⟩

/-- Abstract form of `eq:ac-finite-gap` of the draft (finite times and the limiting error):
for an input of the box, the error at step `J` differs from `|c - z|` by at most the true
radius about `z` plus the endpoint radius of the learned scalar map about `c`. -/
@[blueprint "claim:lt-order-finite-gap"
  (title := /-- Finite times and the limiting error -/)
  (statement := /-- For a unique zero $c_\rho$ and any $u_0\in\mathcal C_\sigma$,
  \[
   \big|e_J(\Phi_\rho;u_0)-|c_\rho-1|\big|
   \le R_{\mathcal C_\sigma}(JT)+
   \max_{c\in\{a,b\}}|\widehat Y_T^{\,J}(c)-c_\rho| .
  \]

  \emph{Formalization.} For two maps that preserve order on
  $\mathcal C=\{a\mathbf 1\le u\le b\mathbf 1\}$ and send constants to constants through
  continuous scalar self-maps $Y_T$, $\widehat Y_T$ of $[a,b]$, and for arbitrary reals $z$
  (in place of $1$) and $c$ (in place of $c_\rho$), with
  $R_{\mathcal C}(JT)=\max_{c'\in\{a,b\}}|Y_T^{\,J}(c')-z|$. The inequality needs neither
  uniqueness nor that $z$ and $c$ are fixed points. -/)]
theorem order_finite_gap (hstar : OrderScalarMap Φstar Y a b)
    (hhat : OrderScalarMap Φhat Yhat a b) {u : ι → ℝ}
    (hu : u ∈ Icc (fun _ : ι => a) (fun _ => b)) (z c : ℝ) (J : ℕ) :
    |(rolloutError Φhat Φstar J u - |c - z|)| ≤
      endpointRadius Y a b z J + endpointRadius Yhat a b c J := by
  /-- Since $|c-z|=\|c\mathbf 1-z\mathbf 1\|_X$, the reverse triangle inequality gives
  $\big|e_J(\widehat\Phi;u_0)-|c-z|\big|
  \le\|\widehat\Phi^J(u_0)-c\mathbf 1\|_X+\|\Phi_\ast^J(u_0)-z\mathbf 1\|_X$, and the two
  endpoint bounds (\texttt{claim:lt-order-dist} for both maps) bound the two terms by
  $\max_{c'\in\{a,b\}}|\widehat Y_T^{\,J}(c')-c|$ and $R_{\mathcal C}(JT)$. -/
  have hconst : |c - z| = dist (fun _ : ι => c) (fun _ => z) := by
    rw [dist_pi_const, Real.dist_eq]
  rw [hconst, rolloutError, ← Real.dist_eq]
  calc dist (dist (Φhat^[J] u) (Φstar^[J] u)) (dist (fun _ : ι => c) fun _ => z)
      ≤ dist (Φhat^[J] u) (fun _ => c) + dist (Φstar^[J] u) (fun _ => z) :=
        dist_dist_dist_le _ _ _ _
    _ ≤ endpointRadius Yhat a b c J + endpointRadius Y a b z J :=
        add_le_add (hhat.dist_iterate_le hu c J) (hstar.dist_iterate_le hu z J)
    _ = endpointRadius Y a b z J + endpointRadius Yhat a b c J := add_comm _ _

omit [Fintype ι] in
/-- Form of `claim:lt-order-finite-gap` at each grid point: every value of the difference of
the two states at step `J` lies within the same distance of `c - z`. -/
@[blueprint "claim:lt-order-finite-gap-pointwise"
  (title := /-- The finite-time gap at each grid point -/)
  (statement := /-- Under the hypotheses of \texttt{claim:lt-order-finite-gap}, for every
  grid point $x$,
  \[
   \big|\big(\widehat\Phi^J(u_0)(x)-\Phi_\ast^J(u_0)(x)\big)-(c-z)\big|
   \le R_{\mathcal C}(JT)+\max_{c'\in\{a,b\}}|\widehat Y_T^{\,J}(c')-c| .
  \]
  Thus the errors at all grid points lie in one interval about $|c-z|$. This is the fact
  behind the draft's remark that the bounds \texttt{claim:lt-order-finite-gap} and
  \texttt{claim:lt-pilot-gap} also hold for the spatial RMS error and for its median over a
  sample of inputs; the RMS error and the median themselves are not formalized. -/)]
theorem order_finite_gap_apply (hstar : OrderScalarMap Φstar Y a b)
    (hhat : OrderScalarMap Φhat Yhat a b) {u : ι → ℝ}
    (hu : u ∈ Icc (fun _ : ι => a) (fun _ => b)) (z c : ℝ) (J : ℕ) (x : ι) :
    |(Φhat^[J] u x - Φstar^[J] u x) - (c - z)| ≤
      endpointRadius Y a b z J + endpointRadius Yhat a b c J := by
  /-- By the sandwich bounds (\texttt{claim:lt-order-invariant} for both maps),
  $\widehat\Phi^J(u_0)(x)\in[\widehat Y_T^{\,J}(a),\widehat Y_T^{\,J}(b)]$ and
  $\Phi_\ast^J(u_0)(x)\in[Y_T^{\,J}(a),Y_T^{\,J}(b)]$. The distance to a point is largest at
  an endpoint of an interval, so $|\widehat\Phi^J(u_0)(x)-c|
  \le\max_{c'\in\{a,b\}}|\widehat Y_T^{\,J}(c')-c|$ and
  $|\Phi_\ast^J(u_0)(x)-z|\le R_{\mathcal C}(JT)$; conclude by the triangle inequality. -/
  have hJhat := hhat.iterate_mem_Icc.2.2 u hu J
  have hJstar := hstar.iterate_mem_Icc.2.2 u hu J
  have h1 : |Φhat^[J] u x - c| ≤ endpointRadius Yhat a b c J :=
    abs_le_max_abs_abs (sub_le_sub_right (hJhat.1 x) c) (sub_le_sub_right (hJhat.2 x) c)
  have h2 : |Φstar^[J] u x - z| ≤ endpointRadius Y a b z J :=
    abs_le_max_abs_abs (sub_le_sub_right (hJstar.1 x) z) (sub_le_sub_right (hJstar.2 x) z)
  have h3 : (Φhat^[J] u x - Φstar^[J] u x) - (c - z) =
      (Φhat^[J] u x - c) - (Φstar^[J] u x - z) := by ring
  rw [h3]
  exact (abs_sub _ _).trans (by linarith)

omit [Fintype ι] in
/-- The right-hand side of `claim:lt-order-finite-gap` tends to zero when `z_*` and `\hat c`
are the only fixed points in `[a, b]` of the true and of the learned scalar map. -/
@[blueprint "claim:lt-order-gap-zero"
  (title := /-- The finite-time gap vanishes in the limit -/)
  (statement := /-- Let $\Phi_\ast$ and $\widehat\Phi$ preserve order on
  $\mathcal C=\{a\mathbf 1\le u\le b\mathbf 1\}$ with continuous scalar self-maps $Y_T$,
  $\widehat Y_T$ of $[a,b]$, $a\le b$. If $z_\ast$ is the only fixed point of $Y_T$ in
  $[a,b]$ and every fixed point of $\widehat Y_T$ in $[a,b]$ equals $\widehat c$, then
  \[
   R_{\mathcal C}(JT)+\max_{c\in\{a,b\}}|\widehat Y_T^{\,J}(c)-\widehat c|
   \longrightarrow0\qquad(J\to\infty).
  \]
  These are the last two terms of the bounds \texttt{claim:lt-order-finite-gap} and
  \texttt{claim:lt-pilot-gap}. -/)]
theorem order_finite_gap_tendsto_zero (hstar : OrderScalarMap Φstar Y a b)
    (hhat : OrderScalarMap Φhat Yhat a b) (hz : zstar ∈ Icc a b)
    (hY : ∀ c ∈ Icc a b, Y c = c → c = zstar) {chat : ℝ}
    (hYhat : ∀ c ∈ Icc a b, Yhat c = c → c = chat) :
    Tendsto (fun J => endpointRadius Y a b zstar J + endpointRadius Yhat a b chat J) atTop
      (𝓝 0) := by
  /-- Both endpoint orbits of $Y_T$ converge to $z_\ast$, so $R_{\mathcal C}(JT)\to0$ (as
  in \texttt{eq:rd-envelope}), and both endpoint orbits of $\widehat Y_T$ converge to
  $\widehat c$ (\texttt{claim:lt-radius-unique} for each map). -/
  have hab : a ≤ b := hz.1.trans hz.2
  have h1 : Tendsto (endpointRadius Y a b zstar) atTop (𝓝 0) :=
    hstar.tendsto_endpointRadius_of_unique hab hY
  have h2 : Tendsto (endpointRadius Yhat a b chat) atTop (𝓝 0) :=
    hhat.tendsto_endpointRadius_of_unique hab hYhat
  simpa using h1.add h2

/-- Last part of the proof of `thm:order-limit`: if the learned scalar map has a single
fixed point `\hat c` in `[a, b]`, the errors converge to `|\hat c - z_*|` uniformly on the
box. -/
@[blueprint "claim:lt-order-unique"
  (statement := /-- Under the hypotheses of \texttt{thm:order-limit}, if $\widehat Y_T$ has
  a unique fixed point $\widehat c$ in $[a,b]$, the bounds on $\widehat\Phi^J(u_0)$ give
  uniform convergence to $\widehat c\,\mathbf 1$, and $e_J(\widehat\Phi;u_0)$ converges to
  $|\widehat c-z_\ast|$ uniformly on $\mathcal C$. -/)]
theorem order_limit_tendstoUniformlyOn (hstar : OrderScalarMap Φstar Y a b)
    (hhat : OrderScalarMap Φhat Yhat a b) (hz : zstar ∈ Icc a b)
    (hY : ∀ c ∈ Icc a b, Y c = c → c = zstar) {chat : ℝ}
    (hYhat : ∀ c ∈ Icc a b, Yhat c = c → c = chat) :
    TendstoUniformlyOn (fun J u => rolloutError Φhat Φstar J u) (fun _ => |chat - zstar|)
      atTop (Icc (fun _ => a) (fun _ => b)) := by
  /-- Step 1. Both endpoint orbits of $\widehat Y_T$ converge to $\widehat c$
  (\texttt{claim:lt-radius-unique}), and $R_{\mathcal C}(JT)\to0$
  (\texttt{eq:rd-envelope}), so
  $R_{\mathcal C}(JT)+\max_{c\in\{a,b\}}|\widehat Y_T^{\,J}(c)-\widehat c|\to0$
  (\texttt{claim:lt-order-gap-zero}). -/
  have h3 := order_finite_gap_tendsto_zero hstar hhat hz hY hYhat
  /-- Step 2. For $u_0\in\mathcal C$, since $|\widehat c-z_\ast|
  =\|\widehat c\,\mathbf 1-z_\ast\mathbf 1\|_X$, the triangle inequality gives
  $\big|e_J(\widehat\Phi;u_0)-|\widehat c-z_\ast|\big|
  \le\|\widehat\Phi^J(u_0)-\widehat c\,\mathbf 1\|_X+\|\Phi_\ast^J(u_0)-z_\ast\mathbf 1\|_X
  \le R_{\mathcal C}(JT)+\max_{c\in\{a,b\}}|\widehat Y_T^{\,J}(c)-\widehat c|$
  (\texttt{claim:lt-order-finite-gap}), a bound that does not depend on $u_0$. -/
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 h3).2 ε hε] with J hJ u hu
  refine lt_of_le_of_lt ?_ hJ
  rw [dist_comm, Real.dist_eq]
  exact order_finite_gap hstar hhat hu zstar chat J

/-! ### `cor:ac-tail` -/

/-- Upper half of `cor:ac-tail` (the corollary as it stood before the two-sided bound): the
bound `B_J`, the sum of the true and the predicted radius at step `J`, bounds the errors at
all later steps, and an error that exceeds it is larger than every error from step `J` on. -/
@[blueprint "claim:lt-ac-tail-upper"
  (title := /-- All later steps: the upper bound -/)
  (statement := /-- Let $\Phi_\ast$ and $\widehat\Phi$ preserve order on
  $\mathcal C=\{a\mathbf 1\le u\le b\mathbf 1\}$, $a\le b$, and send constants to constants
  through continuous scalar self-maps $Y_T$, $\widehat Y_T$ of $[a,b]$. For a real $z$ and an
  integer $J\ge0$ put $B_J=R_{\mathcal C}(JT)+\widehat R_{\mathcal C}(J)$, with both radii
  about $z$ computed from the two endpoint orbits. Then, for every $k\ge J$ and
  $u_0\in\mathcal C$,
  \[
   e_k(\widehat\Phi;u_0)\le B_J,\qquad
   E_k[\widehat\Phi,\mathcal C]\le B_J .
  \]
  If $u_0\in\mathcal C$ and $e_j(\widehat\Phi;u_0)>B_J$ for some $j\ge0$, then
  $e_k(\widehat\Phi;u_0)<e_j(\widehat\Phi;u_0)$ for all $k\ge J$. -/)]
theorem ac_tail_upper (hstar : OrderScalarMap Φstar Y a b) (hhat : OrderScalarMap Φhat Yhat a b)
    (hab : a ≤ b) (z : ℝ) (J : ℕ) :
    (∀ k : ℕ, J ≤ k → ∀ u ∈ Icc (fun _ : ι => a) (fun _ => b),
      rolloutError Φhat Φstar k u ≤ endpointRadius Y a b z J + endpointRadius Yhat a b z J) ∧
    (∀ k : ℕ, J ≤ k →
      supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) k ≤
        ENNReal.ofReal (endpointRadius Y a b z J + endpointRadius Yhat a b z J)) ∧
    (∀ u ∈ Icc (fun _ : ι => a) (fun _ => b), ∀ j : ℕ,
      endpointRadius Y a b z J + endpointRadius Yhat a b z J < rolloutError Φhat Φstar j u →
      ∀ k : ℕ, J ≤ k → rolloutError Φhat Φstar k u < rolloutError Φhat Φstar j u) := by
  /-- Step 1. The endpoint intervals for each map are nested as time increases: the learned
  endpoints move inward by order preservation and invariance, and so do the true ones. Thus
  both radii are nonincreasing (\texttt{claim:lt-radius-antitone}) and $B_k\le B_J$ for
  $k\ge J$. -/
  have hRanti : Antitone (endpointRadius Y a b z) := hstar.endpointRadius_antitone hab z
  have hRhatanti : Antitone (endpointRadius Yhat a b z) := hhat.endpointRadius_antitone hab z
  /-- Step 2. For $k\ge J$ and $u_0\in\mathcal C$, the triangle inequality through
  $z\mathbf 1$ gives
  $e_k(\widehat\Phi;u_0)\le R_{\mathcal C}(kT)+\widehat R_{\mathcal C}(k)=B_k\le B_J$
  (\texttt{claim:lt-order-dist}). -/
  have key : ∀ k : ℕ, J ≤ k → ∀ u ∈ Icc (fun _ : ι => a) (fun _ => b),
      rolloutError Φhat Φstar k u ≤ endpointRadius Y a b z J + endpointRadius Yhat a b z J := by
    intro k hk u hu
    calc rolloutError Φhat Φstar k u
        ≤ dist (Φhat^[k] u) (fun _ => z) + dist (Φstar^[k] u) (fun _ => z) :=
          dist_triangle_right _ _ _
      _ ≤ endpointRadius Yhat a b z k + endpointRadius Y a b z k :=
          add_le_add (hhat.dist_iterate_le hu z k) (hstar.dist_iterate_le hu z k)
      _ ≤ endpointRadius Yhat a b z J + endpointRadius Y a b z J :=
          add_le_add (hRhatanti hk) (hRanti hk)
      _ = endpointRadius Y a b z J + endpointRadius Yhat a b z J := add_comm _ _
  /-- Step 3. Taking the supremum proves the class bound, and the strict comparison
  follows: an error $e_j(\widehat\Phi;u_0)$ above the bound is above every
  $e_k(\widehat\Phi;u_0)$ with $k\ge J$. -/
  refine ⟨key, fun k hk => ?_, fun u hu j hj k hk => (key k hk u hu).trans_lt hj⟩
  unfold supRolloutError
  refine iSup₂_le fun u hu => ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (key k hk u hu)

/-- Lower half of `cor:ac-tail`: the bound `B_J` exceeds the worst-case error at step `J`
itself by at most twice the true radius. -/
@[blueprint "claim:lt-ac-tail-lower"
  (title := /-- All later steps: the lower bound -/)
  (statement := /-- Under the hypotheses of \texttt{claim:lt-ac-tail-upper}, for every real
  $z$ and integer $J\ge0$,
  \[
   B_J-2R_{\mathcal C}(JT)=\widehat R_{\mathcal C}(J)-R_{\mathcal C}(JT)
   \le E_J[\widehat\Phi,\mathcal C],
  \]
  that is $B_J\le E_J[\widehat\Phi,\mathcal C]+2R_{\mathcal C}(JT)$ in $[0,\infty]$. -/)]
theorem ac_tail_lower (hstar : OrderScalarMap Φstar Y a b) (hhat : OrderScalarMap Φhat Yhat a b)
    (hab : a ≤ b) (z : ℝ) (J : ℕ) :
    ENNReal.ofReal (tailBound Y Yhat a b z J) ≤
      supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) J +
        ENNReal.ofReal (2 * endpointRadius Y a b z J) := by
  /-- By the second inequality of \texttt{eq:rd-bracket},
  $\widehat R_{\mathcal C}(J)\le E_J[\widehat\Phi,\mathcal C]+R_{\mathcal C}(JT)$. Add
  $R_{\mathcal C}(JT)$ to both sides. -/
  have hR : 0 ≤ endpointRadius Y a b z J := le_max_of_le_left (abs_nonneg _)
  have hRhat : 0 ≤ endpointRadius Yhat a b z J := le_max_of_le_left (abs_nonneg _)
  rw [tailBound, ENNReal.ofReal_add hR hRhat, two_mul, ENNReal.ofReal_add hR hR]
  calc ENNReal.ofReal (endpointRadius Y a b z J) + ENNReal.ofReal (endpointRadius Yhat a b z J)
      ≤ ENNReal.ofReal (endpointRadius Y a b z J) +
          (supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) J +
            ENNReal.ofReal (endpointRadius Y a b z J)) := by
        gcongr
        exact (eq_rd_bracket hstar hhat hab z J).2
    _ = supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) J +
          (ENNReal.ofReal (endpointRadius Y a b z J) +
            ENNReal.ofReal (endpointRadius Y a b z J)) := by
        rw [add_left_comm]

/-- `cor:ac-tail` of the draft (all later steps), in abstract form. With
`B_J = R_C(JT) + \hat R_C(J)` (`tailBound`):

1. `sup_{k ≥ J} E_k ≤ B_J`; in particular the supremum is finite;
2. `0 ≤ B_J - sup_{k ≥ J} E_k ≤ 2 R_C(JT)` (`eq:ac-tail`);
3. if `R_C(JT) ≤ r`, the gap `B_J - sup_{k ≥ J} E_k` is at most `2 r`;
4. an error `e_j(\hat Φ; u₀)` above `B_J` is larger than every error of the same input from
   step `J` on. -/
@[blueprint "cor:ac-tail"
  (title := /-- All later steps -/)
  (statement := /-- Set
  $\widehat R_{\mathcal C_\sigma}(J):=\max_{c\in\{a,b\}}|\widehat Y_T^{\,J}(c)-1|$ and
  $B_J:=R_{\mathcal C_\sigma}(JT)+\widehat R_{\mathcal C_\sigma}(J)$.
  Under the assumptions of \texttt{thm:ac-zeros}, for every integer $J\ge0$,
  \[
   0\le B_J-\sup_{k\ge J} E_k[\Phi_\rho,\mathcal C_\sigma]
   \le 2R_{\mathcal C_\sigma}(JT).
  \]
  For $[a,b]=[1/2,2]$, the gap is at most $3e^{-2JT}$.
  If $u_0\in\mathcal C_\sigma$ and $e_j(\Phi_\rho;u_0)>B_J$ for some $j<J$,
  then $e_k(\Phi_\rho;u_0)<e_j(\Phi_\rho;u_0)$ for all $k\ge J$.

  \emph{Formalization.} Stated for two maps $\Phi_\ast$, $\widehat\Phi$ that preserve order on
  $\mathcal C=\{a\mathbf 1\le u\le b\mathbf 1\}$, $a\le b$, and send constants to constants
  through continuous scalar self-maps $Y_T$, $\widehat Y_T$ of $[a,b]$, and for any centre
  $z$ (in place of $1$), with both radii computed from the two endpoint orbits. The supremum
  is taken in $[0,\infty]$; the first assertion is $\sup_{k\ge J}E_k\le B_J$, so that it is
  finite and the difference in the display is a difference of real numbers. The sentence on
  $[a,b]=[1/2,2]$ needs the explicit scalar Allen--Cahn flow, which gives
  $R_{\mathcal C_\sigma}(JT)\le\frac32e^{-2JT}$; it is proved separately
  (\texttt{claim:lt-ac-tail-half-two}). This statement contains the step that does not
  depend on the flow: if $R_{\mathcal C}(JT)\le r$, the gap is at most $2r$. In the last
  assertion $j$ is arbitrary ($j<J$ is not needed). -/)]
theorem cor_ac_tail (hstar : OrderScalarMap Φstar Y a b) (hhat : OrderScalarMap Φhat Yhat a b)
    (hab : a ≤ b) (z : ℝ) (J : ℕ) :
    (⨆ k ≥ J, supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) k) ≤
        ENNReal.ofReal (tailBound Y Yhat a b z J) ∧
    (0 ≤ tailBound Y Yhat a b z J -
          (⨆ k ≥ J, supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) k).toReal ∧
      tailBound Y Yhat a b z J -
          (⨆ k ≥ J, supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) k).toReal ≤
        2 * endpointRadius Y a b z J) ∧
    (∀ r : ℝ, endpointRadius Y a b z J ≤ r →
      tailBound Y Yhat a b z J -
          (⨆ k ≥ J, supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) k).toReal ≤
        2 * r) ∧
    (∀ u ∈ Icc (fun _ : ι => a) (fun _ => b), ∀ j : ℕ,
      tailBound Y Yhat a b z J < rolloutError Φhat Φstar j u →
      ∀ k : ℕ, J ≤ k → rolloutError Φhat Φstar k u < rolloutError Φhat Φstar j u) := by
  have hR : 0 ≤ endpointRadius Y a b z J := le_max_of_le_left (abs_nonneg _)
  have hRhat : 0 ≤ endpointRadius Yhat a b z J := le_max_of_le_left (abs_nonneg _)
  have hB : 0 ≤ tailBound Y Yhat a b z J := add_nonneg hR hRhat
  /-- Step 1. The true endpoints and the learned endpoints move inward by order preservation
  and invariance. Thus $B_k\le B_J$ for $k\ge J$, and
  $\sup_{k\ge J}E_k\le\sup_{k\ge J}B_k=B_J$ (\texttt{claim:lt-ac-tail-upper}). In particular
  the supremum is finite. -/
  have hup := ac_tail_upper hstar hhat hab z J
  set s : ℝ≥0∞ := ⨆ k ≥ J, supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) k
    with hs
  have hs_le : s ≤ ENNReal.ofReal (tailBound Y Yhat a b z J) :=
    iSup₂_le fun k hk => hup.2.1 k hk
  have hs_top : s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs_le
  /-- Step 2. Writing $E_k=E_k[\widehat\Phi,\mathcal C]$, \texttt{eq:rd-bracket} gives
  $B_J-2R_{\mathcal C}(JT)=\widehat R_{\mathcal C}(J)-R_{\mathcal C}(JT)\le E_J
  \le\sup_{k\ge J}E_k$ (\texttt{claim:lt-ac-tail-lower}). -/
  have hlow : ENNReal.ofReal (tailBound Y Yhat a b z J) ≤
      s + ENNReal.ofReal (2 * endpointRadius Y a b z J) := by
    refine (ac_tail_lower hstar hhat hab z J).trans ?_
    gcongr
    exact le_iSup₂ (f := fun k (_ : k ≥ J) =>
      supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) k) J le_rfl
  /-- Step 3. Both bounds are inequalities between finite numbers; subtracting gives
  $0\le B_J-\sup_{k\ge J}E_k\le2R_{\mathcal C}(JT)\le2r$ whenever $R_{\mathcal C}(JT)\le r$. -/
  have h1 : s.toReal ≤ tailBound Y Yhat a b z J := ENNReal.toReal_le_of_le_ofReal hB hs_le
  have h2 : tailBound Y Yhat a b z J ≤ s.toReal + 2 * endpointRadius Y a b z J := by
    have h0 : 0 ≤ 2 * endpointRadius Y a b z J := mul_nonneg zero_le_two hR
    rw [← ENNReal.ofReal_toReal hs_top, ← ENNReal.ofReal_add ENNReal.toReal_nonneg h0] at hlow
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg h0)).1 hlow
  /-- Step 4. The strict comparison is the one of \texttt{claim:lt-ac-tail-upper}: an error
  above $B_J$ is above every $e_k(\widehat\Phi;u_0)\le B_k\le B_J$ with $k\ge J$. -/
  exact ⟨hs_le, ⟨by linarith, by linarith⟩, fun r hr => by linarith, hup.2.2⟩

/-! ### Forecasts with an estimated equilibrium (`eq:pilot-shift`, `eq:pilot-gap`) -/

omit [Nonempty ι] [Fintype ι] in
/-- `eq:pilot-shift` of the draft: replacing the true equilibrium `s` by an estimate `p`
changes the predicted limiting error `|r - s|` by at most `|p - s|`. -/
@[blueprint "claim:lt-pilot-shift"
  (title := /-- An estimated equilibrium shifts the forecast by at most its own error -/)
  (statement := /-- In the original coordinates the learned zero is $r_\sigma=\sigma c_\rho$.
  The limiting error is $D_\sigma=|r_\sigma-\sigma|$. The reverse triangle inequality gives
  \[
   \widetilde D_\sigma=|r_\sigma-\widetilde p_\sigma|,
   \qquad |\widetilde D_\sigma-D_\sigma|\le|\widetilde p_\sigma-\sigma|.
  \]

  \emph{Formalization.} For arbitrary reals $r$, $p$, $s$ in place of $r_\sigma$,
  $\widetilde p_\sigma$, $\sigma$. -/)]
theorem pilot_shift (r p s : ℝ) : |(|r - p| - |r - s|)| ≤ |p - s| := by
  /-- The reverse triangle inequality $\big||x|-|y|\big|\le|x-y|$ with $x=r-p$ and
  $y=r-s$, for which $x-y=s-p$. -/
  have h := abs_abs_sub_abs_le_abs_sub (r - p) (r - s)
  rwa [sub_sub_sub_cancel_left, abs_sub_comm s p] at h

/-- Abstract form of `eq:pilot-gap` of the draft: the error at step `J` differs from the
forecast `|c - p|`, computed with an estimate `p` of the true constant `z`, by at most the
error `|p - z|` of the estimate plus the two terms of `eq:ac-finite-gap`. -/
@[blueprint "claim:lt-pilot-gap"
  (title := /-- Forecast with an estimated equilibrium -/)
  (statement := /-- Suppose \texttt{thm:ac-zeros} applies and $f$ has a unique zero $c_\rho$
  in $[a,b]$. With $\widetilde D_\sigma=|\sigma c_\rho-\widetilde p_\sigma|$, for each
  $v\in\mathcal C_\sigma$,
  \[
   |e_J(\Phi_\rho;v)-\widetilde D_\sigma|
   \le |\widetilde p_\sigma-\sigma|+R_{\mathcal C_\sigma}(JT)
        +\max_{c\in\{a,b\}}|\widehat Y_T^{\,J}(c)-c_\rho|.
  \]
  The last two terms tend to zero.

  \emph{Formalization.} In the unsigned setting of \texttt{claim:lt-order-finite-gap}: for
  two maps that preserve order on $\mathcal C=\{a\mathbf 1\le u\le b\mathbf 1\}$ with
  continuous scalar self-maps of $[a,b]$, an input $u_0\in\mathcal C$ and arbitrary reals $z$
  (the true constant, $1$ in signed coordinates), $c$ (in place of $c_\rho$) and $p$ (the
  estimate, $\sigma\widetilde p_\sigma$ in signed coordinates), the forecast is $|c-p|$ and
  \[
   \big|e_J(\widehat\Phi;u_0)-|c-p|\big|\le|p-z|+R_{\mathcal C}(JT)
   +\max_{c'\in\{a,b\}}|\widehat Y_T^{\,J}(c')-c| .
  \]
  The inequality needs no uniqueness; under uniqueness the last two terms tend to zero by
  \texttt{claim:lt-order-gap-zero}. The estimator $\widetilde p_\sigma$, the spatial RMS
  error and the medians of the draft are not formalized. -/)]
theorem order_pilot_gap (hstar : OrderScalarMap Φstar Y a b)
    (hhat : OrderScalarMap Φhat Yhat a b) {u : ι → ℝ}
    (hu : u ∈ Icc (fun _ : ι => a) (fun _ => b)) (z c p : ℝ) (J : ℕ) :
    |(rolloutError Φhat Φstar J u - |c - p|)| ≤
      |p - z| + endpointRadius Y a b z J + endpointRadius Yhat a b c J := by
  /-- Combine \texttt{claim:lt-order-finite-gap} with \texttt{claim:lt-pilot-shift}:
  $\big|e_J-|c-p|\big|\le\big|e_J-|c-z|\big|+\big||c-z|-|c-p|\big|$. -/
  have h1 := order_finite_gap hstar hhat hu z c J
  have h2 := pilot_shift c p z
  have h3 := abs_sub_le (rolloutError Φhat Φstar J u) |c - z| |c - p|
  rw [abs_sub_comm |c - z| |c - p|] at h3
  linarith

end LongTime
