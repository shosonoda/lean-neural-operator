import Mathlib
import Architect

/-!
# Bounded strongly continuous families and the Duhamel (Picard) operator

General material (a candidate for Mathlib) for mild formulations of semilinear evolution
equations `u' + A u = N(u)` in a real Banach space `E`: for a family of bounded operators
`S : ℝ → E →L[ℝ] E` (the paper's `S_A(t)`) and a map `N : E → E` (the nonlinearity), the
Picard map

  `u ↦ (t ↦ S t u₀ + ∫ s in 0..t, S (t - s) (N (u s)))`

on `C([0, T], E)`, with its sup-norm bound and its Lipschitz bounds in `u`, in `u₀` and in `N`.
It imports Mathlib only.

## Encoding

* `Duhamel.IsBoundedStronglyContinuous S T C`: the family is bounded by `C` in operator norm
  and strongly continuous on the closed interval `[0, T]`. **The semigroup law is not assumed**
  (it is not used by the estimates), and neither is `S 0 = id`.
* `Duhamel.duhamelIntegral S g t = ∫ s in 0..t, S (t - s) (g s)` for `g : ℝ → E` (the paper's
  `𝒦[g](t)`): a plain function of `t`, with the junk value `0` of a non-integrable integral.
* `Duhamel.picardFun S N u₀ u : [0, T] → E` is the Picard map as a plain function; the argument
  `u : C([0, T], E)` is extended to `ℝ` by `Set.IccExtend` (constant outside `[0, T]`; only the
  values on `[0, t]` matter).
* `Duhamel.picardMap S N u₀ u : C([0, T], E)` is the Picard map. The definition is total: it
  is `0` when `picardFun S N u₀ u` is not continuous. `Duhamel.picardMap_apply` says that it is
  continuous when `S` is bounded and strongly continuous and `N` is continuous on a set
  containing the values of `u`.
* `Duhamel.picardBall S N M u₀ u` is the Picard map as a self-map of the closed ball of radius
  `M` of `C([0, T], E)`. The definition is total: it returns `u` when the image leaves the ball.
  `Duhamel.picardBall_coe` says that it does not under the condition
  `C * ‖u₀‖ + T * C * L * M ≤ M`.
* `Duhamel.superposition F f = F ∘ f` is the superposition (Nemytskii) operator on `C(X, ℝ)`
  of a function `F : ℝ → ℝ`. The definition is total: it is `0` when `F ∘ f` is not continuous.
  `F` needs to be continuous only on `[-M, M]` for the operator to be the composition on the
  ball of radius `M`.

## Main statements

* `IsBoundedStronglyContinuous.continuousOn_uncurry`: joint continuity of `(t, f) ↦ S t f`;
* `continuousOn_duhamelIntegral`, `norm_duhamelIntegral_le`, `norm_duhamelIntegral_sub_le`;
* `continuous_picardFun`, `picardMap_apply` (well-definedness), `norm_picardMap_le`
  (`‖𝒯[u]‖ ≤ C ‖u₀‖ + T C L M`), `dist_picardMap_le` (`T C L`-Lipschitz in `u` on the ball),
  `dist_picardMap_init_le` (`C`-Lipschitz in `u₀`), `dist_picardMap_nonlin_le`
  (`T C`-Lipschitz in `N` for the uniform distance), and their versions for `picardBall`;
* `superposition_apply`, `lipschitzOnWith_superposition`, `norm_superposition_sub_le`.

All statements are proved (no `sorry`).
-/

open Set Metric MeasureTheory
open scoped NNReal Topology

noncomputable section

namespace Duhamel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Bounded strongly continuous families -/

/-- A family `S : ℝ → E →L[ℝ] E` of bounded operators is bounded by `C` and strongly continuous
on `[0, T]`. No semigroup law is assumed. -/
@[blueprint "def:tm-bounded-strongly-continuous"
  (title := /-- Bounded strongly continuous family -/)
  (statement := /-- Let $E$ be a real Banach space, $T\in\mathbb R$ and $C\ge0$. A family
    $(S(t))_{t\in\mathbb R}$ of bounded linear operators on $E$ is \emph{bounded by $C$ and
    strongly continuous on $[0,T]$} if $\|S(t)\|\le C$ for all $t\in[0,T]$ and, for every
    $f\in E$, the map $t\mapsto S(t)f$ is continuous from $[0,T]$ to $E$. Neither the
    semigroup law $S(s+t)=S(s)S(t)$ nor $S(0)=\mathrm{id}$ is assumed. -/)]
structure IsBoundedStronglyContinuous (S : ℝ → E →L[ℝ] E) (T : ℝ) (C : ℝ≥0) : Prop where
  /-- `‖S t‖ ≤ C` for `t ∈ [0, T]`. -/
  norm_le : ∀ t ∈ Icc (0 : ℝ) T, ‖S t‖ ≤ C
  /-- `t ↦ S t f` is continuous on `[0, T]` for every `f`. -/
  continuousOn : ∀ f : E, ContinuousOn (fun t => S t f) (Icc (0 : ℝ) T)

namespace IsBoundedStronglyContinuous

variable {S : ℝ → E →L[ℝ] E} {T T' : ℝ} {C C' : ℝ≥0}

/-- The constant family `S t = id` is bounded by `1` and strongly continuous (non-vacuity). -/
@[blueprint "def:tm-bounded-strongly-continuous"
  (statement := /-- (Example.) The constant family $S(t)=\mathrm{id}$ is bounded by $1$ and
    strongly continuous
    on $[0,T]$. -/)]
theorem id (T : ℝ) :
    IsBoundedStronglyContinuous (fun _ : ℝ => ContinuousLinearMap.id ℝ E) T 1 :=
  ⟨fun _ _ => by simpa using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E),
    fun _ => continuousOn_const⟩

/-- A family that is bounded and strongly continuous on all of `ℝ` is so on every `[0, T]`. -/
@[blueprint "def:tm-bounded-strongly-continuous"
  (statement := /-- (Global form.) If $\|S(t)\|\le C$ for all real $t$ and $t\mapsto S(t)f$ is
    continuous on
    $\mathbb R$ for every $f\in E$, then $S$ is bounded by $C$ and strongly continuous on
    $[0,T]$ for every $T$. -/)]
theorem of_continuous (hC : ∀ t, ‖S t‖ ≤ C) (hS : ∀ f : E, Continuous fun t => S t f) (T : ℝ) :
    IsBoundedStronglyContinuous S T C :=
  ⟨fun t _ => hC t, fun f => (hS f).continuousOn⟩

/-- Restriction to a shorter interval and a larger bound. -/
@[blueprint "def:tm-bounded-strongly-continuous"
  (statement := /-- (Monotonicity.) A family that is bounded by $C$ and strongly continuous on
    $[0,T]$ is
    bounded by $C'$ and strongly continuous on $[0,T']$ for $T'\le T$ and $C\le C'$. -/)]
theorem mono (h : IsBoundedStronglyContinuous S T C) (hT : T' ≤ T) (hC : C ≤ C') :
    IsBoundedStronglyContinuous S T' C' :=
  ⟨fun t ht => (h.norm_le t ⟨ht.1, ht.2.trans hT⟩).trans (by exact_mod_cast hC),
    fun f => (h.continuousOn f).mono (Icc_subset_Icc_right hT)⟩

/-- `‖S t f‖ ≤ C ‖f‖` for `t ∈ [0, T]`. -/
@[blueprint "def:tm-bounded-strongly-continuous"
  (statement := /-- (Bound.) $\|S(t)f\|\le C\|f\|$ for $t\in[0,T]$ and $f\in E$. -/)]
theorem norm_apply_le (h : IsBoundedStronglyContinuous S T C) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (f : E) : ‖S t f‖ ≤ C * ‖f‖ :=
  (S t).le_of_opNorm_le (h.norm_le t ht) f

/-- A bounded strongly continuous family is jointly continuous: `(t, f) ↦ S t f` is continuous
on `[0, T] × E`. -/
@[blueprint "lem:tm-family-joint-continuous"
  (title := /-- Joint continuity of a bounded strongly continuous family -/)
  (statement := /-- If $(S(t))$ is bounded by $C$ and strongly continuous on $[0,T]$, then
    $(t,f)\mapsto S(t)f$ is continuous on $[0,T]\times E$. -/)]
theorem continuousOn_uncurry (h : IsBoundedStronglyContinuous S T C) :
    ContinuousOn (fun p : ℝ × E => S p.1 p.2) (Icc (0 : ℝ) T ×ˢ (univ : Set E)) := by
  /-- Step 1. Fix $(t_0,f_0)\in[0,T]\times E$. The function
  $(t,f)\mapsto C\|f-f_0\|+\|S(t)f_0-S(t_0)f_0\|$ is continuous on $[0,T]\times E$ by strong
  continuity of $t\mapsto S(t)f_0$, and it vanishes at $(t_0,f_0)$; hence it tends to $0$ as
  $(t,f)\to(t_0,f_0)$ within $[0,T]\times E$. -/
  rintro ⟨t₀, f₀⟩ ht₀
  have hF : ContinuousOn
      (fun p : ℝ × E => (C : ℝ) * dist p.2 f₀ + dist (S p.1 f₀) (S t₀ f₀))
      (Icc (0 : ℝ) T ×ˢ (univ : Set E)) := by
    have h1 : ContinuousOn (fun p : ℝ × E => S p.1 f₀) (Icc (0 : ℝ) T ×ˢ (univ : Set E)) :=
      (h.continuousOn f₀).comp continuousOn_fst fun p hp => hp.1
    have h2 : ContinuousOn (fun p : ℝ × E => dist (S p.1 f₀) (S t₀ f₀))
        (Icc (0 : ℝ) T ×ˢ (univ : Set E)) :=
      (continuous_id.dist continuous_const).comp_continuousOn h1
    exact (continuous_const.mul (continuous_snd.dist continuous_const)).continuousOn.add h2
  have hlim := hF (t₀, f₀) ht₀
  simp only [ContinuousWithinAt, dist_self, mul_zero, add_zero] at hlim
  /-- Step 2. For $t\in[0,T]$,
  $\|S(t)f-S(t_0)f_0\|\le\|S(t)(f-f_0)\|+\|S(t)f_0-S(t_0)f_0\|
    \le C\|f-f_0\|+\|S(t)f_0-S(t_0)f_0\|$, so $S(t)f\to S(t_0)f_0$ by comparison
  (`tendsto\_iff\_dist\_tendsto\_zero`, `squeeze\_zero'`). -/
  refine tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ hlim)
  filter_upwards [self_mem_nhdsWithin] with p hp
  calc dist (S p.1 p.2) (S t₀ f₀)
      ≤ dist (S p.1 p.2) (S p.1 f₀) + dist (S p.1 f₀) (S t₀ f₀) := dist_triangle _ _ _
    _ ≤ C * dist p.2 f₀ + dist (S p.1 f₀) (S t₀ f₀) := by
        gcongr
        rw [dist_eq_norm, ← map_sub, dist_eq_norm]
        exact h.norm_apply_le hp.1 _

end IsBoundedStronglyContinuous

/-! ### The Duhamel integral -/

/-- The Duhamel integral `𝒦[g](t) = ∫ s in 0..t, S (t - s) (g s)`. -/
@[blueprint "def:tm-duhamel-integral"
  (title := /-- Duhamel integral -/)
  (statement := /-- For a family $(S(t))$ of bounded operators on $E$ and $g:\mathbb R\to E$,
    the Duhamel integral is $\mathcal K[g](t):=\int_0^tS(t-s)g(s)\,ds$ (a Bochner integral in
    $E$). -/)]
def duhamelIntegral (S : ℝ → E →L[ℝ] E) (g : ℝ → E) (t : ℝ) : E :=
  ∫ s in (0 : ℝ)..t, S (t - s) (g s)

section DuhamelIntegral

variable {S : ℝ → E →L[ℝ] E} {T : ℝ} {C : ℝ≥0}

/-- The integrand of the Duhamel integral is continuous on `[0, t]`. -/
@[blueprint "lem:tm-duhamel-integrand"
  (statement := /-- If $(S(t))$ is bounded and strongly continuous on $[0,T]$, $g$ is
    continuous on $[0,T]$ and $t\in[0,T]$, then $s\mapsto S(t-s)g(s)$ is continuous on
    $[0,t]$, hence integrable on $[0,t]$. -/)]
theorem continuousOn_duhamel_integrand (hS : IsBoundedStronglyContinuous S T C) {g : ℝ → E}
    (hg : ContinuousOn g (Icc (0 : ℝ) T)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ContinuousOn (fun s => S (t - s) (g s)) (Icc (0 : ℝ) t) := by
  /-- Compose the joint continuity of $(r,f)\mapsto S(r)f$ on $[0,T]\times E$ with the
  continuous map $s\mapsto(t-s,g(s))$, which sends $[0,t]$ into $[0,T]\times E$
  (`ContinuousOn.comp`, `ContinuousOn.prodMk`). -/
  have hmap : MapsTo (fun s => (t - s, g s)) (Icc (0 : ℝ) t)
      (Icc (0 : ℝ) T ×ˢ (univ : Set E)) := fun s hs =>
    ⟨⟨sub_nonneg.2 hs.2, by linarith [hs.1, ht.2]⟩, mem_univ _⟩
  exact hS.continuousOn_uncurry.comp
    ((continuous_const.sub continuous_id).continuousOn.prodMk
      (hg.mono (Icc_subset_Icc_right ht.2))) hmap

/-- The Duhamel integral of a continuous function is continuous on `[0, T]`. -/
@[blueprint "lem:tm-duhamel-continuous"
  (title := /-- Continuity of the Duhamel integral -/)
  (statement := /-- If $(S(t))$ is bounded and strongly continuous on $[0,T]$ and
    $g:[0,T]\to E$ is continuous, then $t\mapsto\int_0^tS(t-s)g(s)\,ds$ is continuous on
    $[0,T]$. -/)]
theorem continuousOn_duhamelIntegral (hS : IsBoundedStronglyContinuous S T C) {g : ℝ → E}
    (hg : ContinuousOn g (Icc (0 : ℝ) T)) :
    ContinuousOn (duhamelIntegral S g) (Icc (0 : ℝ) T) := by
  /-- Step 1. If $T<0$ the interval is empty. Otherwise let $\pi:\mathbb R\to[0,T]$ be the
  projection (`Set.projIcc`) and $\Phi(t,s):=S(\pi(t-s))\,g(\pi(s))$. By the joint
  continuity of $(r,f)\mapsto S(r)f$ on $[0,T]\times E$, $\Phi$ is continuous on
  $\mathbb R\times\mathbb R$. -/
  rcases lt_or_ge T 0 with hT | hT
  · rw [Icc_eq_empty (not_le.2 hT)]
    exact continuousOn_empty _
  let π : ℝ → ℝ := fun r => (projIcc 0 T hT r : ℝ)
  have hπc : Continuous π := continuous_subtypeVal.comp continuous_projIcc
  have hπm : ∀ r, π r ∈ Icc (0 : ℝ) T := fun r => (projIcc 0 T hT r).property
  have hπe : ∀ r ∈ Icc (0 : ℝ) T, π r = r := fun r hr => by
    simp only [π, projIcc_of_mem hT hr]
  let Φ : ℝ → ℝ → E := fun t s => S (π (t - s)) (g (π s))
  have hΦ : Continuous Φ.uncurry := by
    have h1 : Continuous fun p : ℝ × ℝ => (π (p.1 - p.2), g (π p.2)) :=
      (hπc.comp (continuous_fst.sub continuous_snd)).prodMk
        ((hg.comp_continuous hπc hπm).comp continuous_snd)
    exact hS.continuousOn_uncurry.comp_continuous h1 fun p => ⟨hπm _, mem_univ _⟩
  /-- Step 2. Hence $t\mapsto\int_0^t\Phi(t,s)\,ds$ is continuous on $\mathbb R$ (Mathlib:
  `intervalIntegral.continuous\_parametric\_intervalIntegral\_of\_continuous`, the restriction
  to the diagonal of the continuous map $(t,b)\mapsto\int_0^b\Phi(t,s)\,ds$). -/
  have hcont : Continuous fun t => ∫ s in (0 : ℝ)..t, Φ t s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΦ continuous_id
  /-- Step 3. For $t\in[0,T]$ and $s\in[0,t]$ we have $\pi(t-s)=t-s$ and $\pi(s)=s$, so the
  two integrals coincide (`intervalIntegral.integral\_congr`); conclude by
  `ContinuousOn.congr`. -/
  refine hcont.continuousOn.congr fun t ht => ?_
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  simp only [Φ]
  rw [hπe s ⟨hs.1, hs.2.trans ht.2⟩,
    hπe (t - s) ⟨sub_nonneg.2 hs.2, by linarith [hs.1, ht.2]⟩]

/-- `‖𝒦[g](t)‖ ≤ t C G` if `‖g‖ ≤ G` on `[0, t]`. -/
@[blueprint "lem:tm-duhamel-bound"
  (title := /-- Bound of the Duhamel integral -/)
  (statement := /-- If $\|S(r)\|\le C$ for $r\in[0,T]$, $t\in[0,T]$ and $\|g(s)\|\le G$ for
    $s\in[0,t]$, then $\bigl\|\int_0^tS(t-s)g(s)\,ds\bigr\|\le t\,C\,G$. -/)]
theorem norm_duhamelIntegral_le (hS : IsBoundedStronglyContinuous S T C) {g : ℝ → E} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) {G : ℝ} (hG : ∀ s ∈ Icc (0 : ℝ) t, ‖g s‖ ≤ G) :
    ‖duhamelIntegral S g t‖ ≤ t * C * G := by
  /-- For $s\in(0,t]$, $t-s\in[0,T]$ and $\|S(t-s)g(s)\|\le C\,G$; apply
  `intervalIntegral.norm\_integral\_le\_of\_norm\_le\_const` (no integrability is needed) and
  $|t-0|=t$. -/
  have hbound : ∀ s ∈ uIoc (0 : ℝ) t, ‖S (t - s) (g s)‖ ≤ C * G := fun s hs => by
    rw [uIoc_of_le ht.1] at hs
    have hts : t - s ∈ Icc (0 : ℝ) T := ⟨sub_nonneg.2 hs.2, by linarith [hs.1, ht.2]⟩
    exact (hS.norm_apply_le hts (g s)).trans
      (mul_le_mul_of_nonneg_left (hG s ⟨hs.1.le, hs.2⟩) C.coe_nonneg)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_of_nonneg ht.1] at h
  calc ‖duhamelIntegral S g t‖ ≤ C * G * t := h
    _ = t * C * G := by ring

/-- `‖𝒦[g](t) - 𝒦[g'](t)‖ ≤ t C D` if `‖g - g'‖ ≤ D` on `[0, t]`, for continuous `g`, `g'`. -/
@[blueprint "lem:tm-duhamel-lipschitz"
  (title := /-- Lipschitz bound of the Duhamel integral -/)
  (statement := /-- If $(S(t))$ is bounded by $C$ and strongly continuous on $[0,T]$,
    $g,g'$ are continuous on $[0,T]$, $t\in[0,T]$ and $\|g(s)-g'(s)\|\le D$ for $s\in[0,t]$,
    then $\bigl\|\int_0^tS(t-s)g(s)\,ds-\int_0^tS(t-s)g'(s)\,ds\bigr\|\le t\,C\,D$. -/)]
theorem norm_duhamelIntegral_sub_le (hS : IsBoundedStronglyContinuous S T C) {g g' : ℝ → E}
    (hg : ContinuousOn g (Icc (0 : ℝ) T)) (hg' : ContinuousOn g' (Icc (0 : ℝ) T)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) {D : ℝ} (hD : ∀ s ∈ Icc (0 : ℝ) t, ‖g s - g' s‖ ≤ D) :
    ‖duhamelIntegral S g t - duhamelIntegral S g' t‖ ≤ t * C * D := by
  /-- Both integrands are continuous on $[0,t]$, hence interval integrable
  (`ContinuousOn.intervalIntegrable`, with `Set.uIcc\_of\_le`), so the difference of the
  integrals is the integral of $s\mapsto S(t-s)(g(s)-g'(s))$
  (`intervalIntegral.integral\_sub`, `map\_sub`); apply the bound of the Duhamel integral to
  $g-g'$. -/
  have hi : IntervalIntegrable (fun s => S (t - s) (g s)) volume 0 t :=
    ((continuousOn_duhamel_integrand hS hg ht).mono (uIcc_of_le ht.1).subset).intervalIntegrable
  have hi' : IntervalIntegrable (fun s => S (t - s) (g' s)) volume 0 t :=
    ((continuousOn_duhamel_integrand hS hg' ht).mono (uIcc_of_le ht.1).subset).intervalIntegrable
  have heq : duhamelIntegral S g t - duhamelIntegral S g' t =
      duhamelIntegral S (fun s => g s - g' s) t := by
    simp only [duhamelIntegral, map_sub]
    exact (intervalIntegral.integral_sub hi hi').symm
  rw [heq]
  exact norm_duhamelIntegral_le hS ht hD

end DuhamelIntegral

/-! ### The Picard map on `C([0, T], E)` -/

/-- The Picard map as a plain function on `[0, T]`:
`t ↦ S t u₀ + ∫ s in 0..t, S (t - s) (N (u s))`, where `u` is extended to `ℝ` by
`Set.IccExtend` (only its values on `[0, t]` matter). -/
@[blueprint "def:tm-picard-fun"
  (statement := /-- For a family $(S(t))$ of bounded operators on $E$, a map $N:E\to E$,
    $u_0\in E$ and $u\in C([0,T];E)$, the Picard map is the function
    \[
      [0,T]\ni t\longmapsto S(t)u_0+\int_0^tS(t-s)N(u(s))\,ds\in E .
    \] -/)]
def picardFun (S : ℝ → E →L[ℝ] E) (N : E → E) {T : ℝ} (u₀ : E) (u : C(Icc (0 : ℝ) T, E))
    (t : Icc (0 : ℝ) T) : E :=
  S t u₀ + duhamelIntegral S (fun s => N (IccExtend (t.property.1.trans t.property.2) u s)) t

@[blueprint "def:tm-picard-fun"
  (statement := /-- (Formula.) For $T\ge0$ and $t\in[0,T]$ the value is
    $S(t)u_0+\int_0^tS(t-s)N(u(s))\,ds$,
    where $u$ is extended to $\mathbb R$ by constants. -/)]
theorem picardFun_eq (S : ℝ → E →L[ℝ] E) (N : E → E) {T : ℝ} (hT : 0 ≤ T) (u₀ : E)
    (u : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) :
    picardFun S N u₀ u t = S t u₀ + ∫ s in (0 : ℝ)..t, S (t - s) (N (IccExtend hT u s)) :=
  rfl

/-- The Picard map `u ↦ (t ↦ S t u₀ + ∫ s in 0..t, S (t - s) (N (u s)))` on `C([0, T], E)`.
The definition is total: it is `0` when the function is not continuous
(see `picardMap_apply`). -/
@[blueprint "def:tm-picard-map"
  (title := /-- Picard map -/)
  (statement := /-- The Picard map $\mathcal T_{u_0}:C([0,T];E)\to C([0,T];E)$ of a bounded
    strongly continuous family $(S(t))$ and a nonlinearity $N:E\to E$ is
    \[
      \mathcal T_{u_0}[u](t):=S(t)u_0+\int_0^tS(t-s)N(u(s))\,ds .
    \]
    (In Lean the definition is total: it is $0$ if this function of $t$ is not
    continuous.) -/)]
def picardMap (S : ℝ → E →L[ℝ] E) (N : E → E) {T : ℝ} (u₀ : E) (u : C(Icc (0 : ℝ) T, E)) :
    C(Icc (0 : ℝ) T, E) :=
  open Classical in
  if h : Continuous (picardFun S N u₀ u) then ⟨picardFun S N u₀ u, h⟩ else 0

/-- The Picard map as a self-map of the closed ball of radius `M` of `C([0, T], E)`. The
definition is total: it returns `u` when `picardMap S N u₀ u` is not in the ball
(see `picardBall_coe`). -/
@[blueprint "def:tm-picard-ball"
  (title := /-- Picard map on a ball -/)
  (statement := /-- For $M\in\mathbb R$, the Picard map restricted to the closed ball
    $U_M:=\{u\in C([0,T];E):\|u\|_\infty\le M\}$, as a map $U_M\to U_M$. (In Lean the
    definition is total: it returns $u$ if $\mathcal T_{u_0}[u]\notin U_M$.) -/)]
def picardBall (S : ℝ → E →L[ℝ] E) (N : E → E) {T : ℝ} (M : ℝ) (u₀ : E)
    (u : closedBall (0 : C(Icc (0 : ℝ) T, E)) M) : closedBall (0 : C(Icc (0 : ℝ) T, E)) M :=
  open Classical in
  if h : picardMap S N u₀ (u : C(Icc (0 : ℝ) T, E)) ∈ closedBall (0 : C(Icc (0 : ℝ) T, E)) M
  then ⟨picardMap S N u₀ u, h⟩ else u

section Picard

variable {S : ℝ → E →L[ℝ] E} {N N' : E → E} {T M R : ℝ} {C L : ℝ≥0}

/-- **Well-definedness of the Picard map**: `t ↦ S t u₀ + ∫ s in 0..t, S (t - s) (N (u s))` is
continuous on `[0, T]` when `S` is bounded and strongly continuous and `N` is continuous on a
set containing the values of `u`. -/
@[blueprint "lem:tm-picard-continuous"
  (title := /-- The Picard map is well defined -/)
  (statement := /-- Let $(S(t))$ be bounded and strongly continuous on $[0,T]$,
    $u\in C([0,T];E)$, and let $N:E\to E$ be continuous on a set $K\subset E$ containing the
    values of $u$. Then, for every $u_0\in E$,
    $t\mapsto S(t)u_0+\int_0^tS(t-s)N(u(s))\,ds$ is continuous from $[0,T]$ to $E$. -/)]
theorem continuous_picardFun (hS : IsBoundedStronglyContinuous S T C) {K : Set E}
    (hN : ContinuousOn N K) (u₀ : E) {u : C(Icc (0 : ℝ) T, E)} (hu : ∀ t, u t ∈ K) :
    Continuous (picardFun S N u₀ u) := by
  /-- Step 1. If $T<0$ the domain is empty. Otherwise $t\mapsto S(t)u_0$ is continuous on
  $[0,T]$ by strong continuity. -/
  rcases lt_or_ge T 0 with hT | hT
  · have : IsEmpty (Icc (0 : ℝ) T) := isEmpty_coe_sort.2 (Icc_eq_empty (not_le.2 hT))
    exact continuous_iff_continuousAt.2 fun t => isEmptyElim t
  /-- Step 2. $g(s):=N(u(\pi(s)))$, with $\pi$ the projection onto $[0,T]$, is continuous on
  $\mathbb R$ (`Continuous.Icc\_extend'`, `ContinuousOn.comp\_continuous`), so its Duhamel
  integral is continuous on $[0,T]$. The Picard map is the restriction to $[0,T]$ of the sum
  of the two functions (`continuousOn\_iff\_continuous\_domRestrict`). -/
  have hg : Continuous fun s => N (IccExtend hT u s) :=
    hN.comp_continuous u.continuous.Icc_extend' fun s => hu _
  exact continuousOn_iff_continuous_domRestrict.1
    ((hS.continuousOn u₀).add (continuousOn_duhamelIntegral hS hg.continuousOn))

/-- The Picard map has the Duhamel form (the junk branch of the definition is not taken). -/
@[blueprint "lem:tm-picard-continuous"
  (statement := /-- Under the same hypotheses,
    $\mathcal T_{u_0}[u](t)=S(t)u_0+\int_0^tS(t-s)N(u(s))\,ds$ for $t\in[0,T]$. -/)]
theorem picardMap_apply (hS : IsBoundedStronglyContinuous S T C) {K : Set E}
    (hN : ContinuousOn N K) (u₀ : E) {u : C(Icc (0 : ℝ) T, E)} (hu : ∀ t, u t ∈ K)
    (t : Icc (0 : ℝ) T) : picardMap S N u₀ u t = picardFun S N u₀ u t := by
  rw [picardMap, dite_eq_left (continuous_picardFun hS hN u₀ hu)]
  rfl

/-- **Sup-norm bound of the Picard map**: `‖𝒯_{u₀}[u]‖ ≤ C ‖u₀‖ + T C L M` for `‖u‖ ≤ M`, when
`N` is `L`-Lipschitz on the ball of radius `M` and `N 0 = 0`. -/
@[blueprint "lem:tm-picard-bound"
  (title := /-- Sup-norm bound of the Picard map -/)
  (statement := /-- Let $T\ge0$, let $(S(t))$ be bounded by $C$ and strongly continuous on
    $[0,T]$, and let $N:E\to E$ satisfy $N(0)=0$ and be $L$-Lipschitz on the closed ball
    $\overline B_M(0)\subset E$. Then for $u\in C([0,T];E)$ with $\|u\|_\infty\le M$ and
    $u_0\in E$,
    \[
      \|\mathcal T_{u_0}[u]\|_\infty\le C\|u_0\|+T\,C\,L\,M .
    \] -/)]
theorem norm_picardMap_le (hS : IsBoundedStronglyContinuous S T C) (hT : 0 ≤ T)
    (hN : LipschitzOnWith L N (closedBall 0 M)) (hN0 : N 0 = 0) (u₀ : E)
    {u : C(Icc (0 : ℝ) T, E)} (hu : ‖u‖ ≤ M) :
    ‖picardMap S N u₀ u‖ ≤ C * ‖u₀‖ + T * C * L * M := by
  /-- Step 1. $N$ is continuous on $\overline B_M(0)$, which contains the values of $u$
  (`ContinuousMap.norm\_coe\_le\_norm`), so the Picard map has the Duhamel form. Moreover
  $M\ge\|u\|\ge0$, so $0\in\overline B_M(0)$. -/
  have hM : 0 ≤ M := (norm_nonneg u).trans hu
  have huK : ∀ t, u t ∈ closedBall (0 : E) M := fun t =>
    mem_closedBall_zero_iff.2 ((u.norm_coe_le_norm t).trans hu)
  have h0 : (0 : E) ∈ closedBall (0 : E) M := mem_closedBall_self hM
  /-- Step 2. For $t\in[0,T]$: $\|S(t)u_0\|\le C\|u_0\|$, and
  $\|N(u(s))\|=\|N(u(s))-N(0)\|\le L\|u(s)\|\le LM$, so the Duhamel integral is bounded by
  $t\,C\,LM\le T\,C\,L\,M$. Conclude with `ContinuousMap.norm\_le`. -/
  have hCL : (0 : ℝ) ≤ C * L * M := mul_nonneg (mul_nonneg C.coe_nonneg L.coe_nonneg) hM
  have hrhs : 0 ≤ (C : ℝ) * ‖u₀‖ + T * C * L * M := by
    have : 0 ≤ T * (C * L * M) := mul_nonneg hT hCL
    have : 0 ≤ (C : ℝ) * ‖u₀‖ := mul_nonneg C.coe_nonneg (norm_nonneg _)
    nlinarith
  refine (ContinuousMap.norm_le _ hrhs).2 fun t => ?_
  rw [picardMap_apply hS hN.continuousOn u₀ huK, picardFun]
  have hNb : ∀ s ∈ Icc (0 : ℝ) t, ‖N (IccExtend hT u s)‖ ≤ L * M := fun s _ => by
    have hx : IccExtend hT u s ∈ closedBall (0 : E) M := huK _
    have h := hN.dist_le_mul _ hx _ h0
    rw [hN0, dist_zero_right, dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) L.coe_nonneg)
  have hK := norm_duhamelIntegral_le hS t.property hNb
  have ht : (t : ℝ) * (C * L * M) ≤ T * (C * L * M) :=
    mul_le_mul_of_nonneg_right t.property.2 hCL
  calc ‖S t u₀ + duhamelIntegral S (fun s => N (IccExtend hT u s)) t‖
      ≤ ‖S t u₀‖ + ‖duhamelIntegral S (fun s => N (IccExtend hT u s)) t‖ := norm_add_le _ _
    _ ≤ C * ‖u₀‖ + t * C * (L * M) := add_le_add (hS.norm_apply_le t.property u₀) hK
    _ ≤ C * ‖u₀‖ + T * C * L * M := by linarith

/-- **Lipschitz bound in `u`**: `‖𝒯_{u₀}[u] - 𝒯_{u₀}[v]‖ ≤ T C L ‖u - v‖` on the ball of
radius `M`. -/
@[blueprint "lem:tm-picard-lipschitz"
  (title := /-- Lipschitz bound of the Picard map -/)
  (statement := /-- Let $T\ge0$, let $(S(t))$ be bounded by $C$ and strongly continuous on
    $[0,T]$, and let $N$ be $L$-Lipschitz on $\overline B_M(0)\subset E$. Then for
    $u,v\in C([0,T];E)$ with $\|u\|_\infty,\|v\|_\infty\le M$ and $u_0\in E$,
    \[
      \|\mathcal T_{u_0}[u]-\mathcal T_{u_0}[v]\|_\infty\le T\,C\,L\,\|u-v\|_\infty .
    \] -/)]
theorem dist_picardMap_le (hS : IsBoundedStronglyContinuous S T C) (hT : 0 ≤ T)
    (hN : LipschitzOnWith L N (closedBall 0 M)) (u₀ : E) {u v : C(Icc (0 : ℝ) T, E)}
    (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    dist (picardMap S N u₀ u) (picardMap S N u₀ v) ≤ T * C * L * dist u v := by
  /-- Both Picard maps have the Duhamel form and the terms $S(t)u_0$ cancel. With
  $g(s)=N(u(s))$, $g'(s)=N(v(s))$ we have
  $\|g(s)-g'(s)\|\le L\|u(s)-v(s)\|\le L\|u-v\|_\infty$ (`ContinuousMap.dist\_apply\_le\_dist`),
  so the Lipschitz bound of the Duhamel integral gives
  $\|\mathcal T_{u_0}[u](t)-\mathcal T_{u_0}[v](t)\|\le t\,C\,L\|u-v\|_\infty$; conclude with
  `ContinuousMap.dist\_le`. -/
  have hK : ∀ {w : C(Icc (0 : ℝ) T, E)}, ‖w‖ ≤ M → ∀ t, w t ∈ closedBall (0 : E) M :=
    fun {w} hw t => mem_closedBall_zero_iff.2 ((w.norm_coe_le_norm t).trans hw)
  have hg : ∀ {w : C(Icc (0 : ℝ) T, E)}, ‖w‖ ≤ M →
      ContinuousOn (fun s => N (IccExtend hT w s)) (Icc (0 : ℝ) T) := fun {w} hw =>
    (hN.continuousOn.comp_continuous w.continuous.Icc_extend' fun s => hK hw _).continuousOn
  have hCL : (0 : ℝ) ≤ C * (L * dist u v) :=
    mul_nonneg C.coe_nonneg (mul_nonneg L.coe_nonneg dist_nonneg)
  have hrhs : 0 ≤ T * C * L * dist u v := by
    have : 0 ≤ T * (C * (L * dist u v)) := mul_nonneg hT hCL
    nlinarith
  refine (ContinuousMap.dist_le hrhs).2 fun t => ?_
  rw [picardMap_apply hS hN.continuousOn u₀ (hK hu), picardMap_apply hS hN.continuousOn u₀ (hK hv),
    picardFun, picardFun, dist_add_left, dist_eq_norm]
  have hD : ∀ s ∈ Icc (0 : ℝ) t,
      ‖N (IccExtend hT u s) - N (IccExtend hT v s)‖ ≤ L * dist u v := fun s _ => by
    rw [← dist_eq_norm]
    exact (hN.dist_le_mul _ (hK hu _) _ (hK hv _)).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) L.coe_nonneg)
  have h := norm_duhamelIntegral_sub_le hS (hg hu) (hg hv) t.property hD
  have ht : (t : ℝ) * (C * (L * dist u v)) ≤ T * (C * (L * dist u v)) :=
    mul_le_mul_of_nonneg_right t.property.2 hCL
  exact h.trans (by linarith)

/-- **Lipschitz bound in `u₀`**: `‖𝒯_{u₀}[u] - 𝒯_{v₀}[u]‖ ≤ C ‖u₀ - v₀‖`. This needs no
hypothesis on `N` or `u`: the two functions differ by `t ↦ S t (u₀ - v₀)`, so either both
are continuous or both take the junk value. -/
@[blueprint "lem:tm-picard-init"
  (title := /-- Lipschitz dependence of the Picard map on the initial datum -/)
  (statement := /-- Let $(S(t))$ be bounded by $C$ and strongly continuous on $[0,T]$. Then
    for all $u_0,v_0\in E$ and $u\in C([0,T];E)$,
    \[
      \|\mathcal T_{u_0}[u]-\mathcal T_{v_0}[u]\|_\infty\le C\|u_0-v_0\| ,
    \]
    since $\mathcal T_{u_0}[u](t)-\mathcal T_{v_0}[u](t)=S(t)(u_0-v_0)$. -/)]
theorem dist_picardMap_init_le (hS : IsBoundedStronglyContinuous S T C) (N : E → E)
    (u₀ v₀ : E) (u : C(Icc (0 : ℝ) T, E)) :
    dist (picardMap S N u₀ u) (picardMap S N v₀ u) ≤ C * dist u₀ v₀ := by
  /-- Step 1. `picardFun S N u₀ u t - picardFun S N v₀ u t = S t (u₀ - v₀)` for every $t$
  (the Duhamel integrals are the same), and $t\mapsto S(t)(u_0-v_0)$ is continuous on
  $[0,T]$. Hence `picardFun S N u₀ u` is continuous if and only if `picardFun S N v₀ u`
  is. -/
  have hc : Continuous fun t : Icc (0 : ℝ) T => S t (u₀ - v₀) :=
    continuousOn_iff_continuous_domRestrict.1 (hS.continuousOn (u₀ - v₀))
  have heq : ∀ t, picardFun S N u₀ u t = S t (u₀ - v₀) + picardFun S N v₀ u t := fun t => by
    simp only [picardFun, map_sub]
    abel
  have hrhs : 0 ≤ (C : ℝ) * dist u₀ v₀ := mul_nonneg C.coe_nonneg dist_nonneg
  /-- Step 2. If neither is continuous, both Picard maps are $0$ and the distance is $0$.
  If both are, the difference at $t$ is $S(t)(u_0-v_0)$, of norm $\le C\|u_0-v_0\|$
  (`ContinuousMap.dist\_le`). -/
  by_cases hv : Continuous (picardFun S N v₀ u)
  · have hu : Continuous (picardFun S N u₀ u) := by
      rw [funext heq]
      exact hc.add hv
    rw [picardMap, picardMap, dite_eq_left hu, dite_eq_left hv]
    refine (ContinuousMap.dist_le hrhs).2 fun t => ?_
    rw [ContinuousMap.coe_mk, ContinuousMap.coe_mk, heq t, dist_eq_norm, add_sub_cancel_right,
      dist_eq_norm]
    exact hS.norm_apply_le t.property _
  · have hu : ¬ Continuous (picardFun S N u₀ u) := fun hu => hv <| by
      have h : picardFun S N v₀ u = fun t => picardFun S N u₀ u t - S t (u₀ - v₀) :=
        funext fun t => by rw [heq t, add_sub_cancel_left]
      rw [h]
      exact hu.sub hc
    rw [picardMap, picardMap, dite_eq_right hu, dite_eq_right hv, dist_self]
    exact hrhs

/-- **Lipschitz bound in the nonlinearity**: `‖𝒯^N_{u₀}[u] - 𝒯^{N'}_{u₀}[u]‖ ≤ T C η` if
`‖N f - N' f‖ ≤ η` on a set containing the values of `u`. -/
@[blueprint "lem:tm-picard-nonlin"
  (title := /-- Lipschitz dependence of the Picard map on the nonlinearity -/)
  (statement := /-- Let $T\ge0$, let $(S(t))$ be bounded by $C$ and strongly continuous on
    $[0,T]$, let $u\in C([0,T];E)$ take its values in $K\subset E$, and let $N,N':E\to E$ be
    continuous on $K$ with $\|N(f)-N'(f)\|\le\eta$ for $f\in K$. Then, for every $u_0\in E$,
    \[
      \|\mathcal T^{N}_{u_0}[u]-\mathcal T^{N'}_{u_0}[u]\|_\infty\le T\,C\,\eta .
    \] -/)]
theorem dist_picardMap_nonlin_le (hS : IsBoundedStronglyContinuous S T C) (hT : 0 ≤ T)
    {K : Set E} (hN : ContinuousOn N K) (hN' : ContinuousOn N' K) (u₀ : E)
    {u : C(Icc (0 : ℝ) T, E)} (hu : ∀ t, u t ∈ K) {η : ℝ} (hη : ∀ f ∈ K, ‖N f - N' f‖ ≤ η) :
    dist (picardMap S N u₀ u) (picardMap S N' u₀ u) ≤ T * C * η := by
  /-- Both Picard maps have the Duhamel form and the terms $S(t)u_0$ cancel; the Lipschitz
  bound of the Duhamel integral with $g(s)=N(u(s))$, $g'(s)=N'(u(s))$ and $D=\eta$ gives the
  bound $t\,C\,\eta\le T\,C\,\eta$ at every $t$ ($\eta\ge0$ because $[0,T]$ is nonempty).
  Conclude with `ContinuousMap.dist\_le`. -/
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη _ (hu ⟨0, le_rfl, hT⟩))
  have hCη : (0 : ℝ) ≤ C * η := mul_nonneg C.coe_nonneg hη0
  have hg : ∀ {N₁ : E → E}, ContinuousOn N₁ K →
      ContinuousOn (fun s => N₁ (IccExtend hT u s)) (Icc (0 : ℝ) T) := fun {N₁} hN₁ =>
    (hN₁.comp_continuous u.continuous.Icc_extend' fun s => hu _).continuousOn
  refine (ContinuousMap.dist_le (mul_nonneg (mul_nonneg hT C.coe_nonneg) hη0)).2 fun t => ?_
  rw [picardMap_apply hS hN u₀ hu, picardMap_apply hS hN' u₀ hu, picardFun, picardFun,
    dist_add_left, dist_eq_norm]
  have h := norm_duhamelIntegral_sub_le hS (hg hN) (hg hN') t.property
    (D := η) fun s _ => hη _ (hu _)
  have ht : (t : ℝ) * (C * η) ≤ T * (C * η) := mul_le_mul_of_nonneg_right t.property.2 hCη
  exact h.trans (by linarith)

/-! ### The Picard map on a ball -/

/-- **Self-map**: under `C * R + T * C * L * M ≤ M` and `‖u₀‖ ≤ R`, the Picard map sends the
ball of radius `M` of `C([0, T], E)` into itself. -/
@[blueprint "lem:tm-picard-self-map"
  (title := /-- The Picard map preserves the ball -/)
  (statement := /-- Let $T\ge0$, let $(S(t))$ be bounded by $C$ and strongly continuous on
    $[0,T]$, let $N(0)=0$ and $N$ be $L$-Lipschitz on $\overline B_M(0)\subset E$, and assume
    $C R+T\,C\,L\,M\le M$. Then for $\|u_0\|\le R$ and $\|u\|_\infty\le M$,
    $\|\mathcal T_{u_0}[u]\|_\infty\le M$. -/)]
theorem picardMap_mem_closedBall (hS : IsBoundedStronglyContinuous S T C) (hT : 0 ≤ T)
    (hN : LipschitzOnWith L N (closedBall 0 M)) (hN0 : N 0 = 0)
    (hself : C * R + T * C * L * M ≤ M) {u₀ : E} (hu₀ : ‖u₀‖ ≤ R)
    {u : C(Icc (0 : ℝ) T, E)} (hu : u ∈ closedBall (0 : C(Icc (0 : ℝ) T, E)) M) :
    picardMap S N u₀ u ∈ closedBall (0 : C(Icc (0 : ℝ) T, E)) M := by
  /-- By the sup-norm bound,
  $\|\mathcal T_{u_0}[u]\|\le C\|u_0\|+T\,C\,L\,M\le CR+T\,C\,L\,M\le M$
  (`mem\_closedBall\_zero\_iff`). -/
  refine mem_closedBall_zero_iff.2
    ((norm_picardMap_le hS hT hN hN0 u₀ (mem_closedBall_zero_iff.1 hu)).trans ?_)
  have h : (C : ℝ) * ‖u₀‖ ≤ C * R := mul_le_mul_of_nonneg_left hu₀ C.coe_nonneg
  linarith

/-- Under the self-map condition, `picardBall` is the Picard map (the junk branch of the
definition is not taken). -/
@[blueprint "lem:tm-picard-self-map"
  (statement := /-- Under the same hypotheses the Picard map on the ball $U_M$ is the
    restriction of $\mathcal T_{u_0}$. -/)]
theorem picardBall_coe (hS : IsBoundedStronglyContinuous S T C) (hT : 0 ≤ T)
    (hN : LipschitzOnWith L N (closedBall 0 M)) (hN0 : N 0 = 0)
    (hself : C * R + T * C * L * M ≤ M) {u₀ : E} (hu₀ : ‖u₀‖ ≤ R)
    (u : closedBall (0 : C(Icc (0 : ℝ) T, E)) M) :
    (picardBall S N M u₀ u : C(Icc (0 : ℝ) T, E)) = picardMap S N u₀ u := by
  rw [picardBall, dite_eq_left (picardMap_mem_closedBall hS hT hN hN0 hself hu₀ u.property)]

/-- Under the self-map condition, `picardBall` has the Duhamel form. -/
@[blueprint "lem:tm-picard-self-map"
  (statement := /-- Under the same hypotheses, for $u\in U_M$ and $t\in[0,T]$ the Picard map
    on the ball is $S(t)u_0+\int_0^tS(t-s)N(u(s))\,ds$. -/)]
theorem picardBall_apply (hS : IsBoundedStronglyContinuous S T C) (hT : 0 ≤ T)
    (hN : LipschitzOnWith L N (closedBall 0 M)) (hN0 : N 0 = 0)
    (hself : C * R + T * C * L * M ≤ M) {u₀ : E} (hu₀ : ‖u₀‖ ≤ R)
    (u : closedBall (0 : C(Icc (0 : ℝ) T, E)) M) (t : Icc (0 : ℝ) T) :
    (picardBall S N M u₀ u : C(Icc (0 : ℝ) T, E)) t =
      S t u₀ + ∫ s in (0 : ℝ)..t,
        S (t - s) (N (IccExtend hT (u : C(Icc (0 : ℝ) T, E)) s)) := by
  /-- Combine `picardBall\_coe` with the Duhamel form of the Picard map: $N$ is continuous on
  $\overline B_M(0)$ (`LipschitzOnWith.continuousOn`), which contains the values of $u$. -/
  rw [picardBall_coe hS hT hN hN0 hself hu₀,
    picardMap_apply hS hN.continuousOn u₀ fun s => mem_closedBall_zero_iff.2
      (((u : C(Icc (0 : ℝ) T, E)).norm_coe_le_norm s).trans
        (mem_closedBall_zero_iff.1 u.property))]
  rfl

/-- **Contraction on the ball**: `picardBall` is `T C L`-Lipschitz in `u`. -/
@[blueprint "lem:tm-picard-ball-lipschitz"
  (title := /-- Lipschitz bound of the Picard map on the ball -/)
  (statement := /-- Under the hypotheses of the self-map lemma, for $\|u_0\|\le R$ and
    $u,v\in U_M$,
    $\|\mathcal T_{u_0}[u]-\mathcal T_{u_0}[v]\|_\infty\le T\,C\,L\,\|u-v\|_\infty$. -/)]
theorem dist_picardBall_le (hS : IsBoundedStronglyContinuous S T C) (hT : 0 ≤ T)
    (hN : LipschitzOnWith L N (closedBall 0 M)) (hN0 : N 0 = 0)
    (hself : C * R + T * C * L * M ≤ M) {u₀ : E} (hu₀ : ‖u₀‖ ≤ R)
    (u v : closedBall (0 : C(Icc (0 : ℝ) T, E)) M) :
    dist (picardBall S N M u₀ u) (picardBall S N M u₀ v) ≤ T * C * L * dist u v := by
  rw [Subtype.dist_eq, Subtype.dist_eq, picardBall_coe hS hT hN hN0 hself hu₀,
    picardBall_coe hS hT hN hN0 hself hu₀]
  exact dist_picardMap_le hS hT hN u₀ (mem_closedBall_zero_iff.1 u.property)
    (mem_closedBall_zero_iff.1 v.property)

/-- **Lipschitz dependence on the initial datum on the ball**: `picardBall` is `C`-Lipschitz
in `u₀`. -/
@[blueprint "lem:tm-picard-ball-init"
  (title := /-- Dependence on the initial datum, on the ball -/)
  (statement := /-- Under the hypotheses of the self-map lemma, for $\|u_0\|,\|v_0\|\le R$ and
    $u\in U_M$,
    $\|\mathcal T_{u_0}[u]-\mathcal T_{v_0}[u]\|_\infty\le C\|u_0-v_0\|$. -/)]
theorem dist_picardBall_init_le (hS : IsBoundedStronglyContinuous S T C) (hT : 0 ≤ T)
    (hN : LipschitzOnWith L N (closedBall 0 M)) (hN0 : N 0 = 0)
    (hself : C * R + T * C * L * M ≤ M) {u₀ v₀ : E} (hu₀ : ‖u₀‖ ≤ R) (hv₀ : ‖v₀‖ ≤ R)
    (u : closedBall (0 : C(Icc (0 : ℝ) T, E)) M) :
    dist (picardBall S N M u₀ u) (picardBall S N M v₀ u) ≤ C * dist u₀ v₀ := by
  rw [Subtype.dist_eq, picardBall_coe hS hT hN hN0 hself hu₀,
    picardBall_coe hS hT hN hN0 hself hv₀]
  exact dist_picardMap_init_le hS N u₀ v₀ u

/-- **Lipschitz dependence on the nonlinearity on the ball**: if `‖N f - N' f‖ ≤ η` on the
ball of radius `M` of `E`, then `picardBall` for `N` and for `N'` differ by at most `T C η`. -/
@[blueprint "lem:tm-picard-ball-nonlin"
  (title := /-- Dependence on the nonlinearity, on the ball -/)
  (statement := /-- Let $N,N'$ both satisfy the hypotheses of the self-map lemma and
    $\|N(f)-N'(f)\|\le\eta$ for $f\in\overline B_M(0)\subset E$. Then for $\|u_0\|\le R$ and
    $u\in U_M$,
    $\|\mathcal T^{N}_{u_0}[u]-\mathcal T^{N'}_{u_0}[u]\|_\infty\le T\,C\,\eta$. -/)]
theorem dist_picardBall_nonlin_le (hS : IsBoundedStronglyContinuous S T C) (hT : 0 ≤ T)
    (hN : LipschitzOnWith L N (closedBall 0 M)) (hN0 : N 0 = 0)
    (hN' : LipschitzOnWith L N' (closedBall 0 M)) (hN'0 : N' 0 = 0)
    (hself : C * R + T * C * L * M ≤ M) {u₀ : E} (hu₀ : ‖u₀‖ ≤ R)
    {η : ℝ} (hη : ∀ f ∈ closedBall (0 : E) M, ‖N f - N' f‖ ≤ η)
    (u : closedBall (0 : C(Icc (0 : ℝ) T, E)) M) :
    dist (picardBall S N M u₀ u) (picardBall S N' M u₀ u) ≤ T * C * η := by
  rw [Subtype.dist_eq, picardBall_coe hS hT hN hN0 hself hu₀,
    picardBall_coe hS hT hN' hN'0 hself hu₀]
  refine dist_picardMap_nonlin_le hS hT hN.continuousOn hN'.continuousOn u₀ (fun t => ?_) hη
  exact mem_closedBall_zero_iff.2
    (((u : C(Icc (0 : ℝ) T, E)).norm_coe_le_norm t).trans (mem_closedBall_zero_iff.1 u.property))

end Picard

/-! ### The superposition operator on `C(X, ℝ)` -/

section Superposition

variable {X : Type*} [TopologicalSpace X]

/-- The superposition (Nemytskii) operator `f ↦ F ∘ f` on `C(X, ℝ)` of a function
`F : ℝ → ℝ`. The definition is total: it is `0` when `F ∘ f` is not continuous. -/
@[blueprint "def:tm-superposition"
  (title := /-- Superposition operator -/)
  (statement := /-- For $F:\mathbb R\to\mathbb R$ and $f\in C(X,\mathbb R)$ the superposition
    operator is $N_F(f):=F\circ f$, i.e. $N_F(f)(x)=F(f(x))$: the nonlinearity $F(u)$ of the
    equation acts pointwise. (In Lean the definition is total: $N_F(f):=0$ if $F\circ f$ is
    not continuous; if $F$ is continuous on $[-M,M]$ this does not happen for
    $\|f\|_\infty\le M$.) -/)]
def superposition (F : ℝ → ℝ) (f : C(X, ℝ)) : C(X, ℝ) :=
  open Classical in if h : Continuous (F ∘ f) then ⟨F ∘ f, h⟩ else 0

/-- For a continuous `F` the superposition operator is the composition, for every `f`. -/
@[blueprint "lem:tm-superposition-apply"
  (statement := /-- (Continuous $F$.) If $F$ is continuous on $\mathbb R$, then $N_F(f)(x)=F(f(x))$
    for every
    $f\in C(X)$ and $x\in X$. -/)]
theorem superposition_apply_of_continuous {F : ℝ → ℝ} (hF : Continuous F) (f : C(X, ℝ))
    (x : X) : superposition F f x = F (f x) := by
  rw [superposition, dite_eq_left (hF.comp f.continuous)]
  rfl

/-- `N_F(0)` is the constant function `F 0`. -/
@[blueprint "lem:tm-superposition-zero"
  (statement := /-- $N_F(0)$ is the constant function with value $F(0)$; in particular $N_F(0)=0$
    if $F(0)=0$.
    -/)]
theorem superposition_zero_apply (F : ℝ → ℝ) (x : X) :
    superposition F (0 : C(X, ℝ)) x = F 0 := by
  have h : Continuous (F ∘ (0 : C(X, ℝ))) := by
    have : F ∘ (0 : C(X, ℝ)) = fun _ => F 0 := rfl
    rw [this]
    exact continuous_const
  rw [superposition, dite_eq_left h]
  rfl

/-- `N_F(0) = 0` if `F 0 = 0`. -/
@[blueprint "lem:tm-superposition-zero"
  (statement := /-- (Vanishing.) If $F(0)=0$, then $N_F(0)=0$. -/)]
theorem superposition_zero {F : ℝ → ℝ} (hF0 : F 0 = 0) :
    superposition F (0 : C(X, ℝ)) = 0 := by
  ext x
  rw [superposition_zero_apply, hF0]
  rfl

variable [CompactSpace X] {F G : ℝ → ℝ} {M : ℝ} {L : ℝ≥0}

/-- If `F` is continuous on `[-M, M]` and `‖f‖ ≤ M`, then `F ∘ f` is continuous. -/
@[blueprint "lem:tm-superposition-apply"
  (statement := /-- (Continuity.) If $F$ is continuous on $[-M,M]$ and $\|f\|_\infty\le M$, then
    $F\circ f$ is
    continuous. -/)]
theorem continuous_comp_of_norm_le (hF : ContinuousOn F (Icc (-M) M)) {f : C(X, ℝ)}
    (hf : ‖f‖ ≤ M) : Continuous (F ∘ f) :=
  hF.comp_continuous f.continuous fun x =>
    abs_le.1 ((Real.norm_eq_abs _ ▸ f.norm_coe_le_norm x).trans hf)

/-- On the ball of radius `M` the superposition operator of a function that is continuous on
`[-M, M]` is the composition. -/
@[blueprint "lem:tm-superposition-apply"
  (statement := /-- If $F$ is continuous on $[-M,M]$ and $\|f\|_\infty\le M$, then
    $N_F(f)(x)=F(f(x))$ for all $x\in X$. -/)]
theorem superposition_apply (hF : ContinuousOn F (Icc (-M) M)) {f : C(X, ℝ)} (hf : ‖f‖ ≤ M)
    (x : X) : superposition F f x = F (f x) := by
  rw [superposition, dite_eq_left (continuous_comp_of_norm_le hF hf)]
  rfl

/-- The superposition operator of a function that is `L`-Lipschitz on `[-M, M]` is
`L`-Lipschitz on the ball of radius `M` of `C(X, ℝ)`. -/
@[blueprint "lem:tm-superposition-lipschitz"
  (title := /-- Lipschitz bound of the superposition operator -/)
  (statement := /-- If $|F(r)-F(r')|\le L|r-r'|$ for $r,r'\in[-M,M]$, then
    $\|N_F(f)-N_F(g)\|_\infty\le L\|f-g\|_\infty$ for $f,g\in C(X,\mathbb R)$ with
    $\|f\|_\infty,\|g\|_\infty\le M$. -/)]
theorem lipschitzOnWith_superposition (hF : LipschitzOnWith L F (Icc (-M) M)) :
    LipschitzOnWith L (superposition (X := X) F) (closedBall 0 M) := by
  /-- For $f,g$ in the ball and $x\in X$, $f(x),g(x)\in[-M,M]$ and
  $|F(f(x))-F(g(x))|\le L|f(x)-g(x)|\le L\|f-g\|_\infty$; conclude with
  `LipschitzOnWith.of\_dist\_le\_mul` and `ContinuousMap.dist\_le`. -/
  refine LipschitzOnWith.of_dist_le_mul fun f hf g hg => ?_
  have hf' : ‖f‖ ≤ M := mem_closedBall_zero_iff.1 hf
  have hg' : ‖g‖ ≤ M := mem_closedBall_zero_iff.1 hg
  have hmem : ∀ (h : C(X, ℝ)), ‖h‖ ≤ M → ∀ x, h x ∈ Icc (-M) M := fun h hh x =>
    abs_le.1 ((Real.norm_eq_abs _ ▸ h.norm_coe_le_norm x).trans hh)
  refine (ContinuousMap.dist_le (mul_nonneg L.coe_nonneg dist_nonneg)).2 fun x => ?_
  rw [superposition_apply hF.continuousOn hf', superposition_apply hF.continuousOn hg']
  exact (hF.dist_le_mul _ (hmem f hf' x) _ (hmem g hg' x)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist x) L.coe_nonneg)

/-- If `|F - G| ≤ η` on `[-M, M]`, the superposition operators differ by at most `η` on the
ball of radius `M`. -/
@[blueprint "lem:tm-superposition-sub"
  (title := /-- Dependence of the superposition operator on the function -/)
  (statement := /-- If $F,G$ are continuous on $[-M,M]$ and $|F(r)-G(r)|\le\eta$ for
    $r\in[-M,M]$, then $\|N_F(f)-N_G(f)\|_\infty\le\eta$ for $\|f\|_\infty\le M$. -/)]
theorem norm_superposition_sub_le (hF : ContinuousOn F (Icc (-M) M))
    (hG : ContinuousOn G (Icc (-M) M)) {η : ℝ} (hη : ∀ r ∈ Icc (-M) M, |F r - G r| ≤ η)
    {f : C(X, ℝ)} (hf : ‖f‖ ≤ M) : ‖superposition F f - superposition G f‖ ≤ η := by
  /-- $M\ge\|f\|\ge0$, so $0\in[-M,M]$ and $\eta\ge|F(0)-G(0)|\ge0$. For $x\in X$,
  $f(x)\in[-M,M]$ and $|F(f(x))-G(f(x))|\le\eta$; conclude with `ContinuousMap.norm\_le`. -/
  have hM : 0 ≤ M := (norm_nonneg f).trans hf
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη 0 ⟨neg_nonpos.2 hM, hM⟩)
  refine (ContinuousMap.norm_le _ hη0).2 fun x => ?_
  rw [sub_apply, superposition_apply hF hf, superposition_apply hG hf,
    Real.norm_eq_abs]
  exact hη _ (abs_le.1 ((Real.norm_eq_abs _ ▸ f.norm_coe_le_norm x).trans hf))

end Superposition

end Duhamel
