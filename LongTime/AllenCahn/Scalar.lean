import LongTime.AllenCahn.Defs
import LongTime.Order.Limit

/-!
# The explicit scalar Allen–Cahn flow and its constants

Statements and proofs about the scalar flow `Y_t(c) = c / √(c² + (1 - c²) e^{-2t})` of the
Allen–Cahn reaction `F_*(c) = c - c ^ 3` (`acFlow`, `acDenom`, `acReaction` of the definition
module): the displays `eq:ac-true` and `eq:ac-entry` of the draft, the sentence of
`cor:ac-tail` on the interval `[1/2, 2]`, the numerical instance stated after it, and the
constant `m_T` of the explicit constant for the direct bound.

## Contents

* **The flow.** `hasDerivAt_acFlow_time`: `t ↦ Y_t(c)` solves `y' = y - y ^ 3`, and
  `acFlow_zero_time`: `Y_0(c) = c`. `acFlow_add`: `Y_{s+t} = Y_s ∘ Y_t`, and
  `acFlow_iterate`: `(Y_T)^J = Y_{JT}`. `hasDerivAt_acFlow`:
  `∂_c Y_t(c) = e^{-2t} / D_t(c)³ > 0`, hence `acFlow_strictMono` and `continuous_acFlow`.
  `acFlow_one`, `acFlow_mapsTo_Icc`, `acFlow_eq_self_iff`, `tendsto_acFlow_atTop`:
  `Y_t` fixes `1`, maps `[a, b]` into itself for `0 ≤ a ≤ 1 ≤ b`, has no other positive fixed
  point when `t > 0`, and `Y_t(c) → 1` as `t → ∞` for `c > 0`. `acFlow_eq_inv_sqrt`: the two
  other forms of `Y_t(c)` written in the draft.
* **Entry bound.** `eq_ac_entry` (`eq:ac-entry`, first display) and `eq_ac_true`
  (`eq:ac-true`, `eq:ac-entry`):
  `max {1 - Y_t(a), Y_t(b) - 1} ≤ C(a, b) e^{-2t}` for `0 < a ≤ 1 ≤ b`, with
  `C(1/2, 2) = 3/2` (`acEntryConst_half_two`).
* **Local contraction.** `acFlow_deriv_le`, `acFlow_abs_sub_le`, `acFlow_local_contraction`:
  on `[1 - R, 1 + R]`, `0 ≤ R ≤ 1`, the map `Y_T` is Lipschitz with constant
  `δ_* = e^{-[3 (1 - R)² - 1] T}`, which is less than one for `R < 1 - 1/√3` and `T > 0`.
  `acFlow_abs_sub_le_exp`: `Lip(Y_T) ≤ e^T` on the whole line.
* **Link with the order argument.** `endpointRadius_acFlow`, `ac_trueRadius`,
  `ac_tail_gap_le` and `cor_ac_tail_gap`: in the abstract ordered setting of
  `LongTime.cor_ac_tail` with true scalar map `Y_T`, the gap `B_J - sup_{k ≥ J} E_k` is at
  most `2 C(a, b) e^{-2JT}`, and at most `3 e^{-2JT}` for `[a, b] = [1/2, 2]`.
  `three_mul_exp_neg_twenty_lt` and `ac_tail_gap_numeric`: the gap is less than
  `6.19 × 10⁻⁹` once `J T ≥ 10`.
* **The constant `m_T`.** `acDisplacementConst_eq`, `acDisplacementConst_pos`,
  `concaveOn_acFlow`, `acDisplacementConst_mul_le`:
  `m_T |c - 1| ≤ |Y_T(c) - c|` for every `c ≥ 1/2`, with equality at `c = 1/2`.

## Encoding and deviations from the draft

* **Range of `c`.** The draft writes `Y_t(c)` for `c > 0`. The formula `c / D_t(c)` is the
  flow of `y' = y - y ^ 3` for every real `c` when `t ≥ 0`, and the statements that do not
  need `c > 0` are proved for all real `c` (the differential equation, the semigroup
  property, monotonicity, continuity, the Lipschitz bound `e^T`). Statements about the
  distance to `1` assume `c > 0`.
* **`eq:ac-true`, `eq:ac-entry`.** The scalar inequality is `eq_ac_true`. The identity
  `R_{C_σ}(t) = max {1 - Y_t(a), Y_t(b) - 1}` of the draft is a statement about the flow of
  the partial differential equation (comparison); here it is proved in the abstract ordered
  setting, for a true time map with `OrderScalarMap Φstar (acFlow T) a b`, at the times
  `t = J T` (`ac_trueRadius`).
* **Local contraction.** The draft states the contraction of the true map on the ball
  `\bar B_R(u_*)` of the function space; the statement proved here is its scalar part, for
  the map `Y_T` on `[1 - R, 1 + R]`. It holds for `0 ≤ R ≤ 1` and `T ≥ 0` with the factor
  `e^{-[3 (1 - R)² - 1] T}` (which is `≥ 1` unless `R < 1 - 1/√3` and `T > 0`); the Lipschitz
  bound holds on the half-line `[1 - R, ∞)`.
* **The numerical instance.** The draft's sentence is for `T = 0.02` and `J = 500`.
  `ac_tail_gap_numeric` is stated for every `T ≥ 0` and `J` with `J T ≥ 10`.
  `ac_tail_gap_numeric_five_hundred` is the literal instance; `tailBound` and
  `endpointRadius` unfold to a `500`-fold iterate, and the elaborator needs a larger
  `maxRecDepth` whenever it compares two such terms up to unfolding, so the general form is
  the one to use.
* **The constant `m_T`.** The draft derives `m_T = 2 Y_T(1/2) - 1` from the concavity of
  `Y_T` on `I = [1/2, 3/2]`. `concaveOn_acFlow` is concavity on `[0, ∞)`, and the inequality
  `m_T |c - 1| ≤ |Y_T(c) - c|` holds for all `c ≥ 1/2`, not only on `I`.
-/

open Real Set Filter Topology Function
open scoped ENNReal NNReal

namespace LongTime

/-! ### The denominator -/

/-- The radicand of `D_t(c)` is positive for `t ≥ 0`: it is at least `e^{-2t}`. -/
theorem acRadicand_pos {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    0 < c ^ 2 + (1 - c ^ 2) * exp (-2 * t) := by
  have hα : 0 < exp (-2 * t) := exp_pos _
  have hα1 : exp (-2 * t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  nlinarith [sq_nonneg c, mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hα1)]

/-- `D_t(c) > 0` for `t ≥ 0`. -/
theorem acDenom_pos {t : ℝ} (ht : 0 ≤ t) (c : ℝ) : 0 < acDenom t c :=
  Real.sqrt_pos.mpr (acRadicand_pos ht c)

/-- `D_t(c)² = c² + (1 - c²) e^{-2t}` for `t ≥ 0`. -/
theorem acDenom_sq {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    acDenom t c ^ 2 = c ^ 2 + (1 - c ^ 2) * exp (-2 * t) :=
  Real.sq_sqrt (acRadicand_pos ht c).le

/-- `D_t` is even. -/
theorem acDenom_neg (t c : ℝ) : acDenom t (-c) = acDenom t c := by
  simp [acDenom]

/-- `D_0(c) = 1`. -/
theorem acDenom_zero_time (c : ℝ) : acDenom 0 c = 1 := by
  simp [acDenom]

/-- `D_t(1) = 1`. -/
theorem acDenom_one (t : ℝ) : acDenom t 1 = 1 := by
  simp [acDenom]

/-- `min {c, 1} ≤ D_t(c)` for `c ≥ 0` and `t ≥ 0`. -/
theorem min_le_acDenom {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) : min c 1 ≤ acDenom t c := by
  have hα : 0 < exp (-2 * t) := exp_pos _
  have hα1 : exp (-2 * t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  refine Real.le_sqrt_of_sq_le ?_
  rcases le_total c 1 with h | h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hc h : c ^ 2 ≤ 1)) hα.le]
  · rw [min_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_pow₀ h : 1 ≤ c ^ 2)) (sub_nonneg.mpr hα1)]

/-- `D_t(c) ≤ 1` for `|c| ≤ 1` and `t ≥ 0`. -/
theorem acDenom_le_one {t c : ℝ} (ht : 0 ≤ t) (hc : c ^ 2 ≤ 1) : acDenom t c ≤ 1 := by
  have hα1 : exp (-2 * t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  refine Real.sqrt_le_one.mpr ?_
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hα1)]

/-- `1 ≤ D_t(c)` for `|c| ≥ 1` and `t ≥ 0`. -/
theorem one_le_acDenom {t c : ℝ} (ht : 0 ≤ t) (hc : 1 ≤ c ^ 2) : 1 ≤ acDenom t c := by
  have hα1 : exp (-2 * t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hα1)]

/-! ### Elementary properties of the flow -/

/-- `Y_0(c) = c`. -/
theorem acFlow_zero_time (c : ℝ) : acFlow 0 c = c := by
  simp [acFlow, acDenom_zero_time]

/-- `Y_t(1) = 1`: the equilibrium `1` is fixed. -/
theorem acFlow_one (t : ℝ) : acFlow t 1 = 1 := by
  simp [acFlow, acDenom_one]

/-- `Y_t(0) = 0`. -/
theorem acFlow_zero (t : ℝ) : acFlow t 0 = 0 := by
  simp [acFlow]

/-- `Y_t` is odd. -/
theorem acFlow_neg (t c : ℝ) : acFlow t (-c) = -acFlow t c := by
  simp [acFlow, acDenom_neg, neg_div]

/-- `Y_t(c) > 0` for `c > 0` and `t ≥ 0`. -/
theorem acFlow_pos {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) : 0 < acFlow t c :=
  div_pos hc (acDenom_pos ht c)

/-- The two other forms of `Y_t(c)` written in the draft:
`(1 + (c^{-2} - 1) e^{-2t})^{-1/2}` for `c > 0`, and `c (e^{-2t} + (1 - e^{-2t}) c²)^{-1/2}`. -/
@[blueprint "claim:lt-ac-flow-forms"
  (statement := /-- For $c>0$,
  \[
   Y_t(c)=\frac{c}{\sqrt{c^2+(1-c^2)e^{-2t}}}
   =\big(1+(c^{-2}-1)e^{-2t}\big)^{-\frac{1}{2}}
   =c\,\big(e^{-2t}+(1-e^{-2t})c^2\big)^{-\frac{1}{2}} .
  \]
  The last equality holds for every real $c$. -/)]
theorem acFlow_eq_inv_sqrt {t c : ℝ} (hc : 0 < c) :
    acFlow t c = 1 / √(1 + (c⁻¹ ^ 2 - 1) * exp (-2 * t)) ∧
    acFlow t c = c / √(exp (-2 * t) + (1 - exp (-2 * t)) * c ^ 2) := by
  constructor
  · /-- Step 1. $c^2+(1-c^2)e^{-2t}=\big(1+(c^{-2}-1)e^{-2t}\big)c^2$ and $\sqrt{c^2}=c$ for
    $c>0$. -/
    have h : c ^ 2 + (1 - c ^ 2) * exp (-2 * t) =
        (1 + (c⁻¹ ^ 2 - 1) * exp (-2 * t)) * c ^ 2 := by
      field_simp
    rw [acFlow, acDenom, h, Real.sqrt_mul' _ (sq_nonneg c), Real.sqrt_sq hc.le]
    field_simp
  · /-- Step 2. The two radicands are equal. -/
    rw [acFlow, acDenom]
    congr 2
    ring

/-! ### The differential equation and the semigroup property -/

/-- The scalar flow solves the Allen–Cahn ordinary differential equation: for `t ≥ 0`,
`d/dt Y_t(c) = F_*(Y_t(c)) = Y_t(c) - Y_t(c)³`. Together with `acFlow_zero_time`
(`Y_0(c) = c`) this identifies `Y_t(c)`. -/
@[blueprint "claim:lt-ac-flow-ode"
  (title := /-- The explicit flow solves $y'=y-y^3$ -/)
  (statement := /-- For every real $c$ and $t\ge0$, the function $s\mapsto Y_s(c)$ is
  differentiable at $t$ with
  \[
   \frac{d}{dt}Y_t(c)=Y_t(c)-Y_t(c)^3=F_\ast(Y_t(c)),\qquad Y_0(c)=c .
  \]
  -/)]
theorem hasDerivAt_acFlow_time {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    HasDerivAt (fun s => acFlow s c) (acReaction (acFlow t c)) t := by
  have hq := acRadicand_pos ht c
  have hD := acDenom_pos ht c
  have hD2 := acDenom_sq ht c
  /-- Step 1. The radicand $q(s)=c^2+(1-c^2)e^{-2s}$ has derivative
  $q'(t)=-2(1-c^2)e^{-2t}$ and $q(t)>0$, so $D_s(c)=\sqrt{q(s)}$ is differentiable at $t$
  with derivative $q'(t)/(2D_t(c))$. -/
  have h0 : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
  have h1 : HasDerivAt (fun s : ℝ => c ^ 2 + (1 - c ^ 2) * exp (-2 * s))
      ((1 - c ^ 2) * (exp (-2 * t) * (-2))) t :=
    (((Real.hasDerivAt_exp (-2 * t)).comp t h0).const_mul (1 - c ^ 2)).const_add (c ^ 2)
  have h3 : HasDerivAt (fun s => acFlow s c) _ t :=
    (hasDerivAt_const t c).div (h1.sqrt hq.ne') hD.ne'
  /-- Step 2. By the quotient rule, with $D=D_t(c)$ and $D^2=c^2+(1-c^2)e^{-2t}$,
  \[
   \frac{d}{dt}\frac{c}{D}=\frac{c(1-c^2)e^{-2t}}{D^3}=\frac{c(D^2-c^2)}{D^3}
   =\frac cD-\Big(\frac cD\Big)^3 .
  \]
  -/
  refine h3.congr_deriv ?_
  change _ = acFlow t c - acFlow t c ^ 3
  unfold acFlow
  change (0 * acDenom t c - c * ((1 - c ^ 2) * (exp (-2 * t) * (-2)) / (2 * acDenom t c))) /
    acDenom t c ^ 2 = _
  field_simp
  rw [show (-2 : ℝ) * t = -(2 * t) by ring] at hD2
  linear_combination (-c) * hD2

/-- The derivative of the scalar flow in the initial value:
`∂_c Y_t(c) = e^{-2t} / D_t(c)³` for `t ≥ 0`. -/
@[blueprint "claim:lt-ac-flow-deriv"
  (statement := /-- For $t\ge0$ and every real $c$, the map $Y_t$ is differentiable at $c$
  with
  \[
   \partial_cY_t(c)=\frac{e^{-2t}}{D_t(c)^3}>0 .
  \]
  -/)]
theorem hasDerivAt_acFlow {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    HasDerivAt (acFlow t) (exp (-2 * t) / acDenom t c ^ 3) c := by
  have hq := acRadicand_pos ht c
  have hD := acDenom_pos ht c
  have hD2 := acDenom_sq ht c
  /-- Step 1. The radicand $q(c)=c^2+(1-c^2)e^{-2t}$ has derivative $2c(1-e^{-2t})$. -/
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + (1 - x ^ 2) * exp (-2 * t))
      (2 * c + (-(2 * c)) * exp (-2 * t)) c := by
    have ha : HasDerivAt (fun x : ℝ => x ^ 2) (2 * c) c := by
      simpa using hasDerivAt_pow 2 c
    exact ha.add (((hasDerivAt_const c (1 : ℝ)).sub ha).mul_const _ |>.congr_deriv (by ring))
  have h3 : HasDerivAt (acFlow t) _ c := (hasDerivAt_id c).div (h1.sqrt hq.ne') hD.ne'
  /-- Step 2. By the quotient rule, with $D=D_t(c)$,
  $\partial_c(c/D)=\big(D^2-c^2(1-e^{-2t})\big)/D^3=e^{-2t}/D^3$. -/
  refine h3.congr_deriv ?_
  change (1 * acDenom t c - c * ((2 * c + (-(2 * c)) * exp (-2 * t)) / (2 * acDenom t c))) /
    acDenom t c ^ 2 = _
  field_simp
  rw [show (-2 : ℝ) * t = -(2 * t) by ring] at hD2
  linear_combination hD2

/-- The semigroup property of the scalar flow: `Y_{s+t} = Y_s ∘ Y_t` for `t ≥ 0`. -/
@[blueprint "claim:lt-ac-flow-semigroup"
  (statement := /-- For $t\ge0$ and all real $s$ and $c$,
  \[
   Y_{s+t}(c)=Y_s(Y_t(c)) .
  \]
  -/)]
theorem acFlow_add {t : ℝ} (ht : 0 ≤ t) (s c : ℝ) :
    acFlow (s + t) c = acFlow s (acFlow t c) := by
  have hD := acDenom_pos ht c
  have hD2 := acDenom_sq ht c
  have he : exp (-2 * (s + t)) = exp (-2 * s) * exp (-2 * t) := by
    rw [← exp_add]
    congr 1
    ring
  /-- Step 1. With $D=D_t(c)>0$ and $y=c/D$, the identity
  $D^2-c^2=(1-c^2)e^{-2t}$ gives
  \[
   y^2+(1-y^2)e^{-2s}=\frac{c^2+(1-c^2)e^{-2(s+t)}}{D^2} .
  \]
  -/
  have hrad : (c / acDenom t c) ^ 2 + (1 - (c / acDenom t c) ^ 2) * exp (-2 * s) =
      (c ^ 2 + (1 - c ^ 2) * exp (-2 * (s + t))) / acDenom t c ^ 2 := by
    have hq := acRadicand_pos ht c
    rw [he, div_pow, hD2]
    generalize exp (-2 * t) = α at hq ⊢
    generalize exp (-2 * s) = β
    field_simp
    ring
  /-- Step 2. Taking square roots, $D_s(y)=D_{s+t}(c)/D$, hence
  $Y_s(y)=(c/D)/(D_{s+t}(c)/D)=c/D_{s+t}(c)$. -/
  have key : acDenom s (acFlow t c) = acDenom (s + t) c / acDenom t c := by
    rw [acFlow, acDenom, hrad, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hD.le]
    rfl
  change c / acDenom (s + t) c = acFlow t c / acDenom s (acFlow t c)
  rw [key, acFlow, div_div_div_cancel_right₀ hD.ne']

/-- The iterates of the time-`T` map are the flow at the times `J T`:
`(Y_T)^J = Y_{JT}` for `T ≥ 0`. -/
@[blueprint "claim:lt-ac-flow-iterate"
  (statement := /-- For $T\ge0$, every integer $J\ge0$ and every real $c$,
  \[
   Y_T^{\,J}(c)=Y_{JT}(c) .
  \]
  -/)]
theorem acFlow_iterate {T : ℝ} (hT : 0 ≤ T) (J : ℕ) (c : ℝ) :
    (acFlow T)^[J] c = acFlow (J * T) c := by
  /-- Induction on $J$ with $Y_0=\mathrm{id}$ and the semigroup property
  $Y_T\circ Y_{JT}=Y_{(J+1)T}$ (\texttt{claim:lt-ac-flow-semigroup}). -/
  induction J with
  | zero => simp [acFlow_zero_time]
  | succ J ih =>
    rw [Function.iterate_succ_apply', ih, ← acFlow_add (mul_nonneg (Nat.cast_nonneg J) hT)]
    congr 1
    push_cast
    ring

/-! ### Monotonicity, invariance, fixed points and the limit -/

/-- The scalar flow is strictly increasing in the initial value. -/
@[blueprint "claim:lt-ac-flow-mono"
  (statement := /-- For $t\ge0$ the map $c\mapsto Y_t(c)$ is strictly increasing on
  $\mathbb R$, because $\partial_cY_t(c)=e^{-2t}/D_t(c)^3>0$
  (\texttt{claim:lt-ac-flow-deriv}). -/)]
theorem acFlow_strictMono {t : ℝ} (ht : 0 ≤ t) : StrictMono (acFlow t) :=
  strictMono_of_hasDerivAt_pos (fun c => hasDerivAt_acFlow ht c)
    (fun c => div_pos (exp_pos _) (pow_pos (acDenom_pos ht c) 3))

/-- The scalar flow is continuous in the initial value. -/
@[blueprint "claim:lt-ac-flow-continuous"
  (statement := /-- For $t\ge0$ the map $c\mapsto Y_t(c)$ is continuous on $\mathbb R$
  (it is differentiable, \texttt{claim:lt-ac-flow-deriv}). -/)]
theorem continuous_acFlow {t : ℝ} (ht : 0 ≤ t) : Continuous (acFlow t) :=
  continuous_iff_continuousAt.mpr fun c => (hasDerivAt_acFlow ht c).continuousAt

/-- Below the equilibrium the flow moves up: `c ≤ Y_t(c) ≤ 1` for `0 ≤ c ≤ 1`. -/
theorem acFlow_mem_Icc_of_le_one {t c : ℝ} (ht : 0 ≤ t) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c ≤ acFlow t c ∧ acFlow t c ≤ 1 := by
  refine ⟨le_div_self hc0 (acDenom_pos ht c) (acDenom_le_one ht (pow_le_one₀ hc0 hc1)), ?_⟩
  have := (acFlow_strictMono ht).monotone hc1
  rwa [acFlow_one] at this

/-- Above the equilibrium the flow moves down: `1 ≤ Y_t(c) ≤ c` for `c ≥ 1`. -/
theorem acFlow_mem_Icc_of_one_le {t c : ℝ} (ht : 0 ≤ t) (hc1 : 1 ≤ c) :
    1 ≤ acFlow t c ∧ acFlow t c ≤ c := by
  refine ⟨?_, div_le_self (by linarith) (one_le_acDenom ht (one_le_pow₀ hc1))⟩
  have := (acFlow_strictMono ht).monotone hc1
  rwa [acFlow_one] at this

/-- The scalar flow maps `[a, b]` into itself when `0 ≤ a ≤ 1 ≤ b`. -/
@[blueprint "claim:lt-ac-flow-invariant"
  (statement := /-- Let $0\le a\le1\le b$ and $t\ge0$. Then $Y_t([a,b])\subseteq[a,b]$:
  $a\le Y_t(a)\le Y_t(c)\le Y_t(b)\le b$ for $c\in[a,b]$. -/)]
theorem acFlow_mapsTo_Icc {a b t : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (ht : 0 ≤ t) :
    MapsTo (acFlow t) (Icc a b) (Icc a b) := fun _ hc =>
  ⟨(acFlow_mem_Icc_of_le_one ht ha ha1).1.trans ((acFlow_strictMono ht).monotone hc.1),
    ((acFlow_strictMono ht).monotone hc.2).trans (acFlow_mem_Icc_of_one_le ht hb).2⟩

/-- For `T > 0` the only positive fixed point of `Y_T` is the equilibrium `1`. -/
@[blueprint "claim:lt-ac-flow-fixed"
  (statement := /-- For $T>0$ and $c>0$, $Y_T(c)=c$ if and only if $c=1$. In particular,
  for $0<a\le1\le b$ the point $z_\ast=1$ is the only fixed point of $Y_T$ in $[a,b]$. -/)]
theorem acFlow_eq_self_iff {T c : ℝ} (hT : 0 < T) (hc : 0 < c) : acFlow T c = c ↔ c = 1 := by
  have hD := acDenom_pos hT.le c
  have hD2 := acDenom_sq hT.le c
  have hα1 : exp (-2 * T) < 1 := by
    have h := exp_lt_exp.mpr (show -2 * T < 0 by linarith)
    rwa [exp_zero] at h
  constructor
  · /-- If $c/D_T(c)=c$ with $c>0$ then $D_T(c)=1$, that is
    $(1-c^2)(1-e^{-2T})=0$; since $e^{-2T}<1$, $c^2=1$ and $c=1$. Conversely
    $Y_T(1)=1$. -/
    intro h
    rw [acFlow, div_eq_iff hD.ne'] at h
    have hD1 : acDenom T c = 1 := by
      have : c * (acDenom T c - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hc.ne'
      · linarith
    rw [hD1] at hD2
    have h2 : (1 - c ^ 2) * (1 - exp (-2 * T)) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h0 | h0
    · nlinarith
    · linarith
  · rintro rfl
    exact acFlow_one T

/-- The scalar flow converges to the equilibrium: `Y_t(c) → 1` as `t → ∞` for `c > 0`. -/
@[blueprint "claim:lt-ac-flow-limit"
  (statement := /-- For $c>0$, $Y_t(c)\to1$ as $t\to\infty$. -/)]
theorem tendsto_acFlow_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => acFlow t c) atTop (𝓝 1) := by
  /-- $e^{-2t}\to0$, so $D_t(c)^2\to c^2$ and $D_t(c)\to\sqrt{c^2}=c>0$; hence
  $Y_t(c)=c/D_t(c)\to1$. -/
  have h1 : Tendsto (fun t : ℝ => exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have h2 : Tendsto (fun t : ℝ => c ^ 2 + (1 - c ^ 2) * exp (-2 * t)) atTop (𝓝 (c ^ 2)) := by
    simpa using (h1.const_mul (1 - c ^ 2)).const_add (c ^ 2)
  have h3 : Tendsto (fun t : ℝ => acDenom t c) atTop (𝓝 c) := by
    have := (Real.continuous_sqrt.tendsto (c ^ 2)).comp h2
    rwa [Real.sqrt_sq hc.le] at this
  have h4 := (tendsto_const_nhds (x := c)).div h3 hc.ne'
  rwa [div_self hc.ne'] at h4

/-! ### Distance to the equilibrium (`eq:ac-entry`, `eq:ac-true`) -/

/-- The first display of the paragraph "Distance to the equilibrium" of the draft: the
distance of `Y_t(c)` to `1` in closed form, the lower bound `D_t(c) ≥ min {c, 1}`, and the
resulting bound. -/
@[blueprint "claim:lt-ac-entry-scalar"
  (title := /-- Distance of the scalar flow to the equilibrium -/)
  (statement := /-- For $c>0$ and $t\ge0$, $Y_t(c)=c/D_t(c)$ with
  $D_t(c)=\sqrt{c^2+(1-c^2)e^{-2t}}$. Rationalizing and using $D_t(c)\ge\min\{c,1\}$ gives
  \[
   |Y_t(c)-1|=\frac{|1-c^2|e^{-2t}}{D_t(c)(c+D_t(c))}
   \le \frac{|1-c^2|e^{-2t}}{\min\{c,1\}(c+\min\{c,1\})}.
  \]
  -/)]
theorem eq_ac_entry {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) :
    |acFlow t c - 1| = |1 - c ^ 2| * exp (-2 * t) / (acDenom t c * (c + acDenom t c)) ∧
    min c 1 ≤ acDenom t c ∧
    |acFlow t c - 1| ≤ |1 - c ^ 2| * exp (-2 * t) / (min c 1 * (c + min c 1)) := by
  have hD := acDenom_pos ht c
  have hD2 := acDenom_sq ht c
  /-- Step 1. $D_t(c)^2=e^{-2t}+(1-e^{-2t})c^2$ is a convex combination of $1$ and $c^2$,
  so $D_t(c)\ge\min\{c,1\}>0$. -/
  have hmin := min_le_acDenom ht hc.le
  have hmin0 : 0 < min c 1 := lt_min hc one_pos
  /-- Step 2. With $D=D_t(c)$,
  $Y_t(c)-1=(c-D)/D=(c^2-D^2)/(D(c+D))=-(1-c^2)e^{-2t}/(D(c+D))$. -/
  have h1 : acFlow t c - 1 =
      -((1 - c ^ 2) * exp (-2 * t)) / (acDenom t c * (c + acDenom t c)) := by
    rw [acFlow, eq_div_iff (by positivity)]
    field_simp
    simp only [neg_mul] at hD2 ⊢
    linear_combination (-1 : ℝ) * hD2
  have heq : |acFlow t c - 1| =
      |1 - c ^ 2| * exp (-2 * t) / (acDenom t c * (c + acDenom t c)) := by
    rw [h1, abs_div, abs_neg, abs_mul, abs_of_pos (exp_pos _),
      abs_of_pos (show 0 < acDenom t c * (c + acDenom t c) by positivity)]
  /-- Step 3. Replace $D$ by its lower bound $\min\{c,1\}$ in the denominator. -/
  refine ⟨heq, hmin, ?_⟩
  rw [heq]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul hmin (by linarith) (by positivity) hD.le)

/-- `eq:ac-true` and `eq:ac-entry` of the draft, scalar form: for `0 < a ≤ 1 ≤ b` the two
endpoint distances are `1 - Y_t(a)` and `Y_t(b) - 1`, and their maximum is at most
`C(a, b) e^{-2t}`. -/
@[blueprint "eq:ac-true"
  (title := /-- Entry bound for the Allen--Cahn flow -/)
  (statement := /-- Let $0<a\le1\le b$ and $t\ge0$. Then
  \[
   \max_{c\in\{a,b\}}|Y_t(c)-1|=\max\{1-Y_t(a),Y_t(b)-1\}
   \le\max\left\{\frac{a^{-2}-1}{2},b-1\right\}e^{-2t}=C(a,b)e^{-2t}.
  \]
  In the draft the left-hand side is the true radius $R_{\mathcal C_\sigma}(t)$, by
  comparison for the Allen--Cahn equation; in the abstract ordered setting this identity is
  \texttt{claim:lt-ac-true-radius}. -/)]
theorem eq_ac_true {a b t : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (ht : 0 ≤ t) :
    max |acFlow t a - 1| |acFlow t b - 1| = max (1 - acFlow t a) (acFlow t b - 1) ∧
    max (1 - acFlow t a) (acFlow t b - 1) ≤ acEntryConst a b * exp (-2 * t) := by
  have hα : 0 < exp (-2 * t) := exp_pos _
  /-- Step 1. $Y_t(a)\le1\le Y_t(b)$, so $|Y_t(a)-1|=1-Y_t(a)$ and
  $|Y_t(b)-1|=Y_t(b)-1$. -/
  have hYa := acFlow_mem_Icc_of_le_one ht ha.le ha1
  have hYb := acFlow_mem_Icc_of_one_le ht hb
  have hea : |acFlow t a - 1| = 1 - acFlow t a := by
    rw [abs_of_nonpos (by linarith [hYa.2])]
    ring
  have heb : |acFlow t b - 1| = acFlow t b - 1 := abs_of_nonneg (by linarith [hYb.1])
  refine ⟨by rw [hea, heb], ?_⟩
  /-- Step 2. Evaluate the bound of \texttt{claim:lt-ac-entry-scalar} at $c=a\le1$:
  $\min\{a,1\}=a$ and $(1-a^2)/(a\cdot2a)=(a^{-2}-1)/2$. -/
  have h1 : 1 - acFlow t a ≤ (a⁻¹ ^ 2 - 1) / 2 * exp (-2 * t) := by
    have h := (eq_ac_entry ht ha).2.2
    rw [hea, min_eq_left ha1, abs_of_nonneg (by nlinarith)] at h
    refine h.trans_eq ?_
    field_simp
    ring
  /-- Step 3. At $c=b\ge1$: $\min\{b,1\}=1$ and $(b^2-1)/(b+1)=b-1$. -/
  have h2 : acFlow t b - 1 ≤ (b - 1) * exp (-2 * t) := by
    have h := (eq_ac_entry ht (lt_of_lt_of_le one_pos hb)).2.2
    rw [heb, min_eq_right hb, abs_of_nonpos (by nlinarith)] at h
    refine h.trans_eq ?_
    field_simp
    ring
  rw [acEntryConst, max_mul_of_nonneg _ _ hα.le]
  exact max_le_max h1 h2

/-- `C(1/2, 2) = 3/2`. -/
theorem acEntryConst_half_two : acEntryConst (1 / 2) 2 = 3 / 2 := by
  norm_num [acEntryConst]

/-! ### Lipschitz bounds and the local contraction -/

/-- Bound of the derivative of the scalar flow on `{|c| ≥ m}`, `0 ≤ m ≤ 1`:
`∂_c Y_t(c) ≤ e^{-(3 m² - 1) t}`. -/
@[blueprint "claim:lt-ac-flow-deriv-bound"
  (statement := /-- Let $t\ge0$, $0\le m\le1$ and $c^2\ge m^2$. Then
  \[
   \partial_cY_t(c)=\frac{e^{-2t}}{D_t(c)^3}\le e^{-(3m^2-1)t} .
  \]
  This is the bound $\exp\big(\int_0^tF_\ast'(Y_s(c))\,ds\big)$ with
  $F_\ast'(y)=1-3y^2\le1-3m^2$ for $|y|\ge m$. -/)]
theorem acFlow_deriv_le {t m c : ℝ} (ht : 0 ≤ t) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hc : m ^ 2 ≤ c ^ 2) :
    exp (-2 * t) / acDenom t c ^ 3 ≤ exp (-(3 * m ^ 2 - 1) * t) := by
  have hα : 0 < exp (-2 * t) := exp_pos _
  have hα1 : exp (-2 * t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hm2 : m ^ 2 ≤ 1 := pow_le_one₀ hm0 hm1
  have hE0 : 0 < exp (-(1 - m ^ 2) * t) := exp_pos _
  /-- Step 1. By convexity of the exponential, with the weights $1-m^2$ and $m^2$ at the
  points $-2t$ and $0$,
  $e^{-2(1-m^2)t}\le(1-m^2)e^{-2t}+m^2$. -/
  have hconv : exp (-(1 - m ^ 2) * t) ^ 2 ≤ (1 - m ^ 2) * exp (-2 * t) + m ^ 2 := by
    have h := convexOn_exp.2 (mem_univ (-2 * t)) (mem_univ (0 : ℝ)) (sub_nonneg.mpr hm2)
      (sq_nonneg m) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
    calc exp (-(1 - m ^ 2) * t) ^ 2 = exp ((1 - m ^ 2) * (-2 * t)) := by
          rw [← exp_natCast_mul]
          congr 1
          push_cast
          ring
      _ ≤ _ := h
  /-- Step 2. Since $c^2\ge m^2$ and $e^{-2t}\le1$,
  $D_t(c)^2=e^{-2t}+(1-e^{-2t})c^2\ge(1-m^2)e^{-2t}+m^2$, hence
  $D_t(c)\ge e^{-(1-m^2)t}$. -/
  have hDE : exp (-(1 - m ^ 2) * t) ≤ acDenom t c := by
    refine Real.le_sqrt_of_sq_le (hconv.trans ?_)
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hα1)]
  have h3 : exp (-(1 - m ^ 2) * t) ^ 3 ≤ acDenom t c ^ 3 := pow_le_pow_left₀ hE0.le hDE 3
  /-- Step 3. $e^{-2t}=e^{-(3m^2-1)t}\,e^{-3(1-m^2)t}\le e^{-(3m^2-1)t}D_t(c)^3$. -/
  have hsplit : exp (-2 * t) = exp (-(3 * m ^ 2 - 1) * t) * exp (-(1 - m ^ 2) * t) ^ 3 := by
    rw [← exp_natCast_mul, ← exp_add]
    congr 1
    push_cast
    ring
  rw [div_le_iff₀ (pow_pos (acDenom_pos ht c) 3)]
  calc exp (-2 * t) = exp (-(3 * m ^ 2 - 1) * t) * exp (-(1 - m ^ 2) * t) ^ 3 := hsplit
    _ ≤ exp (-(3 * m ^ 2 - 1) * t) * acDenom t c ^ 3 :=
        mul_le_mul_of_nonneg_left h3 (exp_pos _).le

/-- The scalar flow is Lipschitz on the half-line `[m, ∞)`, `0 ≤ m ≤ 1`, with constant
`e^{-(3 m² - 1) T}`. -/
@[blueprint "claim:lt-ac-flow-lip"
  (statement := /-- Let $T\ge0$ and $0\le m\le1$. For all $c,c'\ge m$,
  \[
   |Y_T(c)-Y_T(c')|\le e^{-(3m^2-1)T}|c-c'| .
  \]
  -/)]
theorem acFlow_abs_sub_le {T m : ℝ} (hT : 0 ≤ T) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) {c c' : ℝ}
    (hc : m ≤ c) (hc' : m ≤ c') :
    |acFlow T c - acFlow T c'| ≤ exp (-(3 * m ^ 2 - 1) * T) * |c - c'| := by
  /-- The mean value inequality on the convex set $[m,\infty)$ with the bound
  \texttt{claim:lt-ac-flow-deriv-bound} of the derivative. -/
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := acFlow T)
    (f' := fun x => exp (-2 * T) / acDenom T x ^ 3) (s := Ici m)
    (C := exp (-(3 * m ^ 2 - 1) * T))
    (fun x _ => (hasDerivAt_acFlow hT x).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_of_nonneg (div_nonneg (exp_pos _).le (pow_pos (acDenom_pos hT x) 3).le)]
      exact acFlow_deriv_le hT hm0 hm1 (pow_le_pow_left₀ hm0 hx 2))
    (convex_Ici m) hc' hc
  simpa [Real.norm_eq_abs] using h

/-- The scalar flow is Lipschitz on the whole line with constant `e^T`. -/
@[blueprint "claim:lt-ac-flow-lip-global"
  (statement := /-- For $T\ge0$ and all real $c,c'$,
  \[
   |Y_T(c)-Y_T(c')|\le e^{T}|c-c'| ,
  \]
  that is $\operatorname{Lip}(Y_T)\le e^T$; this is the bound from $F_\ast'\le1$. -/)]
theorem acFlow_abs_sub_le_exp {T : ℝ} (hT : 0 ≤ T) (c c' : ℝ) :
    |acFlow T c - acFlow T c'| ≤ exp T * |c - c'| := by
  /-- The mean value inequality with \texttt{claim:lt-ac-flow-deriv-bound} at $m=0$:
  $\partial_cY_T\le e^{T}$ everywhere. -/
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := acFlow T)
    (f' := fun x => exp (-2 * T) / acDenom T x ^ 3) (s := univ) (C := exp T)
    (fun x _ => (hasDerivAt_acFlow hT x).hasDerivWithinAt)
    (fun x _ => by
      rw [Real.norm_of_nonneg (div_nonneg (exp_pos _).le (pow_pos (acDenom_pos hT x) 3).le)]
      have h := acFlow_deriv_le (m := 0) (c := x) hT le_rfl zero_le_one
        (by simpa using sq_nonneg x)
      refine h.trans_eq ?_
      congr 1
      ring)
    convex_univ (mem_univ c') (mem_univ c)
  simpa [Real.norm_eq_abs] using h

/-- The local contraction stated with `eq:ac-true` in the draft, for the scalar flow: the
interval `[1 - R, 1 + R]` is invariant, `Y_T` is Lipschitz there with constant
`δ_* = e^{-[3 (1 - R)² - 1] T}`, and `δ_* < 1` when `R < 1 - 1/√3` and `T > 0`. -/
@[blueprint "claim:lt-ac-local-contraction"
  (title := /-- Local contraction of the scalar Allen--Cahn flow -/)
  (statement := /-- If $0<R<1-1/\sqrt{3}$, the interval $[1-R,1+R]$ is invariant under
  $Y_T$. Since $F_\ast'\le 1-3(1-R)^2$ there, the map $Y_T$ contracts with factor
  $\delta_\ast=e^{-[3(1-R)^2-1]T}$:
  \[
   |Y_T(c)-Y_T(c')|\le\delta_\ast|c-c'|\quad(c,c'\in[1-R,1+R]),\qquad
   \delta_\ast<1\ \text{ for }T>0 .
  \]
  In Lean the invariance and the Lipschitz bound are proved for $0\le R\le1$ and $T\ge0$
  (the factor is then at least one unless $R<1-1/\sqrt3$ and $T>0$). The draft states this
  for the true map on the ball $\overline B_R(u_\ast)$ of the function space; this is the
  scalar part. -/)]
theorem acFlow_local_contraction {R T : ℝ} (hR : 0 ≤ R) (hR1 : R ≤ 1) (hT : 0 ≤ T) :
    MapsTo (acFlow T) (Icc (1 - R) (1 + R)) (Icc (1 - R) (1 + R)) ∧
    (∀ c ∈ Icc (1 - R) (1 + R), ∀ c' ∈ Icc (1 - R) (1 + R),
      |acFlow T c - acFlow T c'| ≤ exp (-(3 * (1 - R) ^ 2 - 1) * T) * |c - c'|) ∧
    (R < 1 - 1 / √3 → 0 < T → exp (-(3 * (1 - R) ^ 2 - 1) * T) < 1) := by
  /-- Step 1. Invariance is \texttt{claim:lt-ac-flow-invariant} with $a=1-R\in[0,1]$ and
  $b=1+R\ge1$; the Lipschitz bound is \texttt{claim:lt-ac-flow-lip} with $m=1-R$. -/
  refine ⟨acFlow_mapsTo_Icc (by linarith) (by linarith) (by linarith) hT,
    fun c hc c' hc' => acFlow_abs_sub_le hT (by linarith) (by linarith) hc.1 hc'.1,
    fun hR3 hT0 => ?_⟩
  /-- Step 2. If $R<1-1/\sqrt3$ then $1-R>1/\sqrt3>0$, so $3(1-R)^2>1$ and the exponent
  $-[3(1-R)^2-1]T$ is negative for $T>0$. -/
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : 1 / √3 < 1 - R := by linarith
  have h2 : (1 / √3) ^ 2 < (1 - R) ^ 2 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h2
  have h4 : -(3 * (1 - R) ^ 2 - 1) * T < 0 := by nlinarith
  have h := exp_lt_exp.mpr h4
  rwa [exp_zero] at h

/-! ### Link with the order argument (`cor:ac-tail`) -/

/-- The endpoint radius of the scalar Allen–Cahn map `Y_T` about `1` at step `J` is the
maximum of the two endpoint distances at time `J T`, and is at most
`C(a, b) e^{-2JT}`. -/
@[blueprint "claim:lt-ac-endpoint-radius"
  (statement := /-- Let $0<a\le1\le b$ and $T\ge0$. For every integer $J\ge0$,
  \[
   \max_{c\in\{a,b\}}|Y_T^{\,J}(c)-1|=\max\{1-Y_{JT}(a),Y_{JT}(b)-1\}\le C(a,b)e^{-2JT} .
  \]
  -/)]
theorem endpointRadius_acFlow {a b T : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hT : 0 ≤ T) (J : ℕ) :
    endpointRadius (acFlow T) a b 1 J =
        max (1 - acFlow (J * T) a) (acFlow (J * T) b - 1) ∧
      endpointRadius (acFlow T) a b 1 J ≤ acEntryConst a b * exp (-2 * (J * T)) := by
  /-- $Y_T^{\,J}=Y_{JT}$ (\texttt{claim:lt-ac-flow-iterate}), then \texttt{eq:ac-true} at
  $t=JT$. -/
  have h := eq_ac_true ha ha1 hb (mul_nonneg (Nat.cast_nonneg J) hT)
  rw [endpointRadius, acFlow_iterate hT, acFlow_iterate hT, h.1]
  exact ⟨rfl, h.2⟩

/-- For `[a, b] = [1/2, 2]` the endpoint radius of `Y_T` about `1` at step `J` is at most
`(3/2) e^{-2JT}`. -/
@[blueprint "claim:lt-ac-endpoint-radius-half-two"
  (statement := /-- For $[a,b]=[1/2,2]$, $T\ge0$ and every integer $J\ge0$,
  \[
   \max_{c\in\{1/2,\,2\}}|Y_T^{\,J}(c)-1|\le\tfrac32e^{-2JT} .
  \]
  -/)]
theorem endpointRadius_acFlow_half_two {T : ℝ} (hT : 0 ≤ T) (J : ℕ) :
    endpointRadius (acFlow T) (1 / 2) 2 1 J ≤ 3 / 2 * exp (-2 * (J * T)) := by
  /-- \texttt{claim:lt-ac-endpoint-radius} with $C(1/2,2)=\max\{3/2,1\}=3/2$. -/
  have h := (endpointRadius_acFlow (a := 1 / 2) (b := 2) (by norm_num) (by norm_num)
    (by norm_num) hT J).2
  rwa [acEntryConst_half_two] at h

/-- A map that preserves order on the box and sends the constant `c 𝟏` to `Y_T(c) 𝟏`
satisfies the hypotheses of the order argument with the scalar map `Y_T`: the conditions on
the scalar map (self-map of `[a, b]`, continuity) hold for the explicit flow. -/
@[blueprint "claim:lt-ac-order-scalar-map"
  (statement := /-- Let $0\le a\le1\le b$ and $T\ge0$. If $\Phi$ preserves order on
  $\mathcal C=\{a\mathbf 1\le u\le b\mathbf 1\}$ and $\Phi(c\mathbf 1)=Y_T(c)\mathbf 1$ for
  $c\in[a,b]$, then the pair $(\Phi,Y_T)$ satisfies the hypotheses of the order argument
  (\texttt{def:lt-order-scalar-map}): $Y_T:[a,b]\to[a,b]$ is continuous. -/)]
theorem OrderScalarMap.of_acFlow {ι : Type*} {Φ : (ι → ℝ) → (ι → ℝ)} {a b T : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (hb : 1 ≤ b) (hT : 0 ≤ T)
    (hmono : MonotoneOn Φ (Icc (fun _ => a) (fun _ => b)))
    (hconst : ∀ c ∈ Icc a b, Φ (fun _ => c) = fun _ => acFlow T c) :
    OrderScalarMap Φ (acFlow T) a b :=
  ⟨hmono, hconst, acFlow_mapsTo_Icc ha ha1 hb hT, (continuous_acFlow hT).continuousOn⟩

variable {ι : Type*} [Nonempty ι] [Fintype ι] {Φstar Φhat : (ι → ℝ) → (ι → ℝ)} {Yhat : ℝ → ℝ}

/-- `eq:ac-true` in the abstract ordered setting: for a true time map that preserves order
on the box and acts on constants through `Y_T`, the true radius about `𝟏` at step `J` is
`max {1 - Y_{JT}(a), Y_{JT}(b) - 1}`, and is at most `C(a, b) e^{-2JT}`. -/
@[blueprint "claim:lt-ac-true-radius"
  (title := /-- The true radius of the Allen--Cahn flow on an order interval -/)
  (statement := /-- Let $0<a\le1\le b$, $T\ge0$, and let $\Phi_\ast$ preserve order on
  $\mathcal C=\{a\mathbf 1\le u\le b\mathbf 1\}$ with
  $\Phi_\ast(c\mathbf 1)=Y_T(c)\mathbf 1$ for $c\in[a,b]$. Then for every integer $J\ge0$
  \[
   R_{\mathcal C}(JT)=\sup_{u_0\in\mathcal C}\|\Phi_\ast^J(u_0)-\mathbf 1\|_X
   =\max\{1-Y_{JT}(a),Y_{JT}(b)-1\}\le C(a,b)e^{-2JT}.
  \]
  -/)]
theorem ac_trueRadius {a b T : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hT : 0 ≤ T)
    (hstar : OrderScalarMap Φstar (acFlow T) a b) (J : ℕ) :
    trueRadius Φstar (Icc (fun _ => a) (fun _ => b)) (fun _ => 1) J =
        ENNReal.ofReal (max (1 - acFlow (J * T) a) (acFlow (J * T) b - 1)) ∧
      trueRadius Φstar (Icc (fun _ => a) (fun _ => b)) (fun _ => 1) J ≤
        ENNReal.ofReal (acEntryConst a b * exp (-2 * (J * T))) := by
  /-- The true radius is the endpoint radius of $Y_T$ about $1$
  (\texttt{claim:lt-order-radius}); conclude with \texttt{claim:lt-ac-endpoint-radius}. -/
  have hR := endpointRadius_acFlow ha ha1 hb hT J
  rw [trueRadius, hstar.iSup_edist_iterate (ha1.trans hb) 1 J]
  exact ⟨by rw [hR.1], ENNReal.ofReal_le_ofReal hR.2⟩

/-- The gap of `cor:ac-tail` for the Allen–Cahn flow on a general interval: with true scalar
map `Y_T` on `[a, b]`, `0 < a ≤ 1 ≤ b`, the bound `B_J` exceeds `sup_{k ≥ J} E_k` by at most
`2 C(a, b) e^{-2JT}`. -/
@[blueprint "claim:lt-ac-tail-gap"
  (title := /-- All later steps: the gap for the Allen--Cahn flow -/)
  (statement := /-- Let $0<a\le1\le b$ and $T\ge0$. Let $\Phi_\ast$ and $\widehat\Phi$
  preserve order on $\mathcal C=\{a\mathbf 1\le u\le b\mathbf 1\}$ and send constants to
  constants through $Y_T$ and through a continuous $\widehat Y_T:[a,b]\to[a,b]$. With
  $B_J=R_{\mathcal C}(JT)+\widehat R_{\mathcal C}(J)$ (radii about $1$), for every integer
  $J\ge0$,
  \[
   0\le B_J-\sup_{k\ge J} E_k[\widehat\Phi,\mathcal C]
   \le 2R_{\mathcal C}(JT)\le 2C(a,b)e^{-2JT}.
  \]
  -/)]
theorem ac_tail_gap_le {a b T : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hT : 0 ≤ T)
    (hstar : OrderScalarMap Φstar (acFlow T) a b) (hhat : OrderScalarMap Φhat Yhat a b)
    (J : ℕ) :
    0 ≤ tailBound (acFlow T) Yhat a b 1 J -
        (⨆ k ≥ J, supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) k).toReal ∧
    tailBound (acFlow T) Yhat a b 1 J -
        (⨆ k ≥ J, supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) k).toReal ≤
      2 * acEntryConst a b * exp (-2 * (J * T)) := by
  /-- \texttt{cor:ac-tail} gives $0\le B_J-\sup_{k\ge J}E_k\le2r$ whenever
  $R_{\mathcal C}(JT)\le r$; take $r=C(a,b)e^{-2JT}$
  (\texttt{claim:lt-ac-endpoint-radius}). -/
  have hR := (endpointRadius_acFlow ha ha1 hb hT J).2
  have h := cor_ac_tail hstar hhat (ha1.trans hb) 1 J
  refine ⟨h.2.1.1, ?_⟩
  have := h.2.2.1 _ hR
  linarith

/-- The sentence of `cor:ac-tail` on the interval `[1/2, 2]`: with true scalar map `Y_T`,
the gap `B_J - sup_{k ≥ J} E_k` is nonnegative and at most `3 e^{-2JT}`. -/
@[blueprint "claim:lt-ac-tail-half-two"
  (title := /-- All later steps on the interval from $1/2$ to $2$ -/)
  (statement := /-- (The sentence of \texttt{cor:ac-tail} on the interval $[1/2,2]$.) For
  $[a,b]=[1/2,2]$, the gap is at most $3e^{-2JT}$.

  \emph{Formalization.} Let $T\ge0$. Let $\Phi_\ast$ and $\widehat\Phi$ preserve order on
  $\mathcal C=\{\frac12\mathbf 1\le u\le 2\cdot\mathbf 1\}$ and send constants to constants
  through the Allen--Cahn scalar flow $Y_T$ and through a continuous
  $\widehat Y_T:[1/2,2]\to[1/2,2]$. With
  $B_J=R_{\mathcal C}(JT)+\widehat R_{\mathcal C}(J)$ (radii about $1$), for every integer
  $J\ge0$,
  \[
   0\le B_J-\sup_{k\ge J} E_k[\widehat\Phi,\mathcal C]\le 3e^{-2JT}.
  \]
  -/)]
theorem cor_ac_tail_gap {T : ℝ} (hT : 0 ≤ T)
    (hstar : OrderScalarMap Φstar (acFlow T) (1 / 2) 2)
    (hhat : OrderScalarMap Φhat Yhat (1 / 2) 2) (J : ℕ) :
    0 ≤ tailBound (acFlow T) Yhat (1 / 2) 2 1 J -
        (⨆ k ≥ J, supRolloutError Φhat Φstar (Icc (fun _ => 1 / 2) (fun _ => 2)) k).toReal ∧
    tailBound (acFlow T) Yhat (1 / 2) 2 1 J -
        (⨆ k ≥ J, supRolloutError Φhat Φstar (Icc (fun _ => 1 / 2) (fun _ => 2)) k).toReal ≤
      3 * exp (-2 * (J * T)) := by
  /-- By \texttt{eq:ac-entry} with $C(1/2,2)=3/2$,
  $2R_{\mathcal C_\sigma}(JT)\le3e^{-2JT}$ (\texttt{claim:lt-ac-tail-gap}). -/
  have h := ac_tail_gap_le (a := 1 / 2) (b := 2) (by norm_num) (by norm_num) (by norm_num) hT
    hstar hhat J
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [acEntryConst_half_two]
  ring

/-- `3 e^{-20} < 6.19 × 10⁻⁹`. -/
@[blueprint "claim:lt-ac-numeric"
  (statement := /-- $3e^{-20}<6.19\times10^{-9}$. -/)]
theorem three_mul_exp_neg_twenty_lt : 3 * exp (-20) < 6.19e-9 := by
  /-- Step 1. $e>\sum_{k=0}^{7}1/k!=685/252$ (here from the decimal bound
  $e>2.7182818283$), hence $e^{20}>(685/252)^{20}$. -/
  have he : (685 / 252 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h20 : (685 / 252 : ℝ) ^ 20 < exp 20 := by
    have h := pow_lt_pow_left₀ he (by positivity) (n := 20) (by norm_num)
    rw [Real.exp_one_pow] at h
    exact_mod_cast h
  /-- Step 2. A comparison of rational numbers: $3/(6.19\times10^{-9})<(685/252)^{20}$.
  Hence $3<6.19\times10^{-9}\,e^{20}$. -/
  have h1 : (3 : ℝ) / 6.19e-9 < exp 20 := lt_trans (by norm_num) h20
  rw [div_lt_iff₀ (by norm_num)] at h1
  rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
  linarith

/-- The numerical instance stated after `cor:ac-tail` in the draft: on `[1/2, 2]`, once
`J T ≥ 10` (for `T = 0.02`: from `J = 500` on) the gap between `B_J` and the worst error
over all steps from `J` onward is less than `6.19 × 10⁻⁹`. -/
@[blueprint "claim:lt-ac-tail-numeric"
  (title := /-- All later steps: the numerical instance -/)
  (statement := /-- For $[a,b]=[1/2,2]$ and $T=0.02$, the gap between $B_{500}$ and the
  worst error over all steps from time $10$ onward is less than $6.19\times10^{-9}$ in exact
  arithmetic.

  \emph{Formalization.} Under the hypotheses of the formal statement of
  \texttt{cor:ac-tail} on $[1/2,2]$, for every $T\ge0$ and every integer $J$ with
  $JT\ge10$,
  \[
   B_J-\sup_{k\ge J} E_k[\widehat\Phi,\mathcal C]\le3e^{-2JT}\le3e^{-20}<6.19\times10^{-9}.
  \]
  -/)]
theorem ac_tail_gap_numeric {T : ℝ} (hT : 0 ≤ T) {J : ℕ} (hJT : 10 ≤ J * T)
    (hstar : OrderScalarMap Φstar (acFlow T) (1 / 2) 2)
    (hhat : OrderScalarMap Φhat Yhat (1 / 2) 2) :
    tailBound (acFlow T) Yhat (1 / 2) 2 1 J -
        (⨆ k ≥ J, supRolloutError Φhat Φstar (Icc (fun _ => 1 / 2) (fun _ => 2)) k).toReal <
      6.19e-9 := by
  /-- The gap is at most $3e^{-2JT}$ (\texttt{cor:ac-tail}), $e^{-2JT}\le e^{-20}$ because
  $JT\ge10$, and $3e^{-20}<6.19\times10^{-9}$ (\texttt{claim:lt-ac-numeric}). -/
  have h := (cor_ac_tail_gap hT hstar hhat J).2
  have he : exp (-2 * (J * T)) ≤ exp (-20) := exp_le_exp.mpr (by linarith)
  have h3 := three_mul_exp_neg_twenty_lt
  linarith

set_option maxRecDepth 8000 in
/-- The literal instance `T = 1/50`, `J = 500` of `ac_tail_gap_numeric`. The terms
`tailBound … 500` unfold to a `500`-fold iterate, which needs a larger recursion depth
whenever two of them are compared up to unfolding; prefer `ac_tail_gap_numeric`. -/
@[blueprint "claim:lt-ac-tail-numeric-500"
  (statement := /-- The instance $T=1/50$, $J=500$ of \texttt{claim:lt-ac-tail-numeric}:
  $B_{500}-\sup_{k\ge500}E_k[\widehat\Phi,\mathcal C]<6.19\times10^{-9}$. -/)]
theorem ac_tail_gap_numeric_five_hundred
    (hstar : OrderScalarMap Φstar (acFlow (1 / 50)) (1 / 2) 2)
    (hhat : OrderScalarMap Φhat Yhat (1 / 2) 2) :
    tailBound (acFlow (1 / 50)) Yhat (1 / 2) 2 1 500 -
        (⨆ k ≥ 500, supRolloutError Φhat Φstar (Icc (fun _ => 1 / 2) (fun _ => 2)) k).toReal <
      6.19e-9 :=
  ac_tail_gap_numeric (T := 1 / 50) (J := 500) (by norm_num) (by norm_num) hstar hhat

/-! ### The constant `m_T` of the explicit constant for the direct bound -/

/-- `Y_T(1/2) = 1 / √(1 + 3 e^{-2T})`. -/
theorem acFlow_half {T : ℝ} : acFlow T (1 / 2) = 1 / √(1 + 3 * exp (-2 * T)) := by
  have hD : acDenom T (1 / 2) = √(1 + 3 * exp (-2 * T)) / 2 := by
    rw [acDenom, show ((1 : ℝ) / 2) ^ 2 + (1 - (1 / 2) ^ 2) * exp (-2 * T) =
      (1 + 3 * exp (-2 * T)) / 2 ^ 2 by ring, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [acFlow, hD]
  field_simp

/-- The closed form of the constant `m_T`: `m_T = 2 / √(1 + 3 e^{-2T}) - 1`. -/
@[blueprint "claim:lt-ac-displacement-const"
  (statement := /-- For every real $T$,
  \[
   m_T=2Y_T(1/2)-1=\frac{2}{\sqrt{1+3e^{-2T}}}-1 .
  \]
  -/)]
theorem acDisplacementConst_eq (T : ℝ) :
    acDisplacementConst T = 2 / √(1 + 3 * exp (-2 * T)) - 1 := by
  rw [acDisplacementConst, acFlow_half]
  ring

/-- `0 < m_T < 1` for `T > 0`. -/
@[blueprint "claim:lt-ac-displacement-const-pos"
  (statement := /-- For $T>0$, $0<m_T<1$: indeed $1<\sqrt{1+3e^{-2T}}<2$ because
  $0<e^{-2T}<1$. -/)]
theorem acDisplacementConst_pos {T : ℝ} (hT : 0 < T) :
    0 < acDisplacementConst T ∧ acDisplacementConst T < 1 := by
  have hα : 0 < exp (-2 * T) := exp_pos _
  have hα1 : exp (-2 * T) < 1 := by
    have h := exp_lt_exp.mpr (show -2 * T < 0 by linarith)
    rwa [exp_zero] at h
  have hs0 : 1 < √(1 + 3 * exp (-2 * T)) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hs2 : √(1 + 3 * exp (-2 * T)) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  rw [acDisplacementConst_eq]
  constructor
  · rw [sub_pos, lt_div_iff₀ (by positivity)]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    linarith

/-- The scalar flow is concave in the initial value on `[0, ∞)`. -/
@[blueprint "claim:lt-ac-flow-concave"
  (statement := /-- For $T\ge0$ the function
  $Y_T(c)=c\,(e^{-2T}+(1-e^{-2T})c^2)^{-\frac{1}{2}}$ is concave on $[0,\infty)$, in
  particular on $I=[1/2,3/2]$. -/)]
theorem concaveOn_acFlow {T : ℝ} (hT : 0 ≤ T) : ConcaveOn ℝ (Ici 0) (acFlow T) := by
  /-- The derivative $\partial_cY_T(c)=e^{-2T}/D_T(c)^3$ is nonincreasing on $(0,\infty)$,
  because $D_T(c)^2=e^{-2T}+(1-e^{-2T})c^2$ is nondecreasing there. -/
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) (continuous_acFlow hT).continuousOn
    (fun c _ => (hasDerivAt_acFlow hT c).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ici]
  intro c hc c' _ hcc'
  have hα1 : exp (-2 * T) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rw [(hasDerivAt_acFlow hT c).deriv, (hasDerivAt_acFlow hT c').deriv]
  have hD : acDenom T c ≤ acDenom T c' := by
    refine Real.sqrt_le_sqrt ?_
    have h2 : c ^ 2 ≤ c' ^ 2 := pow_le_pow_left₀ (le_of_lt hc) hcc' 2
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hα1)]
  exact div_le_div_of_nonneg_left (exp_pos _).le (pow_pos (acDenom_pos hT c) 3)
    (pow_le_pow_left₀ (acDenom_pos hT c).le hD 3)

/-- The lower bound of the displacement of the scalar flow by `m_T`:
`m_T |c - 1| ≤ |Y_T(c) - c|` for every `c ≥ 1/2`, in particular on `I = [1/2, 3/2]`. -/
@[blueprint "claim:lt-ac-displacement"
  (title := /-- The constant $m_T$ for the Allen--Cahn flow -/)
  (statement := /-- For $I=[1/2,3/2]$, the function $Y_T$ is concave on $I$. Hence the secant
  slope through $(1,1)$ is largest at $c=1/2$, and with $m_T=2Y_T(1/2)-1$,
  \[
   m_T|c-1|\le|Y_T(c)-c|\quad(c\in I).
  \]
  In Lean: for every $T\ge0$ and every $c\ge1/2$. -/)]
theorem acDisplacementConst_mul_le {T c : ℝ} (hT : 0 ≤ T) (hc : 1 / 2 ≤ c) :
    acDisplacementConst T * |c - 1| ≤ |acFlow T c - c| := by
  rcases eq_or_ne c 1 with rfl | hc1
  · simp
  /-- Step 1. $Y_T$ is concave on $[0,\infty)$ (\texttt{claim:lt-ac-flow-concave}) and
  $Y_T(1)=1$, so the secant slope through $(1,1)$ is nonincreasing: for $c\ge1/2$,
  $c\ne1$,
  \[
   \frac{Y_T(c)-1}{c-1}\le\frac{Y_T(1/2)-1}{1/2-1}=2-2Y_T(1/2)=1-m_T .
  \]
  -/
  have hconv : ConvexOn ℝ (Ici 0) (-acFlow T) := neg_convexOn_iff.mpr (concaveOn_acFlow hT)
  have h := hconv.secant_mono (a := 1) (x := 1 / 2) (y := c) (by simp) (by simp)
    (mem_Ici.mpr (by linarith)) (by norm_num) hc1 hc
  simp only [Pi.neg_apply, acFlow_one] at h
  have he : (-acFlow T (1 / 2) - -1) / (1 / 2 - 1) = 2 * acFlow T (1 / 2) - 2 := by ring
  rw [he] at h
  rw [acDisplacementConst]
  rcases lt_or_gt_of_ne hc1 with hlt | hgt
  · /-- Step 2. If $c<1$: $Y_T(c)-1\ge(1-m_T)(c-1)$, that is
    $Y_T(c)-c\ge m_T(1-c)=m_T|c-1|$. -/
    have hneg : c - 1 < 0 := by linarith
    rw [le_div_iff_of_neg hneg] at h
    rw [abs_of_neg hneg]
    have : (2 * acFlow T (1 / 2) - 1) * -(c - 1) ≤ acFlow T c - c := by linarith
    exact this.trans (le_abs_self _)
  · /-- Step 3. If $c>1$: $Y_T(c)-1\le(1-m_T)(c-1)$, that is
    $c-Y_T(c)\ge m_T(c-1)=m_T|c-1|$. -/
    have hpos : 0 < c - 1 := by linarith
    rw [le_div_iff₀ hpos] at h
    rw [abs_of_pos hpos]
    have : (2 * acFlow T (1 / 2) - 1) * (c - 1) ≤ -(acFlow T c - c) := by linarith
    exact this.trans (neg_le_abs _)

/-- The bound of `acDisplacementConst_mul_le` is an equality at `c = 1/2`, so `m_T` is the
least value of `|Y_T(c) - c| / |c - 1|` on `I = [1/2, 3/2]`. -/
theorem acDisplacementConst_mul_eq {T : ℝ} (hT : 0 ≤ T) :
    acDisplacementConst T * |(1 / 2 : ℝ) - 1| = |acFlow T (1 / 2) - 1 / 2| := by
  have h := (acFlow_mem_Icc_of_le_one (c := 1 / 2) hT (by norm_num) (by norm_num)).1
  have e1 : |(1 / 2 : ℝ) - 1| = 1 / 2 := by norm_num [abs_of_neg]
  have e2 : |acFlow T (1 / 2) - 1 / 2| = acFlow T (1 / 2) - 1 / 2 :=
    abs_of_nonneg (by linarith)
  rw [e1, e2, acDisplacementConst]
  ring

/-! ### Non-vacuity

The pointwise map `u ↦ Y_T ∘ u` (the Allen–Cahn flow without diffusion) preserves order and
sends constants to constants through `Y_T`: the hypothesis on the true map in
`cor_ac_tail_gap` is satisfiable. -/

example {κ : Type*} (T : ℝ) (hT : 0 ≤ T) :
    OrderScalarMap (fun (u : κ → ℝ) x => acFlow T (u x)) (acFlow T) (1 / 2) 2 :=
  OrderScalarMap.of_acFlow (by norm_num) (by norm_num) (by norm_num) hT
    (fun _ _ _ _ huw x => (acFlow_strictMono hT).monotone (huw x)) (fun _ _ => rfl)

end LongTime
