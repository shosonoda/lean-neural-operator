import Mathlib
import Architect

/-!
# Rollout errors, risks and the standing assumptions (definitions)

Definition module for the abstract part of the draft (its sections on the problem setting,
on deterministic error propagation and on statistical bounds, and the order argument of the
appendix on additional remarks). It imports no theorem module.

## Encoding

* **State space.** The draft works in a nonempty closed subset `U₀` of a real Banach space
  `X`, with balls taken relative to `U₀`. Here `U₀` is an abstract type `U` carrying a
  (pseudo)metric; theorems add `[MetricSpace U] [CompleteSpace U]` where the fixed point
  theorem is used. No linear structure is assumed, so every hypothesis of the draft that is
  written with the difference `Φhat - Φstar` is stated in its metric form (see
  `LongTime.prop_refined`, `LongTime.eq_mass`).
* **Maps.** The target and the model are self-maps `Φstar Φhat : U → U` ("maps `U₀` into
  itself" is built into the type); `u_j = Φstar^[j] u₀` and `\hat u_j = Φhat^[j] u₀`.
* **Errors.** `rolloutError Φ Φstar J u` is the real number `e_J(Φ; u)`.
  `supRolloutError Φ Φstar C J` (the draft's `E_J[Φ, C]`) and `trueRadius Φstar C ustar J`
  (the draft's `R_C(JT)`) are `ℝ≥0∞`-valued suprema: a real supremum of an unbounded family
  is `0` in Lean, and the draft allows these suprema to be infinite. With `0 * ⊤ = 0` in
  `ℝ≥0∞` this is also the draft's convention "omit terms with zero coefficient even if a
  supremum is infinite".
* **Risks.** `risk Φ Φstar P J` (the draft's `L_J[Φ, Π]`) is a Bochner integral. It is the
  draft's quantity whenever `u ↦ e_J(Φ; u)^2` is integrable, which holds under
  `StatAssumption` for a finite measure `P` on a second-countable Borel space; every
  statement that uses `risk` assumes this. `empRisk Φ Φstar S` is `\hat L_n[Φ]` for the
  sample `S : Fin n → U`.
* **Lipschitz constants.** The draft's `Lip_V(H)` (least constant, possibly infinite) never
  appears: every Lipschitz hypothesis is `LipschitzOnWith K H V` or `LipschitzWith K H` with
  an explicit `K : ℝ≥0`.
* **Diameter.** `diam(U₀)` is replaced by an explicit bound `D` with `dist u v ≤ D`.
* **Order setting.** For the order argument the state space is `ι → ℝ` (`ι` finite and
  nonempty: grid functions with the maximum norm and the pointwise order), the constant
  function `c 𝟏` is `fun _ => c` and the input class is the order interval
  `Set.Icc (fun _ => a) (fun _ => b)`. `OrderScalarMap Φ y a b` packages the hypotheses on
  an order-preserving map that sends constants to constants through a scalar map `y`.
  `endpointRadius y a b z J` is the radius about `z` computed from the two endpoint orbits
  (`\hat R_C(J)` for the learned scalar map, `R_C(JT)` for the scalar true flow), and
  `tailBound Y Yhat a b z J` is their sum, the draft's `B_J` of `cor:ac-tail`.

The Greek capital `Π` is not an identifier character in Lean, so laws are named `P`,
`Ptrain`, `Ptest`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace LongTime

variable {U : Type*}

/-! ### Errors and risks -/

section Errors

variable [PseudoMetricSpace U]

/-- The rollout error `e_J(Φ; u) = dist (Φ^J u) (Φ_*^J u)` of the candidate time map `Φ`
against the target map `Φstar`, after `J` steps from the input `u`. -/
@[blueprint "def:lt-rollout-error"
  (statement := /-- For a candidate time map $\Phi$, the true time map $\Phi_\ast$, an input
  $u_0$ and an integer $J\ge0$,
  \[
   e_J(\Phi;u_0)=\|\Phi^J(u_0)-\Phi_\ast^J(u_0)\|_X .
  \]
  In Lean the state space is a metric space and the norm of the difference is the
  distance. -/)]
def rolloutError (Φ Φstar : U → U) (J : ℕ) (u : U) : ℝ :=
  dist (Φ^[J] u) (Φstar^[J] u)

/-- The worst-case rollout error `E_J[Φ, C] = sup_{u ∈ C} e_J(Φ; u)`, as an extended
nonnegative real. -/
@[blueprint "def:lt-sup-rollout-error"
  (statement := /-- For $\mathcal C\subseteq U_0$ and an integer $J\ge0$,
  \[
   E_J[\Phi,\mathcal C]=\sup_{u_0\in\mathcal C}e_J(\Phi;u_0)\in[0,\infty] .
  \]
  The supremum is taken in $[0,\infty]$, so that it may be infinite; products use
  $0\cdot\infty=0$. -/)]
noncomputable def supRolloutError (Φ Φstar : U → U) (C : Set U) (J : ℕ) : ℝ≥0∞ :=
  ⨆ u ∈ C, edist (Φ^[J] u) (Φstar^[J] u)

/-- The true radius `R_C(JT) = sup_{u ∈ C} dist (Φ_*^J u) u_*` at the rollout step `J`, as
an extended nonnegative real. Only the times `t = JT` occur in the abstract theory. -/
@[blueprint "def:lt-true-radius"
  (statement := /-- For $\mathcal C\subseteq U_0$ and a point $u_\ast$,
  \[
   R_{\mathcal C}(JT)=\sup_{u_0\in\mathcal C}\|u(JT;u_0)-u_\ast\|_X
   =\sup_{u_0\in\mathcal C}\|\Phi_\ast^J(u_0)-u_\ast\|_X\in[0,\infty] .
  \]
  Only the times $t=JT$ occur in the abstract theory. -/)]
noncomputable def trueRadius (Φstar : U → U) (C : Set U) (ustar : U) (J : ℕ) : ℝ≥0∞ :=
  ⨆ u ∈ C, edist (Φstar^[J] u) ustar

/-- The mean squared rollout error `L_J[Φ, P] = E_{u ∼ P} e_J(Φ; u)^2` (Bochner integral;
see the module docstring for the integrability caveat). The one-step population risk
`L[Φ, P]` is `risk Φ Φstar P 1`. -/
@[blueprint "def:lt-risk"
  (statement := /-- For a law $\Pi$ on $U_0$ and an integer $J\ge0$,
  \[
   L_J[\Phi,\Pi]=\mathbb E_{u_0\sim\Pi}\,e_J(\Phi;u_0)^2 ,\qquad
   L[\Phi,\Pi]=L_1[\Phi,\Pi].
  \]
  In Lean this is a Bochner integral; every statement that uses it carries hypotheses
  (bounded state space, measurable maps, finite measure) that make the integrand
  integrable. -/)]
noncomputable def risk [MeasurableSpace U] (Φ Φstar : U → U) (P : Measure U) (J : ℕ) : ℝ :=
  ∫ u, rolloutError Φ Φstar J u ^ 2 ∂P

/-- The one-step empirical risk `\hat L_n[Φ] = n⁻¹ ∑ᵢ e_1(Φ; u_{0,i})^2` on the sample
`S : Fin n → U` of training inputs (observations are exact). -/
@[blueprint "def:lt-emp-risk"
  (statement := /-- For training inputs $u_{0,1},\dots,u_{0,n}$,
  \[
   \widehat L_n[\Phi]=\frac1n\sum_{i=1}^n e_1(\Phi;u_{0,i})^2 .
  \]
  -/)]
noncomputable def empRisk {n : ℕ} (Φ Φstar : U → U) (S : Fin n → U) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, rolloutError Φ Φstar 1 (S i) ^ 2

open Classical in
/-- The number `N_r` of training inputs in the open ball `B_r(u_*)`. -/
@[blueprint "def:lt-ball-count"
  (statement := /-- For training inputs $u_{0,1},\dots,u_{0,n}$, a point $u_\ast$ and
  $r>0$, $N_r=\#\{i:u_{0,i}\in B_r(u_\ast)\}$ counts the training inputs in the open ball
  $B_r(u_\ast)$. -/)]
noncomputable def ballCount {n : ℕ} (S : Fin n → U) (ustar : U) (r : ℝ) : ℕ :=
  (Finset.univ.filter fun i => S i ∈ ball ustar r).card

end Errors

/-! ### Assumptions of the deterministic and of the statistical theory -/

section Assumptions

variable [PseudoMetricSpace U]

/-- Assumption `ass:local` of the draft (entry into a ball about a fixed point of the target
map on which both maps contract), together with the standing hypothesis `Φ_*(u_*) = u_*`.

`δstar` and `δhat` are explicit Lipschitz bounds (`ℝ≥0`), not least constants. The class `C`
is not required to be nonempty here; statements about `E_J[Φhat, C]` add `C.Nonempty`. -/
@[blueprint "ass:local"
  (statement := /-- Fix $u_\ast\in U_0$ with $\Phi_\ast(u_\ast)=u_\ast$. For some $R>0$,
  integer $J_0\ge0$ and $\delta_\ast,\widehat\delta\in[0,1)$,
  \begin{gather*}
   \Phi_\ast^{J_0}(\mathcal C)\cup\widehat\Phi^{J_0}(\mathcal C)
   \subseteq\overline B_R(u_\ast),\\
   \operatorname{Lip}_{\overline B_R(u_\ast)}(\Phi_\ast)\le\delta_\ast,\quad
   \operatorname{Lip}_{\overline B_R(u_\ast)}(\widehat\Phi)\le\widehat\delta,\\
   e_1(\widehat\Phi;u_\ast)=\|\widehat\Phi(u_\ast)-u_\ast\|_X
   \le (1-\widehat\delta)R.
  \end{gather*}
  Here $\overline B_R(u_\ast)$ is the closed ball in $U_0$. -/)]
structure LocalAssumption (Φstar Φhat : U → U) (C : Set U) (ustar : U) (R : ℝ) (J₀ : ℕ)
    (δstar δhat : ℝ≥0) : Prop where
  /-- The radius is positive. -/
  R_pos : 0 < R
  /-- The contraction factor of the target map is less than one. -/
  δstar_lt_one : δstar < 1
  /-- The contraction factor of the model is less than one. -/
  δhat_lt_one : δhat < 1
  /-- `u_*` is a fixed point of the target map. -/
  fixed : Φstar ustar = ustar
  /-- The true states lie in the ball at step `J₀`. -/
  entry_true : ∀ u ∈ C, Φstar^[J₀] u ∈ closedBall ustar R
  /-- The predicted states lie in the ball at step `J₀`. -/
  entry_model : ∀ u ∈ C, Φhat^[J₀] u ∈ closedBall ustar R
  /-- The target map is `δstar`-Lipschitz on the ball. -/
  lip_true : LipschitzOnWith δstar Φstar (closedBall ustar R)
  /-- The model is `δhat`-Lipschitz on the ball. -/
  lip_model : LipschitzOnWith δhat Φhat (closedBall ustar R)
  /-- The one-step error at the true fixed point is at most `(1 - δhat) R`. -/
  error_le : dist (Φhat ustar) ustar ≤ (1 - δhat) * R

/-- Assumption `ass:stat` of the draft for one fixed fitted map: the state space is bounded
(`D` is an explicit bound of its diameter), the target map is Lipschitz and the fitted map
is Borel measurable.

Separability of `X` is the instance argument `[SecondCountableTopology U]` of the theorems,
and the Borel σ-algebra is `[MeasurableSpace U] [BorelSpace U]`. The draft's "jointly
measurable in the training randomness and the input" reduces to `Measurable Φhat` because
the theorems of the statistical part are stated for a deterministic map (the randomness of
the sample is handled by an event of the sample space, see `LongTime.thm_direct`). -/
@[blueprint "ass:stat"
  (statement := /-- Let $X$ be separable, $U_0$ bounded and $\Phi_\ast$ Lipschitz on
  $U_0$. The fitted map $\widehat\Phi_n:U_0\to U_0$ is jointly measurable in the training
  randomness and the input.

  In Lean: one fixed Borel measurable map $\widehat\Phi$, an explicit bound $D$ of
  $\operatorname{diam}(U_0)$, and a Lipschitz target map. -/)]
structure StatAssumption [MeasurableSpace U] (Φstar Φhat : U → U) (D : ℝ) : Prop where
  /-- The state space has diameter at most `D`. -/
  dist_le : ∀ u v : U, dist u v ≤ D
  /-- The target map is Lipschitz. -/
  lipschitz_true : ∃ K : ℝ≥0, LipschitzWith K Φstar
  /-- The fitted map is measurable. -/
  measurable_model : Measurable Φhat

/-- Assumption `ass:attraction` of the draft: the true states converge to the fixed point
`u_*` in mean square under the test law, and the fitted map is `δhat`-Lipschitz on the
closed ball of radius `R` about `u_*`.

The integral in `attraction` is a Bochner integral. Under `StatAssumption` and for a finite
measure on a second-countable Borel space its integrand is bounded and measurable, so it is
the draft's expectation; the theorems use the two assumptions together. -/
@[blueprint "ass:attraction"
  (statement := /-- For a fixed point $u_\ast$ of $\Phi_\ast$,
  \[
   \lim_{j\to\infty}\mathbb E_{u_0\sim\Pi_{\mathrm{test}}}\|u_j-u_\ast\|_X^2=0 .
  \]
  Fix $R>0$ and $\widehat\delta\in[0,1)$ with
  $\operatorname{Lip}_{\overline B_R(u_\ast)}(\widehat\Phi_n)\le\widehat\delta$. -/)]
structure AttractionAssumption [MeasurableSpace U] (Φstar Φhat : U → U) (Ptest : Measure U)
    (ustar : U) (R : ℝ) (δhat : ℝ≥0) : Prop where
  /-- `u_*` is a fixed point of the target map. -/
  fixed : Φstar ustar = ustar
  /-- Mean-square attraction of the true states under the test law. -/
  attraction :
    Tendsto (fun j : ℕ => ∫ u, dist (Φstar^[j] u) ustar ^ 2 ∂Ptest) atTop (𝓝 0)
  /-- The radius is positive. -/
  R_pos : 0 < R
  /-- The contraction factor of the model is less than one. -/
  δhat_lt_one : δhat < 1
  /-- The model is `δhat`-Lipschitz on the ball. -/
  lip_model : LipschitzOnWith δhat Φhat (closedBall ustar R)

end Assumptions

/-- The right-hand side of the bound `eq:local` of `thm:local`, as a function of
`k = J - J₀`, with `b = e_1(\hat Φ; u_*)`:
`R δ_*^k + (R - b / (1 - \hat δ)) \hat δ^k + b / (1 - \hat δ)`. -/
@[blueprint "def:lt-local-bound"
  (statement := /-- For $R>0$, $\delta_\ast,\widehat\delta\in[0,1)$, $b\ge0$ and an integer
  $k\ge0$, the right-hand side of the bound of \texttt{thm:local} at $J=J_0+k$ is
  \[
   \beta_k=R\delta_\ast^{k}
   +\left(R-\frac{b}{1-\widehat\delta}\right)\widehat\delta^{k}
   +\frac{b}{1-\widehat\delta},\qquad b=e_1(\widehat\Phi;u_\ast).
  \]
  -/)]
noncomputable def localBound (R δstar δhat b : ℝ) (k : ℕ) : ℝ :=
  R * δstar ^ k + (R - b / (1 - δhat)) * δhat ^ k + b / (1 - δhat)

/-- The constant `C_loc` of `thm:direct`, with `\bar η = δhat + Lstar` (`Lstar` a Lipschitz
bound of the target map on the ball) and `D` a bound of the diameter of the state space. -/
@[blueprint "def:lt-C-loc"
  (statement := /-- With $\bar\eta=\widehat\delta+L_\ast$, where $L_\ast$ bounds
  $\operatorname{Lip}_{\overline B_R(u_\ast)}(\Phi_\ast)$, and $D$ a bound of
  $\operatorname{diam}(U_0)$,
  \[
   C_{\rm loc}=\max\left\{\frac{\bar\eta+2c_\Pi^{-\frac{1}{2}}}{1-\widehat\delta},
   \frac{D}{R_0}\right\}^{2}
   \max\left\{1,\left(\frac{8}{c_\Pi}\right)^{\frac{2}{\alpha}}\right\}.
  \]
  -/)]
noncomputable def Cloc (δhat Lstar cP α D R₀ : ℝ) : ℝ :=
  max ((δhat + Lstar + 2 / Real.sqrt cP) / (1 - δhat)) (D / R₀) ^ 2 *
    max 1 ((8 / cP) ^ (2 / α))

/-! ### Order setting -/

section Order

variable {ι : Type*}

/-- The hypotheses of the order argument on a self-map `Φ` of the space `ι → ℝ` of grid
functions and a scalar map `y`: `Φ` preserves the pointwise order on the box
`{u | a 𝟏 ≤ u ≤ b 𝟏}`, it sends the constant `c 𝟏` to `y c 𝟏` for `c ∈ [a, b]`, and `y` is a
continuous self-map of `[a, b]`.

For the model this is the hypothesis of `thm:order-limit` on `\hat Φ` and `\hat Y_T`; for
the target map it abstracts the properties of the true flow used there (comparison, and the
scalar flow `Y_T` on constant states). -/
@[blueprint "def:lt-order-scalar-map"
  (statement := /-- Let $\mathcal C=\{u:a\mathbf 1\le u\le b\mathbf 1\}$ in the space of real
  grid functions with the pointwise order. A map $\Phi$ \emph{preserves order on $\mathcal C$
  with scalar map $y$} if $u\le w$ implies $\Phi(u)\le\Phi(w)$ for $u,w\in\mathcal C$,
  $\Phi(c\mathbf 1)=y(c)\mathbf 1$ for $c\in[a,b]$, and $y:[a,b]\to[a,b]$ is continuous.
  These are the hypotheses of \texttt{thm:order-limit} on the pair
  $(\widehat\Phi,\widehat Y_T)$, and the properties of the true flow $(\Phi_\ast,Y_T)$ used
  in its proof. -/)]
structure OrderScalarMap (Φ : (ι → ℝ) → (ι → ℝ)) (y : ℝ → ℝ) (a b : ℝ) : Prop where
  /-- `Φ` preserves order on the box. -/
  monotoneOn : MonotoneOn Φ (Set.Icc (fun _ => a) (fun _ => b))
  /-- Constants are mapped to constants through `y`. -/
  map_const : ∀ c ∈ Set.Icc a b, Φ (fun _ => c) = fun _ => y c
  /-- `y` maps `[a, b]` into itself. -/
  mapsTo : Set.MapsTo y (Set.Icc a b) (Set.Icc a b)
  /-- `y` is continuous on `[a, b]`. -/
  continuousOn : ContinuousOn y (Set.Icc a b)

/-- The endpoint radius `max_{c ∈ {a, b}} |y^J(c) - z|` of a scalar map `y` about `z`. For
`y = \hat Y_T` this is the predicted radius `\hat R_C(J)` of `thm:order-limit`; for the
scalar true flow `y = Y_T` it is the true radius `R_C(JT)`. -/
@[blueprint "def:lt-endpoint-radius"
  (statement := /-- For a scalar map $y:[a,b]\to[a,b]$, a point $z$ and an integer $J\ge0$,
  \[
   \rho_J(y;z)=\max_{c\in\{a,b\}}|y^{J}(c)-z| .
  \]
  With $y=\widehat Y_T$ and $z=z_\ast$ this is the predicted radius
  $\widehat R_{\mathcal C}(J)$; with $y=Y_T$ it is the true radius $R_{\mathcal C}(JT)$. -/)]
def endpointRadius (y : ℝ → ℝ) (a b z : ℝ) (J : ℕ) : ℝ :=
  max |y^[J] a - z| |y^[J] b - z|

/-- The bound `B_J = R_C(JT) + \hat R_C(J)` of `cor:ac-tail`: the sum of the endpoint radii
about `z` at step `J` of the scalar true map `Y` and of the learned scalar map `Yhat`. It is
computed from the two orbits of the endpoints `a` and `b` under each map. -/
@[blueprint "def:lt-tail-bound"
  (title := /-- The bound $B_J$ from two constant inputs -/)
  (statement := /-- For scalar maps $Y_T,\widehat Y_T:[a,b]\to[a,b]$, a point $z$ and an
  integer $J\ge0$, with
  $R_{\mathcal C}(JT)=\max_{c\in\{a,b\}}|Y_T^{\,J}(c)-z|$ and
  $\widehat R_{\mathcal C}(J)=\max_{c\in\{a,b\}}|\widehat Y_T^{\,J}(c)-z|$,
  \[
   B_J:=R_{\mathcal C}(JT)+\widehat R_{\mathcal C}(J).
  \]
  In the Allen--Cahn case $z=1$ in signed coordinates and
  $\mathcal C=\mathcal C_\sigma$. -/)]
def tailBound (Y Yhat : ℝ → ℝ) (a b z : ℝ) (J : ℕ) : ℝ :=
  endpointRadius Y a b z J + endpointRadius Yhat a b z J

end Order

/-! ### Non-vacuity

A model of `LocalAssumption` on `U = ℝ` with `u_* = 0`, `R = 1`, `J₀ = 0`: the target map
`u ↦ u / 2` and the model `u ↦ u / 2 + 1 / 4` (its fixed point `1 / 2` attains the upper
bound `e_1 / (1 - δhat)` of `eq:limit`). -/

example :
    LocalAssumption (fun u : ℝ => u / 2) (fun u : ℝ => u / 2 + 1 / 4) (closedBall 0 1) 0 1 0
      2⁻¹ 2⁻¹ where
  R_pos := one_pos
  δstar_lt_one := by rw [← NNReal.coe_lt_coe]; norm_num
  δhat_lt_one := by rw [← NNReal.coe_lt_coe]; norm_num
  fixed := by norm_num
  entry_true := fun u hu => by simpa using hu
  entry_model := fun u hu => by simpa using hu
  lip_true := by
    refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
    simp only [Real.dist_eq, NNReal.coe_inv, NNReal.coe_ofNat]
    rw [show x / 2 - y / 2 = 2⁻¹ * (x - y) by ring, abs_mul]
    norm_num
  lip_model := by
    refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
    simp only [Real.dist_eq, NNReal.coe_inv, NNReal.coe_ofNat]
    rw [show x / 2 + 1 / 4 - (y / 2 + 1 / 4) = 2⁻¹ * (x - y) by ring, abs_mul]
    norm_num
  error_le := by
    simp only [Real.dist_eq, NNReal.coe_inv, NNReal.coe_ofNat]
    norm_num

end LongTime
