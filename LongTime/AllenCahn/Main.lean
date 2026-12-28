import LongTime.Setting.AllenCahn
import LongTime.AllenCahn.Scalar
import LongTime.PicardGrid.Order
import LongTime.Order.Risk

/-!
# The Allen–Cahn example: entry, limiting error and larger test amplitudes

Statements and proofs of `thm:ac-zeros` (entry and limiting error) and `cor:ac-data` (larger
test amplitudes) of the draft, with the explicit constant of the direct bound, for the
Picard-type grid model `picardMap S B ρ M K` of `LongTime/PicardGrid/Defs.lean` and a true
time map that acts as the Allen–Cahn flow (`ACGridFlow`). The definitions are in
`LongTime/Setting/AllenCahn.lean`.

## Contents

* **Change of variables.** `rolloutError_of_semiconj`, `supRolloutError_image_of_semiconj`,
  `trueRadius_image_of_semiconj`, `empRisk_comp_of_semiconj`, `risk_map_of_semiconj`: the
  rollout error, the worst-case error on a class, the true radius, the empirical and the
  population risk are invariant under an isometry that intertwines the two pairs of maps.
  `rolloutError_signed`, `supRolloutError_signedBox`, `empRisk_signed`: the case of the sign
  change `u ↦ σ u`, which maps the box `{a 𝟏 ≤ w ≤ b 𝟏}` onto `C_σ = signedBox ι σ a b`.
* **The model in signed coordinates.** `signConj_picardMap`: `w ↦ σ Φ_ρ(σ w)` is the grid
  model of the signed reaction `f(c) = σ ρ(σ c)`. `ac_scalar_map`:
  `σ Φ_ρ(σ c 𝟏) = Ŷ_T(c) 𝟏` with `Ŷ_T = scalarPicardMap τ f M K`, for every real `c`.
  `ACModelCondition.orderScalarMap`, `ACModelCondition.fixed_iff`: under the conditions of
  the theorem the signed model satisfies the hypotheses of the order argument on `[a, b]`,
  and `Ŷ_T(c) = c ↔ ρ(σ c) = 0` there. `ACModelCondition.scalar_lipschitz`,
  `ACModelCondition.sub_acFlow_lipschitz`: `Lip_{[a,b]}(Ŷ_T) ≤ e^{1/2}` and
  `Lip_{[a,b]}(Ŷ_T - Y_T) ≤ e^{1/2} + e^T`.
* **The true map.** `ACGridFlow.orderScalarMap`: in signed coordinates it satisfies the
  hypotheses of the order argument with the scalar flow `Y_T = acFlow T`.
  `ac_grid_trueRadius` (`eq:ac-entry`):
  `R_{C_σ}(J T) = max {1 - Y_{JT}(a), Y_{JT}(b) - 1} ≤ C(a, b) e^{-2JT}`.
* **`thm:ac-zeros`.** `ac_zeros_mapsTo` (the model maps `C_σ` into itself), `eq_ac_both`
  (`eq:ac-both`), `eq_ac_zeros` (`eq:ac-zeros`), `ac_zeros_uniform` (uniform convergence of
  the rollout error when the zero is unique), and `thm_ac_zeros`, their conjunction.
* **The training law.** `isProbabilityMeasure_acUniformConst`, `ACTrainingLaw.of_mixture`
  (the mixture of the draft is a probability law and satisfies `ACTrainingLaw`),
  `ACTrainingLaw.constantMass`, `ACTrainingLaw.constantMass_signed` (the mass condition
  `eq:constant-law` on `I = [1/2, 3/2]` with `p_lower = 1/6` for the law of `σ u_0`, both
  signs), `ACTrainingLaw.ball_mass` (`Π_train(B_r(σ 𝟏)) ≥ r/3` for `0 < r ≤ 1/2`, open and
  closed balls of the maximum norm).
* **`cor:ac-data`.** `ac_zero_mem_I`, `ACModelCondition.fixed_mem_I` (the zeros of `f` in
  `[1/2, 2]` lie in `I`), `ac_zeros_le_half` (the cap `1/2`), `ac_data_sign` (one sign),
  `cor_ac_data_explicit` (both signs, the explicit bound), `eq_ac_direct` (`eq:ac-direct`:
  the explicit bound is at most `C_T' max {L̂_n^{1/3}, log(2/ζ)/n}`), and `cor_ac_data`.

## Encoding and deviations from the draft

* **Signs.** `σ` is a real number with `σ = 1 ∨ σ = -1`; `u_* = σ 𝟏` is `fun _ => σ`. The
  proofs work in signed coordinates `w = σ u`: the maps `w ↦ σ Φ(σ w)` (`signConj`) on the
  box, with the equilibrium `𝟏`. The sign change is an isometry of the maximum norm, so all
  errors, radii and risks are unchanged.
* **The grid and the model.** The grid is a finite nonempty index type `ι`, the state space
  is `ι → ℝ` with the maximum norm, `S = S_τ` and `B = 𝓑_τ` are matrices with nonnegative
  entries, `S 𝟏 = 𝟏`, `B 𝟏 = τ 𝟏`, `τ > 0`, and `T = M τ`. `K ≥ 1` and `M ≥ 1` are
  hypotheses (for `K = 0` the model is `S^M`, every constant is a fixed point and
  `eq:ac-zeros` fails). "`L_ρ = Lip_{[a,b]}(f)`" is: some `L` such that `f` is
  `L`-Lipschitz on `[a, b]` and `2 M L 𝓑_τ ≤ S_τ` entrywise. Nothing is assumed on `ρ`
  outside the signed interval. All this is `ACModelCondition`.
* **The true map** is any map `Φstar` with `ACGridFlow Φstar T a b`: odd and order
  preserving on the box, and equal to `c 𝟏 ↦ Y_T(c) 𝟏` on its constants. These are the
  properties of the exact time-`T` map of the grid equation `u' = -A_h u + u - u^3` that the
  proofs use (the draft takes them from `prop:rd-true`). The exact map has them; the
  theorems of this file are restated for it in `LongTime/AllenCahn/GridFlow.lean`.
* **The interval.** `0 < a ≤ 1 ≤ b` instead of `0 < a < 1 < b`. The set `U_0` and the bound
  `b ≤ R_in` do not appear: they only say that `C_σ` is a set of admissible inputs.
* **`eq:ac-both`** is stated for every real `R` (not only `R > 0`), with the maximum over
  `c ∈ {a, b}` written out.
* **`eq:ac-zeros`.** The right-hand side is a number `m` with
  `IsGreatest ((fun c => |c - 1|) '' {c | c ∈ [a, b] ∧ ρ (σ c) = 0}) m`: the set of zeros
  is nonempty and the maximum is attained. The limit is in `ℝ≥0∞`, where `E_J` lives.
* **Unique zero.** The hypothesis is "every zero of `f` in `[a, b]` equals `c_ρ`"; that
  `c_ρ` is a zero follows, since a zero exists.
* **The training law** is any probability law `Ptrain` with `(1/2) Π_unif ≤ Ptrain`
  (`ACTrainingLaw`), `Π_unif` the law of `c 𝟏` for `c` uniform on `[-3/2, 3/2]`: "with
  probability `1/2` a uniform constant, otherwise any law". The other half need not be
  carried by `U_0`.
* **The event.** `T > 0`, the true map (`ACGridFlow Φstar T (1/2) 2`), `n ≥ 1` and `ζ` are
  fixed first. The statements give one measurable set `A` of samples
  `D : Fin n → (ι → ℝ)` with `Ptrain^{⊗n}(A) ≥ 1 - ζ`, and then, for every `D ∈ A`, both
  signs and every model: matrices `S`, `B`, step `τ`, reaction `ρ`, Lipschitz bound `L`,
  numbers `M`, `K` with `T = M τ`, the conditions of the theorem on `[1/2, 2]` for that
  sign, and `f < 0` on `(3/2, 2]`. So the event depends on the input sample only, and all
  of the model, including the matrices and the step, is chosen after it; the constant
  depends on `T` only. For `σ = -1` the event is the preimage, under the sign change of
  the sample, of the event of `prop:several` for the law of `-u_0`; the uniform half of
  the training law is invariant under this reflection. The two events have failure
  probability `ζ/2` each.
* **The risks.** `L̂_n[Φ_ρ] = empRisk (picardMap S B ρ M K) Φstar D` is the empirical
  one-step risk of the original model on the original sample, with the error in the
  maximum norm, as in `prop_several`.
* **The Lipschitz bound of `Ŷ_T` on `I`.** The scalar bound `e^{K T L}` needs a reaction
  that is Lipschitz on the whole line. The reaction is replaced by its clamped version,
  which has the same Lipschitz constant and gives the same stages on `[a, b]`, since the
  stages stay in `[a, b]`.
* **The constant.** `C_T' = acDataConst T = max {(96 N / m_T²)^{1/3},
  48 N log(16 N) / log 2}` with `N = acDataCount T = max {1, ⌈4 (e^{1/2} + e^T) / m_T⌉}`
  and `m_T = acDisplacementConst T`; the draft gives no value. The comparison
  `eq_ac_direct` uses `log(16 N / ζ) ≤ (log(16 N) / log 2) log(2 / ζ)` for `ζ < 1`.
* **Test laws.** The statements include the consequence for a test law carried by `C_σ`:
  `limsup_J L_J ≤` the square of the bound.
-/

open MeasureTheory Filter Topology Metric Function Set
open scoped ENNReal NNReal Matrix

namespace LongTime

/-! ### Change of variables by an isometry -/

section ChangeOfVariables

variable {U V : Type*} [PseudoMetricSpace U] [PseudoMetricSpace V] {g : U → V}
  {Φ' Φstar' : U → U} {Φ Φstar : V → V}

/-- The rollout error is invariant under an isometric change of variables `g` that
intertwines the two pairs of maps. -/
@[blueprint "lem:lt-rollout-error-isometry"
  (statement := /-- Let $g:U\to V$ be an isometry between metric spaces and let
  $\Phi',\Phi_\ast':U\to U$ and $\Phi,\Phi_\ast:V\to V$ satisfy
  $g\circ\Phi'=\Phi\circ g$ and $g\circ\Phi_\ast'=\Phi_\ast\circ g$. Then for every $u\in U$
  and $J\ge0$, the rollout errors of the two pairs agree:
  \[
   e_J(\Phi;g(u))=e_J(\Phi';u),
  \]
  where the left-hand side is computed with the target map $\Phi_\ast$ and the right-hand
  side with $\Phi_\ast'$. -/)]
theorem rolloutError_of_semiconj (hg : Isometry g) (h : Semiconj g Φ' Φ)
    (hstar : Semiconj g Φstar' Φstar) (J : ℕ) (u : U) :
    rolloutError Φ Φstar J (g u) = rolloutError Φ' Φstar' J u := by
  /-- By induction $g\circ\Phi'^J=\Phi^J\circ g$ and $g\circ\Phi_\ast'^J=\Phi_\ast^J\circ g$,
  and $g$ preserves distances. -/
  rw [rolloutError, rolloutError, ← (h.iterate_right J).eq u, ← (hstar.iterate_right J).eq u,
    hg.dist_eq]

/-- The worst-case rollout error over the image of a class under an isometric change of
variables is the worst-case rollout error of the transformed maps over the class. -/
@[blueprint "lem:lt-sup-rollout-error-isometry"
  (statement := /-- Under the hypotheses of \texttt{lem:lt-rollout-error-isometry}, for
  every class $\mathcal C\subseteq U$ and $J\ge0$,
  \[
   E_J[\Phi,g(\mathcal C)]=E_J[\Phi',\mathcal C].
  \]
  -/)]
theorem supRolloutError_image_of_semiconj (hg : Isometry g) (h : Semiconj g Φ' Φ)
    (hstar : Semiconj g Φstar' Φstar) (C : Set U) (J : ℕ) :
    supRolloutError Φ Φstar (g '' C) J = supRolloutError Φ' Φstar' C J := by
  /-- The supremum over $g(\mathcal C)$ is the supremum over $u\in\mathcal C$ of the errors
  at $g(u)$, which are the errors of the transformed maps at $u$. -/
  rw [supRolloutError, supRolloutError, iSup_image]
  refine iSup_congr fun u => iSup_congr fun _ => ?_
  rw [← (h.iterate_right J).eq u, ← (hstar.iterate_right J).eq u, hg.edist_eq]

/-- The true radius is invariant under an isometric change of variables. -/
@[blueprint "lem:lt-true-radius-isometry"
  (statement := /-- Let $g:U\to V$ be an isometry with
  $g\circ\Phi_\ast'=\Phi_\ast\circ g$. For every class $\mathcal C\subseteq U$, point
  $u_\ast\in U$ and $J\ge0$, the true radius of $g(\mathcal C)$ about $g(u_\ast)$ for
  $\Phi_\ast$ equals the true radius of $\mathcal C$ about $u_\ast$ for $\Phi_\ast'$:
  \[
   \sup_{v\in g(\mathcal C)}\|\Phi_\ast^J(v)-g(u_\ast)\|
   =\sup_{u\in\mathcal C}\|\Phi_\ast'^J(u)-u_\ast\| .
  \]
  -/)]
theorem trueRadius_image_of_semiconj (hg : Isometry g) (hstar : Semiconj g Φstar' Φstar)
    (C : Set U) (ustar : U) (J : ℕ) :
    trueRadius Φstar (g '' C) (g ustar) J = trueRadius Φstar' C ustar J := by
  rw [trueRadius, trueRadius, iSup_image]
  refine iSup_congr fun u => iSup_congr fun _ => ?_
  rw [← (hstar.iterate_right J).eq u, hg.edist_eq]

/-- The empirical one-step risk is invariant under an isometric change of variables applied
to the maps and to the sample. -/
@[blueprint "lem:lt-emp-risk-isometry"
  (statement := /-- Under the hypotheses of \texttt{lem:lt-rollout-error-isometry}, for
  training inputs $u_{0,1},\dots,u_{0,n}\in U$, the empirical one-step risk of $\Phi$ on the
  transformed sample $g(u_{0,1}),\dots,g(u_{0,n})$ equals the empirical one-step risk of
  $\Phi'$ on the sample:
  \[
   \frac1n\sum_{i=1}^ne_1(\Phi;g(u_{0,i}))^2=\frac1n\sum_{i=1}^ne_1(\Phi';u_{0,i})^2 .
  \]
  For the sign change this is the remark of the draft that under $u_0\mapsto\sigma u_0$ the
  one-step risk is unchanged for the transformed map. -/)]
theorem empRisk_comp_of_semiconj (hg : Isometry g) (h : Semiconj g Φ' Φ)
    (hstar : Semiconj g Φstar' Φstar) {n : ℕ} (D : Fin n → U) :
    empRisk Φ Φstar (fun i => g (D i)) = empRisk Φ' Φstar' D := by
  simp only [empRisk, rolloutError_of_semiconj hg h hstar]

/-- The risk at step `J` is invariant under an isometric change of variables applied to the
maps and to the law (the image measure). -/
@[blueprint "lem:lt-risk-isometry"
  (statement := /-- Under the hypotheses of \texttt{lem:lt-rollout-error-isometry}, let $g$
  also be a measurable embedding. For every measure $\Pi$ on $U$ and $J\ge0$,
  \[
   L_J[\Phi,g_\#\Pi]=L_J[\Phi',\Pi].
  \]
  -/)]
theorem risk_map_of_semiconj [MeasurableSpace U] [MeasurableSpace V] (hg : Isometry g)
    (hgm : MeasurableEmbedding g) (h : Semiconj g Φ' Φ) (hstar : Semiconj g Φstar' Φstar)
    (P : Measure U) (J : ℕ) :
    risk Φ Φstar (P.map g) J = risk Φ' Φstar' P J := by
  /-- Change of variables in the integral, and \texttt{lem:lt-rollout-error-isometry}. -/
  rw [risk, risk, hgm.integral_map]
  simp only [rolloutError_of_semiconj hg h hstar]

end ChangeOfVariables

/-! ### The sign change -/

section Sign

variable {ι : Type*} {σ a b : ℝ}

/-- `σ² = 1` for a sign. -/
@[blueprint "claim:lt-sign-sq"
  (statement := /-- For $\sigma\in\{-1,1\}$, $\sigma^2=1$. -/)]
theorem sign_mul_self (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

/-- The sign change is an involution. -/
@[blueprint "claim:lt-sign-involution"
  (statement := /-- For $\sigma\in\{-1,1\}$ and a grid function $u$,
  $\sigma(\sigma u)=u$: the sign change $u\mapsto\sigma u$ is an involution. -/)]
theorem sign_smul_smul (hσ : σ = 1 ∨ σ = -1) (u : ι → ℝ) : σ • σ • u = u := by
  rw [smul_smul, sign_mul_self hσ, one_smul]

/-- The sign change is an isometry of the grid functions with the maximum norm. -/
@[blueprint "claim:lt-sign-isometry"
  (statement := /-- For $\sigma\in\{-1,1\}$, the sign change $u\mapsto\sigma u$ is an
  isometry of the grid functions with the maximum norm. -/)]
theorem isometry_sign_smul [Fintype ι] (hσ : σ = 1 ∨ σ = -1) :
    Isometry (fun u : ι → ℝ => σ • u) := by
  refine Isometry.of_dist_eq fun u v => ?_
  have h1 : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  rw [dist_smul₀, h1, one_mul]

/-- The sign change is a measurable embedding. -/
@[blueprint "claim:lt-sign-measurable"
  (statement := /-- For $\sigma\in\{-1,1\}$, the sign change $u\mapsto\sigma u$ is a
  measurable embedding of the grid functions (a bijection, measurable in both
  directions). -/)]
theorem measurableEmbedding_sign_smul [Finite ι] (hσ : σ = 1 ∨ σ = -1) :
    MeasurableEmbedding (fun u : ι → ℝ => σ • u) :=
  measurableEmbedding_const_smul₀ (by rcases hσ with rfl | rfl <;> norm_num)

/-- A map in signed coordinates is conjugate to the map through the sign change:
`σ (σ Φ(σ w)) = Φ(σ w)`. -/
@[blueprint "claim:lt-sign-conj"
  (statement := /-- For $\sigma\in\{-1,1\}$ and a map $\Phi$ of grid functions, the map in
  signed coordinates $\Phi^\sigma(w)=\sigma\Phi(\sigma w)$
  (\texttt{def:lt-sign-conj}) satisfies $\sigma\,\Phi^\sigma(w)=\Phi(\sigma w)$ for
  every $w$: the sign change intertwines $\Phi^\sigma$ and $\Phi$. -/)]
theorem semiconj_sign_smul (hσ : σ = 1 ∨ σ = -1) (Φ : (ι → ℝ) → (ι → ℝ)) :
    Semiconj (fun u : ι → ℝ => σ • u) (signConj σ Φ) Φ := fun w =>
  sign_smul_smul hσ (Φ (σ • w))

/-- The class `C_σ` is the image of the box `{a 𝟏 ≤ w ≤ b 𝟏}` under the sign change. -/
@[blueprint "claim:lt-signed-box-image"
  (statement := /-- For $\sigma\in\{-1,1\}$, the class
  $\mathcal C_\sigma=\{u_0:a\mathbf 1\le\sigma u_0\le b\mathbf 1\}$
  (\texttt{def:lt-signed-box}) is the image of the box
  $\{a\mathbf 1\le w\le b\mathbf 1\}$ under the sign change $w\mapsto\sigma w$. -/)]
theorem image_sign_smul_Icc (hσ : σ = 1 ∨ σ = -1) :
    (fun u : ι → ℝ => σ • u) '' Icc (fun _ => a) (fun _ => b) = signedBox ι σ a b := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    change σ • σ • w ∈ Icc (fun _ : ι => a) (fun _ => b)
    rwa [sign_smul_smul hσ]
  · intro hu
    exact ⟨σ • u, hu, sign_smul_smul hσ u⟩

/-- The equilibrium `σ 𝟏` is the image of `𝟏` under the sign change. -/
@[blueprint "claim:lt-sign-equilibrium"
  (statement := /-- The equilibrium $u_\ast=\sigma\mathbf 1$ is the image of $\mathbf 1$
  under the sign change $w\mapsto\sigma w$. -/)]
theorem sign_smul_const_one (σ : ℝ) : (σ • fun _ : ι => (1 : ℝ)) = fun _ => σ := by
  ext
  simp

/-- The signed reaction vanishes exactly where the reaction vanishes at the signed value. -/
@[blueprint "claim:lt-signed-reaction-zero"
  (statement := /-- For $\sigma\in\{-1,1\}$, a reaction $\rho$ and a real $c$, the signed
  reaction $f(c)=\sigma\rho(\sigma c)$ (\texttt{def:lt-signed-reaction}) satisfies
  $f(c)=0$ if and only if $\rho(\sigma c)=0$. -/)]
theorem signedReaction_eq_zero_iff (hσ : σ = 1 ∨ σ = -1) (ρ : ℝ → ℝ) (c : ℝ) :
    signedReaction σ ρ c = 0 ↔ ρ (σ * c) = 0 := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  simp [signedReaction, hσ0]

/-- The rollout error at an input equals the rollout error of the maps in signed coordinates
at the signed input. -/
@[blueprint "lem:lt-rollout-error-signed"
  (statement := /-- Let $\sigma\in\{-1,1\}$. For maps $\Phi,\Phi_\ast$ of grid functions, an
  input $u_0$ and $J\ge0$, with $\Phi^\sigma(w)=\sigma\Phi(\sigma w)$ and
  $\Phi_\ast^\sigma(w)=\sigma\Phi_\ast(\sigma w)$,
  \[
   e_J(\Phi;u_0)=e_J(\Phi^\sigma;\sigma u_0),
  \]
  where the right-hand side is computed with the target map $\Phi_\ast^\sigma$: the sign
  change preserves the maximum norm. -/)]
theorem rolloutError_signed [Fintype ι] (hσ : σ = 1 ∨ σ = -1) (Φ Φstar : (ι → ℝ) → (ι → ℝ))
    (J : ℕ) (u : ι → ℝ) :
    rolloutError Φ Φstar J u = rolloutError (signConj σ Φ) (signConj σ Φstar) J (σ • u) := by
  /-- \texttt{lem:lt-rollout-error-isometry} for the isometric involution
  $g(w)=\sigma w$, at the point $\sigma u_0$: $g(\sigma u_0)=u_0$. -/
  have h := rolloutError_of_semiconj (isometry_sign_smul hσ) (semiconj_sign_smul hσ Φ)
    (semiconj_sign_smul hσ Φstar) J (σ • u)
  rwa [sign_smul_smul hσ] at h

/-- The worst-case rollout error on `C_σ` equals the worst-case rollout error of the maps in
signed coordinates on the box. -/
@[blueprint "lem:lt-sup-rollout-error-signed"
  (statement := /-- Let $\sigma\in\{-1,1\}$. For maps $\Phi,\Phi_\ast$ of grid functions and
  $J\ge0$,
  \[
   E_J[\Phi,\mathcal C_\sigma]=E_J[\Phi^\sigma,\{a\mathbf 1\le w\le b\mathbf 1\}],
  \]
  where the right-hand side is computed with the target map $\Phi_\ast^\sigma$. -/)]
theorem supRolloutError_signedBox [Fintype ι] (hσ : σ = 1 ∨ σ = -1)
    (Φ Φstar : (ι → ℝ) → (ι → ℝ)) (a b : ℝ) (J : ℕ) :
    supRolloutError Φ Φstar (signedBox ι σ a b) J =
      supRolloutError (signConj σ Φ) (signConj σ Φstar) (Icc (fun _ => a) (fun _ => b)) J := by
  /-- $\mathcal C_\sigma$ is the image of the box under $w\mapsto\sigma w$; apply
  \texttt{lem:lt-sup-rollout-error-isometry}. -/
  rw [← image_sign_smul_Icc hσ]
  exact supRolloutError_image_of_semiconj (isometry_sign_smul hσ) (semiconj_sign_smul hσ Φ)
    (semiconj_sign_smul hσ Φstar) _ J

/-- The empirical one-step risk on a sample equals the empirical one-step risk of the maps in
signed coordinates on the signed sample. -/
@[blueprint "lem:lt-emp-risk-signed"
  (statement := /-- Let $\sigma\in\{-1,1\}$. For maps $\Phi,\Phi_\ast$ of grid functions and
  training inputs $u_{0,1},\dots,u_{0,n}$,
  \[
   \widehat L_n[\Phi]=\frac1n\sum_{i=1}^ne_1(\Phi^\sigma;\sigma u_{0,i})^2 ,
  \]
  the empirical one-step risk of $\Phi^\sigma$ against $\Phi_\ast^\sigma$ on the signed
  sample: under $u_0\mapsto\sigma u_0$ the one-step risk is unchanged for the transformed
  map. -/)]
theorem empRisk_signed [Fintype ι] (hσ : σ = 1 ∨ σ = -1) (Φ Φstar : (ι → ℝ) → (ι → ℝ))
    {n : ℕ} (D : Fin n → ι → ℝ) :
    empRisk Φ Φstar D = empRisk (signConj σ Φ) (signConj σ Φstar) (fun i => σ • D i) := by
  have h := empRisk_comp_of_semiconj (isometry_sign_smul hσ) (semiconj_sign_smul hσ Φ)
    (semiconj_sign_smul hσ Φstar) (fun i => σ • D i)
  simpa only [sign_smul_smul hσ] using h

end Sign

/-! ### The Picard-type grid model in signed coordinates -/

section Model

variable {ι : Type*} [Fintype ι] {S B : Matrix ι ι ℝ} {τ T σ a b : ℝ} {ρ : ℝ → ℝ} {L : ℝ≥0}
  {M K : ℕ} {Φstar : (ι → ℝ) → (ι → ℝ)}

/-- The Picard stages of a signed input are the signed Picard stages of the model with the
signed reaction. -/
@[blueprint "claim:lt-picard-stage-signed"
  (statement := /-- Let $\sigma\in\{-1,1\}$ and $f(c)=\sigma\rho(\sigma c)$. In signed
  coordinates $w=\sigma u$, induction in the recursion of \texttt{def:fno-picard} gives, for
  all $k,i\ge0$,
  \[
   u_i^{(k)}[\rho](\sigma w)=\sigma\,u_i^{(k)}[f](w),
  \]
  where the bracket names the reaction and the argument the initial state. No hypothesis on
  $S_\tau$, $\mathcal B_\tau$ or $\rho$ is needed. -/)]
theorem picardStage_sign_smul (hσ : σ = 1 ∨ σ = -1) (S B : Matrix ι ι ℝ) (ρ : ℝ → ℝ)
    (w : ι → ℝ) (k i : ℕ) :
    picardStage S B ρ (σ • w) k i = σ • picardStage S B (signedReaction σ ρ) w k i := by
  /-- Induction on $k$ and, inside, on $i$. The matrices are linear, and
  $\rho(\sigma y)=\sigma f(y)$ because $\sigma^2=1$. -/
  have hρ : ∀ v : ι → ℝ, (fun x => ρ ((σ • v) x)) = σ • fun x => signedReaction σ ρ (v x) := by
    intro v
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, signedReaction]
    rw [← mul_assoc, sign_mul_self hσ, one_mul]
  induction k generalizing i with
  | zero =>
    induction i with
    | zero => simp [picardStage]
    | succ i ih => rw [picardStage, ih, picardStage, Matrix.mulVec_smul]
  | succ k ihk =>
    induction i with
    | zero => simp [picardStage]
    | succ i ih =>
      rw [picardStage, ih, ihk, picardStage, hρ, Matrix.mulVec_smul, Matrix.mulVec_smul,
        smul_add]

/-- `σ Φ_ρ(σ w) = Φ_f(w)`: in signed coordinates the Picard-type grid model with reaction `ρ`
is the Picard-type grid model with the signed reaction `f(c) = σ ρ(σ c)`. -/
@[blueprint "claim:lt-picard-map-signed"
  (statement := /-- In signed coordinates $w=\sigma u$, induction in the recursion of
  \texttt{def:fno-picard} gives $\sigma\Phi_\rho(\sigma w)=\Phi_f(w)$ with
  $f(c)=\sigma\rho(\sigma c)$. -/)]
theorem signConj_picardMap (hσ : σ = 1 ∨ σ = -1) (S B : Matrix ι ι ℝ) (ρ : ℝ → ℝ)
    (M K : ℕ) :
    signConj σ (picardMap S B ρ M K) = picardMap S B (signedReaction σ ρ) M K := by
  /-- \texttt{claim:lt-picard-stage-signed} at the stage $(K,M)$, and $\sigma^2=1$. -/
  funext w
  rw [signConj, picardMap, picardStage_sign_smul hσ, sign_smul_smul hσ]
  rfl

/-- The learned scalar map: `σ Φ_ρ(σ c 𝟏) = \hat Y_T(c) 𝟏`, where `\hat Y_T` is the scalar
Picard map of the signed reaction. -/
@[blueprint "claim:lt-ac-scalar-map"
  (statement := /-- Let $\sigma\in\{-1,1\}$, $S_\tau\mathbf 1=\mathbf 1$ and
  $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$. Let $\widehat Y_T$ be the scalar Picard map
  (\texttt{def:lt-scalar-picard-map}) of the signed reaction $f(c)=\sigma\rho(\sigma c)$.
  Then for every real $c$,
  \[
   \widehat Y_T(c)\mathbf 1=\sigma\Phi_\rho(\sigma c\mathbf 1).
  \]
  -/)]
theorem ac_scalar_map (hσ : σ = 1 ∨ σ = -1)
    (hS1 : S *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hB1 : B *ᵥ (fun _ => (1 : ℝ)) = fun _ => τ)
    (ρ : ℝ → ℝ) (M K : ℕ) (c : ℝ) :
    σ • picardMap S B ρ M K (fun _ => σ * c) =
      fun _ => scalarPicardMap τ (signedReaction σ ρ) M K c := by
  /-- $\sigma\Phi_\rho(\sigma c\mathbf 1)=\Phi_f(c\mathbf 1)$
  (\texttt{claim:lt-picard-map-signed}), and constants follow the scalar recursion
  (\texttt{claim:lt-const-stage}). -/
  have h1 : (fun _ : ι => σ * c) = σ • fun _ : ι => c := by
    ext
    simp
  have h2 := congrFun (signConj_picardMap hσ S B ρ M K) (fun _ => c)
  rw [signConj] at h2
  rw [h1, h2]
  exact picardStage_const hS1 hB1 (signedReaction σ ρ) c K M

/-- Under the conditions of `thm:ac-zeros` the model in signed coordinates preserves order on
the box and maps constants to constants through the scalar Picard map of the signed
reaction. -/
@[blueprint "claim:lt-ac-model-order"
  (statement := /-- Under the conditions of \texttt{thm:ac-zeros} on the model
  (\texttt{def:lt-ac-model-condition}) with $a\le b$ and a nonempty grid,
  \texttt{lem:stage-box} puts all stages for the signed inputs in $[a,b]$. Thus
  \texttt{prop:rd-order} applies: $\Phi_f$ preserves order on
  $\{a\mathbf 1\le w\le b\mathbf 1\}$, $\Phi_f(c\mathbf 1)=\widehat Y_T(c)\mathbf 1$, and the
  scalar map $\widehat Y_T:[a,b]\to[a,b]$ is continuous (and nondecreasing). -/)]
theorem ACModelCondition.orderScalarMap [Nonempty ι]
    (h : ACModelCondition S B τ ρ M K σ a b L) (hab : a ≤ b) :
    OrderScalarMap (picardMap S B (signedReaction σ ρ) M K)
      (scalarPicardMap τ (signedReaction σ ρ) M K) a b :=
  (claim_box_order_sign h.S_nonneg h.B_nonneg h.S_one h.B_one hab h.sign_left h.sign_right
    h.lipschitz h.matrix_test K).1

/-- Under the conditions of `thm:ac-zeros` the fixed points of the learned scalar map in
`[a, b]` are the zeros of the signed reaction. -/
@[blueprint "claim:lt-ac-fixed-zero"
  (statement := /-- Under the conditions of \texttt{thm:ac-zeros} on the model
  (\texttt{def:lt-ac-model-condition}) with $a\le b$ and a nonempty grid,
  \texttt{lem:rd-sign} gives
  \[
   \widehat Y_T(c)=c\ \Longleftrightarrow\ \rho(\sigma c)=0
   \quad (c\in[a,b]).
  \]
  -/)]
theorem ACModelCondition.fixed_iff [Nonempty ι] (hσ : σ = 1 ∨ σ = -1)
    (h : ACModelCondition S B τ ρ M K σ a b L) (hab : a ≤ b) {c : ℝ} (hc : c ∈ Icc a b) :
    scalarPicardMap τ (signedReaction σ ρ) M K c = c ↔ ρ (σ * c) = 0 := by
  /-- By \texttt{claim:lt-box-order-sign}, $\widehat Y_T(c)-c$ and $f(c)$ have the same
  sign, including zero, and $f(c)=\sigma\rho(\sigma c)$ vanishes exactly when
  $\rho(\sigma c)$ does. -/
  have hs := (claim_box_order_sign h.S_nonneg h.B_nonneg h.S_one h.B_one hab h.sign_left
    h.sign_right h.lipschitz h.matrix_test K).2 h.τ_pos h.one_le_M h.one_le_K c hc
  rw [← signedReaction_eq_zero_iff hσ, ← sub_eq_zero, ← sign_eq_zero_iff, hs, sign_eq_zero_iff]

/-- Under the conditions of `thm:ac-zeros` the horizon `T = M τ` is positive. -/
@[blueprint "claim:lt-ac-horizon-pos"
  (statement := /-- Under the conditions of \texttt{thm:ac-zeros} on the model
  (\texttt{def:lt-ac-model-condition}), which contain $\tau>0$ and $M\ge1$, the horizon
  $T=M\tau$ is positive. -/)]
theorem ACModelCondition.T_pos (h : ACModelCondition S B τ ρ M K σ a b L) (hT : T = M * τ) :
    0 < T := by
  rw [hT]
  exact mul_pos (Nat.cast_pos.mpr h.one_le_M) h.τ_pos

/-- Under the conditions of `thm:ac-zeros` the learned scalar map is Lipschitz on `[a, b]`
with constant `e^{1/2}`. -/
@[blueprint "lem:lt-ac-scalar-lip"
  (statement := /-- Under the conditions of \texttt{thm:ac-zeros} on the model
  (\texttt{def:lt-ac-model-condition}) with $a\le b$ and a nonempty grid, for all
  $c,c'\in[a,b]$,
  \[
   |\widehat Y_T(c)-\widehat Y_T(c')|\le e^{\frac12}|c-c'| ,
  \]
  that is $\operatorname{Lip}_{[a,b]}(\widehat Y_T)\le e^{TL_\rho}\le e^{\frac12}$. -/)]
theorem ACModelCondition.scalar_lipschitz [Nonempty ι]
    (h : ACModelCondition S B τ ρ M K σ a b L) (hab : a ≤ b) {c c' : ℝ} (hc : c ∈ Icc a b)
    (hc' : c' ∈ Icc a b) :
    |scalarPicardMap τ (signedReaction σ ρ) M K c -
        scalarPicardMap τ (signedReaction σ ρ) M K c'| ≤ Real.exp (1 / 2) * |c - c'| := by
  /-- Step 1. The scalar Lipschitz claim (\texttt{claim:lt-scalar-lip}) is stated for a
  globally Lipschitz reaction. By \texttt{claim:lt-clamp} the clamped reaction
  $\widetilde f=f\circ P$, $P(c)=\min\{b,\max\{a,c\}\}$, is globally $L_\rho$-Lipschitz and
  the stages of inputs in the box are the same for $f$ and for $\widetilde f$; for constant
  inputs this says that the scalar maps of $f$ and of $\widetilde f$ agree on $[a,b]$. -/
  obtain ⟨ρ', hρ'L, -, hst⟩ := exists_clamped_reaction h.S_nonneg h.B_nonneg h.S_one h.B_one
    hab h.sign_left h.sign_right h.lipschitz h.matrix_test
  obtain ⟨hτ, hTL⟩ := step_of_matrix_test h.B_nonneg h.S_one h.B_one h.matrix_test
  obtain ⟨x₀⟩ := ‹Nonempty ι›
  have hsc : ∀ c ∈ Icc a b, scalarPicardMap τ (signedReaction σ ρ) M K c =
      scalarPicardMap τ ρ' M K c := by
    intro c hc
    have h1 := (hst (fun _ => c) ⟨fun _ => hc.1, fun _ => hc.2⟩ K M le_rfl).1
    rw [picardStage_const h.S_one h.B_one, picardStage_const h.S_one h.B_one] at h1
    exact congrFun h1 x₀
  /-- Step 2. The scalar map of $\widetilde f$ has Lipschitz constant
  $(1+\tau L_\rho)^M\le e^{TL_\rho}$, and the matrix test applied to $\mathbf 1$ gives
  $TL_\rho\le1/2$. -/
  rw [hsc c hc, hsc c' hc']
  have h2 := claim_scalar_lip hτ hρ'L M K
  have h3 : (1 + τ * L) ^ M ≤ Real.exp (1 / 2) := h2.2.trans (Real.exp_le_exp.2 hTL)
  exact (h2.1 c c').trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))

/-- Under the conditions of `thm:ac-zeros` the difference of the learned scalar map and of
the scalar Allen–Cahn flow is Lipschitz on `[a, b]` with constant `e^{1/2} + e^T`. -/
@[blueprint "lem:lt-ac-diff-lip"
  (statement := /-- Under the conditions of \texttt{thm:ac-zeros} on the model
  (\texttt{def:lt-ac-model-condition}) with $a\le b$, a nonempty grid and $T\ge0$,
  \[
   \operatorname{Lip}_{[a,b]}(\widehat Y_T-Y_T)\le e^{\frac{1}{2}}+e^T ,
  \]
  in particular on $I=[1/2,3/2]$ when $[a,b]=[1/2,2]$. -/)]
theorem ACModelCondition.sub_acFlow_lipschitz [Nonempty ι]
    (h : ACModelCondition S B τ ρ M K σ a b L) (hab : a ≤ b) (hT : 0 ≤ T) :
    LipschitzOnWith (acLipConst T)
      (fun c => scalarPicardMap τ (signedReaction σ ρ) M K c - acFlow T c) (Icc a b) := by
  /-- $\operatorname{Lip}_{[a,b]}(\widehat Y_T)\le e^{\frac12}$
  (\texttt{lem:lt-ac-scalar-lip}) and $\operatorname{Lip}(Y_T)\le e^T$ by $F_\ast'\le1$
  (\texttt{claim:lt-ac-flow-lip-global}); add the two bounds. -/
  refine LipschitzOnWith.of_dist_le_mul fun c hc c' hc' => ?_
  have h1 := h.scalar_lipschitz hab hc hc'
  have h2 := acFlow_abs_sub_le_exp hT c c'
  have h3 : (acLipConst T : ℝ) = Real.exp (1 / 2) + Real.exp T := rfl
  rw [Real.dist_eq, Real.dist_eq, h3]
  calc |scalarPicardMap τ (signedReaction σ ρ) M K c - acFlow T c -
        (scalarPicardMap τ (signedReaction σ ρ) M K c' - acFlow T c')|
      = |(scalarPicardMap τ (signedReaction σ ρ) M K c -
          scalarPicardMap τ (signedReaction σ ρ) M K c') - (acFlow T c - acFlow T c')| := by
        congr 1
        ring
    _ ≤ |scalarPicardMap τ (signedReaction σ ρ) M K c -
          scalarPicardMap τ (signedReaction σ ρ) M K c'| + |acFlow T c - acFlow T c'| :=
        abs_sub _ _
    _ ≤ (Real.exp (1 / 2) + Real.exp T) * |c - c'| := by linarith

end Model

/-! ### The true map in signed coordinates -/

section TrueMap

variable {ι : Type*} {T σ a b : ℝ} {Φstar : (ι → ℝ) → (ι → ℝ)}

/-- On the box, the true map in signed coordinates is the true map: it is odd. -/
@[blueprint "claim:lt-ac-true-odd"
  (statement := /-- Let $\sigma\in\{-1,1\}$ and let $\Phi_\ast$ act as the Allen--Cahn flow
  on $\{a\mathbf 1\le w\le b\mathbf 1\}$ (\texttt{def:lt-ac-grid-flow}). Since
  $\Phi_\ast(-w)=-\Phi_\ast(w)$ on the box, the true map in signed coordinates
  $\Phi_\ast^\sigma(w)=\sigma\Phi_\ast(\sigma w)$ equals $\Phi_\ast(w)$ for every $w$ of
  the box. -/)]
theorem ACGridFlow.signConj_eqOn (hσ : σ = 1 ∨ σ = -1) (h : ACGridFlow Φstar T a b) :
    EqOn (signConj σ Φstar) Φstar (Icc (fun _ => a) (fun _ => b)) := by
  intro w hw
  rcases hσ with rfl | rfl
  · simp [signConj]
  · simp only [signConj, neg_smul, one_smul]
    rw [h.map_neg w hw, neg_neg]

/-- The true map of the Allen–Cahn example, in signed coordinates, satisfies the hypotheses
of the order argument with the scalar flow `Y_T`. -/
@[blueprint "claim:lt-ac-true-order"
  (statement := /-- Let $\sigma\in\{-1,1\}$, $0\le a\le1\le b$, $T\ge0$, and let
  $\Phi_\ast$ act as the Allen--Cahn flow on $\{a\mathbf 1\le w\le b\mathbf 1\}$
  (\texttt{def:lt-ac-grid-flow}). Since the true flow is odd, in signed coordinates
  $\Phi_\ast^\sigma(w)=\sigma\Phi_\ast(\sigma w)$ equals $\Phi_\ast(w)$ on the box. Hence
  $\Phi_\ast^\sigma$ preserves order on the box and
  $\Phi_\ast^\sigma(c\mathbf 1)=Y_T(c)\mathbf 1$ for $c\in[a,b]$, with
  $Y_T:[a,b]\to[a,b]$ continuous: the pair $(\Phi_\ast^\sigma,Y_T)$ satisfies the hypotheses
  of the order argument (\texttt{def:lt-order-scalar-map}). -/)]
theorem ACGridFlow.orderScalarMap (hσ : σ = 1 ∨ σ = -1) (h : ACGridFlow Φstar T a b)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hT : 0 ≤ T) :
    OrderScalarMap (signConj σ Φstar) (acFlow T) a b := by
  have heq := h.signConj_eqOn hσ
  refine OrderScalarMap.of_acFlow ha ha1 hb hT (h.monotoneOn.congr heq.symm) fun c hc => ?_
  rw [heq ⟨fun _ => hc.1, fun _ => hc.2⟩]
  exact h.map_const c hc

/-- For `T > 0` the only fixed point of `Y_T` in `[a, b]`, `a > 0`, is `1`. -/
@[blueprint "claim:lt-ac-true-fixed"
  (statement := /-- For $T>0$ and $a>0$, the only fixed point of the scalar flow $Y_T$ in
  $[a,b]$ is $z_\ast=1$: if $c\in[a,b]$ and $Y_T(c)=c$, then $c=1$. -/)]
theorem acFlow_fixed_unique (ha : 0 < a) (hT : 0 < T) :
    ∀ c ∈ Icc a b, acFlow T c = c → c = 1 := fun _ hc h =>
  (acFlow_eq_self_iff hT (ha.trans_le hc.1)).1 h

/-- `eq:ac-entry` of the draft for a true map that acts as the Allen–Cahn flow on the box:
the true radius of `C_σ` about `σ 𝟏` at step `J` is `max {1 - Y_{JT}(a), Y_{JT}(b) - 1}`,
and is at most `C(a, b) e^{-2JT}`. -/
@[blueprint "eq:ac-entry"
  (title := /-- The true radius of the class $\mathcal C_\sigma$ -/)
  (statement := /-- By \texttt{eq:rd-envelope}, it suffices to evaluate the bound of
  \texttt{claim:lt-ac-entry-scalar} at $a$ and $b$. Hence
  \[
   R_{\mathcal C_\sigma}(t)=\max\{1-Y_t(a),Y_t(b)-1\}\le
   \max\left\{\frac{a^{-2}-1}{2},b-1\right\}e^{-2t}=C(a,b)e^{-2t}.
  \]

  \emph{Formalization.} For $\sigma\in\{-1,1\}$, $0<a\le1\le b$, $T\ge0$, a true map
  $\Phi_\ast$ that acts as the Allen--Cahn flow on $\{a\mathbf 1\le w\le b\mathbf 1\}$
  (\texttt{def:lt-ac-grid-flow}), and the times $t=JT$, $J\ge0$:
  $R_{\mathcal C_\sigma}(JT)=\sup_{u_0\in\mathcal C_\sigma}\|\Phi_\ast^J(u_0)-\sigma\mathbf 1\|$
  in the maximum norm. -/)]
theorem ac_grid_trueRadius [Fintype ι] [Nonempty ι] (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a)
    (ha1 : a ≤ 1) (hb : 1 ≤ b) (hT : 0 ≤ T) (hstar : ACGridFlow Φstar T a b) (J : ℕ) :
    trueRadius Φstar (signedBox ι σ a b) (fun _ => σ) J =
        ENNReal.ofReal (max (1 - acFlow (J * T) a) (acFlow (J * T) b - 1)) ∧
      trueRadius Φstar (signedBox ι σ a b) (fun _ => σ) J ≤
        ENNReal.ofReal (acEntryConst a b * Real.exp (-2 * (J * T))) := by
  /-- The sign change is an isometry that maps the box onto $\mathcal C_\sigma$ and
  $\mathbf 1$ to $\sigma\mathbf 1$, so the true radius is the true radius of
  $\Phi_\ast^\sigma$ on the box about $\mathbf 1$ (\texttt{lem:lt-true-radius-isometry}).
  Conclude with \texttt{claim:lt-ac-true-order} and \texttt{claim:lt-ac-true-radius}. -/
  have h := trueRadius_image_of_semiconj (isometry_sign_smul hσ) (semiconj_sign_smul hσ Φstar)
    (Icc (fun _ : ι => a) (fun _ => b)) (fun _ => 1) J
  rw [image_sign_smul_Icc hσ, sign_smul_const_one] at h
  rw [h]
  exact ac_trueRadius ha ha1 hb hT (hstar.orderScalarMap hσ ha.le ha1 hb hT) J

end TrueMap

/-! ### `thm:ac-zeros` -/

section Zeros

variable {ι : Type*} [Fintype ι] [Nonempty ι] {S B : Matrix ι ι ℝ} {τ T σ a b : ℝ}
  {ρ : ℝ → ℝ} {L : ℝ≥0} {M K : ℕ} {Φstar : (ι → ℝ) → (ι → ℝ)}

/-- First conclusion of `thm:ac-zeros`: the model maps the class `C_σ` into itself. -/
@[blueprint "claim:lt-ac-zeros-invariant"
  (statement := /-- Let $\sigma\in\{-1,1\}$ and $a\le b$. Under the conditions of
  \texttt{thm:ac-zeros} on the model (\texttt{def:lt-ac-model-condition}), $\Phi_\rho$ maps
  $\mathcal C_\sigma$ into itself. -/)]
theorem ac_zeros_mapsTo (hσ : σ = 1 ∨ σ = -1) (hab : a ≤ b)
    (hmod : ACModelCondition S B τ ρ M K σ a b L) :
    MapsTo (picardMap S B ρ M K) (signedBox ι σ a b) (signedBox ι σ a b) := by
  /-- For $u_0\in\mathcal C_\sigma$ the signed input $w=\sigma u_0$ lies in the box, which
  $\Phi_f$ maps into itself (\texttt{claim:lt-ac-model-order},
  \texttt{claim:lt-order-invariant}), and
  $\sigma\Phi_\rho(u_0)=\sigma\Phi_\rho(\sigma w)=\Phi_f(w)$
  (\texttt{claim:lt-picard-map-signed}). -/
  intro u hu
  have h1 := (hmod.orderScalarMap hab).iterate_mem_Icc.1
    (show σ • u ∈ Icc (fun _ : ι => a) (fun _ => b) from hu)
  rw [← signConj_picardMap hσ, signConj, sign_smul_smul hσ] at h1
  exact h1

/-- `eq:ac-both` of the draft: the entry criterion of `thm:ac-zeros`. -/
@[blueprint "eq:ac-both"
  (statement := /-- Under the hypotheses of \texttt{thm:ac-zeros}, for $R>0$ and $J\ge0$,
  both trajectories lie in $\overline B_R(u_\ast)$ at step $J$ for every
  $u_0\in\mathcal C_\sigma$ if and only if
  \[
   \max_{c\in\{a,b\}}\max\{|Y_{JT}(c)-1|,|\widehat Y_T^{\,J}(c)-1|\}\le R .
  \]

  \emph{Formalization.} For every real $R$; the hypotheses are those of the formal statement
  of \texttt{thm:ac-zeros}. -/)]
theorem eq_ac_both (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hT : T = M * τ) (hmod : ACModelCondition S B τ ρ M K σ a b L)
    (hstar : ACGridFlow Φstar T a b) (R : ℝ) (J : ℕ) :
    (∀ u ∈ signedBox ι σ a b, Φstar^[J] u ∈ closedBall (fun _ => σ) R ∧
        (picardMap S B ρ M K)^[J] u ∈ closedBall (fun _ => σ) R) ↔
      max (max |acFlow (J * T) a - 1| |(scalarPicardMap τ (signedReaction σ ρ) M K)^[J] a - 1|)
        (max |acFlow (J * T) b - 1|
          |(scalarPicardMap τ (signedReaction σ ρ) M K)^[J] b - 1|) ≤ R := by
  have hab : a ≤ b := ha1.trans hb
  have hT0 : 0 < T := hmod.T_pos hT
  have hst := hstar.orderScalarMap hσ ha.le ha1 hb hT0.le
  have hhat := hmod.orderScalarMap hab
  have hg := isometry_sign_smul (ι := ι) hσ
  /-- Step 1. The sign change $g(w)=\sigma w$ is an isometry of the maximum norm that maps
  the box onto $\mathcal C_\sigma$ and $\mathbf 1$ to $u_\ast=\sigma\mathbf 1$, and
  $\Phi^J(\sigma w)=\sigma(\Phi^\sigma)^J(w)$ for every map $\Phi$. So the states
  $\Phi_\ast^J(u_0)$, $\Phi_\rho^J(u_0)$ lie in $\overline B_R(u_\ast)$ for all
  $u_0\in\mathcal C_\sigma$ if and only if $(\Phi_\ast^\sigma)^J(w)$, $\Phi_f^J(w)$ lie in
  $\overline B_R(\mathbf 1)$ for all $w$ in the box (\texttt{claim:lt-picard-map-signed}). -/
  have key : ∀ (Φ : (ι → ℝ) → (ι → ℝ)) (w : ι → ℝ),
      Φ^[J] (σ • w) ∈ closedBall (fun _ => σ) R ↔
        (signConj σ Φ)^[J] w ∈ closedBall (fun _ => 1) R := by
    intro Φ w
    rw [mem_closedBall, mem_closedBall, ← ((semiconj_sign_smul hσ Φ).iterate_right J).eq w,
      ← sign_smul_const_one σ, hg.dist_eq]
  rw [← image_sign_smul_Icc hσ, forall_mem_image]
  simp only [key, signConj_picardMap hσ]
  /-- Step 2. In signed coordinates this is the entry criterion of
  \texttt{thm:order-limit} (\texttt{claim:lt-order-entry}) for the pairs
  $(\Phi_\ast^\sigma,Y_T)$ and $(\Phi_f,\widehat Y_T)$ (\texttt{claim:lt-ac-true-order},
  \texttt{claim:lt-ac-model-order}) with $z_\ast=1$: both endpoint radii are at most $R$.
  Finally $Y_T^{\,J}=Y_{JT}$ (\texttt{claim:lt-ac-flow-iterate}). -/
  rw [order_entry_iff hst hhat hab 1 R J, endpointRadius, endpointRadius,
    acFlow_iterate hT0.le, acFlow_iterate hT0.le, max_max_max_comm]

/-- `eq:ac-zeros` of the draft: the worst-case error on `C_σ` converges to the largest
distance `|c - 1|` over the zeros `c ∈ [a, b]` of `c ↦ ρ(σ c)`. -/
@[blueprint "eq:ac-zeros"
  (statement := /-- Under the hypotheses of \texttt{thm:ac-zeros},
  \[
   \lim_{J\to\infty} E_J[\Phi_\rho,\mathcal C_\sigma]
   =\max_{\substack{a\le c\le b\\\rho(\sigma c)=0}}|c-1|.
  \]

  \emph{Formalization.} The set of zeros of $c\mapsto\rho(\sigma c)$ in $[a,b]$ is nonempty,
  $|c-1|$ attains its maximum $m$ on it, and $E_J[\Phi_\rho,\mathcal C_\sigma]\to m$ in
  $[0,\infty]$. -/)]
theorem eq_ac_zeros (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hT : T = M * τ) (hmod : ACModelCondition S B τ ρ M K σ a b L)
    (hstar : ACGridFlow Φstar T a b) :
    ∃ m : ℝ, IsGreatest ((fun c => |c - 1|) '' {c | c ∈ Icc a b ∧ ρ (σ * c) = 0}) m ∧
      Tendsto (fun J => supRolloutError (picardMap S B ρ M K) Φstar (signedBox ι σ a b) J)
        atTop (𝓝 (ENNReal.ofReal m)) := by
  have hab : a ≤ b := ha1.trans hb
  have hT0 : 0 < T := hmod.T_pos hT
  have hst := hstar.orderScalarMap hσ ha.le ha1 hb hT0.le
  have hhat := hmod.orderScalarMap hab
  /-- Step 1. In signed coordinates the pairs $(\Phi_\ast^\sigma,Y_T)$ and
  $(\Phi_f,\widehat Y_T)$ satisfy the hypotheses of \texttt{thm:order-limit} with
  $z_\ast=1$, the only fixed point of $Y_T$ in $[a,b]$ (\texttt{claim:lt-ac-flow-fixed}).
  By \texttt{eq:order-limit}, $E_J[\Phi_f,\{a\mathbf 1\le w\le b\mathbf 1\}]$ converges to
  the largest $|c-1|$ over the fixed points $c\in[a,b]$ of $\widehat Y_T$. -/
  obtain ⟨m, hmG, hTend⟩ := eq_order_limit hst hhat ⟨ha1, hb⟩ (acFlow_fixed_unique ha hT0)
  /-- Step 2. The fixed points of $\widehat Y_T$ in $[a,b]$ are the zeros of
  $c\mapsto\rho(\sigma c)$ (\texttt{claim:lt-ac-fixed-zero}). -/
  have hset : {c | c ∈ Icc a b ∧ scalarPicardMap τ (signedReaction σ ρ) M K c = c} =
      {c | c ∈ Icc a b ∧ ρ (σ * c) = 0} := by
    ext c
    exact and_congr_right fun hc => hmod.fixed_iff hσ hab hc
  rw [hset] at hmG
  /-- Step 3. The sign change preserves the norm:
  $E_J[\Phi_\rho,\mathcal C_\sigma]=E_J[\Phi_f,\{a\mathbf 1\le w\le b\mathbf 1\}]$
  (\texttt{lem:lt-sup-rollout-error-signed}, \texttt{claim:lt-picard-map-signed}). -/
  refine ⟨m, hmG, ?_⟩
  simp only [supRolloutError_signedBox hσ, signConj_picardMap hσ]
  exact hTend

/-- Last conclusion of `thm:ac-zeros`: if the signed reaction has a single zero `c_ρ` in
`[a, b]`, the errors converge to `|c_ρ - 1|` uniformly on `C_σ`. -/
@[blueprint "claim:lt-ac-zeros-uniform"
  (statement := /-- Under the hypotheses of \texttt{thm:ac-zeros}, if $f$ has a unique zero
  $c_\rho$ in $[a,b]$, then $e_J(\Phi_\rho;u_0)\to|c_\rho-1|$ uniformly on
  $\mathcal C_\sigma$.

  \emph{Formalization.} The hypothesis is that every zero of $f$ in $[a,b]$ equals $c_\rho$;
  a zero exists by \texttt{eq:ac-zeros}. -/)]
theorem ac_zeros_uniform (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hT : T = M * τ) (hmod : ACModelCondition S B τ ρ M K σ a b L)
    (hstar : ACGridFlow Φstar T a b) {cρ : ℝ}
    (huniq : ∀ c ∈ Icc a b, signedReaction σ ρ c = 0 → c = cρ) :
    TendstoUniformlyOn (fun J u => rolloutError (picardMap S B ρ M K) Φstar J u)
      (fun _ => |cρ - 1|) atTop (signedBox ι σ a b) := by
  have hab : a ≤ b := ha1.trans hb
  have hT0 : 0 < T := hmod.T_pos hT
  have hst := hstar.orderScalarMap hσ ha.le ha1 hb hT0.le
  have hhat := hmod.orderScalarMap hab
  /-- Step 1. Every fixed point of $\widehat Y_T$ in $[a,b]$ is a zero of $f$
  (\texttt{claim:lt-ac-fixed-zero}), hence equals $c_\rho$. By
  \texttt{claim:lt-order-unique}, in signed coordinates the errors
  $e_J(\Phi_f;w)$ converge to $|c_\rho-1|$ uniformly on the box. -/
  have h := order_limit_tendstoUniformlyOn hst hhat ⟨ha1, hb⟩ (acFlow_fixed_unique ha hT0)
    (chat := cρ) (fun c hc hfix => huniq c hc
      ((signedReaction_eq_zero_iff hσ ρ c).2 ((hmod.fixed_iff hσ hab hc).1 hfix)))
  /-- Step 2. $e_J(\Phi_\rho;u_0)=e_J(\Phi_f;\sigma u_0)$
  (\texttt{lem:lt-rollout-error-signed}), and $u_0\in\mathcal C_\sigma$ means that
  $\sigma u_0$ lies in the box. -/
  have hF : (fun J u => rolloutError (picardMap S B ρ M K) Φstar J u) =
      fun J => (fun w => rolloutError (picardMap S B (signedReaction σ ρ) M K)
        (signConj σ Φstar) J w) ∘ fun u : ι → ℝ => σ • u := by
    funext J u
    rw [rolloutError_signed hσ, signConj_picardMap hσ]
    rfl
  rw [hF]
  exact h.comp (fun u : ι → ℝ => σ • u)

/-- `thm:ac-zeros` of the draft (entry and limiting error).

Let `σ = ±1`, `0 < a ≤ 1 ≤ b`, let the Picard-type grid model `Φ_ρ = picardMap S B ρ M K`
satisfy `ACModelCondition` (in particular `f(a) ≥ 0 ≥ f(b)` and `2 M L B ≤ S` entrywise for
the signed reaction `f(c) = σ ρ(σ c)`, `L`-Lipschitz on `[a, b]`), and let the true map act
as the Allen–Cahn flow at time `T = M τ` on the box (`ACGridFlow`). With
`\hat Y_T = scalarPicardMap τ f M K`:

1. `σ Φ_ρ(σ c 𝟏) = \hat Y_T(c) 𝟏` for every real `c`;
2. `Φ_ρ` maps `C_σ` into itself;
3. for every `R` and `J`, the true and the predicted states of all inputs of `C_σ` lie in
   the closed ball of radius `R` about `u_* = σ 𝟏` at step `J` if and only if
   `max_{c ∈ {a, b}} max {|Y_{JT}(c) - 1|, |\hat Y_T^J(c) - 1|} ≤ R` (`eq:ac-both`);
4. `E_J[Φ_ρ, C_σ]` converges to the maximum of `|c - 1|` over the zeros `c ∈ [a, b]` of
   `c ↦ ρ(σ c)` (`eq:ac-zeros`);
5. if every zero of `f` in `[a, b]` equals `c_ρ`, then `e_J(Φ_ρ; u₀) → |c_ρ - 1|` uniformly
   on `C_σ`. -/
@[blueprint "thm:ac-zeros"
  (title := /-- Entry and limiting error -/)
  (statement := /-- Use signed coordinates $w=\sigma u$ and write
  $f(c)=\sigma\rho(\sigma c)$,
  $\widehat Y_T(c)\mathbf 1=\sigma\Phi_\rho(\sigma c\mathbf 1)$, where
  $\Phi_\rho=\Phi^{\rm P}_{h,M,K,\rho}$ is the time-$T$ map of \texttt{def:fno-picard}.
  For this grid model, let $L_\rho=\operatorname{Lip}_{[a,b]}(f)$. Assume
  \[
   f(a)\ge0\ge f(b),\quad 2ML_\rho\mathcal B_\tau\le S_\tau
  \]
  with the matrix inequality taken entrywise.
  Then $\Phi_\rho$ maps $\mathcal C_\sigma$ into itself. For $R>0$ and
  $J\ge0$, both trajectories lie in $\overline B_R(u_\ast)$ at step $J$
  for every $u_0\in\mathcal C_\sigma$ if and only if
  \[
   \max_{c\in\{a,b\}}\max\{|Y_{JT}(c)-1|,|\widehat Y_T^{\,J}(c)-1|\}\le R .
  \]
  Moreover,
  \[
   \lim_{J\to\infty} E_J[\Phi_\rho,\mathcal C_\sigma]
   =\max_{\substack{a\le c\le b\\\rho(\sigma c)=0}}|c-1|.
  \]
  If $f$ has a unique zero $c_\rho$ in $[a,b]$, then
  $e_J(\Phi_\rho;u_0)\to {|c_\rho-1|}$ uniformly on $\mathcal C_\sigma$.

  \emph{Formalization.} The grid is finite and nonempty, with the maximum norm;
  $\sigma\in\{-1,1\}$ and $0<a\le1\le b$ (the draft has $a<1<b$; $U_0$ and $b\le R_{\rm in}$
  play no role). The conditions on the model are \texttt{def:lt-ac-model-condition}:
  $S_\tau,\mathcal B_\tau\ge0$ entrywise, $S_\tau\mathbf 1=\mathbf 1$,
  $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$, $\tau>0$, $M,K\ge1$, $T=M\tau$, and $L_\rho$ is
  any finite Lipschitz bound of $f$ on $[a,b]$ that passes the matrix test. The true map
  $\Phi_\ast$ is a map that acts as the Allen--Cahn flow at time $T$ on
  $\{a\mathbf 1\le w\le b\mathbf 1\}$ (\texttt{def:lt-ac-grid-flow}); for the exact map of
  the grid equation see \texttt{cor:lt-ac-zeros-true}. $\widehat Y_T$ is the scalar Picard
  map of $f$, and the
  identity $\widehat Y_T(c)\mathbf 1=\sigma\Phi_\rho(\sigma c\mathbf 1)$ is the first
  conclusion. The entry criterion holds for every real $R$. The limit is stated as: the zero
  set is nonempty, $|c-1|$ attains its maximum $m$ on it and
  $E_J[\Phi_\rho,\mathcal C_\sigma]\to m$ in $[0,\infty]$. In the last sentence the
  hypothesis is that every zero of $f$ in $[a,b]$ equals $c_\rho$. -/)]
theorem thm_ac_zeros (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hT : T = M * τ) (hmod : ACModelCondition S B τ ρ M K σ a b L)
    (hstar : ACGridFlow Φstar T a b) :
    (∀ c : ℝ, σ • picardMap S B ρ M K (fun _ => σ * c) =
      fun _ => scalarPicardMap τ (signedReaction σ ρ) M K c) ∧
    MapsTo (picardMap S B ρ M K) (signedBox ι σ a b) (signedBox ι σ a b) ∧
    (∀ (R : ℝ) (J : ℕ),
      (∀ u ∈ signedBox ι σ a b, Φstar^[J] u ∈ closedBall (fun _ => σ) R ∧
        (picardMap S B ρ M K)^[J] u ∈ closedBall (fun _ => σ) R) ↔
      max (max |acFlow (J * T) a - 1| |(scalarPicardMap τ (signedReaction σ ρ) M K)^[J] a - 1|)
        (max |acFlow (J * T) b - 1|
          |(scalarPicardMap τ (signedReaction σ ρ) M K)^[J] b - 1|) ≤ R) ∧
    (∃ m : ℝ, IsGreatest ((fun c => |c - 1|) '' {c | c ∈ Icc a b ∧ ρ (σ * c) = 0}) m ∧
      Tendsto (fun J => supRolloutError (picardMap S B ρ M K) Φstar (signedBox ι σ a b) J)
        atTop (𝓝 (ENNReal.ofReal m))) ∧
    ∀ cρ : ℝ, (∀ c ∈ Icc a b, signedReaction σ ρ c = 0 → c = cρ) →
      TendstoUniformlyOn (fun J u => rolloutError (picardMap S B ρ M K) Φstar J u)
        (fun _ => |cρ - 1|) atTop (signedBox ι σ a b) := by
  /-- Step 1. In signed coordinates $w=\sigma u$, induction in the recursion of
  \texttt{def:fno-picard} gives $\sigma\Phi_\rho(\sigma w)=\Phi_f(w)$ with
  $f(c)=\sigma\rho(\sigma c)$ (\texttt{claim:lt-picard-map-signed}); on constants,
  $\Phi_f(c\mathbf 1)=\widehat Y_T(c)\mathbf 1$ (\texttt{claim:lt-ac-scalar-map}). -/
  /-- Step 2. \texttt{lem:stage-box} puts all stages for the signed inputs in $[a,b]$. Thus
  \texttt{prop:rd-order} applies with $L_\rho=\operatorname{Lip}_{[a,b]}(f)$. The scalar map
  $\widehat Y_T$ is continuous and nondecreasing (\texttt{claim:lt-ac-model-order}).
  \texttt{lem:rd-sign} gives
  $a\le\widehat Y_T(a)\le\widehat Y_T(c)\le\widehat Y_T(b)\le b$ and
  $\widehat Y_T(c)=c\Longleftrightarrow\rho(\sigma c)=0$ for $c\in[a,b]$
  (\texttt{claim:lt-ac-fixed-zero}). -/
  /-- Step 3. The true flow is odd, so in signed coordinates it is the true flow on the box
  (\texttt{claim:lt-ac-true-order}). \texttt{thm:order-limit} and its proof with
  $z_\ast=1$ give \texttt{eq:ac-both}, \texttt{eq:ac-zeros} and uniform convergence for a
  unique zero (\texttt{claim:lt-ac-zeros-uniform}). The sign change preserves the norm
  (\texttt{lem:lt-rollout-error-signed}, \texttt{lem:lt-sup-rollout-error-signed}). -/
  exact ⟨fun c => ac_scalar_map hσ hmod.S_one hmod.B_one ρ M K c,
    ac_zeros_mapsTo hσ (ha1.trans hb) hmod,
    fun R J => eq_ac_both hσ ha ha1 hb hT hmod hstar R J,
    eq_ac_zeros hσ ha ha1 hb hT hmod hstar,
    fun _ huniq => ac_zeros_uniform hσ ha ha1 hb hT hmod hstar huniq⟩

end Zeros

/-! ### The training law of `cor:ac-data` -/

section TrainingLaw

variable {ι : Type*} {σ : ℝ}

/-- The map `c ↦ c 𝟏` is measurable. -/
@[blueprint "claim:lt-const-measurable"
  (statement := /-- The map $c\mapsto c\mathbf 1$ from the reals to the grid functions is
  measurable. -/)]
theorem measurable_constFun : Measurable (fun c : ℝ => fun _ : ι => c) :=
  measurable_pi_iff.2 fun _ => measurable_id

/-- The uniform law on the constant states with value in `[-3/2, 3/2]` is a probability
measure. -/
@[blueprint "lem:lt-ac-uniform-prob"
  (statement := /-- The law $\Pi_{\rm unif}$ of $c\mathbf 1$ for $c$ uniform on $[-3/2,3/2]$
  (\texttt{def:lt-ac-uniform-const}) is a probability measure. -/)]
theorem isProbabilityMeasure_acUniformConst : IsProbabilityMeasure (acUniformConst ι) := by
  /-- The interval has length $3$, and the image of a probability measure under a measurable
  map is a probability measure. -/
  have : IsProbabilityMeasure
      ((3⁻¹ : ℝ≥0∞) • volume.restrict (Icc (-(3 / 2) : ℝ) (3 / 2))) := by
    refine ⟨?_⟩
    rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Icc, smul_eq_mul, show (3 / 2 : ℝ) - -(3 / 2) = 3 by norm_num,
      ENNReal.ofReal_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  exact (Measure.isProbabilityMeasure_map_iff measurable_constFun.aemeasurable).2 this

/-- Non-vacuity of the hypothesis on the training law: the mixture
`(1/2) Π_unif + (1/2) Q` of the uniform law on constants and of any probability law `Q` is a
probability measure that satisfies `ACTrainingLaw`. -/
@[blueprint "lem:lt-ac-mixture"
  (statement := /-- With probability $1/2$, draw a constant uniformly on $[-3/2,3/2]$.
  Otherwise use any law $Q$. The law of this draw,
  \[
   \Pi_{\rm train}=\tfrac12\Pi_{\rm unif}+\tfrac12Q ,
  \]
  is a probability measure for every probability measure $Q$ on the grid functions, and it
  satisfies the hypothesis \texttt{def:lt-ac-training-law}. -/)]
theorem ACTrainingLaw.of_mixture (Q : Measure (ι → ℝ)) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • acUniformConst ι + (2⁻¹ : ℝ≥0∞) • Q) ∧
      ACTrainingLaw ((2⁻¹ : ℝ≥0∞) • acUniformConst ι + (2⁻¹ : ℝ≥0∞) • Q) := by
  have := isProbabilityMeasure_acUniformConst (ι := ι)
  refine ⟨⟨?_⟩, Measure.le_add_right le_rfl⟩
  simp [ENNReal.inv_two_add_inv_two]

/-- The mass condition is inherited by subintervals. -/
@[blueprint "lem:lt-constant-mass-mono"
  (statement := /-- If the measure $\Pi$ satisfies the mass condition
  \texttt{eq:constant-law} on the interval $[lo,hi]$ with the constant $p_{\mathrm{lower}}$,
  it satisfies it on every subinterval $[lo',hi']\subseteq[lo,hi]$ with the same
  constant. -/)]
theorem ConstantMass.mono {P : Measure (ι → ℝ)} {lo hi lo' hi' p : ℝ}
    (h : ConstantMass P lo hi p) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    ConstantMass P lo' hi' p :=
  fun s t hs hst ht => h s t (hlo.trans hs) hst (ht.trans hhi)

/-- The mass condition on a symmetric interval is invariant under the sign change of the
law. -/
@[blueprint "lem:lt-constant-mass-sign"
  (statement := /-- Let $\sigma\in\{-1,1\}$ and $g(u)=\sigma u$. If the measure $\Pi$ on the
  grid functions satisfies the mass condition \texttt{eq:constant-law} on the symmetric
  interval $[-r,r]$ with the constant $p_{\mathrm{lower}}$, so does its image $g_\#\Pi$,
  the law of the signed input $\sigma u_0$. -/)]
theorem ConstantMass.map_sign_smul [Nonempty ι] [Finite ι] {P : Measure (ι → ℝ)} {r p : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (h : ConstantMass P (-r) r p) :
    ConstantMass (P.map fun u : ι → ℝ => σ • u) (-r) r p := by
  /-- The preimage under $g$ of the constants with value in $[s,t]$ is the set of constants
  with value in $[s,t]$ for $\sigma=1$ and in $[-t,-s]$ for $\sigma=-1$; both intervals lie
  in $[-r,r]$ and have length $t-s$. -/
  intro s t hs hst ht
  rw [map_measureReal_apply (measurable_const_smul σ) (measurableSet_constStates_Icc s t)]
  rcases hσ with rfl | rfl
  · have h1 : (fun u : ι → ℝ => (1 : ℝ) • u) ⁻¹' constStates ι (Icc s t) =
        constStates ι (Icc s t) := by
      ext u
      simp
    rw [h1]
    exact h s t hs hst ht
  · have h1 : (fun u : ι → ℝ => (-1 : ℝ) • u) ⁻¹' constStates ι (Icc s t) =
        constStates ι (Icc (-t) (-s)) := by
      ext u
      simp only [mem_preimage, constStates, mem_image, mem_Icc]
      constructor
      · rintro ⟨c, hc, hcu⟩
        refine ⟨-c, ⟨by linarith [hc.2], by linarith [hc.1]⟩, ?_⟩
        ext x
        have hx := congrFun hcu x
        simp only [Pi.smul_apply, smul_eq_mul] at hx
        linarith
      · rintro ⟨c, hc, rfl⟩
        refine ⟨-c, ⟨by linarith [hc.2], by linarith [hc.1]⟩, ?_⟩
        ext x
        simp
    rw [h1]
    have h2 := h (-t) (-s) (by linarith) (by linarith) (by linarith)
    rwa [show -s - -t = t - s by ring] at h2

/-- The training law of `cor:ac-data` satisfies the mass condition on `[-3/2, 3/2]` with
`p_lower = 1/6`. -/
@[blueprint "lem:lt-ac-constant-mass"
  (statement := /-- Let the finite measure $\Pi_{\rm train}$ satisfy
  \texttt{def:lt-ac-training-law}. Then it satisfies the mass condition
  \texttt{eq:constant-law} on $[-3/2,3/2]$ with $p_{\rm lower}=1/6$:
  \[
   \Pi_{\rm train}(\{c\mathbf 1:s\le c\le t\})\ge\frac{t-s}{6}
   \quad(-3/2\le s\le t\le3/2).
  \]
  -/)]
theorem ACTrainingLaw.constantMass [Nonempty ι] [Finite ι] {P : Measure (ι → ℝ)}
    [IsFiniteMeasure P] (h : ACTrainingLaw P) :
    ConstantMass P (-(3 / 2)) (3 / 2) (1 / 6) := by
  /-- $\Pi_{\rm train}\ge\frac12\kappa_\#(\frac13\lambda)=\kappa_\#(\frac16\lambda)$ with
  $\lambda$ the Lebesgue measure on $[-3/2,3/2]$ and $\kappa(c)=c\mathbf 1$; apply
  \texttt{lem:lt-constant-law-uniform}. -/
  refine ConstantMass.of_map_le (by norm_num) (le_trans (le_of_eq ?_) h)
  have h6 : ENNReal.ofReal (1 / 6) = (2⁻¹ : ℝ≥0∞) * 3⁻¹ := by
    rw [show (1 / 6 : ℝ) = 2⁻¹ * 3⁻¹ by norm_num, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  rw [acUniformConst, h6, ← smul_smul, Measure.map_smul _ measurable_constFun.aemeasurable]

/-- In signed coordinates the training law of `cor:ac-data` satisfies the mass condition on
`I = [1/2, 3/2]` with `p_lower = 1/6`, for both signs. -/
@[blueprint "lem:lt-ac-constant-mass-signed"
  (statement := /-- In signed coordinates the mixture satisfies \texttt{eq:constant-law} on
  $I=[1/2,3/2]$ with $p_{\rm lower}=1/6$: for $\sigma\in\{-1,1\}$, the law of $\sigma u_0$,
  $u_0\sim\Pi_{\rm train}$, gives mass at least $(t-s)/6$ to the constants with value in
  $[s,t]\subseteq I$. For $\sigma=-1$ this uses the reflection $u\mapsto-u$, which leaves
  the uniform component invariant. -/)]
theorem ACTrainingLaw.constantMass_signed [Nonempty ι] [Finite ι] {P : Measure (ι → ℝ)}
    [IsFiniteMeasure P] (h : ACTrainingLaw P) (hσ : σ = 1 ∨ σ = -1) :
    ConstantMass (P.map fun u : ι → ℝ => σ • u) (1 / 2) (3 / 2) (1 / 6) :=
  (h.constantMass.map_sign_smul hσ).mono (by norm_num) le_rfl

/-- The training law of `cor:ac-data` gives mass at least `r / 3` to the ball of radius
`r ≤ 1/2` about `u_* = σ 𝟏`, open or closed, for both signs. -/
@[blueprint "lem:lt-ac-ball-mass"
  (statement := /-- For both signs this gives
  $\Pi_{\rm train}(B_r(u_\ast))\ge r/3$ for ${0<r\le1/2}$.

  \emph{Formalization.} Let the finite measure $\Pi_{\rm train}$ satisfy
  \texttt{def:lt-ac-training-law}, $\sigma\in\{-1,1\}$ and $u_\ast=\sigma\mathbf 1$. For
  $0<r\le1/2$, the open ball $B_r(u_\ast)$ and the closed ball $\overline B_r(u_\ast)$ of
  the maximum norm both have mass at least $r/3$. This is the mass condition of
  \texttt{thm:direct} with $c_\Pi=1/3$, $\alpha=1$ and $R_0=1/2$. -/)]
theorem ACTrainingLaw.ball_mass [Nonempty ι] [Fintype ι] {P : Measure (ι → ℝ)}
    [IsFiniteMeasure P] (h : ACTrainingLaw P) (hσ : σ = 1 ∨ σ = -1) {r : ℝ} (hr : 0 < r)
    (hr2 : r ≤ 1 / 2) :
    r / 3 ≤ P.real (ball (fun _ => σ) r) ∧ r / 3 ≤ P.real (closedBall (fun _ => σ) r) := by
  have hC := h.constantMass
  have hσ1 : -1 ≤ σ ∧ σ ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  /-- Step 1. For $0\le r'\le1/2$ the constants with value in $[\sigma-r',\sigma+r']$ lie
  in $\overline B_{r'}(u_\ast)$ and in $[-3/2,3/2]$, so by
  \texttt{lem:lt-ac-constant-mass} the closed ball has mass at least $2r'/6=r'/3$. -/
  have hcl : ∀ r' : ℝ, 0 ≤ r' → r' ≤ 1 / 2 → r' / 3 ≤ P.real (closedBall (fun _ => σ) r') := by
    intro r' hr' hr'2
    have hsub : constStates ι (Icc (σ - r') (σ + r')) ⊆ closedBall (fun _ => σ) r' := by
      rintro _ ⟨c, hc, rfl⟩
      rw [mem_closedBall, dist_pi_const, Real.dist_eq, abs_le]
      constructor <;> linarith [hc.1, hc.2]
    have h1 := hC (σ - r') (σ + r') (by linarith) (by linarith) (by linarith)
    have h2 : P.real (constStates ι (Icc (σ - r') (σ + r'))) ≤
        P.real (closedBall (fun _ => σ) r') := measureReal_mono hsub
    linarith
  refine ⟨?_, hcl r hr.le hr2⟩
  /-- Step 2. The open ball of radius $r$ contains the closed balls of radius $r'<r$, so its
  mass is at least $r'/3$ for every $r'<r$, hence at least $r/3$. -/
  refine le_of_forall_lt fun y hy => ?_
  have hm : 3 * y ≤ max (3 * y) 0 := le_max_left _ _
  have hm0 : 0 ≤ max (3 * y) 0 := le_max_right _ _
  have hmr : max (3 * y) 0 < r := max_lt (by linarith) hr
  have h1 := hcl ((max (3 * y) 0 + r) / 2) (by linarith) (by linarith)
  have h2 : P.real (closedBall (fun _ => σ) ((max (3 * y) 0 + r) / 2)) ≤
      P.real (ball (fun _ => σ) r) :=
    measureReal_mono (closedBall_subset_ball (by linarith))
  linarith

end TrainingLaw

/-! ### `cor:ac-data` -/

section Data

variable {ι : Type*} [Fintype ι] [Nonempty ι] {S B : Matrix ι ι ℝ} {τ T σ : ℝ}
  {ρ : ℝ → ℝ} {L : ℝ≥0} {M K : ℕ} {Φstar : (ι → ℝ) → (ι → ℝ)}

/-- The sign condition of `cor:ac-data` puts every zero of `c ↦ ρ(σ c)` in `[1/2, 2]` in
the interval `I = [1/2, 3/2]`. -/
@[blueprint "claim:lt-ac-zero-in-I"
  (statement := /-- Let $\sigma\in\{-1,1\}$ and $f(c)=\sigma\rho(\sigma c)$. If $f(c)<0$ for
  $3/2<c\le2$, the sign check puts every relevant zero in $I=[1/2,3/2]$: every
  $c\in[1/2,2]$ with $\rho(\sigma c)=0$ lies in $I$. -/)]
theorem ac_zero_mem_I (hσ : σ = 1 ∨ σ = -1)
    (hneg : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, signedReaction σ ρ c < 0) {c : ℝ}
    (hc : c ∈ Icc (1 / 2 : ℝ) 2) (h0 : ρ (σ * c) = 0) : c ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
  refine ⟨hc.1, not_lt.1 fun h32 => ?_⟩
  have h1 := (signedReaction_eq_zero_iff hσ ρ c).2 h0
  have h2 := hneg c ⟨h32, hc.2⟩
  linarith

/-- Under the conditions of `thm:ac-zeros` on `[1/2, 2]` and the sign condition of
`cor:ac-data`, every fixed point of the learned scalar map lies in `I = [1/2, 3/2]`. -/
@[blueprint "claim:lt-ac-fixed-in-I"
  (statement := /-- Under the conditions of \texttt{thm:ac-zeros} on $[a,b]=[1/2,2]$
  (\texttt{def:lt-ac-model-condition}), if $f(c)<0$ for $3/2<c\le2$, the sign test and
  \texttt{lem:rd-sign} put all scalar fixed points in $I=[1/2,3/2]$: every $c\in[1/2,2]$
  with $\widehat Y_T(c)=c$ lies in $I$. -/)]
theorem ACModelCondition.fixed_mem_I (hσ : σ = 1 ∨ σ = -1)
    (hmod : ACModelCondition S B τ ρ M K σ (1 / 2) 2 L)
    (hneg : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, signedReaction σ ρ c < 0) :
    ∀ c ∈ Icc (1 / 2 : ℝ) 2, scalarPicardMap τ (signedReaction σ ρ) M K c = c →
      c ∈ Icc (1 / 2 : ℝ) (3 / 2) := fun _ hc hfix =>
  ac_zero_mem_I hσ hneg hc ((hmod.fixed_iff hσ (by norm_num) hc).1 hfix)

/-- The cap of the explicit bound: under the sign condition of `cor:ac-data` the largest
distance `|c - 1|` over the zeros of `c ↦ ρ(σ c)` in `[1/2, 2]` is at most `1/2`. -/
@[blueprint "claim:lt-ac-cap"
  (statement := /-- All relevant zeros lie in $I$, so we can cap the bound at $1/2$: if
  $f(c)<0$ for $3/2<c\le2$, then
  \[
   \max_{\substack{1/2\le c\le2\\\rho(\sigma c)=0}}|c-1|\le\frac12 ,
  \]
  and this maximum is the limit of $E_J[\Phi_\rho,\mathcal C_\sigma]$ by
  \texttt{eq:ac-zeros}. -/)]
theorem ac_zeros_le_half (hσ : σ = 1 ∨ σ = -1)
    (hneg : ∀ c ∈ Ioc (3 / 2 : ℝ) 2, signedReaction σ ρ c < 0) {m : ℝ}
    (hm : IsGreatest ((fun c => |c - 1|) '' {c | c ∈ Icc (1 / 2 : ℝ) 2 ∧ ρ (σ * c) = 0}) m) :
    m ≤ 1 / 2 := by
  obtain ⟨c, ⟨hc, h0⟩, rfl⟩ := hm.1
  have hI := ac_zero_mem_I hσ hneg hc h0
  rw [abs_le]
  constructor <;> linarith [hI.1, hI.2]

/-- The bound of `cor:ac-data` for one sign: an event of the sample of probability at least
`1 - ζ` on which every model that meets the conditions of `thm:ac-zeros` for the sign `σ` on
`[1/2, 2]` and the sign condition has a limiting worst-case error on `C_σ` of at most
`max {(96 N \hat L_n / m_T^2)^{1/3}, 48 N log (8 N / ζ) / n}`. -/
@[blueprint "lem:lt-ac-data-sign"
  (title := /-- Larger test amplitudes: one sign -/)
  (statement := /-- Let $[a,b]=[1/2,2]$, $T>0$, $\sigma\in\{-1,1\}$, let $\Phi_\ast$ act as
  the Allen--Cahn flow at time $T$ on $\{\frac12\mathbf 1\le w\le2\cdot\mathbf 1\}$
  (\texttt{def:lt-ac-grid-flow}) and let the probability measure $\Pi_{\rm train}$ satisfy
  \texttt{def:lt-ac-training-law}. With $m_T=2Y_T(1/2)-1$ and
  $N=\lceil4(e^{\frac12}+e^T)/m_T\rceil$, for $n\ge1$ i.i.d.\ training inputs and
  $0<\zeta<1$ there is a measurable event of samples of probability at least $1-\zeta$ on
  which every model with $T=M\tau$ that meets the conditions of \texttt{thm:ac-zeros} for
  this $\sigma$ and satisfies $f(c)<0$ for $3/2<c\le2$ obeys
  \[
   \lim_{J\to\infty}E_J[\Phi_\rho,\mathcal C_\sigma]\le
   \max\left\{\left(\frac{96N\widehat L_n[\Phi_\rho]}{m_T^2}\right)^{\frac{1}{3}},
   \frac{48N\log(8N/\zeta)}{n}\right\}.
  \]
  -/)]
theorem ac_data_sign {n : ℕ} (hn : 0 < n) (Ptrain : Measure (ι → ℝ))
    [IsProbabilityMeasure Ptrain] (hP : ACTrainingLaw Ptrain) (hT : 0 < T)
    (hstar : ACGridFlow Φstar T (1 / 2) 2) (hσ : σ = 1 ∨ σ = -1) {ζ : ℝ} (hζ : 0 < ζ)
    (hζ1 : ζ < 1) :
    ∃ A : Set (Fin n → ι → ℝ), MeasurableSet A ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => Ptrain).real A ∧
      ∀ D ∈ A, ∀ (S B : Matrix ι ι ℝ) (τ : ℝ) (ρ : ℝ → ℝ) (L : ℝ≥0) (M K : ℕ),
        ACModelCondition S B τ ρ M K σ (1 / 2) 2 L → T = M * τ →
        (∀ c ∈ Ioc (3 / 2 : ℝ) 2, signedReaction σ ρ c < 0) →
        ∃ m : ℝ,
          IsGreatest ((fun c => |c - 1|) '' {c | c ∈ Icc (1 / 2 : ℝ) 2 ∧ ρ (σ * c) = 0}) m ∧
          Tendsto (fun J => supRolloutError (picardMap S B ρ M K) Φstar
            (signedBox ι σ (1 / 2) 2) J) atTop (𝓝 (ENNReal.ofReal m)) ∧
          m ≤ max ((96 * acDataCount T * empRisk (picardMap S B ρ M K) Φstar D /
              acDisplacementConst T ^ 2) ^ (1 / 3 : ℝ))
            (48 * acDataCount T * Real.log (8 * acDataCount T / ζ) / n) := by
  have hab : (1 / 2 : ℝ) ≤ 2 := by norm_num
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmT : 0 < acDisplacementConst T := (acDisplacementConst_pos hT).1
  /-- Step 1. Use signed coordinates $w=\sigma u$. The signed inputs $\sigma u_{0,i}$ are
  i.i.d.\ with law $g_\#\Pi_{\rm train}$, $g(u)=\sigma u$, which satisfies
  \texttt{eq:constant-law} on $I=[1/2,3/2]$ with $p_{\rm lower}=1/6$
  (\texttt{lem:lt-ac-constant-mass-signed}). The true map in signed coordinates
  $\Phi_\ast^\sigma$ preserves order on the box with scalar map $Y_T$
  (\texttt{claim:lt-ac-true-order}), whose only fixed point in $[1/2,2]$ is $1$
  (\texttt{claim:lt-ac-flow-fixed}), and $m_T|c-1|\le|Y_T(c)-c|$ on $I$ with
  $m_T=2Y_T(1/2)-1>0$ (\texttt{claim:lt-ac-displacement}). -/
  have hgm : Measurable (fun u : ι → ℝ => σ • u) := measurable_const_smul σ
  have : IsProbabilityMeasure (Ptrain.map fun u : ι → ℝ => σ • u) :=
    (Measure.isProbabilityMeasure_map_iff hgm.aemeasurable).2 inferInstance
  have hmass := hP.constantMass_signed hσ
  have hst := hstar.orderScalarMap hσ (by norm_num) (by norm_num) (by norm_num) hT.le
  /-- Step 2. \texttt{prop:several} with $\eta_I=e^{\frac12}+e^T$, for the law of the signed
  inputs, gives an event $A_\sigma$ of signed samples of probability at least $1-\zeta$.
  Its preimage under the sign change of the sample is an event of the original sample with
  the same probability. -/
  obtain ⟨A, hAm, hAP, hA⟩ := prop_several (η := acLipConst T) (a := 1 / 2) (b := 2)
    (lo := 1 / 2) (hi := 3 / 2) (zstar := 1) (pl := 1 / 6) hn
    (Ptrain.map fun u : ι → ℝ => σ • u) hst (acFlow_fixed_unique (by norm_num) hT) le_rfl
    (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) hmass hmT
    (fun c hc => acDisplacementConst_mul_le hT.le hc.1) hζ hζ1
  have hGm : Measurable (fun (D : Fin n → ι → ℝ) i => σ • D i) :=
    measurable_pi_iff.2 fun i => hgm.comp (measurable_pi_apply i)
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin n => Ptrain)
    (f := fun _ (u : ι → ℝ) => σ • u) (fun _ => hgm.aemeasurable)
  refine ⟨(fun (D : Fin n → ι → ℝ) i => σ • D i) ⁻¹' A, hAm.preimage hGm, ?_, ?_⟩
  · rw [← map_measureReal_apply hGm hAm, hpi]
    exact hAP
  intro D hD S B τ ρ L M K hmod hTM hneg
  /-- Step 3. Fix a sample in the event and a model. In signed coordinates the model is
  $\Phi_f$ (\texttt{claim:lt-picard-map-signed}); it preserves order on the box with scalar
  map $\widehat Y_T$ (\texttt{claim:lt-ac-model-order}), the sign test and
  \texttt{lem:rd-sign} put all scalar fixed points in $I$
  (\texttt{claim:lt-ac-fixed-in-I}), and
  $\operatorname{Lip}_I(\widehat Y_T-Y_T)\le e^{\frac{1}{2}}+e^T$
  (\texttt{lem:lt-ac-diff-lip}). -/
  have hhat := hmod.orderScalarMap hab
  have hfix := hmod.fixed_mem_I hσ hneg
  have hlip := (hmod.sub_acFlow_lipschitz hab hT.le).mono
    (Icc_subset_Icc le_rfl (by norm_num : (3 / 2 : ℝ) ≤ 2))
  obtain ⟨m, hmG, hTend, hmle, -⟩ := hA _ hD _ _ hhat hfix hlip
  /-- Step 4. Return to the original coordinates: the fixed points of $\widehat Y_T$ are
  the zeros of $c\mapsto\rho(\sigma c)$ (\texttt{claim:lt-ac-fixed-zero}),
  $E_J[\Phi_\rho,\mathcal C_\sigma]$ equals the worst-case error of $\Phi_f$ on the box
  (\texttt{lem:lt-sup-rollout-error-signed}), and under $u_0\mapsto\sigma u_0$ the one-step
  empirical risk is unchanged for the transformed map (\texttt{lem:lt-emp-risk-signed}).
  With $p_{\rm lower}=1/6$ the two terms of \texttt{prop:several} are
  $(96N\widehat L_n/m_T^2)^{1/3}$ and $48N\log(8N/\zeta)/n$. -/
  have hset : {c | c ∈ Icc (1 / 2 : ℝ) 2 ∧ scalarPicardMap τ (signedReaction σ ρ) M K c = c} =
      {c | c ∈ Icc (1 / 2 : ℝ) 2 ∧ ρ (σ * c) = 0} := by
    ext c
    exact and_congr_right fun hc => hmod.fixed_iff hσ hab hc
  rw [hset] at hmG
  refine ⟨m, hmG, ?_, ?_⟩
  · simp only [supRolloutError_signedBox hσ, signConj_picardMap hσ]
    exact hTend
  · have he : empRisk (picardMap S B (signedReaction σ ρ) M K) (signConj σ Φstar)
        (fun i => σ • D i) = empRisk (picardMap S B ρ M K) Φstar D := by
      rw [empRisk_signed hσ (picardMap S B ρ M K) Φstar D, signConj_picardMap hσ]
    have hN : severalCount (acLipConst T) (acDisplacementConst T) = acDataCount T := rfl
    rw [he, hN] at hmle
    refine hmle.trans (le_of_eq ?_)
    congr 1
    · congr 1
      field_simp
      ring
    · field_simp
      ring

/-- The explicit form of `cor:ac-data` (the paragraph of the draft on an explicit constant
for the direct bound).

Fix the horizon `T > 0`, a true map that acts as the Allen–Cahn flow at time `T` on
`{(1/2) 𝟏 ≤ w ≤ 2 𝟏}`, and a training law that dominates half of the uniform law on the
constants with value in `[-3/2, 3/2]`. For `n ≥ 1` i.i.d. training inputs and `0 < ζ < 1`
there is one measurable event of samples of probability at least `1 - ζ` on which, for both
signs `σ`, every Picard-type grid model with `T = M τ` that meets the conditions of
`thm:ac-zeros` on `[1/2, 2]` for this `σ` and has `f(c) < 0` for `3/2 < c ≤ 2` satisfies
`lim_J E_J[Φ_ρ, C_σ] ≤ max {(96 N \hat L_n[Φ_ρ] / m_T^2)^{1/3}, 48 N log (16 N / ζ) / n}`,
with `m_T = 2 Y_T(1/2) - 1` and `N = ⌈4 (e^{1/2} + e^T) / m_T⌉`; and for every test law
carried by `C_σ` the upper limit of the mean squared errors is at most the square of the
limit. -/
@[blueprint "lem:lt-ac-data-explicit"
  (title := /-- Larger test amplitudes: the explicit bound -/)
  (statement := /-- For $I=[1/2,3/2]$, the function
  $Y_T(c)=c(e^{-2T}+(1-e^{-2T})c^2)^{-\frac{1}{2}}$ is concave on $I$. Hence the secant slope
  through $(1,1)$ is largest at $c=1/2$. In \texttt{prop:several} we may use
  \[
   m_T=2Y_T(1/2)-1=\frac{2}{\sqrt{1+3e^{-2T}}}-1,\quad
   N=\left\lceil\frac{4(e^{\frac{1}{2}}+e^T)}{m_T}\right\rceil .
  \]
  With failure probability $\zeta/2$ for each sign, \texttt{prop:several} gives the
  following upper bound for the left-hand side of \texttt{eq:ac-direct}, namely
  \[
   \max\left\{\left(\frac{96N\widehat L_n[\Phi_\rho]}{m_T^2}\right)^{\frac{1}{3}},
   \frac{48N\log(16N/\zeta)}{n}\right\}.
  \]

  \emph{Formalization.} Fix $T>0$, a true map $\Phi_\ast$ that acts as the Allen--Cahn flow
  at time $T$ on $\{\frac12\mathbf 1\le w\le2\cdot\mathbf 1\}$
  (\texttt{def:lt-ac-grid-flow}), a probability measure $\Pi_{\rm train}$ on the grid
  functions that satisfies \texttt{def:lt-ac-training-law}, $n\ge1$ and $0<\zeta<1$. There
  is a measurable set $A$ of samples $(u_{0,1},\dots,u_{0,n})$ with
  $\Pi_{\rm train}^{\otimes n}(A)\ge1-\zeta$ such that for every sample in $A$, every
  $\sigma\in\{-1,1\}$ and every model $(S_\tau,\mathcal B_\tau,\tau,\rho,M,K)$ with
  $T=M\tau$ that satisfies \texttt{def:lt-ac-model-condition} for this $\sigma$ on
  $[1/2,2]$ and $f(c)<0$ for $3/2<c\le2$: the limit
  $m=\lim_JE_J[\Phi_\rho,\mathcal C_\sigma]
  =\max\{|c-1|:1/2\le c\le2,\ \rho(\sigma c)=0\}$ is at most the displayed bound, where
  $\widehat L_n[\Phi_\rho]$ is the empirical one-step risk of the model on the sample in
  the maximum norm, and $\limsup_JL_J[\Phi_\rho,\Pi_{\rm test}]\le m^2$ for every
  probability measure $\Pi_{\rm test}$ with $\Pi_{\rm test}(\mathcal C_\sigma)=1$. The
  event depends on the inputs only; the model (matrices, step, reaction, $M$, $K$) is
  quantified after the event and may depend on the sample. -/)]
theorem cor_ac_data_explicit {n : ℕ} (hn : 0 < n) (Ptrain : Measure (ι → ℝ))
    [IsProbabilityMeasure Ptrain] (hP : ACTrainingLaw Ptrain) (hT : 0 < T)
    (hstar : ACGridFlow Φstar T (1 / 2) 2) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ A : Set (Fin n → ι → ℝ), MeasurableSet A ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => Ptrain).real A ∧
      ∀ D ∈ A, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        ∀ (S B : Matrix ι ι ℝ) (τ : ℝ) (ρ : ℝ → ℝ) (L : ℝ≥0) (M K : ℕ),
        ACModelCondition S B τ ρ M K σ (1 / 2) 2 L → T = M * τ →
        (∀ c ∈ Ioc (3 / 2 : ℝ) 2, signedReaction σ ρ c < 0) →
        ∃ m : ℝ,
          IsGreatest ((fun c => |c - 1|) '' {c | c ∈ Icc (1 / 2 : ℝ) 2 ∧ ρ (σ * c) = 0}) m ∧
          Tendsto (fun J => supRolloutError (picardMap S B ρ M K) Φstar
            (signedBox ι σ (1 / 2) 2) J) atTop (𝓝 (ENNReal.ofReal m)) ∧
          m ≤ max ((96 * acDataCount T * empRisk (picardMap S B ρ M K) Φstar D /
              acDisplacementConst T ^ 2) ^ (1 / 3 : ℝ))
            (48 * acDataCount T * Real.log (16 * acDataCount T / ζ) / n) ∧
          ∀ Ptest : Measure (ι → ℝ), IsProbabilityMeasure Ptest →
            (∀ᵐ u ∂Ptest, u ∈ signedBox ι σ (1 / 2) 2) →
            limsup (fun J => risk (picardMap S B ρ M K) Φstar Ptest J) atTop ≤ m ^ 2 := by
  /-- Step 1. Apply \texttt{lem:lt-ac-data-sign} with failure probability $\zeta/2$ for
  each sign, and intersect the two events: the intersection has probability at least
  $1-\zeta$. -/
  obtain ⟨A₁, hA₁m, hA₁P, hA₁⟩ := ac_data_sign hn Ptrain hP hT hstar (σ := 1) (Or.inl rfl)
    (half_pos hζ) (by linarith)
  obtain ⟨A₂, hA₂m, hA₂P, hA₂⟩ := ac_data_sign hn Ptrain hP hT hstar (σ := -1) (Or.inr rfl)
    (half_pos hζ) (by linarith)
  refine ⟨A₁ ∩ A₂, hA₁m.inter hA₂m, ?_, ?_⟩
  · have h := measureReal_union_add_inter (μ := Measure.pi fun _ : Fin n => Ptrain) (s := A₁)
      hA₂m
    have h1 : (Measure.pi fun _ : Fin n => Ptrain).real (A₁ ∪ A₂) ≤ 1 := measureReal_le_one
    linarith
  rintro D ⟨hD1, hD2⟩ σ hσ S B τ ρ L M K hmod hTM hneg
  /-- Step 2. On the intersection, the bound of \texttt{lem:lt-ac-data-sign} holds for the
  sign of the model with $\zeta/2$ in place of $\zeta$, and
  $\log(8N/(\zeta/2))=\log(16N/\zeta)$. Each sign uses its own hypotheses. -/
  have key : ∃ m : ℝ,
      IsGreatest ((fun c => |c - 1|) '' {c | c ∈ Icc (1 / 2 : ℝ) 2 ∧ ρ (σ * c) = 0}) m ∧
      Tendsto (fun J => supRolloutError (picardMap S B ρ M K) Φstar
        (signedBox ι σ (1 / 2) 2) J) atTop (𝓝 (ENNReal.ofReal m)) ∧
      m ≤ max ((96 * acDataCount T * empRisk (picardMap S B ρ M K) Φstar D /
          acDisplacementConst T ^ 2) ^ (1 / 3 : ℝ))
        (48 * acDataCount T * Real.log (8 * acDataCount T / (ζ / 2)) / n) := by
    rcases hσ with rfl | rfl
    · exact hA₁ D hD1 S B τ ρ L M K hmod hTM hneg
    · exact hA₂ D hD2 S B τ ρ L M K hmod hTM hneg
  obtain ⟨m, hmG, hTend, hmle⟩ := key
  have hm0 : 0 ≤ m := by
    obtain ⟨c, -, rfl⟩ := hmG.1
    exact abs_nonneg _
  /-- Step 3. For a test law on $\mathcal C_\sigma$, the mean squared error at step $J$ is
  at most $E_J[\Phi_\rho,\mathcal C_\sigma]^2$, so its upper limit is at most $m^2$
  (\texttt{lem:lt-test-risk-limsup}). -/
  refine ⟨m, hmG, hTend, ?_, fun Ptest _ hC => (limsup_risk_le_sq hTend hm0 Ptest hC).2⟩
  have e : 8 * (acDataCount T : ℝ) / (ζ / 2) = 16 * acDataCount T / ζ := by
    field_simp
    ring
  rwa [e] at hmle

/-- `eq:ac-direct` of the draft, as an inequality between the two forms of the bound: the
explicit bound `max {(96 N ℓ / m_T^2)^{1/3}, 48 N log (16 N / ζ) / n}` is at most
`C_T' max {ℓ^{1/3}, log (2 / ζ) / n}` with the explicit constant `C_T' = acDataConst T`. -/
@[blueprint "eq:ac-direct"
  (title := /-- The constant $C_T'$ -/)
  (statement := /-- Let $T>0$, $m_T=2Y_T(1/2)-1$,
  $N=\lceil4(e^{\frac12}+e^T)/m_T\rceil$, $n\ge1$, $0<\zeta<1$ and $\ell\ge0$ (the
  empirical risk $\widehat L_n[\Phi_\rho]$). Then
  \[
   \max\left\{\left(\frac{96N\ell}{m_T^2}\right)^{\frac{1}{3}},
   \frac{48N\log(16N/\zeta)}{n}\right\}
   \le C_T'\max\left\{\ell^{\frac{1}{3}},\frac{\log(2/\zeta)}{n}\right\},
   \qquad
   C_T'=\max\left\{\left(\frac{96N}{m_T^2}\right)^{\frac13},\,
   \frac{48N\log(16N)}{\log 2}\right\}.
  \]
  The right-hand side is the bound of \texttt{cor:ac-data}; the constant depends only on
  $T$. -/)]
theorem eq_ac_direct (hT : 0 < T) {n : ℕ} (hn : 0 < n) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    max ((96 * acDataCount T * ℓ / acDisplacementConst T ^ 2) ^ (1 / 3 : ℝ))
        (48 * acDataCount T * Real.log (16 * acDataCount T / ζ) / n) ≤
      acDataConst T * max (ℓ ^ (1 / 3 : ℝ)) (Real.log (2 / ζ) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmT : 0 < acDisplacementConst T := (acDisplacementConst_pos hT).1
  have hN : (1 : ℝ) ≤ acDataCount T := by
    exact_mod_cast one_le_severalCount (Real.exp (1 / 2) + Real.exp T) (acDisplacementConst T)
  rw [acDataConst]
  generalize (acDataCount T : ℝ) = N at hN ⊢
  generalize acDisplacementConst T = mT at hmT ⊢
  have hN0 : 0 < N := by linarith
  /-- Step 1. Write $l=\log2$, $x=\log(2/\zeta)$ and $y=\log(8N)$. Then $x\ge l>0$ because
  $\zeta<1$, $y\ge0$ because $N\ge1$, $\log(16N/\zeta)=y+x$ and $\log(16N)=y+l$. -/
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlx : Real.log 2 ≤ Real.log (2 / ζ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hζ]; linarith)
  have hy0 : 0 ≤ Real.log (8 * N) := Real.log_nonneg (by linarith)
  have e1 : Real.log (16 * N / ζ) = Real.log (8 * N) + Real.log (2 / ζ) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have e2 : Real.log (16 * N) = Real.log (8 * N) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    congr 1
    ring
  rw [e1, e2]
  generalize Real.log 2 = l at hl0 hlx ⊢
  generalize Real.log (2 / ζ) = x at hlx ⊢
  generalize Real.log (8 * N) = y at hy0 ⊢
  have hp0 : 0 ≤ ℓ ^ (1 / 3 : ℝ) := Real.rpow_nonneg hℓ _
  have hq0 : 0 ≤ x / n := div_nonneg (hl0.le.trans hlx) hn'.le
  have hC1 : 0 ≤ (96 * N / mT ^ 2) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hC2 : 0 ≤ 48 * N * (y + l) / l := by positivity
  refine max_le ?_ ?_
  · /-- Step 2. The first term is $(96N/m_T^2)^{1/3}\ell^{1/3}$. -/
    rw [show 96 * N * ℓ / mT ^ 2 = 96 * N / mT ^ 2 * ℓ by ring,
      Real.mul_rpow (by positivity) hℓ]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) hp0 (hC1.trans (le_max_left _ _))
  · /-- Step 3. For the second term, $l(y+x)\le(y+l)x$ because $y(x-l)\ge0$, that is
    $y+x\le\frac{y+l}{l}\,x$; multiply by $48N/n$. -/
    have h1 : 48 * N * (y + x) / n ≤ 48 * N * (y + l) / l * (x / n) := by
      rw [div_mul_div_comm, div_le_div_iff₀ hn' (mul_pos hl0 hn')]
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 48 * N) hn'.le)
        hy0) (sub_nonneg.2 hlx)]
    exact h1.trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) hq0 (hC2.trans (le_max_right _ _)))

/-- `cor:ac-data` of the draft (larger test amplitudes).

Fix the horizon `T > 0`, a true map that acts as the Allen–Cahn flow at time `T` on
`{(1/2) 𝟏 ≤ w ≤ 2 𝟏}`, and a training law that dominates half of the uniform law on the
constants with value in `[-3/2, 3/2]`. For `n ≥ 1` i.i.d. training inputs and `0 < ζ < 1`
there is one measurable event of samples of probability at least `1 - ζ` on which, for both
signs `σ`, every Picard-type grid model with `T = M τ` that meets the conditions of
`thm:ac-zeros` on `[1/2, 2]` for this `σ` and has `f(c) < 0` for `3/2 < c ≤ 2` satisfies
`lim_J E_J[Φ_ρ, C_σ] ≤ C_T' max {\hat L_n[Φ_ρ]^{1/3}, log (2 / ζ) / n}` with the explicit
constant `C_T' = acDataConst T`, and for every test law carried by `C_σ` the upper limit of
the mean squared errors is at most the square of this bound. -/
@[blueprint "cor:ac-data"
  (title := /-- Larger test amplitudes -/)
  (statement := /-- Take $R_{\rm in}=2$ and $[a,b]=[1/2,2]$. With probability $1/2$, draw a
  constant uniformly on $[-3/2,3/2]$. Otherwise use any law on $U_0$.
  Draw $n$ i.i.d.\ training inputs from this mixture.
  For $0<\zeta<1$, with probability at least $1-\zeta$,
  every model that meets the conditions of
  \texttt{thm:ac-zeros} and satisfies $f(c)<0$ for $3/2<c\le2$
  obeys
  \[
   \lim_{J\to\infty} E_J[\Phi_\rho,\mathcal C_\sigma]
   \le C_T'\max\left\{\widehat L_n[\Phi_\rho]^{\frac{1}{3}},
   \frac{\log(2/\zeta)}{n}\right\}.
  \]
  The constant depends only on $T$. The event covers
  both signs, each subject to its own hypotheses.
  For any test law on $\mathcal C_\sigma$, the square of the bound controls the upper limit
  of the mean squared error.

  \emph{Formalization.} Fix $T>0$, a true map $\Phi_\ast$ that acts as the Allen--Cahn flow
  at time $T$ on $\{\frac12\mathbf 1\le w\le2\cdot\mathbf 1\}$
  (\texttt{def:lt-ac-grid-flow}; for the exact map of the grid equation see
  \texttt{cor:lt-ac-data-true}), a
  probability measure $\Pi_{\rm train}$ on the grid functions with
  $\Pi_{\rm train}\ge\frac12\Pi_{\rm unif}$ (\texttt{def:lt-ac-training-law}; the other
  half is arbitrary and $U_0$ plays no role), $n\ge1$ and $0<\zeta<1$. There is a measurable
  set $A$ of samples $(u_{0,1},\dots,u_{0,n})$ with
  $\Pi_{\rm train}^{\otimes n}(A)\ge1-\zeta$ such that for every sample in $A$, every
  $\sigma\in\{-1,1\}$ and every model $(S_\tau,\mathcal B_\tau,\tau,\rho,M,K)$ with
  $T=M\tau$ that satisfies \texttt{def:lt-ac-model-condition} for this $\sigma$ on
  $[1/2,2]$ and $f(c)<0$ for $3/2<c\le2$: the limit
  $m=\lim_JE_J[\Phi_\rho,\mathcal C_\sigma]
  =\max\{|c-1|:1/2\le c\le2,\ \rho(\sigma c)=0\}$ satisfies the displayed bound with the
  explicit constant
  $C_T'=\max\{(96N/m_T^2)^{\frac13},48N\log(16N)/\log2\}$
  (\texttt{def:lt-ac-data-const}), and
  $\limsup_JL_J[\Phi_\rho,\Pi_{\rm test}]$ is at most the square of the bound for every
  probability measure $\Pi_{\rm test}$ with $\Pi_{\rm test}(\mathcal C_\sigma)=1$. Here
  $\widehat L_n[\Phi_\rho]$ is the empirical one-step risk of the model on the sample, in
  the maximum norm. The event depends on the inputs only; the model (matrices, step,
  reaction, $M$, $K$) is quantified after the event and may depend on the sample. -/)]
theorem cor_ac_data {n : ℕ} (hn : 0 < n) (Ptrain : Measure (ι → ℝ))
    [IsProbabilityMeasure Ptrain] (hP : ACTrainingLaw Ptrain) (hT : 0 < T)
    (hstar : ACGridFlow Φstar T (1 / 2) 2) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ A : Set (Fin n → ι → ℝ), MeasurableSet A ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => Ptrain).real A ∧
      ∀ D ∈ A, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        ∀ (S B : Matrix ι ι ℝ) (τ : ℝ) (ρ : ℝ → ℝ) (L : ℝ≥0) (M K : ℕ),
        ACModelCondition S B τ ρ M K σ (1 / 2) 2 L → T = M * τ →
        (∀ c ∈ Ioc (3 / 2 : ℝ) 2, signedReaction σ ρ c < 0) →
        ∃ m : ℝ,
          IsGreatest ((fun c => |c - 1|) '' {c | c ∈ Icc (1 / 2 : ℝ) 2 ∧ ρ (σ * c) = 0}) m ∧
          Tendsto (fun J => supRolloutError (picardMap S B ρ M K) Φstar
            (signedBox ι σ (1 / 2) 2) J) atTop (𝓝 (ENNReal.ofReal m)) ∧
          m ≤ acDataConst T * max (empRisk (picardMap S B ρ M K) Φstar D ^ (1 / 3 : ℝ))
            (Real.log (2 / ζ) / n) ∧
          ∀ Ptest : Measure (ι → ℝ), IsProbabilityMeasure Ptest →
            (∀ᵐ u ∂Ptest, u ∈ signedBox ι σ (1 / 2) 2) →
            limsup (fun J => risk (picardMap S B ρ M K) Φstar Ptest J) atTop ≤
              (acDataConst T * max (empRisk (picardMap S B ρ M K) Φstar D ^ (1 / 3 : ℝ))
                (Real.log (2 / ζ) / n)) ^ 2 := by
  /-- Step 1. Take the event of \texttt{lem:lt-ac-data-explicit}. On it, the limit $m$ is
  at most $\max\{(96N\widehat L_n/m_T^2)^{1/3},48N\log(16N/\zeta)/n\}$. -/
  obtain ⟨A, hAm, hAP, hA⟩ := cor_ac_data_explicit hn Ptrain hP hT hstar hζ hζ1
  refine ⟨A, hAm, hAP, fun D hD σ hσ S B τ ρ L M K hmod hTM hneg => ?_⟩
  obtain ⟨m, hmG, hTend, hmle, htest⟩ := hA D hD σ hσ S B τ ρ L M K hmod hTM hneg
  have hm0 : 0 ≤ m := by
    obtain ⟨c, -, rfl⟩ := hmG.1
    exact abs_nonneg _
  /-- Step 2. By \texttt{eq:ac-direct} this is at most
  $C_T'\max\{\widehat L_n^{1/3},\log(2/\zeta)/n\}$, since $\widehat L_n\ge0$. -/
  have hℓ : 0 ≤ empRisk (picardMap S B ρ M K) Φstar D := by
    rw [empRisk]
    positivity
  have hb := hmle.trans (eq_ac_direct hT hn hζ hζ1 hℓ)
  /-- Step 3. For a test law on $\mathcal C_\sigma$,
  $\limsup_JL_J\le m^2$, and $0\le m$ is at most the bound. -/
  exact ⟨m, hmG, hTend, hb, fun Ptest hPtest hC =>
    (htest Ptest hPtest hC).trans (pow_le_pow_left₀ hm0 hb 2)⟩

end Data

/-! ### Non-vacuity

The hypothesis on the true map is satisfiable: the pointwise map `u ↦ Y_T ∘ u` (the grid
Allen–Cahn flow without diffusion) acts as the Allen–Cahn flow on every box, for every
`T ≥ 0`. The conditions on the model are satisfiable for both signs: with no diffusion
(`S = 1`, `B = τ • 1`), `τ = 1/4`, `M = K = 1` and the reaction `ρ(u) = σ - u`, the signed
reaction is `f(c) = 1 - c`, which satisfies the conditions of `thm:ac-zeros` on `[1/2, 2]`
with `L = 1` and the sign condition of `cor:ac-data`. The hypothesis on the training law is
satisfiable by `ACTrainingLaw.of_mixture`. -/

example {κ : Type*} (T a b : ℝ) (hT : 0 ≤ T) :
    ACGridFlow (fun (u : κ → ℝ) x => acFlow T (u x)) T a b where
  map_neg w _ := by
    ext x
    simp [acFlow_neg]
  monotoneOn := fun _ _ _ _ huw x => (acFlow_strictMono hT).monotone (huw x)
  map_const := fun _ _ => rfl

example {κ : Type*} [Fintype κ] [DecidableEq κ] {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ACModelCondition (1 : Matrix κ κ ℝ) ((1 / 4 : ℝ) • (1 : Matrix κ κ ℝ)) (1 / 4)
        (fun u => σ - u) 1 1 σ (1 / 2) 2 1 ∧
      ∀ c ∈ Ioc (3 / 2 : ℝ) 2, signedReaction σ (fun u => σ - u) c < 0 := by
  have hf : ∀ c : ℝ, signedReaction σ (fun u => σ - u) c = 1 - c := by
    intro c
    simp only [signedReaction]
    linear_combination (1 - c) * sign_mul_self hσ
  refine ⟨⟨fun i j => ?_, fun i j => ?_, by simp, ?_, by norm_num, le_rfl, le_rfl, ?_, ?_, ?_,
    fun i j => ?_⟩, fun c hc => ?_⟩
  · rw [Matrix.one_apply]
    split_ifs <;> norm_num
  · rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> norm_num
  · ext i
    simp [Matrix.smul_mulVec]
  · rw [hf]
    norm_num
  · rw [hf]
    norm_num
  · refine LipschitzOnWith.of_dist_le_mul fun c _ c' _ => ?_
    rw [hf, hf, Real.dist_eq, Real.dist_eq, show 1 - c - (1 - c') = -(c - c') by ring, abs_neg]
    simp
  · rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> norm_num
  · rw [hf]
    linarith [hc.1]

end LongTime
