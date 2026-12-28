import NeuralOperator.Torus.Contraction

/-!
# Optimality of the Picard truncation bound and two refinements

The paper bounds the Picard truncation error, the distance of the `ℓ`-step Picard model to the
solution operator, by `M δ^ℓ` (Lemma 4.1, `lem:picard_error1`), and for finite observations by
`M δ^ℓ + C_S / (1 - δ) · ‖E(P_m u₀) - u₀‖` (Lemma 4.2, `lem:picard_error2`); the proof uses
that the state space `U_M` is the closed ball of radius `M` around the base point `0`. This
module shows that the bound `M δ^ℓ` is attained, hence cannot be improved under
Assumption 3.1, that the hypothesis on the state space cannot be dropped (without it the
a posteriori bound `M δ^ℓ / (1 - δ)` of Proposition 3.2 (ii) is attained), and it records two
refinements that the paper does not state: the factor of the reconstruction term of Lemma 4.2
is `C_S (1 - δ^ℓ) / (1 - δ)`, and for semilinear classes the truncation error is also bounded
in terms of the size of the initial datum.

## Optimality

* `exists_picardSystem_truncation_eq` (`lem:ext-truncation-attained`): for all `δ < 1` and
  `M ≥ 0` there is a Picard system whose state space is the `M`-ball `[-M, M]` around its base
  point and whose truncation error equals `M δ^ℓ` for every `ℓ`, in the state space and at the
  query point (the Picard map is `u ↦ δ u + (1 - δ) M`). So the bound of Lemma 4.1 is an
  equality in the worst case.
* `exists_picardSystem_truncation_eq_paper` (`lem:ext-truncation-geom-attained`): for all
  `δ < 1` and `M ≥ 0` there is an abstract Picard system (state space `ℝ`, Picard map
  `u ↦ δ u + M`) whose truncation error equals `M δ^ℓ / (1 - δ)` for every `ℓ`. Its solution
  lies outside the `M`-ball around the base point. So the hypothesis `hsol` of
  `lem_picard_error1` (`d(𝒢_ω[v], 0) ≤ M`, which always holds in the paper) cannot be dropped
  for abstract Picard systems, and the a posteriori form `lem_picard_error1_geom` is optimal
  without it.
* `PicardSystem.truncation_lt_geom` (`lem:ext-truncation-lt-geom`): for `δ, M > 0` the bound
  `M δ^ℓ` is strictly smaller than `M δ^ℓ / (1 - δ)` (the non-strict comparison is
  `PicardSystem.truncation_le_geom`). Together with Lemma 4.1: when the solutions lie in the
  `M`-ball around the base point, the a posteriori bound is not attained.

## Refinements

* `lem_picard_error2_geomFactor` (`lem:ext-picard-error2-geom-factor`): in Lemma 4.2,
  `‖b_{ω,E,ℓ}(P_m u₀,·) - 𝒢_ω[u₀]‖ ≤ M δ^ℓ + C_S (1 - δ^ℓ) / (1 - δ) · ‖E(P_m u₀) - u₀‖`.
  The factor `(1 - δ^ℓ) / (1 - δ) = ∑_{i<ℓ} δ^i` is at most `1 / (1 - δ)`, the factor of
  Lemma 4.2; for `ℓ = 0` the reconstruction term vanishes.
* `dist_semilinear_first_step_le`, `semilinear_truncation_error_le_init`
  (`lem:ext-semilinear-truncation-init`), `Torus.picard_truncation_error_le_init`
  (`lem:ext-torus-truncation-init`): for a semilinear class (Proposition B.1) the first Picard
  step is `𝒯_{ω,u₀}[0] = S_ω(·) u₀`, of norm at most `C ‖u₀‖`, so the a posteriori estimate
  gives `‖u^{(ℓ)} - 𝒢_ω(u₀)‖ ≤ C ‖u₀‖ δ^ℓ / (1 - δ)`. When `δ = T C L` this is at most
  `M δ^ℓ`; in general neither bound implies the other, and the truncation error is at most
  `min (M, C R / (1 - δ)) δ^ℓ`.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace NeuralOperator

/-! ### The comparison of the two truncation terms is strict -/

section Abstract

variable {Ω V U Z A : Type*} [PseudoMetricSpace V] [MetricSpace U] [CompleteSpace U]
  (P : PicardSystem Ω V U Z)

omit [CompleteSpace U] in
/-- For `δ > 0` and `M > 0` the truncation term `M δ^ℓ` of Lemma 4.1 is strictly smaller than
the a posteriori term `M δ^ℓ / (1 - δ)`. -/
@[blueprint "lem:ext-truncation-lt-geom"
  (title := /-- The truncation term is strictly smaller than the a posteriori term -/)
  (statement := /-- For $0<\delta<1$, $M>0$ and $\ell\in\mathbb N$,
    $M\delta^\ell<\frac{M\delta^\ell}{1-\delta}$. (The non-strict inequality for
    $0\le\delta<1$, $M\ge0$ is Lemma \ref{lem:no-truncation-le-geom}.) -/)]
theorem PicardSystem.truncation_lt_geom (hδ : 0 < P.δ) (hM : 0 < P.M) (ℓ : ℕ) :
    P.M * (P.δ : ℝ) ^ ℓ < P.M * (P.δ : ℝ) ^ ℓ / (1 - (P.δ : ℝ)) := by
  have hδ0 : (0 : ℝ) < P.δ := NNReal.coe_pos.2 hδ
  have hδ1 : 0 < 1 - (P.δ : ℝ) := sub_pos.2 (NNReal.coe_lt_one.2 P.δ_lt_one)
  have h1 : 0 < P.M * (P.δ : ℝ) ^ ℓ := mul_pos hM (pow_pos hδ0 ℓ)
  rw [lt_div_iff₀ hδ1]
  nlinarith

/-! ### Lemma 4.2 with the geometric factor -/

/-- **Lemma 4.2 with the geometric factor**, pointwise part in the state space:
`‖𝒯_{ω,E(P_m u₀)}^{[ℓ]}[0] - 𝒢_ω[u₀]‖ ≤
  M δ^ℓ + C_S (1 - δ^ℓ) / (1 - δ) · ‖E(P_m u₀) - u₀‖` whenever `d(𝒢_ω[u₀], 0) ≤ M` (in the
paper: always). The factor of the reconstruction term is `(1 - δ^ℓ) / (1 - δ)` in place of the
`1 / (1 - δ)` of `lem_picard_error2`. -/
@[blueprint "lem:ext-picard-error2-geom-factor"
  (title := /-- Picard truncation error, finite observations, with the geometric factor -/)
  (statement := /-- Suppose that Assumption \ref{ass:contraction} holds and that
    $\|\mathcal G_\omega[u_0]\|_{L^\infty(Q_T)}\le M$ (as in the paper, where $U_M$ is the
    closed ball of radius $M$ around $0$). Then for any reconstruction map $E$ and
    $\ell\in\mathbb N$,
    \[
      \|b_{\omega,E,\ell}(P_m u_0,\cdot)-\mathcal G_{\omega}[u_0]\|_{L^\infty(Q_T)}
      \le M\delta^\ell
        +\frac{1-\delta^\ell}{1-\delta}\,C_S\|E(P_m u_0)-u_0\|_{L^\infty(D)}.
    \]
    Since $\frac{1-\delta^\ell}{1-\delta}=\sum_{i<\ell}\delta^i\le\frac1{1-\delta}$, this
    implies the first part of Lemma \ref{lem:picard_error2}; the factor of the reconstruction
    term depends on the truncation level and vanishes for $\ell=0$. -/)]
theorem lem_picard_error2_geomFactor (ω : Ω) (E : A → V) (obs : V → A) (u₀ : V) (ℓ : ℕ)
    (hsol : dist (P.solution ω u₀) P.base ≤ P.M) :
    dist (P.iterate ω ℓ (E (obs u₀))) (P.solution ω u₀) ≤
      P.M * (P.δ : ℝ) ^ ℓ +
        (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * ((P.CS : ℝ) * dist (E (obs u₀)) u₀) := by
  /-- Put $\widetilde u_0:=E(P_m u_0)$. Since
  $b_{\omega,E,\ell}(P_m u_0,\cdot)=\mathcal T_{\omega,\widetilde u_0}^{[\ell]}[0]$ and
  $\mathcal G_\omega[u_0]=\mathcal T_{\omega,u_0}^{[\ell]}[\mathcal G_\omega[u_0]]$
  (Proposition \ref{prop:LWP} (i)), Lemma \ref{lem:no-perturbed-iterate} with the
  starting points $0$ and $\mathcal G_\omega[u_0]$ gives the bound
  $\delta^\ell\|\mathcal G_\omega[u_0]\|
    +\frac{1-\delta^\ell}{1-\delta}C_S\|\widetilde u_0-u_0\|$. -/
  have hfix : (P.T ω u₀)^[ℓ] (P.solution ω u₀) = P.solution ω u₀ :=
    Function.iterate_fixed ((prop_LWP_i P ω).1 u₀) ℓ
  have h1 := P.dist_iterate_perturbed_le ω ℓ (E (obs u₀)) u₀ P.base (P.solution ω u₀)
  rw [hfix] at h1
  have h2 : dist (P.iterate ω ℓ (E (obs u₀))) (P.solution ω u₀) ≤
      (P.δ : ℝ) ^ ℓ * dist P.base (P.solution ω u₀) +
        (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * ((P.CS : ℝ) * dist (E (obs u₀)) u₀) := h1
  rw [dist_comm] at hsol
  have h3 : (P.δ : ℝ) ^ ℓ * dist P.base (P.solution ω u₀) ≤ (P.δ : ℝ) ^ ℓ * P.M :=
    mul_le_mul_of_nonneg_left hsol (pow_nonneg P.δ.coe_nonneg ℓ)
  linarith

end Abstract

/-! ### Optimality: the two bounds are attained -/

/-- **The bound of Lemma 4.1 is attained.** For all `δ < 1` and `M ≥ 0` there is a Picard
system whose state space is the interval `[-M, M]`, the closed `M`-ball around its base point
`0`, with contraction constant `δ` and radius `M`, whose truncation error equals `M δ^ℓ` for
every `ℓ`, in the state space and at the query point. The Picard map is
`u ↦ δ u + (1 - δ) M`, with fixed point `M` and iterates `(1 - δ^ℓ) M`. -/
@[blueprint "lem:ext-truncation-attained"
  (title := /-- The truncation bound $M\delta^\ell$ is attained -/)
  (statement := /-- Let $0\le\delta<1$ and $M\ge0$. On the state space $U_M=[-M,M]$ (the
    closed ball of radius $M$ around the base point $0$ of $\mathbb R$), with one equation,
    one initial datum and one query point, the map
    $\mathcal T[u]:=\delta u+(1-\delta)M$ satisfies Assumption \ref{ass:contraction} with the
    constants $\delta$, $C_S=0$ and $M$, its solution is $\mathcal G=M$, and
    \[
      \left|\mathcal T^{[\ell]}[0]-\mathcal G\right|=M\delta^\ell
      \qquad\text{for every }\ell\in\mathbb N .
    \]
    Hence the bound of Lemma \ref{lem:picard_error1} cannot be improved in the
    setting of Assumption \ref{ass:contraction}; and for $\delta,M>0$ the a posteriori bound
    $M\delta^\ell/(1-\delta)$ of Lemma \ref{lem:picard-error1-geom} is not attained here
    (Lemma \ref{lem:ext-truncation-lt-geom}). -/)]
theorem exists_picardSystem_truncation_eq (δ : ℝ≥0) (hδ : δ < 1) {M : ℝ} (hM : 0 ≤ M) :
    ∃ P : PicardSystem Unit Unit (Set.Icc (-M) M) Unit,
      P.δ = δ ∧ P.M = M ∧ (∀ u, dist u P.base ≤ P.M) ∧
      (∀ ℓ : ℕ, dist (P.iterate () ℓ ()) (P.solution () ()) = M * (δ : ℝ) ^ ℓ) ∧
      ∀ (ℓ : ℕ) (z : Unit), |P.b () ℓ () z - P.solutionEval () () z| = M * (δ : ℝ) ^ ℓ := by
  /-- Step 1. $\mathcal T$ maps $[-M,M]$ into itself and
  $|\mathcal T[u]-\mathcal T[w]|=\delta|u-w|$; the evaluation is the identity. This is a
  Picard system. -/
  have hmem : ∀ u : Set.Icc (-M) M, (δ : ℝ) * u.val + (1 - δ) * M ∈ Set.Icc (-M) M := by
    intro u
    obtain ⟨h1, h2⟩ := u.property
    constructor <;> nlinarith [δ.coe_nonneg, NNReal.coe_lt_one.2 hδ]
  let T : Set.Icc (-M) M → Set.Icc (-M) M := fun u => ⟨(δ : ℝ) * u.val + (1 - δ) * M, hmem u⟩
  have hT : ∀ u w, dist (T u) (T w) = δ * dist u w := by
    intro u w
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    change |δ * u.val + (1 - δ) * M - (δ * w.val + (1 - δ) * M)| = _
    rw [show (δ : ℝ) * u.val + (1 - δ) * M - (δ * w.val + (1 - δ) * M) = δ * (u.val - w.val) by
      ring, abs_mul, abs_of_nonneg δ.coe_nonneg]
  let base : Set.Icc (-M) M := ⟨0, by constructor <;> linarith⟩
  let top : Set.Icc (-M) M := ⟨M, by constructor <;> linarith⟩
  let P : PicardSystem Unit Unit (Set.Icc (-M) M) Unit :=
    { T := fun _ _ => T
      base := base
      eval := fun u _ => u.val
      δ := δ
      CS := 0
      M := M
      δ_lt_one := hδ
      M_nonneg := hM
      contracting := fun _ _ => ⟨hδ, LipschitzWith.of_dist_le_mul fun u w => (hT u w).le⟩
      lipschitz_init := fun _ u => LipschitzWith.const _
      dist_T_base_le := fun _ _ => by
        rw [Subtype.dist_eq, Real.dist_eq]
        change |(δ : ℝ) * 0 + (1 - δ) * M - 0| ≤ M
        rw [abs_of_nonneg (by nlinarith [δ.coe_nonneg, NNReal.coe_lt_one.2 hδ])]
        nlinarith [δ.coe_nonneg]
      eval_lipschitz := fun _ => LipschitzWith.subtypeVal _
      abs_eval_le := fun u _ => abs_le.2 u.property }
  /-- Step 2. $\mathcal T[M]=M$, so $\mathcal G=M$ by uniqueness of the fixed point
  (Proposition \ref{prop:LWP} (i)), and $|0-M|=M$. -/
  have htop : T top = top := Subtype.ext (by change (δ : ℝ) * M + (1 - δ) * M = M; ring)
  have hsol : P.solution () () = top := ((prop_LWP_i P ()).2.1 () top htop).symm
  have hbase : dist base top = M := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(0 : ℝ) - M| = M
    rw [zero_sub, abs_neg, abs_of_nonneg hM]
  /-- Step 3. By induction,
  $|\mathcal T^{[\ell+1]}[0]-M|=|\mathcal T[\mathcal T^{[\ell]}[0]]-\mathcal T[M]|
    =\delta|\mathcal T^{[\ell]}[0]-M|=M\delta^{\ell+1}$. -/
  have hiter : ∀ ℓ : ℕ, dist (P.iterate () ℓ ()) top = M * (δ : ℝ) ^ ℓ := by
    intro ℓ
    induction ℓ with
    | zero => simpa using hbase
    | succ ℓ ih =>
      rw [P.iterate_succ]
      change dist (T (P.iterate () ℓ ())) top = _
      have h1 : dist (T (P.iterate () ℓ ())) (T top) = δ * dist (P.iterate () ℓ ()) top :=
        hT _ _
      rw [htop] at h1
      rw [h1, ih, pow_succ]
      ring
  refine ⟨P, rfl, rfl, fun u => ?_, fun ℓ => ?_, fun ℓ z => ?_⟩
  · rw [Subtype.dist_eq, Real.dist_eq]
    change |u.val - 0| ≤ M
    rw [sub_zero]
    exact abs_le.2 u.property
  · rw [hsol]
    exact hiter ℓ
  · have h := hiter ℓ
    rw [← hsol, Subtype.dist_eq, Real.dist_eq] at h
    exact h

/-- **Without the ball hypothesis the a posteriori bound is attained.** For all `δ < 1` and
`M ≥ 0` there is a Picard system (state space `ℝ`, base point `0`, values clipped to
`[-M, M]`) with contraction constant `δ` and radius `M` whose truncation error in the state
space equals `M δ^ℓ / (1 - δ)` for every `ℓ`. The Picard map is `u ↦ δ u + M`, with fixed point
`M / (1 - δ)`, which is outside the `M`-ball around `0` when `δ, M > 0`. Hence the hypothesis
`hsol` of `lem_picard_error1` cannot be dropped for abstract Picard systems. -/
@[blueprint "lem:ext-truncation-geom-attained"
  (title := /-- Without the ball hypothesis the a posteriori bound is attained -/)
  (statement := /-- Let $0\le\delta<1$ and $M\ge0$. On the state space $\mathbb R$ with the
    base point $0$ and the evaluation $u\mapsto\max(-M,\min(u,M))$, with one equation, one
    initial datum and one query point, the map $\mathcal T[u]:=\delta u+M$ satisfies the
    abstract form of Assumption \ref{ass:contraction} with the constants $\delta$, $C_S=0$
    and $M$ (in particular $|\mathcal T[0]-0|\le M$), its fixed point is
    $\mathcal G=M/(1-\delta)$, and
    \[
      \left|\mathcal T^{[\ell]}[0]-\mathcal G\right|=\frac{M\delta^\ell}{1-\delta}
      \qquad\text{for every }\ell\in\mathbb N .
    \]
    Hence in the abstract setting, where the state space need not be the ball of radius $M$
    around the base point, the a posteriori bound of Lemma \ref{lem:picard-error1-geom} is
    optimal and the hypothesis $\|\mathcal G_\omega[v]\|\le M$ of
    Lemma \ref{lem:picard_error1} cannot be dropped. -/)]
theorem exists_picardSystem_truncation_eq_paper (δ : ℝ≥0) (hδ : δ < 1) {M : ℝ} (hM : 0 ≤ M) :
    ∃ P : PicardSystem Unit Unit ℝ Unit, P.δ = δ ∧ P.M = M ∧
      ∀ ℓ : ℕ, dist (P.iterate () ℓ ()) (P.solution () ()) =
        M * (δ : ℝ) ^ ℓ / (1 - (δ : ℝ)) := by
  /-- Step 1. $|\mathcal T[u]-\mathcal T[w]|=\delta|u-w|$, $|\mathcal T[0]|=M$, and the
  clipping is $1$-Lipschitz with values in $[-M,M]$. This is a Picard system. -/
  have hδ1 : 0 < 1 - (δ : ℝ) := sub_pos.2 (NNReal.coe_lt_one.2 hδ)
  let T : ℝ → ℝ := fun u => (δ : ℝ) * u + M
  have hT : ∀ u w, dist (T u) (T w) = δ * dist u w := by
    intro u w
    rw [Real.dist_eq, Real.dist_eq]
    change |δ * u + M - (δ * w + M)| = _
    rw [show (δ : ℝ) * u + M - (δ * w + M) = δ * (u - w) by ring, abs_mul,
      abs_of_nonneg δ.coe_nonneg]
  let P : PicardSystem Unit Unit ℝ Unit :=
    { T := fun _ _ => T
      base := 0
      eval := fun u _ => max (-M) (min u M)
      δ := δ
      CS := 0
      M := M
      δ_lt_one := hδ
      M_nonneg := hM
      contracting := fun _ _ => ⟨hδ, LipschitzWith.of_dist_le_mul fun u w => (hT u w).le⟩
      lipschitz_init := fun _ u => LipschitzWith.const _
      dist_T_base_le := fun _ _ => by
        rw [Real.dist_eq]
        change |(δ : ℝ) * 0 + M - 0| ≤ M
        rw [mul_zero, zero_add, sub_zero, abs_of_nonneg hM]
      eval_lipschitz := fun _ => (LipschitzWith.id.min_const M).const_max (-M)
      abs_eval_le := fun u _ =>
        abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩ }
  /-- Step 2. $\mathcal T[M/(1-\delta)]=M/(1-\delta)$, so $\mathcal G=M/(1-\delta)$ by
  uniqueness of the fixed point, and $|0-\mathcal G|=M/(1-\delta)$. -/
  have htop : T (M / (1 - (δ : ℝ))) = M / (1 - (δ : ℝ)) := by
    change (δ : ℝ) * (M / (1 - (δ : ℝ))) + M = M / (1 - (δ : ℝ))
    field_simp
    ring
  have hsol : P.solution () () = M / (1 - (δ : ℝ)) :=
    ((prop_LWP_i P ()).2.1 () (M / (1 - (δ : ℝ))) htop).symm
  have hbase : dist (0 : ℝ) (M / (1 - (δ : ℝ))) = M / (1 - (δ : ℝ)) := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (div_nonneg hM hδ1.le)]
  /-- Step 3. By induction,
  $|\mathcal T^{[\ell+1]}[0]-\mathcal G|=\delta|\mathcal T^{[\ell]}[0]-\mathcal G|
    =\delta^{\ell+1}M/(1-\delta)$. -/
  refine ⟨P, rfl, rfl, fun ℓ => ?_⟩
  rw [hsol]
  induction ℓ with
  | zero =>
    rw [pow_zero, mul_one]
    exact hbase
  | succ ℓ ih =>
    rw [P.iterate_succ]
    change dist (T (P.iterate () ℓ ())) (M / (1 - (δ : ℝ))) = _
    have h1 : dist (T (P.iterate () ℓ ())) (T (M / (1 - (δ : ℝ)))) =
        δ * dist (P.iterate () ℓ ()) (M / (1 - (δ : ℝ))) := hT _ _
    rw [htop] at h1
    rw [h1, ih, pow_succ]
    ring


/-! ### Semilinear classes: a bound in terms of the initial datum -/

section Semilinear

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {T M : ℝ}
  {Ω : Type*} {R : ℝ} {S : Ω → ℝ → C(X, ℝ) →L[ℝ] C(X, ℝ)} {F : Ω → ℝ → ℝ} {C L δ : ℝ≥0}

/-- The first Picard step of a semilinear class from the zero state:
`‖𝒯_{ω,u₀}[0]‖ ≤ C ‖u₀‖` (the nonlinearity vanishes at `0`, so `𝒯_{ω,u₀}[0](t) = S_ω(t) u₀`).
The abstract system only records `‖𝒯_{ω,u₀}[0]‖ ≤ M`. -/
@[blueprint "lem:ext-semilinear-first-step"
  (title := /-- The first Picard step of a semilinear class -/)
  (statement := /-- Under the hypotheses of Proposition \ref{prop:ass_app}, for every
    $\omega$ and $u_0\in U_{0,R}$,
    $\|\mathcal T_{\omega,u_0}[0]\|_{L^\infty(Q_T)}\le C\|u_0\|_{L^\infty(D)}\le CR$. -/)]
theorem dist_semilinear_first_step_le (h : IsSemilinearClass S F T R M C L δ) (ω : Ω)
    (u₀ : InitialData X R) :
    dist ((semilinearPicardSystem h).iterate ω 1 u₀) (semilinearPicardSystem h).base ≤
      C * ‖u₀.val‖ := by
  /-- By the sup-norm bound of the Picard map (Lemma \ref{lem:tm-picard-bound}) on the ball of
  radius $0$: $\|\mathcal T_{\omega,u_0}[0]\|\le C\|u_0\|+T\,C\,L\cdot0$. -/
  have hM := h.M_nonneg
  have h1 : ((semilinearPicardSystem h).iterate ω 1 u₀).val =
      Duhamel.picardMap (S ω) (Duhamel.superposition (F ω)) u₀.val 0 :=
    semilinearPicardMap_coe h ω u₀ (SolutionSpace.zero T hM)
  have h2 := Duhamel.norm_picardMap_le (M := 0) (h.family ω) h.T_nonneg
    ((h.lipschitzOnWith_superposition ω).mono (Metric.closedBall_subset_closedBall hM))
    (Duhamel.superposition_zero (h.nonlin_zero ω)) u₀.val
    (u := (0 : C(Set.Icc (0 : ℝ) T, C(X, ℝ)))) (by simp)
  rw [mul_zero, add_zero] at h2
  have h3 : dist ((semilinearPicardSystem h).iterate ω 1 u₀) (semilinearPicardSystem h).base =
      ‖((semilinearPicardSystem h).iterate ω 1 u₀).val‖ := by
    rw [Subtype.dist_eq]
    exact dist_zero_right ((semilinearPicardSystem h).iterate ω 1 u₀).val
  rw [h3, h1]
  exact h2

/-- **Data-dependent Picard truncation error for semilinear classes**:
`‖u^{(ℓ)}_{ω,u₀} - 𝒢_ω(u₀)‖ ≤ C ‖u₀‖ δ^ℓ / (1 - δ)` (`≤ C R δ^ℓ / (1 - δ)`). This is the
a posteriori estimate of Proposition 3.2 (ii) with the size `C ‖u₀‖` of the first step in
place of `M`. When
`δ = T C L`, the condition `C R + T C L M ≤ M` gives `C R / (1 - δ) ≤ M`, so this bound is then
at most the bound `M δ^ℓ` of `semilinear_truncation_error`; for a larger `δ` neither
bound implies the other. -/
@[blueprint "lem:ext-semilinear-truncation-init"
  (title := /-- Data-dependent Picard truncation error for semilinear classes -/)
  (statement := /-- Under the hypotheses of Proposition \ref{prop:ass_app}, for every
    $\omega$, $\ell$ and $u_0\in U_{0,R}$,
    \[
      \left\|\mathcal T_{\omega,u_0}^{[\ell]}[0]-\mathcal G_\omega(u_0)
      \right\|_{L^\infty(Q_T)}
      \le\frac{C\|u_0\|_{L^\infty(D)}\,\delta^\ell}{1-\delta}
      \le\frac{CR\,\delta^\ell}{1-\delta} .
    \]
    If $\delta=TCL$, then $CR/(1-\delta)\le M$ by $CR+TCLM\le M$, and this bound is at most
    $M\delta^\ell$. -/)]
theorem semilinear_truncation_error_le_init (h : IsSemilinearClass S F T R M C L δ) (ω : Ω)
    (ℓ : ℕ) (u₀ : InitialData X R) :
    dist ((semilinearPicardSystem h).iterate ω ℓ u₀) ((semilinearPicardSystem h).solution ω u₀) ≤
      C * ‖u₀.val‖ * (δ : ℝ) ^ ℓ / (1 - (δ : ℝ)) := by
  /-- By Proposition \ref{prop:LWP} (ii),
  $d(u^{(\ell)},\mathcal G_\omega(u_0))\le\frac{\delta^\ell}{1-\delta}d(u^{(1)},u^{(0)})$, and
  $d(u^{(1)},u^{(0)})=\|\mathcal T_{\omega,u_0}[0]\|\le C\|u_0\|$
  (Lemma \ref{lem:ext-semilinear-first-step}). -/
  have hδ : 0 < 1 - (δ : ℝ) := sub_pos.2 (NNReal.coe_lt_one.2 h.δ_lt_one)
  have h1 := (prop_LWP_ii (semilinearPicardSystem h) ω u₀).2 ℓ
  rw [semilinearPicardSystem_δ] at h1
  have h2 := dist_semilinear_first_step_le h ω u₀
  calc dist ((semilinearPicardSystem h).iterate ω ℓ u₀)
        ((semilinearPicardSystem h).solution ω u₀)
      ≤ (δ : ℝ) ^ ℓ / (1 - (δ : ℝ)) *
          dist ((semilinearPicardSystem h).iterate ω 1 u₀) (semilinearPicardSystem h).base := h1
    _ ≤ (δ : ℝ) ^ ℓ / (1 - (δ : ℝ)) * (C * ‖u₀.val‖) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg (pow_nonneg δ.coe_nonneg ℓ) hδ.le)
    _ = C * ‖u₀.val‖ * (δ : ℝ) ^ ℓ / (1 - (δ : ℝ)) := by ring

end Semilinear

/-! ### The torus -/

namespace Torus

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-- **Data-dependent Picard truncation error on the torus**:
`‖u^{(ℓ)}_{F,u₀} - 𝒢_F(u₀)‖_{L^∞(Q_T)} ≤ ‖u₀‖ δ^ℓ / (1 - δ)` (`≤ R δ^ℓ / (1 - δ)`). When
`δ = T L`, `key_para` gives `R / (1 - δ) ≤ M`, so this bound is then at most `M δ^ℓ`. -/
@[blueprint "lem:ext-torus-truncation-init"
  (title := /-- Data-dependent Picard truncation error on the torus -/)
  (statement := /-- Assume \eqref{key_para}. For all $F\in\mathcal F_{M,L}$,
    $u_0\in U_{0,R}$ and $\ell$,
    \[
      \left\|u_{F,u_0}^{(\ell)}-\mathcal G_F(u_0)\right\|_{L^\infty(Q_T)}
      \le\frac{\|u_0\|_{L^\infty(\mathbb T^d)}\,\delta^\ell}{1-\delta}
      \le\frac{R\,\delta^\ell}{1-\delta} .
    \]
    If $\delta=TL$, then $R/(1-\delta)\le M$ by \eqref{key_para}, and this bound is at most
    $M\delta^\ell$. -/)]
theorem picard_truncation_error_le_init (h : KeyPara R M L T δ) (F : lipClass M L) (ℓ : ℕ)
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) :
    dist ((picardSystem d h).iterate F ℓ u₀) ((picardSystem d h).solution F u₀) ≤
      ‖u₀.val‖ * (δ : ℝ) ^ ℓ / (1 - (δ : ℝ)) := by
  /-- The torus Picard system is the semilinear Picard system for the heat semigroup, with
  $C=1$; apply Lemma \ref{lem:ext-semilinear-truncation-init}. -/
  have h1 := semilinear_truncation_error_le_init (isSemilinearClass d h) F ℓ u₀
  rw [← picardSystem_eq_semilinear d h, NNReal.coe_one, one_mul] at h1
  exact h1

end Torus

end NeuralOperator
