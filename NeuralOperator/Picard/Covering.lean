import NeuralOperator.Setting.Rademacher
import NeuralOperator.ToMathlib.ContractingIterate

/-!
# Lipschitz dependence of the Picard class on the parameter, covering numbers, separability

Theorem module for the claims of the paragraph "A more explicit form" of Section 5 that do not
involve statistics (the paper gives the argument in Appendix D for the finite-observation class
and in Appendix F for the torus):

* `lem_picard_param_lipschitz`:
  `‖𝒯_ω^{[ℓ]}[0] - 𝒯_{ω'}^{[ℓ]}[0]‖ ≤ (1 - δ^ℓ) / (1 - δ) · d_Ω(ω, ω')`, uniformly in the
  initial datum; `edist_b_le_paramEDist` and `edist_sampleVec_b_le_paramEDist` are the
  consequences for the values `b_{ω,ℓ}(v,z)` and for the empirical metric `d_{S,2}`;
* `dist_iterate_init_le`: the iterates are `C_S (1 - δ^ℓ) / (1 - δ)`-Lipschitz in the initial
  datum;
* `empCoveringNumber_b_le`: the covering-number reduction
  `N(𝓑_ℓ, d_{S,2}, ε) ≤ N(Ω_eq, d_Ω, (1 - δ) ε / (1 - δ^ℓ))`, and its `ℓ`-independent form
  `empCoveringNumber_b_le_of_le`: `N(𝓑_ℓ, d_{S,2}, ε) ≤ N(Ω_eq, d_Ω, (1 - δ) ε)`;
* `isSupSeparable_b`, `isSupSeparable_bObs`: the Picard classes are separable in the sup norm
  when `(Ω_eq, d_Ω)` is separable (and the class of reconstruction maps is separable for the
  uniform distance).

Auxiliary lemmas: `coveringNumber_image_le_of_lipschitzWith` (internal covering numbers do not
increase along a Lipschitz map, a candidate for Mathlib), `edist_sampleVec_le`
(`d_{S,2}(f, f') ≤ sup |f - f'|`), `abs_b_sub_le_of_paramEDist_le` and `abs_b_sub_le_init` (the
real-valued forms of the two Lipschitz estimates for the values `b_{ω,ℓ}(v,z)`).

## Deviations from the paper

* `d_Ω` takes values in `ℝ≥0∞`, so the Lipschitz estimates are stated with `edist`; the factor
  `(1 - δ^ℓ) / (1 - δ)` is nonnegative and enters through `ENNReal.ofReal`.
* The covering-number reduction is stated as "`(1 - δ^ℓ) / (1 - δ) · ε' ≤ ε` implies
  `N(𝓑_ℓ, d_{S,2}, ε) ≤ N(Ω_eq, d_Ω, ε')`", which avoids the division by `1 - δ^ℓ = 0` for
  `ℓ = 0`. Covering numbers are internal (centers in the set), with closed balls, and take
  values in `ℕ∞` (the inequality is trivial when the right-hand side is infinite).
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace NeuralOperator

variable {Ω V U Z A : Type*} [PseudoMetricSpace V] [MetricSpace U] (P : PicardSystem Ω V U Z)

/-! ### Auxiliary lemmas -/

/-- The factor `(1 - δ^ℓ) / (1 - δ) = ∑_{j<ℓ} δ^j` is nonnegative. -/
theorem PicardSystem.geomFactor_nonneg (ℓ : ℕ) :
    0 ≤ (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) :=
  div_nonneg (sub_nonneg.2 (pow_le_one₀ P.δ.coe_nonneg (NNReal.coe_lt_one.2 P.δ_lt_one).le))
    (sub_nonneg.2 (NNReal.coe_lt_one.2 P.δ_lt_one).le)

/-- `(1 - δ^ℓ) / (1 - δ) · ((1 - δ) x) ≤ x` for `x ≥ 0`: the factor is at most `1 / (1 - δ)`. -/
theorem PicardSystem.geomFactor_mul_le (ℓ : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * ((1 - (P.δ : ℝ)) * x) ≤ x := by
  have hδ : 0 < 1 - (P.δ : ℝ) := sub_pos.2 (NNReal.coe_lt_one.2 P.δ_lt_one)
  have hpow : 0 ≤ (P.δ : ℝ) ^ ℓ := pow_nonneg P.δ.coe_nonneg ℓ
  calc (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * ((1 - (P.δ : ℝ)) * x)
      = (1 - (P.δ : ℝ) ^ ℓ) * x := by field_simp
    _ ≤ 1 * x := by gcongr; linarith
    _ = x := one_mul x

omit [PseudoMetricSpace V] in
/-- The empirical metric `d_{S,2}` is at most the largest pointwise difference on the sample. -/
theorem empDist_le_of_forall_abs_sub_le {n q : ℕ} (S : BlockSample n q V Z) {f f' : V → Z → ℝ}
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ i j, |f (S i).1 ((S i).2 j) - f' (S i).1 ((S i).2 j)| ≤ d) :
    empDist S f f' ≤ d := by
  have hnq : 0 ≤ (n : ℝ) * q := by positivity
  have hsum : ∑ i : Fin n, ∑ j : Fin q, (f (S i).1 ((S i).2 j) - f' (S i).1 ((S i).2 j)) ^ 2 ≤
      (n : ℝ) * q * d ^ 2 := by
    calc ∑ i : Fin n, ∑ j : Fin q, (f (S i).1 ((S i).2 j) - f' (S i).1 ((S i).2 j)) ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin q, d ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
      _ = (n : ℝ) * q * d ^ 2 := by simp [mul_assoc]
  refine Real.sqrt_le_iff.2 ⟨hd, ?_⟩
  rcases hnq.eq_or_lt with h0 | hpos
  · rw [← h0, inv_zero, zero_mul]
    positivity
  · rw [inv_mul_le_iff₀ hpos]
    exact hsum

omit [PseudoMetricSpace V] in
/-- If two functions are uniformly at distance at most `D ∈ [0, ∞]`, so are their normalized
vectors of values on any sample: `d_{S,2}(f, f') ≤ sup |f - f'|`. -/
theorem edist_sampleVec_le {n q : ℕ} (S : BlockSample n q V Z) {f f' : V → Z → ℝ} {D : ℝ≥0∞}
    (h : ∀ v z, edist (f v z) (f' v z) ≤ D) : edist (sampleVec S f) (sampleVec S f') ≤ D := by
  rcases eq_or_ne D ⊤ with rfl | hD
  · exact le_top
  · rw [edist_dist, dist_sampleVec]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    refine empDist_le_of_forall_abs_sub_le S ENNReal.toReal_nonneg fun i j => ?_
    have hij := h (S i).1 ((S i).2 j)
    rw [edist_dist, Real.dist_eq] at hij
    exact (ENNReal.ofReal_le_iff_le_toReal hD).1 hij

/-- Covering numbers do not increase along a Lipschitz map: if `f` is `K`-Lipschitz and
`K * ε' ≤ ε`, then `N(f(s), ε) ≤ N(s, ε')` (internal covering numbers). -/
@[blueprint "lem:no-covering-lipschitz-image"
  (statement := /-- Let $f:X\to Y$ be $K$-Lipschitz between pseudo-metric spaces (distances in
    $[0,\infty]$), $s\subset X$ and $K\varepsilon'\le\varepsilon$. Then the internal covering
    numbers satisfy $N(f(s),\varepsilon)\le N(s,\varepsilon')$. -/)]
theorem coveringNumber_image_le_of_lipschitzWith {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} {K ε ε' : ℝ≥0} (hf : LipschitzWith K f)
    (h : K * ε' ≤ ε) (s : Set X) :
    Metric.coveringNumber ε (f '' s) ≤ Metric.coveringNumber ε' s := by
  /-- The image of an internal $\varepsilon'$-net $C$ of $s$ is an internal
  $K\varepsilon'$-net of $f(s)$, hence an $\varepsilon$-net, with at most $|C|$ elements. -/
  refine le_iInf fun C => le_iInf fun hCs => le_iInf fun hC => ?_
  exact (((hC.image_lipschitz hf).mono_radius h).coveringNumber_le_encard
    (Set.image_mono hCs)).trans (Set.encard_image_le f C)

/-! ### Lipschitz dependence on the parameter and on the initial datum -/

/-- The `ℓ`-th Picard iterates of two equations are at distance at most
`(1 - δ^ℓ) / (1 - δ) · d_Ω(ω, ω')`, uniformly in the initial datum. -/
@[blueprint "lem:no-picard-param-lipschitz"
  (title := /-- Lipschitz dependence on the parameter -/)
  (statement := /-- Under Assumption \ref{ass:contraction}, for all
    $\omega,\omega'\in\Omega_{\rm eq}$, $u_0\in U_{0,R}$ and $\ell\in\mathbb N$,
    \[
      \|\mathcal T^{[\ell]}_{\omega,u_0}[0]-\mathcal T^{[\ell]}_{\omega',u_0}[0]\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}\,d_\Omega(\omega,\omega').
    \]
    In particular the bound is at most $d_\Omega(\omega,\omega')/(1-\delta)$, independently of
    the Picard depth $\ell$. -/)]
theorem lem_picard_param_lipschitz (ω ω' : Ω) (ℓ : ℕ) (v : V) :
    edist (P.iterate ω ℓ v) (P.iterate ω' ℓ v) ≤
      ENNReal.ofReal ((1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ))) * P.paramEDist ω ω' := by
  /-- The maps $\mathcal T_{\omega,u_0}$ and $\mathcal T_{\omega',u_0}$ are at uniform distance
  $\le d_\Omega(\omega,\omega')$ and $\mathcal T_{\omega,u_0}$ is a $\delta$-contraction. With
  $e_j:=\|\mathcal T^{[j]}_{\omega,u_0}[0]-\mathcal T^{[j]}_{\omega',u_0}[0]\|$ we get
  $e_0=0$ and $e_{j+1}\le\delta e_j+d_\Omega(\omega,\omega')$, hence
  $e_\ell\le\sum_{j<\ell}\delta^j\,d_\Omega(\omega,\omega')$
  (the perturbation lemma for iterates of nearby contractions). -/
  exact (P.contracting ω v).toLipschitzWith.edist_iterate_iterate_le_of_lt_one P.δ_lt_one
    (fun u => P.edist_T_le_paramEDist ω ω' v u) P.base ℓ

/-- The values of the Picard models of two equations differ by at most
`(1 - δ^ℓ) / (1 - δ) · d_Ω(ω, ω')`. -/
@[blueprint "lem:no-picard-class-lipschitz"
  (statement := /-- For all $\omega,\omega'\in\Omega_{\rm eq}$, $\ell$, $v\in U_{0,R}$ and
    $z\in Q_T$,
    $|b_{\omega,\ell}(v,z)-b_{\omega',\ell}(v,z)|
      \le\frac{1-\delta^\ell}{1-\delta}\,d_\Omega(\omega,\omega')$. -/)]
theorem edist_b_le_paramEDist (ω ω' : Ω) (ℓ : ℕ) (v : V) (z : Z) :
    edist (P.b ω ℓ v z) (P.b ω' ℓ v z) ≤
      ENNReal.ofReal ((1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ))) * P.paramEDist ω ω' := by
  /-- The evaluation at a query point is $1$-Lipschitz on $U_M$; apply
  Lemma \ref{lem:no-picard-param-lipschitz}. -/
  have h : edist (P.eval (P.iterate ω ℓ v) z) (P.eval (P.iterate ω' ℓ v) z) ≤
      edist (P.iterate ω ℓ v) (P.iterate ω' ℓ v) := by
    simpa using P.eval_lipschitz z (P.iterate ω ℓ v) (P.iterate ω' ℓ v)
  exact h.trans (lem_picard_param_lipschitz P ω ω' ℓ v)

/-- The Picard class is Lipschitz from `(Ω_eq, d_Ω)` to the empirical metric:
`d_{S,2}(b_{ω,ℓ}, b_{ω',ℓ}) ≤ (1 - δ^ℓ) / (1 - δ) · d_Ω(ω, ω')`. -/
@[blueprint "lem:no-picard-class-emp-lipschitz"
  (statement := /-- For every sample and all $\omega,\omega'\in\Omega_{\rm eq}$,
    $d_{\mathcal S,2}(b_{\omega,\ell},b_{\omega',\ell})
      \le\frac{1-\delta^\ell}{1-\delta}\,d_\Omega(\omega,\omega')$. -/)]
theorem edist_sampleVec_b_le_paramEDist (ω ω' : Ω) (ℓ : ℕ) {n q : ℕ} (S : BlockSample n q V Z) :
    edist (sampleVec S (P.b ω ℓ)) (sampleVec S (P.b ω' ℓ)) ≤
      ENNReal.ofReal ((1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ))) * P.paramEDist ω ω' := by
  /-- The empirical metric $d_{\mathcal S,2}$ is a root mean square of the pointwise
  differences, hence at most their supremum; apply the pointwise bound. -/
  exact edist_sampleVec_le S fun v z => edist_b_le_paramEDist P ω ω' ℓ v z

/-- The `ℓ`-th Picard iterate is `C_S (1 - δ^ℓ) / (1 - δ)`-Lipschitz in the initial datum. -/
@[blueprint "lem:no-picard-init-lipschitz"
  (title := /-- Lipschitz dependence of the iterates on the initial datum -/)
  (statement := /-- Under Assumption \ref{ass:contraction}, for all $\omega\in\Omega_{\rm eq}$,
    $u_0,v_0\in U_{0,R}$ and $\ell\in\mathbb N$,
    \[
      \|\mathcal T^{[\ell]}_{\omega,u_0}[0]-\mathcal T^{[\ell]}_{\omega,v_0}[0]\|_{L^\infty(Q_T)}
      \le\frac{1-\delta^\ell}{1-\delta}\,C_S\,\|u_0-v_0\|_{L^\infty(D)}.
    \] -/)]
theorem dist_iterate_init_le (ω : Ω) (ℓ : ℕ) (v v' : V) :
    dist (P.iterate ω ℓ v) (P.iterate ω ℓ v') ≤
      (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * ((P.CS : ℝ) * dist v v') := by
  /-- The maps $\mathcal T_{\omega,u_0}$ and $\mathcal T_{\omega,v_0}$ are $\delta$-contractions
  at uniform distance $\le C_S\|u_0-v_0\|$; apply the perturbation lemma for iterates of
  nearby contractions. -/
  exact (P.contracting ω v).toLipschitzWith.dist_iterate_iterate_le_of_lt_one P.δ_lt_one
    (fun u => (P.lipschitz_init ω u).dist_le_mul v v') P.base ℓ

/-- The values of the Picard models of two equations whose parameter distance is at most
`r < ∞` differ by at most `(1 - δ^ℓ) / (1 - δ) · r` (the real-valued form of
`edist_b_le_paramEDist`). -/
theorem abs_b_sub_le_of_paramEDist_le (ω ω' : Ω) (ℓ : ℕ) (v : V) (z : Z) {r : ℝ} (hr : 0 ≤ r)
    (h : P.paramEDist ω ω' ≤ ENNReal.ofReal r) :
    |P.b ω ℓ v z - P.b ω' ℓ v z| ≤ (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * r := by
  have hc := P.geomFactor_nonneg ℓ
  have h1 := (edist_b_le_paramEDist P ω ω' ℓ v z).trans (mul_le_mul_right h _)
  rwa [← ENNReal.ofReal_mul hc, edist_dist, Real.dist_eq,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc hr)] at h1

/-- The values of the Picard model are `C_S (1 - δ^ℓ) / (1 - δ)`-Lipschitz in the initial
datum. -/
theorem abs_b_sub_le_init (ω : Ω) (ℓ : ℕ) (v v' : V) (z : Z) :
    |P.b ω ℓ v z - P.b ω ℓ v' z| ≤
      (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * ((P.CS : ℝ) * dist v v') := by
  have h := (P.eval_lipschitz z).dist_le_mul (P.iterate ω ℓ v) (P.iterate ω ℓ v')
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
  exact h.trans (dist_iterate_init_le P ω ℓ v v')

/-! ### Covering numbers -/

/-- **Covering-number reduction**: if `(1 - δ^ℓ) / (1 - δ) · ε' ≤ ε`, then
`N(𝓑_ℓ, d_{S,2}, ε) ≤ N(Ω_eq, d_Ω, ε')`. -/
@[blueprint "lem:no-covering-reduction"
  (title := /-- Covering-number reduction -/)
  (statement := /-- Under Assumption \ref{ass:contraction}, for every sample, every $\ell$ and
    every $\varepsilon>0$,
    \[
      N(\mathcal B^{\Omega_{\rm eq}}_\ell,d_{\mathcal S,2},\varepsilon)
      \le N\Bigl(\Omega_{\rm eq},d_\Omega,\frac{(1-\delta)\varepsilon}{1-\delta^\ell}\Bigr)
      \le N\bigl(\Omega_{\rm eq},d_\Omega,(1-\delta)\varepsilon\bigr).
    \]

    \emph{Formalization.} If $\frac{1-\delta^\ell}{1-\delta}\varepsilon'\le\varepsilon$ then
    $N(\mathcal B^{\Omega_{\rm eq}}_\ell,d_{\mathcal S,2},\varepsilon)
      \le N(\Omega_{\rm eq},d_\Omega,\varepsilon')$ (this covers $\ell=0$). Covering numbers
    are internal and may be infinite. -/)]
theorem empCoveringNumber_b_le (ℓ : ℕ) {n q : ℕ} (S : BlockSample n q V Z) {ε ε' : ℝ≥0}
    (h : (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * ε' ≤ ε) :
    empCoveringNumber (fun ω => P.b ω ℓ) S ε ≤ P.paramCoveringNumber ε' := by
  /-- Let $C\subset\Omega_{\rm eq}$ be any $\varepsilon'$-net of $(\Omega_{\rm eq},d_\Omega)$
  (if there is no finite one, the right-hand side is infinite). By the Lipschitz estimate in
  the empirical metric (Lemma \ref{lem:no-picard-class-emp-lipschitz}), every
  $b_{\omega,\ell}$ is within $d_{\mathcal S,2}$-distance
  $\frac{1-\delta^\ell}{1-\delta}\varepsilon'\le\varepsilon$ of some $b_{\omega',\ell}$ with
  $\omega'\in C$, so $\{b_{\omega',\ell}:\omega'\in C\}$ is an internal $\varepsilon$-net of
  the class with at most $|C|$ elements: this is the image of a net under a Lipschitz map
  (Lemma \ref{lem:no-covering-lipschitz-image}), applied to
  $\omega\mapsto\bigl((nq)^{-1/2}b_{\omega,\ell}(a_i,z_{i,j})\bigr)_{i,j}$. -/
  have hc := P.geomFactor_nonneg ℓ
  have hF : LipschitzWith (Real.toNNReal ((1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ))))
      (fun ω : P.Param => sampleVec S (P.b (P.toParam.symm ω) ℓ)) := fun ω ω' =>
    edist_sampleVec_b_le_paramEDist P (P.toParam.symm ω) (P.toParam.symm ω') ℓ S
  have hK : Real.toNNReal ((1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ))) * ε' ≤ ε := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hc]
    exact h
  have himg : empImage (fun ω => P.b ω ℓ) S =
      (fun ω : P.Param => sampleVec S (P.b (P.toParam.symm ω) ℓ)) '' Set.univ := by
    rw [Set.image_univ]
    rfl
  rw [empCoveringNumber, himg]
  exact coveringNumber_image_le_of_lipschitzWith hF hK Set.univ

/-- **Covering-number reduction, independent of the depth**: if `ε' ≤ (1 - δ) ε`, then
`N(𝓑_ℓ, d_{S,2}, ε) ≤ N(Ω_eq, d_Ω, ε')` for every `ℓ`. -/
@[blueprint "lem:no-covering-reduction"
  (statement := /-- The depth-independent form:
    $N(\mathcal B^{\Omega_{\rm eq}}_\ell,d_{\mathcal S,2},\varepsilon)
      \le N(\Omega_{\rm eq},d_\Omega,\varepsilon')$ whenever
    $\varepsilon'\le(1-\delta)\varepsilon$. -/)]
theorem empCoveringNumber_b_le_of_le (ℓ : ℕ) {n q : ℕ} (S : BlockSample n q V Z) {ε ε' : ℝ≥0}
    (h : (ε' : ℝ) ≤ (1 - (P.δ : ℝ)) * ε) :
    empCoveringNumber (fun ω => P.b ω ℓ) S ε ≤ P.paramCoveringNumber ε' := by
  /-- Since $0\le\frac{1-\delta^\ell}{1-\delta}\le\frac1{1-\delta}$, the hypothesis gives
  $\frac{1-\delta^\ell}{1-\delta}\varepsilon'\le\varepsilon$; apply the reduction. -/
  refine empCoveringNumber_b_le P ℓ S ?_
  calc (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * ε'
      ≤ (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * ((1 - (P.δ : ℝ)) * ε) :=
        mul_le_mul_of_nonneg_left h (P.geomFactor_nonneg ℓ)
    _ ≤ ε := P.geomFactor_mul_le ℓ ε.coe_nonneg

/-! ### Separability -/

/-- If `(Ω_eq, d_Ω)` is separable, the Picard class `𝓑_ℓ` is separable in the sup norm. -/
@[blueprint "lem:no-class-separable"
  (title := /-- Separability of the Picard class -/)
  (statement := /-- If $(\Omega_{\rm eq},d_\Omega)$ is separable, then for every $\ell$ the
    abstract Picard class $\mathcal B^{\Omega_{\rm eq}}_\ell$ is separable in the sup norm:
    there is a countable $D\subset\Omega_{\rm eq}$ such that for every $\omega$ and
    $\varepsilon>0$ there is $\omega'\in D$ with
    $\sup_{v,z}|b_{\omega,\ell}(v,z)-b_{\omega',\ell}(v,z)|\le\varepsilon$. -/)]
theorem isSupSeparable_b [TopologicalSpace.SeparableSpace P.Param] (ℓ : ℕ) :
    IsSupSeparable (fun ω => P.b ω ℓ) := by
  /-- Let $D$ be a countable $d_\Omega$-dense subset of $\Omega_{\rm eq}$. Given $\omega$ and
  $\varepsilon>0$, choose $\omega'\in D$ with $d_\Omega(\omega,\omega')<(1-\delta)\varepsilon$;
  by the Lipschitz dependence on the parameter,
  $|b_{\omega,\ell}(v,z)-b_{\omega',\ell}(v,z)|
    \le\frac{1}{1-\delta}d_\Omega(\omega,\omega')\le\varepsilon$ for all $v$, $z$. -/
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense P.Param
  refine ⟨P.toParam.symm '' D, hDc.image _, fun ω ε hε => ?_⟩
  have hδ : 0 < 1 - (P.δ : ℝ) := sub_pos.2 (NNReal.coe_lt_one.2 P.δ_lt_one)
  have hr : 0 < (1 - (P.δ : ℝ)) * ε := mul_pos hδ hε
  obtain ⟨ω', hω'D, hω'⟩ :=
    EMetric.mem_closure_iff.1 (hDd (P.toParam ω)) _ (ENNReal.ofReal_pos.2 hr)
  refine ⟨P.toParam.symm ω', Set.mem_image_of_mem _ hω'D, fun v z => ?_⟩
  exact (abs_b_sub_le_of_paramEDist_le P ω (P.toParam.symm ω') ℓ v z hr.le hω'.le).trans
    (P.geomFactor_mul_le ℓ hε.le)

/-- If `(Ω_eq, d_Ω)` is separable and the class `𝓔` of reconstruction maps is separable for the
uniform distance, the finite-observation Picard class `𝓑_{m,ℓ}` is separable in the sup norm. -/
@[blueprint "lem:no-class-separable-obs"
  (title := /-- Separability of the finite-observation Picard class -/)
  (statement := /-- If $(\Omega_{\rm eq},d_\Omega)$ is separable and $\mathcal E_m$ is separable
    for the uniform distance $\sup_a\|E(a)-E'(a)\|_{L^\infty(D)}$, then for every $\ell$ the
    abstract finite-observation Picard class $\mathcal B^{\Omega_{\rm eq}}_{m,\ell}$ is
    separable in the sup norm. -/)]
theorem isSupSeparable_bObs [TopologicalSpace.SeparableSpace P.Param] {𝓔 : Set (A → V)}
    (h𝓔 : IsUniformlySeparable 𝓔) (ℓ : ℕ) :
    IsSupSeparable (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) := by
  /-- By the triangle inequality and the two Lipschitz estimates,
  $|b_{\omega,E,\ell}(a,z)-b_{\omega',E',\ell}(a,z)|
    \le\frac{1-\delta^\ell}{1-\delta}\bigl(C_S\|E(a)-E'(a)\|+d_\Omega(\omega,\omega')\bigr)$.
  Take the product of a countable $d_\Omega$-dense subset of $\Omega_{\rm eq}$ and a countable
  uniformly dense subset of $\mathcal E_m$. -/
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense P.Param
  obtain ⟨D', hD'sub, hD'c, hD'd⟩ := h𝓔
  refine ⟨(P.toParam.symm '' D) ×ˢ (Subtype.val ⁻¹' D' : Set 𝓔),
    (hDc.image _).prod (hD'c.preimage Subtype.val_injective), ?_⟩
  rintro ⟨ω, E⟩ ε hε
  have hδ : 0 < 1 - (P.δ : ℝ) := sub_pos.2 (NNReal.coe_lt_one.2 P.δ_lt_one)
  have hr : 0 < (1 - (P.δ : ℝ)) * (ε / 2) := mul_pos hδ (half_pos hε)
  /-- Choose $\omega'$ in the dense set with
  $d_\Omega(\omega,\omega')<(1-\delta)\varepsilon/2$ and $E'$ in the dense subclass with
  $\sup_a\|E(a)-E'(a)\|\le(1-\delta)\varepsilon/(2(C_S+1))$; each of the two terms is then at
  most $\varepsilon/2$. -/
  obtain ⟨ω', hω'D, hω'⟩ :=
    EMetric.mem_closure_iff.1 (hDd (P.toParam ω)) _ (ENNReal.ofReal_pos.2 hr)
  have hCS : 0 < (P.CS : ℝ) + 1 := by positivity
  obtain ⟨E', hE'D, hE'⟩ := hD'd E.val E.property ((1 - (P.δ : ℝ)) * (ε / 2) / ((P.CS : ℝ) + 1))
    (div_pos hr hCS)
  refine ⟨(P.toParam.symm ω', ⟨E', hD'sub hE'D⟩), ⟨Set.mem_image_of_mem _ hω'D, hE'D⟩,
    fun a z => ?_⟩
  have h1 : |P.b ω ℓ (E.val a) z - P.b (P.toParam.symm ω') ℓ (E.val a) z| ≤ ε / 2 :=
    (abs_b_sub_le_of_paramEDist_le P ω (P.toParam.symm ω') ℓ (E.val a) z hr.le hω'.le).trans
      (P.geomFactor_mul_le ℓ (half_pos hε).le)
  have h2 : (P.CS : ℝ) * dist (E.val a) (E' a) ≤ (1 - (P.δ : ℝ)) * (ε / 2) := by
    calc (P.CS : ℝ) * dist (E.val a) (E' a)
        ≤ (P.CS : ℝ) * ((1 - (P.δ : ℝ)) * (ε / 2) / ((P.CS : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (hE' a) P.CS.coe_nonneg
      _ = (P.CS : ℝ) / ((P.CS : ℝ) + 1) * ((1 - (P.δ : ℝ)) * (ε / 2)) := by ring
      _ ≤ 1 * ((1 - (P.δ : ℝ)) * (ε / 2)) :=
          mul_le_mul_of_nonneg_right ((div_le_one hCS).2 (by linarith)) hr.le
      _ = (1 - (P.δ : ℝ)) * (ε / 2) := one_mul _
  have h3 : |P.b (P.toParam.symm ω') ℓ (E.val a) z - P.b (P.toParam.symm ω') ℓ (E' a) z| ≤
      ε / 2 :=
    ((abs_b_sub_le_init P (P.toParam.symm ω') ℓ (E.val a) (E' a) z).trans
      (mul_le_mul_of_nonneg_left h2 (P.geomFactor_nonneg ℓ))).trans
      (P.geomFactor_mul_le ℓ (half_pos hε).le)
  calc |P.bObs ω E.val ℓ a z - P.bObs (P.toParam.symm ω') E' ℓ a z|
      ≤ |P.b ω ℓ (E.val a) z - P.b (P.toParam.symm ω') ℓ (E.val a) z| +
          |P.b (P.toParam.symm ω') ℓ (E.val a) z - P.b (P.toParam.symm ω') ℓ (E' a) z| :=
        abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h3
    _ = ε := add_halves ε

end NeuralOperator
