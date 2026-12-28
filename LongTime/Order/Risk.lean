import LongTime.Setting.OrderRisk
import LongTime.Order.Limit
import NeuralOperator.ToMathlib.SampleCount

/-!
# From one-step risk to the limiting error

Statements and proofs of `thm:order-risk` (training on constant inputs: from one step to the
limit), of the display `eq:rd-scalar` in its proof, and of `prop:several` (an empirical bound
for several learned fixed points) of the draft, in the abstract order setting of
`LongTime/Order/Limit.lean`.

## Encoding and deviations from the draft

* **No differential equation.** As in `thm_order_limit`, the true map `Φstar` and the model
  `Φhat` are maps of grid functions `ι → ℝ` (`ι` finite and nonempty, maximum norm) with
  `OrderScalarMap Φstar Y a b` and `OrderScalarMap Φhat Yhat a b`, and `z_*` is the only
  fixed point of `Y` in `[a, b]`. The limiting error `lim_J E_J[\hat Φ, C]` is the number
  `m` of `eq_order_limit`: the largest distance `|c - z_*|` over the fixed points `c` of
  `\hat Y_T` in `[a, b]`, with `E_J → m` in `ℝ≥0∞`. Each statement returns this `m`.
* **The interval.** `I = [lo, hi]` with `a ≤ lo`, `hi ≤ b` and `z_* ∈ I` (the draft asks
  `z_*` in the interior of `I`; this is not needed, and `lo = hi` is allowed).
* **The number `m_T`.** The draft puts `m_T = inf_{c ∈ I \ {z_*}} |Y_T(c) - c| / |c - z_*|`
  and proves `m_T > 0` from the variational equation of the scalar flow. Here any `mT > 0`
  with `mT |c - z_*| ≤ |Y_T(c) - c|` for `c ∈ I` is taken as a hypothesis.
* **The mass condition** `eq:constant-law` is `ConstantMass Ptrain lo hi pl`: it is only
  asked for closed subintervals of `I` (see `ConstantMass.of_borel`).
* **Measurability.** "`\hat Φ` Borel measurable" serves in the draft to define the one-step
  risk `L[\hat Φ, Π_train]`, possibly infinite. Here the risk is a Bochner integral and the
  maps are arbitrary outside the box, so the hypothesis is that the squared one-step error
  is integrable for the training law, that is, measurability together with
  `L[\hat Φ, Π_train] < ∞` (for an infinite risk the bound of the draft says nothing).
  `integrable_rolloutError_one_sq_of_ae_mem` derives it from Borel measurability of both
  maps when the training law is carried by the box. The training law may be any finite
  measure. No measurability is needed in `prop_several`, where the risk is empirical.
* **Norms.** The worst-case error `E_J` and the errors inside the risks are taken in the
  maximum norm of `ι → ℝ` (the norm of `X` in the draft's order setting, and the convention
  of `thm_order_limit`). The proofs use the one-step errors of constant inputs only, and on
  constant states the maximum norm equals every normalized grid norm (the draft notes this
  for the normalized Euclidean norm), so the bounds do not depend on the norm inside the
  risks.
* **`eq:rd-scalar`** is proved by a minimum instead of an average: on the interval
  `I ∩ [c - r, c + r]`, of length at least `r`, the error `|h|` is at least
  `|h(c)| - η_I r`, and Markov's inequality for the squared error gives
  `(|h(c)| - η_I r)_+^2 p_lower r ≤ L`. This needs the mass condition for intervals only
  and no change of variables; the bound is the same.
* **A bound without the factor `max {1, ·}`.** `order_risk_local` and `order_risk_cube` use
  the interval between a learned fixed point `c` and `z_*` instead: it lies in `I` and its
  length is proportional to `|c - z_*|`, which gives
  `p_lower θ (m_T - η_I θ)^2 |c - z_*|^3 ≤ L` for `0 ≤ θ ≤ min {1, m_T / η_I}`, and with
  `θ = 1 / N`, `N = max {1, ⌈4 η_I / m_T⌉}`,
  the bound `lim_J E_J ≤ (16 N L / (9 p_lower m_T^2))^{1/3}`, the population form of
  `eq:many`. Unlike `C_I L^{1/3}` it is invariant under a change of the unit of the state.
* **`prop:several`.** "An event of probability at least `1 - ζ` on which every model
  satisfying `thm:order-risk` obeys ..." is: a measurable event `A` of the sample space
  `Fin n → (ι → ℝ)` with the product measure, fixed before the model, and then all maps
  `Φhat` with scalar map `Yhat` satisfying the listed conditions (order preserving with
  scalar map, all scalar fixed points in `I`, Lipschitz bound `η_I` of `\hat Y_T - Y_T` on
  `I`). `n ≥ 1` is a hypothesis (the draft divides by `n`). The last sentence of the
  proposition (test laws on `C`) is the last part of the statement, in the form
  `limsup_J L_J[\hat Φ, Π_test] ≤ m^2`, where `m` is the limiting error bounded before.
-/

open MeasureTheory Filter Topology Metric Function Set
open scoped ENNReal NNReal

namespace LongTime

/-! ### General facts on risks -/

section General

variable {U : Type*} [PseudoMetricSpace U] {Φ Φstar : U → U}

/-- Markov's inequality for the risk: if the error at step `J` is at least `ε ≥ 0` on a set
`K`, then `ε^2 P(K) ≤ L_J[Φ, P]`. -/
@[blueprint "lem:lt-risk-markov"
  (statement := /-- Let $P$ be a finite measure such that $u\mapsto e_J(\Phi;u)^2$ is
  $P$-integrable. If $\varepsilon\ge0$ and $e_J(\Phi;u)\ge\varepsilon$ for all $u$ in a set
  $K$, then
  \[
   \varepsilon^2P(K)\le L_J[\Phi,P] .
  \]
  -/)]
theorem sq_mul_measureReal_le_risk [MeasurableSpace U] {P : Measure U} [IsFiniteMeasure P]
    {J : ℕ} (hint : Integrable (fun u => rolloutError Φ Φstar J u ^ 2) P) {K : Set U} {ε : ℝ}
    (hε : 0 ≤ ε) (hK : ∀ u ∈ K, ε ≤ rolloutError Φ Φstar J u) :
    ε ^ 2 * P.real K ≤ risk Φ Φstar P J := by
  /-- Markov's inequality for the nonnegative integrable function $e_J^2$ at the level
  $\varepsilon^2$, and $K\subseteq\{e_J^2\ge\varepsilon^2\}$. -/
  have h := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (f := fun u => rolloutError Φ Φstar J u ^ 2) (ae_of_all _ fun u => sq_nonneg _) hint (ε ^ 2)
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun u hu => ?_) (sq_nonneg ε)) h
  exact pow_le_pow_left₀ hε (hK u hu) 2

/-- The empirical form of `lem:lt-risk-markov`: if the one-step error is at least `ε ≥ 0` on
a set `K`, then `ε^2` times the number of training inputs in `K` is at most `n \hat L_n`. -/
@[blueprint "lem:lt-emp-risk-count"
  (statement := /-- Let $u_{0,1},\dots,u_{0,n}$ be training inputs. If $\varepsilon\ge0$ and
  $e_1(\Phi;u)\ge\varepsilon$ for all $u$ in a set $K$, then
  \[
   \varepsilon^2\,\#\{i:u_{0,i}\in K\}\le n\widehat L_n[\Phi] .
  \]
  -/)]
theorem sq_mul_count_le_empRisk {n : ℕ} (S : Fin n → U) {K : Set U} {ε : ℝ} (hε : 0 ≤ ε)
    (hK : ∀ u ∈ K, ε ≤ rolloutError Φ Φstar 1 u) :
    ε ^ 2 * ∑ i, K.indicator (fun _ => (1 : ℝ)) (S i) ≤ n * empRisk Φ Φstar S := by
  /-- Each training input in $K$ contributes at least $\varepsilon^2$ to
  $n\widehat L_n[\Phi]=\sum_i e_1(\Phi;u_{0,i})^2$, and the other terms are nonnegative. -/
  have h1 : ε ^ 2 * ∑ i, K.indicator (fun _ => (1 : ℝ)) (S i) ≤
      ∑ i, rolloutError Φ Φstar 1 (S i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : S i ∈ K
    · rw [Set.indicator_of_mem hi, mul_one]
      exact pow_le_pow_left₀ hε (hK _ hi) 2
    · rw [Set.indicator_of_notMem hi, mul_zero]
      exact sq_nonneg _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [empRisk, ← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul]
    exact h1

/-- If the worst-case errors on a class `C` converge to `m`, the risks of a test law carried
by `C` have upper limit at most `m^2`. -/
@[blueprint "lem:lt-test-risk-limsup"
  (statement := /-- Suppose $E_J[\Phi,\mathcal C]\to m$ as $J\to\infty$, with $0\le m<\infty$,
  and let $\Pi_{\mathrm{test}}$ be a probability measure with
  $\Pi_{\mathrm{test}}(\mathcal C)=1$. Then
  \[
   \limsup_{J\to\infty}L_J[\Phi,\Pi_{\mathrm{test}}]\le m^2 .
  \]
  More precisely, for every $\varepsilon>0$, $L_J[\Phi,\Pi_{\mathrm{test}}]\le(m+\varepsilon)^2$
  for all large $J$. (In Lean $L_J$ is a Bochner integral: it is the expectation of the
  squared error when this is $\Pi_{\mathrm{test}}$-integrable, for instance when both maps are
  Borel measurable; no measurability is assumed, since for a non-integrable squared error the
  integral is $0$ by convention and the bound holds trivially.) -/)]
theorem limsup_risk_le_sq [MeasurableSpace U] {C : Set U} {m : ℝ}
    (hT : Tendsto (fun J => supRolloutError Φ Φstar C J) atTop (𝓝 (ENNReal.ofReal m)))
    (hm : 0 ≤ m) (Ptest : Measure U) [IsProbabilityMeasure Ptest]
    (hC : ∀ᵐ u ∂Ptest, u ∈ C) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop, risk Φ Φstar Ptest J ≤ (m + ε) ^ 2) ∧
    limsup (fun J => risk Φ Φstar Ptest J) atTop ≤ m ^ 2 := by
  have hnn : ∀ J, 0 ≤ risk Φ Φstar Ptest J := fun J => integral_nonneg fun u => sq_nonneg _
  /-- Step 1. Let $\varepsilon>0$. For all large $J$, $E_J[\Phi,\mathcal C]<m+\varepsilon$, so
  $e_J(\Phi;u)\le m+\varepsilon$ on $\mathcal C$, and integrating the square against the
  probability measure $\Pi_{\mathrm{test}}$, which is carried by $\mathcal C$, gives
  $L_J[\Phi,\Pi_{\mathrm{test}}]\le(m+\varepsilon)^2$. -/
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop, risk Φ Φstar Ptest J ≤ (m + ε) ^ 2 := by
    intro ε hε
    have hlt : ENNReal.ofReal m < ENNReal.ofReal (m + ε) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    filter_upwards [hT.eventually_lt_const hlt] with J hJ
    have hb : ∀ u ∈ C, rolloutError Φ Φstar J u ≤ m + ε := by
      intro u hu
      have h1 : edist (Φ^[J] u) (Φstar^[J] u) ≤ ENNReal.ofReal (m + ε) :=
        (le_iSup₂ (f := fun (u : U) (_ : u ∈ C) => edist (Φ^[J] u) (Φstar^[J] u)) u hu).trans
          hJ.le
      rw [edist_dist] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h1
    calc risk Φ Φstar Ptest J ≤ ∫ _, (m + ε) ^ 2 ∂Ptest :=
          integral_mono_of_nonneg (ae_of_all _ fun u => sq_nonneg _) (integrable_const _)
            (hC.mono fun u hu => pow_le_pow_left₀ dist_nonneg (hb u hu) 2)
      _ = (m + ε) ^ 2 := by simp
  /-- Step 2. Hence $\limsup_JL_J\le(m+\varepsilon)^2$ for every $\varepsilon>0$ (the risks
  are nonnegative); let $\varepsilon\downarrow0$. -/
  refine ⟨key, le_of_forall_pos_le_add fun δ hδ => ?_⟩
  set ε : ℝ := min 1 (δ / (2 * m + 1)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hle : (m + ε) ^ 2 ≤ m ^ 2 + δ := by
    have h1 : ε ≤ 1 := min_le_left _ _
    have h2 : ε * (2 * m + 1) ≤ δ := by
      have := min_le_right 1 (δ / (2 * m + 1))
      rwa [← hε, le_div_iff₀ (by positivity)] at this
    nlinarith
  exact (limsup_le_of_le (isCoboundedUnder_le_of_le atTop hnn) (key ε hε0)).trans hle

/-- If `m^3 ≤ X` with `m ≥ 0`, then `m ≤ X^{1/3}`. -/
theorem le_rpow_third_of_pow_three_le {m X : ℝ} (hm : 0 ≤ m) (h : m ^ 3 ≤ X) :
    m ≤ X ^ (1 / 3 : ℝ) := by
  calc m = (m ^ 3) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm]
        norm_num
    _ ≤ X ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)

end General

/-! ### Constant states -/

section Order

variable {ι : Type*} {Φstar Φhat : (ι → ℝ) → (ι → ℝ)} {Y Yhat : ℝ → ℝ}
  {a b zstar lo hi pl mT : ℝ} {η : ℝ≥0}

/-- The mass condition of the draft, for all Borel subsets of `I`, implies the condition
`ConstantMass` for the closed subintervals of `I`. -/
@[blueprint "lem:lt-constant-law-borel"
  (statement := /-- If $\Pi_{\mathrm{train}}(\{c\mathbf 1:c\in B\})\ge p_{\mathrm{lower}}|B|$
  for all Borel sets $B\subseteq I=[l,h]$, where $|B|$ is the Lebesgue measure, then
  $\Pi_{\mathrm{train}}(\{c\mathbf 1:s\le c\le t\})\ge p_{\mathrm{lower}}(t-s)$ for
  $l\le s\le t\le h$. -/)]
theorem ConstantMass.of_borel {P : Measure (ι → ℝ)}
    (H : ∀ B : Set ℝ, MeasurableSet B → B ⊆ Icc lo hi →
      pl * volume.real B ≤ P.real (constStates ι B)) :
    ConstantMass P lo hi pl := by
  /-- Take $B=[s,t]$, of Lebesgue measure $t-s$. -/
  intro s t hs hst ht
  have h := H (Icc s t) measurableSet_Icc (Icc_subset_Icc hs ht)
  rwa [Real.volume_real_Icc_of_le hst] at h

/-- The set of constant states with value in a closed interval is closed. -/
theorem isClosed_constStates_Icc (s t : ℝ) : IsClosed (constStates ι (Icc s t)) :=
  (isCompact_Icc.image (continuous_pi fun _ => continuous_id)).isClosed

/-- The set of constant states with value in a closed interval is measurable. -/
theorem measurableSet_constStates_Icc [Finite ι] (s t : ℝ) :
    MeasurableSet (constStates ι (Icc s t)) :=
  (isClosed_constStates_Icc s t).measurableSet

/-- A sufficient condition for the mass condition: the training law dominates the image of
`p_lower` times the Lebesgue measure on `I` under `c ↦ c 𝟏` (for instance, it is a mixture
with a component that is uniform on the constant states with value in `I`). -/
@[blueprint "lem:lt-constant-law-uniform"
  (statement := /-- Let $\lambda_I$ be the Lebesgue measure on $I=[l,h]$ and
  $\kappa(c)=c\mathbf 1$. If the finite measure $\Pi_{\mathrm{train}}$ satisfies
  $\Pi_{\mathrm{train}}\ge p_{\mathrm{lower}}\,\kappa_\#\lambda_I$ with
  $p_{\mathrm{lower}}\ge0$, then the mass condition \texttt{eq:constant-law} holds on $I$
  with the constant $p_{\mathrm{lower}}$. For instance, a mixture with a component that is
  uniform on the constant states with value in $I$ has this property. -/)]
theorem ConstantMass.of_map_le [Nonempty ι] [Finite ι] {P : Measure (ι → ℝ)}
    [IsFiniteMeasure P] (hpl : 0 ≤ pl)
    (hP : Measure.map (fun c : ℝ => fun _ : ι => c)
      (ENNReal.ofReal pl • volume.restrict (Icc lo hi)) ≤ P) :
    ConstantMass P lo hi pl := by
  /-- The map $\kappa$ is measurable and injective, and the constant states with value in
  $[s,t]\subseteq I$ form a closed set whose preimage is $[s,t]$, of measure
  $p_{\mathrm{lower}}(t-s)$. -/
  intro s t hs hst ht
  have hmeas : Measurable (fun c : ℝ => fun _ : ι => c) :=
    measurable_pi_iff.2 fun _ => measurable_id
  have hinj : Function.Injective (fun c : ℝ => fun _ : ι => c) :=
    fun x y h => congrFun h (Classical.arbitrary ι)
  have h1 := Measure.le_iff'.1 hP (constStates ι (Icc s t))
  rw [Measure.map_apply hmeas (measurableSet_constStates_Icc s t), constStates,
    hinj.preimage_image, smul_apply, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.2 (Icc_subset_Icc hs ht), Real.volume_Icc, smul_eq_mul,
    ← ENNReal.ofReal_mul hpl] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h1

/-- Non-vacuity of the mass condition: the uniform law on the constant states with value in
`[0, 1]` is a probability measure that satisfies it on `[0, 1]` with `p_lower = 1`. -/
example [Nonempty ι] [Finite ι] :
    IsProbabilityMeasure
        (Measure.map (fun c : ℝ => fun _ : ι => c) (volume.restrict (Icc (0 : ℝ) 1))) ∧
      ConstantMass
        (Measure.map (fun c : ℝ => fun _ : ι => c) (volume.restrict (Icc (0 : ℝ) 1))) 0 1 1 := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]; simp⟩
  exact ⟨inferInstance, ConstantMass.of_map_le zero_le_one (by simp)⟩

variable [Nonempty ι] [Fintype ι]

/-- In the order setting the squared one-step error is integrable for a finite measure
carried by the box, as soon as both maps are Borel measurable: on the box it is at most
`(b - a)^2`. -/
@[blueprint "lem:lt-order-risk-integrable"
  (statement := /-- Let $\Phi_\ast$ and $\widehat\Phi$ be Borel measurable and preserve order
  on $\mathcal C=\{a\mathbf 1\le u\le b\mathbf 1\}$ with continuous scalar self-maps of
  $[a,b]$. If the finite measure $\Pi$ satisfies $\Pi(\mathcal C^c)=0$, then
  $u\mapsto e_1(\widehat\Phi;u)^2$ is $\Pi$-integrable; it is bounded by $(b-a)^2$ on
  $\mathcal C$. -/)]
theorem integrable_rolloutError_one_sq_of_ae_mem (hstar : OrderScalarMap Φstar Y a b)
    (hhat : OrderScalarMap Φhat Yhat a b) (hmstar : Measurable Φstar)
    (hmhat : Measurable Φhat) {P : Measure (ι → ℝ)} [IsFiniteMeasure P]
    (hP : ∀ᵐ u ∂P, u ∈ Icc (fun _ : ι => a) (fun _ => b)) :
    Integrable (fun u => rolloutError Φhat Φstar 1 u ^ 2) P := by
  /-- Both maps send $\mathcal C$ into $\mathcal C$ (\texttt{claim:lt-order-invariant}), and
  two points of $\mathcal C$ are at distance at most $b-a$ in the maximum norm. -/
  have hmeas : Measurable (fun u => rolloutError Φhat Φstar 1 u ^ 2) :=
    ((hmhat.iterate 1).dist (hmstar.iterate 1)).pow_const 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((b - a) ^ 2) (hP.mono fun u hu => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 := hhat.iterate_mem_Icc.1 hu
  have h2 := hstar.iterate_mem_Icc.1 hu
  have hab : a ≤ b := (hu.1 (Classical.arbitrary ι)).trans (hu.2 (Classical.arbitrary ι))
  refine pow_le_pow_left₀ dist_nonneg ?_ 2
  rw [Function.iterate_one, Function.iterate_one]
  refine (dist_pi_le_iff (sub_nonneg.2 hab)).2 fun i => ?_
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [h1.1 i, h1.2 i, h2.1 i, h2.2 i]

/-- The one-step error at a constant state is the distance of the two scalar maps. -/
theorem rolloutError_one_const {c : ℝ} (hhat : Φhat (fun _ => c) = fun _ => Yhat c)
    (hstar : Φstar (fun _ => c) = fun _ => Y c) :
    rolloutError Φhat Φstar 1 (fun _ => c) = |Yhat c - Y c| := by
  rw [rolloutError, Function.iterate_one, Function.iterate_one, hhat, hstar, dist_pi_const,
    Real.dist_eq]

/-- A lower bound of `|Yhat - Y|` on a set `B` of reals is a lower bound of the one-step
error on the constant states with value in `B`. -/
theorem le_rolloutError_one_of_mem_constStates {B : Set ℝ} {ε : ℝ}
    (hΦhat : ∀ c ∈ B, Φhat (fun _ => c) = fun _ => Yhat c)
    (hΦstar : ∀ c ∈ B, Φstar (fun _ => c) = fun _ => Y c)
    (hB : ∀ x ∈ B, ε ≤ |Yhat x - Y x|) :
    ∀ u ∈ constStates ι B, ε ≤ rolloutError Φhat Φstar 1 u := by
  rintro _ ⟨x, hx, rfl⟩
  rw [rolloutError_one_const (hΦhat x hx) (hΦstar x hx)]
  exact hB x hx

omit [Nonempty ι] [Fintype ι] in
/-- For an `η`-Lipschitz difference `h = Yhat - Y` on `I`: `|h(c)| ≤ |h(x)| + η |x - c|`. -/
theorem abs_sub_le_abs_sub_add_of_lipschitzOnWith {x c : ℝ}
    (hlip : LipschitzOnWith η (fun c => Yhat c - Y c) (Icc lo hi))
    (hx : x ∈ Icc lo hi) (hc : c ∈ Icc lo hi) :
    |Yhat c - Y c| ≤ |Yhat x - Y x| + η * |x - c| := by
  have h1 := hlip.dist_le_mul x hx c hc
  rw [Real.dist_eq, Real.dist_eq] at h1
  have h2 := abs_sub_abs_le_abs_sub (Yhat c - Y c) (Yhat x - Y x)
  rw [abs_sub_comm (Yhat c - Y c)] at h2
  linarith

omit [Nonempty ι] [Fintype ι] in
/-- The gap at a learned fixed point spreads to its neighbourhood: if `c ∈ I` is a fixed
point of `Yhat` and `mT |c - z_*| ≤ |Y c - c|`, then
`|Yhat x - Y x| ≥ mT |c - z_*| - η |x - c|` for `x ∈ I`. -/
@[blueprint "lem:lt-fixed-gap"
  (statement := /-- Let $h=\widehat Y_T-Y_T$ be $\eta_I$-Lipschitz on the interval $I$. Let
  $c\in I$ with $\widehat Y_T(c)=c$ and $m_T|c-z_\ast|\le|Y_T(c)-c|$. Then, for every
  $x\in I$,
  \[
   |\widehat Y_T(x)-Y_T(x)|\ge m_T|c-z_\ast|-\eta_I|x-c| .
  \]
  -/)]
theorem abs_sub_ge_of_fixed {x c : ℝ}
    (hlip : LipschitzOnWith η (fun c => Yhat c - Y c) (Icc lo hi))
    (hc : c ∈ Icc lo hi) (hfix : Yhat c = c) (hm : mT * |c - zstar| ≤ |Y c - c|)
    (hx : x ∈ Icc lo hi) :
    mT * |c - zstar| - η * |x - c| ≤ |Yhat x - Y x| := by
  /-- At the fixed point, $|h(c)|=|c-Y_T(c)|\ge m_T|c-z_\ast|$, and
  $|h(x)|\ge|h(c)|-|h(x)-h(c)|\ge|h(c)|-\eta_I|x-c|$. -/
  have h1 := abs_sub_le_abs_sub_add_of_lipschitzOnWith hlip hx hc
  have h2 : |Yhat c - Y c| = |Y c - c| := by rw [hfix, abs_sub_comm]
  linarith

/-! ### `eq:rd-scalar` and `thm:order-risk` -/

/-- `eq:rd-scalar` of the draft: under the mass condition, the distance of the two scalar
maps on `I` is bounded through the one-step risk, for every scale `0 < r ≤ |I|`. -/
@[blueprint "eq:rd-scalar"
  (statement := /-- Let $I=[l,h]$, and suppose
  $\widehat\Phi(c\mathbf 1)=\widehat Y_T(c)\mathbf 1$ and $\Phi_\ast(c\mathbf 1)=Y_T(c)\mathbf 1$
  for $c\in I$, the mass condition \texttt{eq:constant-law} on $I$ with $p_{\mathrm{lower}}>0$,
  and $\operatorname{Lip}_I(\widehat Y_T-Y_T)\le\eta_I$. Write
  $\ell=L[\widehat\Phi,\Pi_{\mathrm{train}}]$ (the squared one-step error is assumed
  integrable). Then, for $0<r\le|I|$,
  \[
   \sup_{c\in I}|\widehat Y_T(c)-Y_T(c)|\le \eta_I r+\sqrt{\frac{\ell}{p_{\mathrm{lower}}\,r}}.
  \]
  In Lean the bound is stated for each $c\in I$. -/)]
theorem eq_rd_scalar {Ptrain : Measure (ι → ℝ)} [IsFiniteMeasure Ptrain]
    (hΦhat : ∀ c ∈ Icc lo hi, Φhat (fun _ => c) = fun _ => Yhat c)
    (hΦstar : ∀ c ∈ Icc lo hi, Φstar (fun _ => c) = fun _ => Y c)
    (hpl : 0 < pl) (hmass : ConstantMass Ptrain lo hi pl)
    (hint : Integrable (fun u => rolloutError Φhat Φstar 1 u ^ 2) Ptrain)
    (hlip : LipschitzOnWith η (fun c => Yhat c - Y c) (Icc lo hi))
    {r : ℝ} (hr : 0 < r) (hrI : r ≤ hi - lo) {c : ℝ} (hc : c ∈ Icc lo hi) :
    |Yhat c - Y c| ≤ η * r + Real.sqrt (risk Φhat Φstar Ptrain 1 / (pl * r)) := by
  /-- Step 1. Write $h=\widehat Y_T-Y_T$. For $c\in I$ and $0<r\le|I|$, the interval
  $[s,t]=I\cap[c-r,c+r]$ has length at least $r$. -/
  set s : ℝ := max lo (c - r) with hs
  set t : ℝ := min hi (c + r) with ht
  have hls : lo ≤ s := le_max_left _ _
  have hth : t ≤ hi := min_le_left _ _
  have hsc : s ≤ c := max_le hc.1 (by linarith)
  have hct : c ≤ t := le_min hc.2 (by linarith)
  have hlen : r ≤ t - s := by
    rcases max_cases lo (c - r) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases min_cases hi (c + r) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rw [hs, ht, h1, h2] <;> linarith [hc.1, hc.2]
  /-- Step 2. For $x\in[s,t]$, $|h(c)|\le\eta_Ir+|h(x)|$, so
  $|h(x)|\ge\varepsilon:=(|h(c)|-\eta_Ir)_+$. -/
  set ε : ℝ := max (|Yhat c - Y c| - η * r) 0 with hε
  have hε0 : 0 ≤ ε := le_max_right _ _
  have hB : ∀ x ∈ Icc s t, ε ≤ |Yhat x - Y x| := by
    intro x hx
    have hxI : x ∈ Icc lo hi := ⟨hls.trans hx.1, hx.2.trans hth⟩
    have hxc : |x - c| ≤ r := by
      rw [abs_le]
      constructor
      · have := le_max_right lo (c - r)
        linarith [hx.1]
      · have := min_le_right hi (c + r)
        linarith [hx.2]
    have h1 := abs_sub_le_abs_sub_add_of_lipschitzOnWith hlip hxI hc
    have h3 : (η : ℝ) * |x - c| ≤ η * r := mul_le_mul_of_nonneg_left hxc η.coe_nonneg
    exact max_le (by linarith) (abs_nonneg _)
  /-- Step 3. The one-step error of the constant input $x\mathbf 1$ is $|h(x)|$. By Markov's
  inequality for the squared error (\texttt{lem:lt-risk-markov}) and the mass condition,
  $\varepsilon^2p_{\mathrm{lower}}r\le\varepsilon^2\,\Pi_{\mathrm{train}}(\{x\mathbf 1:
  x\in[s,t]\})\le\ell$. Hence $\varepsilon\le\sqrt{\ell/(p_{\mathrm{lower}}r)}$. -/
  have hst : Icc s t ⊆ Icc lo hi := Icc_subset_Icc hls hth
  have h1 := sq_mul_measureReal_le_risk hint hε0
    (le_rolloutError_one_of_mem_constStates (fun c hc => hΦhat c (hst hc))
      (fun c hc => hΦstar c (hst hc)) hB)
  have h2 := hmass s t hls (hsc.trans hct) hth
  have h3 : ε ^ 2 * (pl * r) ≤ risk Φhat Φstar Ptrain 1 := by
    calc ε ^ 2 * (pl * r) ≤ ε ^ 2 * (pl * (t - s)) := by gcongr
      _ ≤ ε ^ 2 * Ptrain.real (constStates ι (Icc s t)) := by gcongr
      _ ≤ risk Φhat Φstar Ptrain 1 := h1
  have h4 : ε ≤ Real.sqrt (risk Φhat Φstar Ptrain 1 / (pl * r)) := by
    calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε0).symm
      _ ≤ Real.sqrt (risk Φhat Φstar Ptrain 1 / (pl * r)) := by
          apply Real.sqrt_le_sqrt
          rw [le_div_iff₀ (by positivity)]
          exact h3
  linarith [le_max_left (|Yhat c - Y c| - η * r) 0]

/-- `thm:order-risk` of the draft (from one step to the limit), in abstract form. For an
order-preserving true map `Φstar` with scalar map `Y` whose only fixed point in `[a, b]` is
`z_*`, an order-preserving model `Φhat` with scalar map `Yhat`, an interval
`I = [lo, hi] ⊆ [a, b]` containing `z_*` and a training law with the mass condition on `I`:
if every fixed point of `Yhat` lies in `I`, `Yhat - Y` is `η_I`-Lipschitz on `I` and
`mT |c - z_*| ≤ |Y c - c|` on `I` with `mT > 0`, then the limiting worst-case error `m` is
at most `C_I L[\hat Φ, Π_train]^{1/3}` with `C_I = max {1, (η_I + p_lower^{-1/2}) / mT}`. -/
@[blueprint "thm:order-risk"
  (title := /-- From one step to the limit -/)
  (statement := /-- Let the assumptions of \texttt{thm:order-limit} and
  \texttt{eq:constant-law} hold. Suppose $\widehat\Phi:U_0\to X$ is Borel measurable.
  If every fixed point of $\widehat Y_T$ lies in $I$ and
  $\operatorname{Lip}_I(\widehat Y_T-Y_T)\le\eta_I$, then
  \[
   \lim_{J\to\infty}E_J[\widehat\Phi,\mathcal C]
   \le C_I L[\widehat\Phi,\Pi_{\mathrm{train}}]^{\frac{1}{3}},
  \]
  where $C_I$ depends only on $F,T,I,p_{\mathrm{lower}},\eta_I$:
  \[
   C_I=\max\left\{1,\frac{\eta_I+p_{\mathrm{lower}}^{-\frac{1}{2}}}{m_T}\right\},\qquad
   m_T=\inf_{c\in I\setminus\{z_\ast\}}\frac{|Y_T(c)-c|}{|c-z_\ast|}>0 .
  \]

  \emph{Formalization.} In the abstract setting of \texttt{thm:order-limit}: $\Phi_\ast$ and
  $\widehat\Phi$ preserve order on $\mathcal C=\{a\mathbf 1\le u\le b\mathbf 1\}$ with
  continuous scalar self-maps $Y_T$, $\widehat Y_T$ of $[a,b]$, and $z_\ast$ is the only fixed
  point of $Y_T$ in $[a,b]$. The interval is $I=[l,h]\subseteq[a,b]$ with $z_\ast\in I$ (not
  necessarily in the interior). The number $m_T$ is any positive number with
  $m_T|c-z_\ast|\le|Y_T(c)-c|$ for $c\in I$ (its positivity is not derived from the
  differential equation). The mass condition is asked for closed subintervals of $I$ only,
  the training law may be any finite measure, and measurability of $\widehat\Phi$ is replaced
  by integrability of the squared one-step error under the training law, that is,
  measurability and $L[\widehat\Phi,\Pi_{\mathrm{train}}]<\infty$ (for an infinite risk the
  bound says nothing; see \texttt{lem:lt-order-risk-integrable}). All errors are measured in
  the maximum norm. The limit is the number
  $m=\max\{|c-z_\ast|:c\in[a,b],\ \widehat Y_T(c)=c\}$ of \texttt{eq:order-limit}, and the
  statement is $E_J[\widehat\Phi,\mathcal C]\to m$ and
  $m\le C_IL[\widehat\Phi,\Pi_{\mathrm{train}}]^{1/3}$. -/)]
theorem thm_order_risk {Ptrain : Measure (ι → ℝ)} [IsFiniteMeasure Ptrain]
    (hstar : OrderScalarMap Φstar Y a b) (hhat : OrderScalarMap Φhat Yhat a b)
    (hY : ∀ c ∈ Icc a b, Y c = c → c = zstar)
    (hlo : a ≤ lo) (hhi : hi ≤ b) (hzI : zstar ∈ Icc lo hi)
    (hpl : 0 < pl) (hmass : ConstantMass Ptrain lo hi pl)
    (hint : Integrable (fun u => rolloutError Φhat Φstar 1 u ^ 2) Ptrain)
    (hfix : ∀ c ∈ Icc a b, Yhat c = c → c ∈ Icc lo hi)
    (hlip : LipschitzOnWith η (fun c => Yhat c - Y c) (Icc lo hi))
    (hmT : 0 < mT) (hm : ∀ c ∈ Icc lo hi, mT * |c - zstar| ≤ |Y c - c|) :
    ∃ m : ℝ, IsGreatest ((fun c => |c - zstar|) '' {c | c ∈ Icc a b ∧ Yhat c = c}) m ∧
      Tendsto (fun J => supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) J) atTop
        (𝓝 (ENNReal.ofReal m)) ∧
      m ≤ orderRiskConst η pl mT * risk Φhat Φstar Ptrain 1 ^ (1 / 3 : ℝ) := by
  have hIab : Icc lo hi ⊆ Icc a b := Icc_subset_Icc hlo hhi
  /-- Step 1. By \texttt{eq:order-limit} the limit exists and equals $m=|c-z_\ast|$ for a
  fixed point $c$ of $\widehat Y_T$ in $[a,b]$; by hypothesis $c\in I$, and
  $m_T|c-z_\ast|\le|Y_T(c)-c|=|Y_T(c)-\widehat Y_T(c)|$. -/
  obtain ⟨m, hmG, hT⟩ := eq_order_limit hstar hhat (hIab hzI) hY
  refine ⟨m, hmG, hT, ?_⟩
  obtain ⟨c, ⟨hcab, hcfix⟩, hcm⟩ := hmG.1
  have hcm' : |c - zstar| = m := hcm
  have hcI : c ∈ Icc lo hi := hfix c hcab hcfix
  have hgap : mT * m ≤ |Yhat c - Y c| := by
    have h1 := hm c hcI
    rw [hcm', abs_sub_comm] at h1
    rwa [hcfix]
  /-- Step 2. Write $h=\widehat Y_T-Y_T$ and $\ell=L[\widehat\Phi,\Pi_{\mathrm{train}}]$. By
  \texttt{eq:rd-scalar}, $m_Tm\le|h(c)|\le\eta_Ir+\sqrt{\ell/(p_{\mathrm{lower}}r)}$ for
  $0<r\le|I|$. -/
  have hsc : ∀ r : ℝ, 0 < r → r ≤ hi - lo →
      mT * m ≤ η * r + Real.sqrt (risk Φhat Φstar Ptrain 1 / (pl * r)) := fun r hr hrI =>
    hgap.trans (eq_rd_scalar (fun c hc => hhat.map_const c (hIab hc))
      (fun c hc => hstar.map_const c (hIab hc)) hpl hmass hint hlip hr hrI hcI)
  have hℓ0 : 0 ≤ risk Φhat Φstar Ptrain 1 := integral_nonneg fun u => sq_nonneg _
  generalize risk Φhat Φstar Ptrain 1 = ℓ at hsc hℓ0 ⊢
  have hr₀0 : 0 ≤ ℓ ^ (1 / 3 : ℝ) := Real.rpow_nonneg hℓ0 _
  have hC1 : 1 ≤ orderRiskConst η pl mT := le_max_left _ _
  rcases le_or_gt (hi - lo) (ℓ ^ (1 / 3 : ℝ)) with hw | hw
  · /-- Step 3. If $\ell^{1/3}\ge|I|$, use $|c-z_\ast|\le|I|\le\ell^{1/3}\le C_I\ell^{1/3}$,
    since $c,z_\ast\in I$ and $C_I\ge1$. -/
    have h1 : m ≤ hi - lo := by
      rw [← hcm', abs_le]
      constructor <;> linarith [hcI.1, hcI.2, hzI.1, hzI.2]
    exact (h1.trans hw).trans (le_mul_of_one_le_left hr₀0 hC1)
  · rcases hℓ0.eq_or_lt with hℓz | hℓpos
    · /-- Step 4. If $\ell=0<|I|$, then $m_Tm\le\eta_Ir$ for all $0<r\le|I|$; let
      $r\downarrow0$ to get $m=0$. -/
      subst hℓz
      have hw' : 0 < hi - lo := lt_of_le_of_lt hr₀0 hw
      have hm0' : m ≤ 0 := by
        by_contra hcon
        rw [not_le] at hcon
        have hpos : 0 < mT * m := mul_pos hmT hcon
        set r : ℝ := min (hi - lo) (mT * m / (2 * (η + 1))) with hr
        have hr0 : 0 < r := lt_min hw' (by positivity)
        have h1 := hsc r hr0 (min_le_left _ _)
        rw [zero_div, Real.sqrt_zero, add_zero] at h1
        have h2 : r * (2 * (η + 1)) ≤ mT * m := by
          have := min_le_right (hi - lo) (mT * m / (2 * (η + 1)))
          rwa [← hr, le_div_iff₀ (by positivity)] at this
        linarith [mul_nonneg η.coe_nonneg hr0.le]
      exact hm0'.trans (mul_nonneg (zero_le_one.trans hC1) hr₀0)
    · /-- Step 5. If $0<\ell^{1/3}<|I|$, take $r=\ell^{1/3}$: then
      $\sqrt{\ell/(p_{\mathrm{lower}}r)}=p_{\mathrm{lower}}^{-1/2}r$, so
      $m_Tm\le(\eta_I+p_{\mathrm{lower}}^{-1/2})\ell^{1/3}$ and
      $m\le C_I\ell^{1/3}$. -/
      have hr₀pos : 0 < ℓ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hℓpos _
      have h1 := hsc _ hr₀pos hw.le
      have hℓ3 : (ℓ ^ (1 / 3 : ℝ)) ^ 3 = ℓ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0]
        norm_num
      have h2 : ℓ / (pl * ℓ ^ (1 / 3 : ℝ)) = (ℓ ^ (1 / 3 : ℝ)) ^ 2 / pl := by
        nth_rewrite 1 [← hℓ3]
        field_simp
      rw [h2, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hr₀0] at h1
      have h3 : m ≤ (η + 1 / Real.sqrt pl) / mT * ℓ ^ (1 / 3 : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hmT]
        calc m * mT = mT * m := mul_comm _ _
          _ ≤ η * ℓ ^ (1 / 3 : ℝ) + ℓ ^ (1 / 3 : ℝ) / Real.sqrt pl := h1
          _ = (η + 1 / Real.sqrt pl) * ℓ ^ (1 / 3 : ℝ) := by ring
      exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr₀0)

/-- A local form of the step from the one-step risk to a learned fixed point: the interval
between a fixed point `c ∈ I` of `Yhat` and `z_*` carries enough training mass. For
`0 ≤ θ ≤ 1` with `η θ ≤ mT`, `p_lower θ (mT - η θ)^2 |c - z_*|^3 ≤ L[\hat Φ, Π_train]`. -/
@[blueprint "lem:lt-order-risk-local"
  (title := /-- The cube of the distance of a learned fixed point -/)
  (statement := /-- Let $I=[l,h]\ni z_\ast$, suppose
  $\widehat\Phi(x\mathbf 1)=\widehat Y_T(x)\mathbf 1$ and
  $\Phi_\ast(x\mathbf 1)=Y_T(x)\mathbf 1$ for $x\in I$, the mass condition
  \texttt{eq:constant-law} on $I$, and $\operatorname{Lip}_I(\widehat Y_T-Y_T)\le\eta_I$. Let
  $c\in I$ with $\widehat Y_T(c)=c$ and $m_T|c-z_\ast|\le|Y_T(c)-c|$. Then, for
  $0\le\theta\le1$ with $\eta_I\theta\le m_T$,
  \[
   p_{\mathrm{lower}}\,\theta\,(m_T-\eta_I\theta)^2\,|c-z_\ast|^3
   \le L[\widehat\Phi,\Pi_{\mathrm{train}}] .
  \]
  This bound is invariant under a change of the unit of the state, and needs no restriction
  on the size of $I$. -/)]
theorem order_risk_local {Ptrain : Measure (ι → ℝ)} [IsFiniteMeasure Ptrain]
    (hΦhat : ∀ c ∈ Icc lo hi, Φhat (fun _ => c) = fun _ => Yhat c)
    (hΦstar : ∀ c ∈ Icc lo hi, Φstar (fun _ => c) = fun _ => Y c)
    (hzI : zstar ∈ Icc lo hi) (hmass : ConstantMass Ptrain lo hi pl)
    (hint : Integrable (fun u => rolloutError Φhat Φstar 1 u ^ 2) Ptrain)
    (hlip : LipschitzOnWith η (fun c => Yhat c - Y c) (Icc lo hi))
    {c : ℝ} (hc : c ∈ Icc lo hi) (hfix : Yhat c = c) (hm : mT * |c - zstar| ≤ |Y c - c|)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ : η * θ ≤ mT) :
    pl * θ * (mT - η * θ) ^ 2 * |c - zstar| ^ 3 ≤ risk Φhat Φstar Ptrain 1 := by
  /-- Step 1. Put $d=|c-z_\ast|$ and $x_\theta=c+\theta(z_\ast-c)$. The interval with
  endpoints $c$ and $x_\theta$ lies between $c$ and $z_\ast$, hence in $I$, and has length
  $\theta d$. -/
  set d : ℝ := |c - zstar| with hd
  have hd0 : 0 ≤ d := abs_nonneg _
  set xθ : ℝ := c + θ * (zstar - c) with hxθ
  have hxθI : xθ ∈ Icc lo hi := by
    constructor
    · nlinarith [mul_nonneg hθ0 (sub_nonneg.2 hzI.1), mul_nonneg (sub_nonneg.2 hθ1)
        (sub_nonneg.2 hc.1)]
    · nlinarith [mul_nonneg hθ0 (sub_nonneg.2 hzI.2), mul_nonneg (sub_nonneg.2 hθ1)
        (sub_nonneg.2 hc.2)]
  have hlen : |xθ - c| = θ * d := by
    rw [hxθ, add_sub_cancel_left, abs_mul, abs_of_nonneg hθ0, hd, abs_sub_comm]
  have hsub : Icc (min c xθ) (max c xθ) ⊆ Icc lo hi :=
    Icc_subset_Icc (le_min hc.1 hxθI.1) (max_le hc.2 hxθI.2)
  /-- Step 2. For $x$ in this interval, $|x-c|\le\theta d$, so
  $|\widehat Y_T(x)-Y_T(x)|\ge m_Td-\eta_I\theta d=:\varepsilon\ge0$
  (\texttt{lem:lt-fixed-gap}). -/
  have hε0 : 0 ≤ (mT - η * θ) * d := mul_nonneg (sub_nonneg.2 hθ) hd0
  have hB : ∀ x ∈ Icc (min c xθ) (max c xθ), (mT - η * θ) * d ≤ |Yhat x - Y x| := by
    intro x hx
    have h1 := abs_sub_ge_of_fixed hlip hc hfix hm (hsub hx)
    have h2 : |x - c| ≤ θ * d := hlen ▸ Set.abs_sub_left_of_mem_uIcc hx
    have h3 : (η : ℝ) * |x - c| ≤ η * (θ * d) := mul_le_mul_of_nonneg_left h2 η.coe_nonneg
    rw [← hd] at h1
    linarith
  /-- Step 3. Markov's inequality for the squared error (\texttt{lem:lt-risk-markov}) and the
  mass condition give
  $\varepsilon^2p_{\mathrm{lower}}\theta d\le\varepsilon^2\,\Pi_{\mathrm{train}}(\{x\mathbf 1\})
  \le L[\widehat\Phi,\Pi_{\mathrm{train}}]$, the set being the constant states of the
  interval. -/
  have h1 := sq_mul_measureReal_le_risk hint hε0
    (le_rolloutError_one_of_mem_constStates (fun c hc => hΦhat c (hsub hc))
      (fun c hc => hΦstar c (hsub hc)) hB)
  have h2 := hmass (min c xθ) (max c xθ) (le_min hc.1 hxθI.1) min_le_max (max_le hc.2 hxθI.2)
  rw [max_sub_min_eq_abs, hlen] at h2
  calc pl * θ * (mT - η * θ) ^ 2 * d ^ 3 = ((mT - η * θ) * d) ^ 2 * (pl * (θ * d)) := by ring
    _ ≤ ((mT - η * θ) * d) ^ 2 * Ptrain.real (constStates ι (Icc (min c xθ) (max c xθ))) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ ≤ risk Φhat Φstar Ptrain 1 := h1

/-- The integer `N = max {1, ⌈4 η / mT⌉}` is at least one. -/
theorem one_le_severalCount (η mT : ℝ) : 1 ≤ severalCount η mT := le_max_left _ _

/-- The integer `N = max {1, ⌈4 η / mT⌉}` satisfies `4 η ≤ N mT`. -/
theorem four_mul_le_severalCount_mul {η mT : ℝ} (hmT : 0 < mT) :
    4 * η ≤ severalCount η mT * mT := by
  have h1 : 4 * η / mT ≤ (⌈4 * η / mT⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈4 * η / mT⌉₊ : ℝ) ≤ severalCount η mT := by
    exact_mod_cast le_max_right 1 ⌈4 * η / mT⌉₊
  have h3 := h1.trans h2
  rwa [div_le_iff₀ hmT] at h3

/-- A bound of the limiting error by the one-step risk that is invariant under a change of
the unit of the state: under the hypotheses of `thm_order_risk`,
`lim_J E_J ≤ (16 N L[\hat Φ, Π_train] / (9 p_lower mT^2))^{1/3}` with
`N = max {1, ⌈4 η_I / mT⌉}`. This is the population form of `eq:many`. -/
@[blueprint "lem:lt-order-risk-cube"
  (title := /-- From one step to the limit: a bound without the factor $\max\{1,\cdot\}$ -/)
  (statement := /-- Under the hypotheses of \texttt{thm:order-risk} (in the form stated
  there), with $N=\max\{1,\lceil4\eta_I/m_T\rceil\}$,
  \[
   \lim_{J\to\infty}E_J[\widehat\Phi,\mathcal C]
   \le\left(\frac{16N\,L[\widehat\Phi,\Pi_{\mathrm{train}}]}
   {9\,p_{\mathrm{lower}}m_T^2}\right)^{\frac{1}{3}} .
  \]
  This is the population form of \texttt{prop:several}: the constant $16N$ is replaced by
  $16N/9$ and there is no sample term. -/)]
theorem order_risk_cube {Ptrain : Measure (ι → ℝ)} [IsFiniteMeasure Ptrain]
    (hstar : OrderScalarMap Φstar Y a b) (hhat : OrderScalarMap Φhat Yhat a b)
    (hY : ∀ c ∈ Icc a b, Y c = c → c = zstar)
    (hlo : a ≤ lo) (hhi : hi ≤ b) (hzI : zstar ∈ Icc lo hi)
    (hpl : 0 < pl) (hmass : ConstantMass Ptrain lo hi pl)
    (hint : Integrable (fun u => rolloutError Φhat Φstar 1 u ^ 2) Ptrain)
    (hfix : ∀ c ∈ Icc a b, Yhat c = c → c ∈ Icc lo hi)
    (hlip : LipschitzOnWith η (fun c => Yhat c - Y c) (Icc lo hi))
    (hmT : 0 < mT) (hm : ∀ c ∈ Icc lo hi, mT * |c - zstar| ≤ |Y c - c|) :
    ∃ m : ℝ, IsGreatest ((fun c => |c - zstar|) '' {c | c ∈ Icc a b ∧ Yhat c = c}) m ∧
      Tendsto (fun J => supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) J) atTop
        (𝓝 (ENNReal.ofReal m)) ∧
      m ≤ (16 * severalCount η mT * risk Φhat Φstar Ptrain 1 / (9 * pl * mT ^ 2)) ^
        (1 / 3 : ℝ) := by
  have hIab : Icc lo hi ⊆ Icc a b := Icc_subset_Icc hlo hhi
  /-- Step 1. By \texttt{eq:order-limit} the limit is $m=|c-z_\ast|$ for a fixed point $c$
  of $\widehat Y_T$, and $c\in I$. -/
  obtain ⟨m, hmG, hT⟩ := eq_order_limit hstar hhat (hIab hzI) hY
  refine ⟨m, hmG, hT, ?_⟩
  obtain ⟨c, ⟨hcab, hcfix⟩, hcm⟩ := hmG.1
  have hcm' : |c - zstar| = m := hcm
  have hcI : c ∈ Icc lo hi := hfix c hcab hcfix
  have hm0 : 0 ≤ m := hcm' ▸ abs_nonneg _
  /-- Step 2. Apply \texttt{lem:lt-order-risk-local} with $\theta=1/N$: since
  $N\ge4\eta_I/m_T$, $\eta_I\theta\le m_T/4$ and $(m_T-\eta_I\theta)^2\ge9m_T^2/16$, so
  $9p_{\mathrm{lower}}m_T^2m^3/(16N)\le L[\widehat\Phi,\Pi_{\mathrm{train}}]$. -/
  have hN : (1 : ℝ) ≤ severalCount η mT := by exact_mod_cast one_le_severalCount (η : ℝ) mT
  have hNη : 4 * (η : ℝ) ≤ severalCount η mT * mT := four_mul_le_severalCount_mul hmT
  generalize (severalCount η mT : ℝ) = N at hN hNη ⊢
  have hN0 : 0 < N := by linarith
  have hθ : (η : ℝ) * (1 / N) ≤ mT / 4 := by
    rw [mul_one_div, div_le_iff₀ hN0]
    linarith
  have h1 := order_risk_local (fun c hc => hhat.map_const c (hIab hc))
    (fun c hc => hstar.map_const c (hIab hc)) hzI hmass hint hlip hcI hcfix (hm c hcI)
    (θ := 1 / N) (by positivity) (by rw [div_le_one hN0]; exact hN) (by linarith)
  rw [hcm'] at h1
  refine le_rpow_third_of_pow_three_le hm0 ?_
  rw [le_div_iff₀ (by positivity)]
  have h2 : (3 * mT / 4) ^ 2 ≤ (mT - η * (1 / N)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h3 : pl * (1 / N) * (3 * mT / 4) ^ 2 * m ^ 3 ≤
      pl * (1 / N) * (mT - η * (1 / N)) ^ 2 * m ^ 3 := by gcongr
  have h4 : m ^ 3 * (9 * pl * mT ^ 2) = 16 * N * (pl * (1 / N) * (3 * mT / 4) ^ 2 * m ^ 3) := by
    field_simp
    ring
  rw [h4]
  have h5 := h3.trans h1
  gcongr

/-- The display after the proof of `thm:order-risk`: for a test law carried by the box, the
upper limit of the test risks is at most `C_I^2 L[\hat Φ, Π_train]^{2/3}`. -/
@[blueprint "lem:lt-order-risk-test"
  (title := /-- Test laws on the box -/)
  (statement := /-- Under the hypotheses of \texttt{thm:order-risk} (in the form stated
  there), if $\Pi_{\mathrm{test}}$ is a probability measure with
  $\Pi_{\mathrm{test}}(\mathcal C)=1$, even for a law supported entirely on nonconstant
  inputs, we obtain
  \[
   \limsup_{J\to\infty}L_J[\widehat\Phi,\Pi_{\mathrm{test}}]
   \le C_I^2 L[\widehat\Phi,\Pi_{\mathrm{train}}]^{\frac{2}{3}}.
  \]
  -/)]
theorem order_risk_test {Ptrain : Measure (ι → ℝ)} [IsFiniteMeasure Ptrain]
    (hstar : OrderScalarMap Φstar Y a b) (hhat : OrderScalarMap Φhat Yhat a b)
    (hY : ∀ c ∈ Icc a b, Y c = c → c = zstar)
    (hlo : a ≤ lo) (hhi : hi ≤ b) (hzI : zstar ∈ Icc lo hi)
    (hpl : 0 < pl) (hmass : ConstantMass Ptrain lo hi pl)
    (hint : Integrable (fun u => rolloutError Φhat Φstar 1 u ^ 2) Ptrain)
    (hfix : ∀ c ∈ Icc a b, Yhat c = c → c ∈ Icc lo hi)
    (hlip : LipschitzOnWith η (fun c => Yhat c - Y c) (Icc lo hi))
    (hmT : 0 < mT) (hm : ∀ c ∈ Icc lo hi, mT * |c - zstar| ≤ |Y c - c|)
    (Ptest : Measure (ι → ℝ)) [IsProbabilityMeasure Ptest]
    (hC : ∀ᵐ u ∂Ptest, u ∈ Icc (fun _ : ι => a) (fun _ => b)) :
    limsup (fun J => risk Φhat Φstar Ptest J) atTop ≤
      orderRiskConst η pl mT ^ 2 * risk Φhat Φstar Ptrain 1 ^ (2 / 3 : ℝ) := by
  /-- By \texttt{thm:order-risk}, $E_J[\widehat\Phi,\mathcal C]\to m$ with
  $0\le m\le C_IL[\widehat\Phi,\Pi_{\mathrm{train}}]^{1/3}$, and
  $\limsup_JL_J[\widehat\Phi,\Pi_{\mathrm{test}}]\le m^2$ by
  \texttt{lem:lt-test-risk-limsup}. -/
  obtain ⟨m, hmG, hT, hmle⟩ :=
    thm_order_risk hstar hhat hY hlo hhi hzI hpl hmass hint hfix hlip hmT hm
  have hm0 : 0 ≤ m := by
    obtain ⟨c, -, hcm⟩ := hmG.1
    exact (show |c - zstar| = m from hcm) ▸ abs_nonneg _
  have hℓ0 : 0 ≤ risk Φhat Φstar Ptrain 1 := integral_nonneg fun u => sq_nonneg _
  have h1 : (risk Φhat Φstar Ptrain 1 ^ (1 / 3 : ℝ)) ^ 2 =
      risk Φhat Φstar Ptrain 1 ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0]
    norm_num
  calc limsup (fun J => risk Φhat Φstar Ptest J) atTop ≤ m ^ 2 :=
        (limsup_risk_le_sq hT hm0 Ptest hC).2
    _ ≤ (orderRiskConst η pl mT * risk Φhat Φstar Ptrain 1 ^ (1 / 3 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hm0 hmle 2
    _ = orderRiskConst η pl mT ^ 2 * risk Φhat Φstar Ptrain 1 ^ (2 / 3 : ℝ) := by
        rw [mul_pow, h1]

/-! ### `prop:several` -/

/-- The deterministic step of `prop:several` at one scale `s`. Suppose that every interval
`z_* + [k s / N, (k + 1) s / N]` (`-2N ≤ k < 2N`) that lies in `I` contains at least
`n p_lower s / (2N)` constant training inputs. Then every fixed point `c ∈ I` of `Yhat` with
`s ≤ |c - z_*| < 2s` satisfies `|c - z_*|^3 ≤ 16 N \hat L_n / (p_lower mT^2)`. -/
@[blueprint "lem:lt-several-scale"
  (title := /-- One scale of the count argument -/)
  (statement := /-- Let $I=[l,h]\ni z_\ast$, $N\ge1$ an integer with $4\eta_I\le Nm_T$,
  $m_T>0$, $p_{\mathrm{lower}}>0$, $n\ge1$ training inputs and $s>0$. Suppose
  $\widehat\Phi(x\mathbf 1)=\widehat Y_T(x)\mathbf 1$ and $\Phi_\ast(x\mathbf 1)=Y_T(x)\mathbf 1$
  for $x\in I$, $\operatorname{Lip}_I(\widehat Y_T-Y_T)\le\eta_I$, and that for every integer
  $-2N\le k<2N$ such that the interval
  $I_k=[z_\ast+ks/N,\,z_\ast+(k+1)s/N]$ lies in $I$, at least $np_{\mathrm{lower}}s/(2N)$
  training inputs are constants with value in $I_k$. Then every $c\in I$ with
  $\widehat Y_T(c)=c$, $m_T|c-z_\ast|\le|Y_T(c)-c|$ and $s\le d_c=|c-z_\ast|<2s$ satisfies
  \[
   d_c^3\le\frac{16N\widehat L_n[\widehat\Phi]}{p_{\mathrm{lower}}m_T^2} .
  \]
  -/)]
theorem several_one_scale {n : ℕ} (hn : 0 < n) (S : Fin n → ι → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (hNη : 4 * (η : ℝ) ≤ N * mT) (hmT : 0 < mT) (hpl : 0 < pl)
    (hΦhat : ∀ c ∈ Icc lo hi, Φhat (fun _ => c) = fun _ => Yhat c)
    (hΦstar : ∀ c ∈ Icc lo hi, Φstar (fun _ => c) = fun _ => Y c)
    (hlip : LipschitzOnWith η (fun c => Yhat c - Y c) (Icc lo hi))
    (hzI : zstar ∈ Icc lo hi) {c : ℝ} (hc : c ∈ Icc lo hi) (hfix : Yhat c = c)
    (hm : mT * |c - zstar| ≤ |Y c - c|)
    {s : ℝ} (hs : 0 < s) (hsd : s ≤ |c - zstar|) (hds : |c - zstar| < 2 * s)
    (hcount : ∀ k : ℤ, -(2 * (N : ℤ)) ≤ k → k < 2 * (N : ℤ) → lo ≤ zstar + k * (s / N) →
      zstar + (k + 1) * (s / N) ≤ hi →
      n * pl * (s / N) / 2 ≤ ∑ i, (constStates ι (Icc (zstar + k * (s / N))
        (zstar + (k + 1) * (s / N)))).indicator (fun _ => (1 : ℝ)) (S i)) :
    |c - zstar| ^ 3 ≤ 16 * N * empRisk Φhat Φstar S / (pl * mT ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set d : ℝ := |c - zstar| with hd
  have hd0 : 0 < d := lt_of_lt_of_le hs hsd
  set δ : ℝ := s / N with hδ
  have hδ0 : 0 < δ := div_pos hs hN0
  have hsδ : s = N * δ := by
    rw [hδ]
    field_simp
  /-- Step 1. Put $\delta=s/N$ and $k_0=\lfloor d_c/\delta\rfloor$. Then
  $k_0\delta\le d_c<(k_0+1)\delta$, and $N\le k_0<2N$ because $s\le d_c<2s$. -/
  set kk : ℕ := ⌊d / δ⌋₊ with hkk
  have hk1 : (kk : ℝ) * δ ≤ d := by
    have := Nat.floor_le (div_nonneg hd0.le hδ0.le)
    rwa [← hkk, le_div_iff₀ hδ0] at this
  have hk2 : d < (kk + 1) * δ := by
    have := Nat.lt_floor_add_one (d / δ)
    rwa [← hkk, div_lt_iff₀ hδ0] at this
  have hkN : N ≤ kk := Nat.le_floor (by rw [le_div_iff₀ hδ0]; linarith)
  have hk2N : kk < 2 * N := by
    have h1 : (kk : ℝ) * δ < 2 * N * δ := by linarith
    have h2 : (kk : ℝ) < 2 * N := lt_of_mul_lt_mul_right h1 hδ0.le
    exact_mod_cast h2
  have hkN' : (N : ℝ) ≤ kk := by exact_mod_cast hkN
  /-- Step 2. Let $I_k=[z_\ast+k\delta,z_\ast+(k+1)\delta]$ be an interval of the grid that
  lies in $I$ and whose points satisfy $|x-c|\le2\delta$. For $x\in I_k$,
  $|\widehat Y_T(x)-Y_T(x)|\ge m_Td_c-2\eta_I\delta\ge m_Td_c/2$
  (\texttt{lem:lt-fixed-gap}), since $2\eta_I\delta\le m_Ts/2\le m_Td_c/2$. The count on
  $I_k$ yields (\texttt{lem:lt-emp-risk-count})
  $\widehat L_n[\widehat\Phi]\ge p_{\mathrm{lower}}m_T^2\delta d_c^2/8
  \ge p_{\mathrm{lower}}m_T^2d_c^3/(16N)$, because $\delta=s/N>d_c/(2N)$. -/
  have key : ∀ k : ℤ, -(2 * (N : ℤ)) ≤ k → k < 2 * (N : ℤ) → lo ≤ zstar + k * δ →
      zstar + (k + 1) * δ ≤ hi →
      (∀ x ∈ Icc (zstar + k * δ) (zstar + (k + 1) * δ), |x - c| ≤ 2 * δ) →
      d ^ 3 ≤ 16 * N * empRisk Φhat Φstar S / (pl * mT ^ 2) := by
    intro k hk1' hk2' hklo hkhi hx
    have hcnt := hcount k hk1' hk2' hklo hkhi
    have hsub : Icc (zstar + k * δ) (zstar + (k + 1) * δ) ⊆ Icc lo hi :=
      Icc_subset_Icc hklo hkhi
    have hε0 : 0 ≤ mT * d / 2 := by positivity
    have hB : ∀ x ∈ Icc (zstar + k * δ) (zstar + (k + 1) * δ),
        mT * d / 2 ≤ |Yhat x - Y x| := by
      intro x hxk
      have h1 := abs_sub_ge_of_fixed hlip hc hfix hm (hsub hxk)
      have h2 : (η : ℝ) * |x - c| ≤ η * (2 * δ) :=
        mul_le_mul_of_nonneg_left (hx x hxk) η.coe_nonneg
      have h3 : (η : ℝ) * (2 * δ) ≤ mT * d / 2 := by
        have h4 : 4 * (η : ℝ) * δ ≤ N * mT * δ := mul_le_mul_of_nonneg_right hNη hδ0.le
        have h5 : mT * s ≤ mT * d := mul_le_mul_of_nonneg_left hsd hmT.le
        rw [hsδ] at h5
        linarith
      rw [← hd] at h1
      linarith
    have h1 := sq_mul_count_le_empRisk S hε0
      (le_rolloutError_one_of_mem_constStates (fun c hc => hΦhat c (hsub hc))
        (fun c hc => hΦstar c (hsub hc)) hB)
    have h2 : (mT * d / 2) ^ 2 * (n * pl * δ / 2) ≤ n * empRisk Φhat Φstar S :=
      le_trans (mul_le_mul_of_nonneg_left hcnt (sq_nonneg _)) h1
    have h3 : mT ^ 2 * d ^ 2 * pl * δ / 8 ≤ empRisk Φhat Φstar S := by
      have h : n * (mT ^ 2 * d ^ 2 * pl * δ / 8) ≤ n * empRisk Φhat Φstar S := by
        calc n * (mT ^ 2 * d ^ 2 * pl * δ / 8) = (mT * d / 2) ^ 2 * (n * pl * δ / 2) := by ring
          _ ≤ n * empRisk Φhat Φstar S := h2
      exact le_of_mul_le_mul_left h hn'
    have h4 : d < 2 * N * δ := by
      rw [hsδ] at hds
      linarith
    rw [le_div_iff₀ (by positivity)]
    have h5 : d * (mT ^ 2 * d ^ 2 * pl) ≤ 2 * N * δ * (mT ^ 2 * d ^ 2 * pl) :=
      mul_le_mul_of_nonneg_right h4.le (by positivity)
    calc d ^ 3 * (pl * mT ^ 2) = d * (mT ^ 2 * d ^ 2 * pl) := by ring
      _ ≤ 2 * N * δ * (mT ^ 2 * d ^ 2 * pl) := h5
      _ = 16 * N * (mT ^ 2 * d ^ 2 * pl * δ / 8) := by ring
      _ ≤ 16 * N * empRisk Φhat Φstar S := by gcongr
  /-- Step 3. On the side of $z_\ast$ containing $c$, the interval of distances
  $[(k_0-1)\delta,k_0\delta]$ from $z_\ast$ lies between $z_\ast$ and $c$, so it lies in
  $I$; it is $I_k$ with $k=k_0-1$ if $c\ge z_\ast$ and $k=-k_0$ if $c\le z_\ast$, and
  $-2N\le k<2N$. Every $x$ there satisfies $|x-c|\le d_c-(k_0-1)\delta<2\delta$. -/
  rcases le_total zstar c with hzc | hcz
  · have hdc : d = c - zstar := by rw [hd, abs_of_nonneg (sub_nonneg.2 hzc)]
    have hkcast : (((kk : ℤ) - 1 : ℤ) : ℝ) = (kk : ℝ) - 1 := by push_cast; ring
    refine key ((kk : ℤ) - 1) (by omega) (by omega) ?_ ?_ ?_
    · rw [hkcast]
      have h1 : 0 ≤ ((kk : ℝ) - 1) * δ := mul_nonneg (by linarith) hδ0.le
      linarith [hzI.1]
    · rw [hkcast]
      linarith [hc.2]
    · intro x hx
      rw [hkcast] at hx
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
  · have hdc : d = zstar - c := by rw [hd, abs_of_nonpos (sub_nonpos.2 hcz)]; ring
    have hkcast : ((-(kk : ℤ) : ℤ) : ℝ) = -(kk : ℝ) := by push_cast; ring
    refine key (-(kk : ℤ)) (by omega) (by omega) ?_ ?_ ?_
    · rw [hkcast]
      linarith [hc.1]
    · rw [hkcast]
      have h1 : 0 ≤ ((kk : ℝ) - 1) * δ := mul_nonneg (by linarith) hδ0.le
      linarith [hzI.2]
    · intro x hx
      rw [hkcast] at hx
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]

/-- `prop:several` of the draft (an empirical bound for several learned fixed points), in
abstract form.

Fix the true map `Φstar` with scalar map `Y`, the training law, the interval
`I = [lo, hi] ∋ z_*`, `p_lower`, `η_I` and `mT > 0` with `mT |c - z_*| ≤ |Y c - c|` on `I`.
Put `N = max {1, ⌈4 η_I / mT⌉}`. For `n ≥ 1` i.i.d. training inputs and `0 < ζ < 1` there is
a measurable event of samples of probability at least `1 - ζ` on which every
order-preserving model `Φhat` with scalar map `Yhat`, all of whose scalar fixed points lie in
`I` and with `Yhat - Y` `η_I`-Lipschitz on `I`, has a limiting worst-case error `m` with
`m ≤ max {(16 N \hat L_n[\hat Φ] / (p_lower mT^2))^{1/3}, 8 N log (8 N / ζ) / (n p_lower)}`,
and `limsup_J L_J[\hat Φ, Π_test] ≤ m^2` for every test law carried by the box. -/
@[blueprint "prop:several"
  (title := /-- An empirical bound for several learned fixed points -/)
  (statement := /-- Fix $I,p_{\rm lower},\eta_I$ as in \texttt{thm:order-risk} before
  sampling, with $\eta_I$ a common upper bound. Set
  \[
   m_T=\inf_{c\in I\setminus\{z_\ast\}}\frac{|Y_T(c)-c|}{|c-z_\ast|}>0,\quad
   N=\max\left\{1,\left\lceil\frac{4\eta_I}{m_T}\right\rceil\right\}.
  \]
  For $n$ i.i.d.\ inputs from $\Pi_{\rm train}$ and $0<\zeta<1$, there is an event of
  probability at least $1-\zeta$ on which every model satisfying \texttt{thm:order-risk}
  obeys
  \[
   \lim_{J\to\infty}E_J[\widehat\Phi,\mathcal C]\le
   \max\left\{
   \left(\frac{16N\widehat L_n[\widehat\Phi]}{p_{\rm lower}m_T^2}\right)^{\frac{1}{3}},
   \frac{8N\log(8N/\zeta)}{np_{\rm lower}}\right\}.
  \]
  For a test law on $\mathcal C$, the square of this bound controls
  $\limsup_{J\to\infty} L_J[\widehat\Phi,\Pi_{\rm test}]$.

  \emph{Formalization.} In the abstract setting of \texttt{thm:order-limit}, with
  $I=[l,h]\subseteq[a,b]$, $z_\ast\in I$, the mass condition for closed subintervals of $I$,
  any $m_T>0$ with $m_T|c-z_\ast|\le|Y_T(c)-c|$ on $I$, and $n\ge1$. The event is a
  measurable set $A$ of samples $(u_{0,1},\dots,u_{0,n})$ with
  $\Pi_{\rm train}^{\otimes n}(A)\ge1-\zeta$ that depends only on the fixed parameters.
  For every sample in $A$ and every pair $(\widehat\Phi,\widehat Y_T)$ such that
  $\widehat\Phi$ preserves order on $\mathcal C$ with the continuous scalar self-map
  $\widehat Y_T$ of $[a,b]$, every fixed point of $\widehat Y_T$ in $[a,b]$ lies in $I$, and
  $\operatorname{Lip}_I(\widehat Y_T-Y_T)\le\eta_I$: the limit
  $m=\lim_JE_J[\widehat\Phi,\mathcal C]=\max\{|c-z_\ast|:\widehat Y_T(c)=c\}$ satisfies the
  displayed bound, and $\limsup_JL_J[\widehat\Phi,\Pi_{\rm test}]\le m^2$ for every
  probability measure $\Pi_{\rm test}$ with $\Pi_{\rm test}(\mathcal C)=1$. The model need not
  be measurable and may depend on the sample in any way (the bound of $E_J$ needs no
  measurability; the test risk $L_J$ is a Bochner integral and is the expectation of the
  squared error when the model and $\Phi_\ast$ are Borel measurable). -/)]
theorem prop_several {n : ℕ} (hn : 0 < n) (Ptrain : Measure (ι → ℝ))
    [IsProbabilityMeasure Ptrain]
    (hstar : OrderScalarMap Φstar Y a b) (hY : ∀ c ∈ Icc a b, Y c = c → c = zstar)
    (hlo : a ≤ lo) (hhi : hi ≤ b) (hzI : zstar ∈ Icc lo hi)
    (hpl : 0 < pl) (hmass : ConstantMass Ptrain lo hi pl)
    (hmT : 0 < mT) (hm : ∀ c ∈ Icc lo hi, mT * |c - zstar| ≤ |Y c - c|)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ A : Set (Fin n → ι → ℝ), MeasurableSet A ∧
      1 - ζ ≤ (Measure.pi fun _ : Fin n => Ptrain).real A ∧
      ∀ S ∈ A, ∀ (Φhat : (ι → ℝ) → (ι → ℝ)) (Yhat : ℝ → ℝ),
        OrderScalarMap Φhat Yhat a b →
        (∀ c ∈ Icc a b, Yhat c = c → c ∈ Icc lo hi) →
        LipschitzOnWith η (fun c => Yhat c - Y c) (Icc lo hi) →
        ∃ m : ℝ, IsGreatest ((fun c => |c - zstar|) '' {c | c ∈ Icc a b ∧ Yhat c = c}) m ∧
          Tendsto (fun J => supRolloutError Φhat Φstar (Icc (fun _ => a) (fun _ => b)) J)
            atTop (𝓝 (ENNReal.ofReal m)) ∧
          m ≤ max ((16 * severalCount η mT * empRisk Φhat Φstar S / (pl * mT ^ 2)) ^
              (1 / 3 : ℝ))
            (8 * severalCount η mT * Real.log (8 * severalCount η mT / ζ) / (n * pl)) ∧
          ∀ Ptest : Measure (ι → ℝ), IsProbabilityMeasure Ptest →
            (∀ᵐ u ∂Ptest, u ∈ Icc (fun _ : ι => a) (fun _ => b)) →
            limsup (fun J => risk Φhat Φstar Ptest J) atTop ≤ m ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : 1 ≤ severalCount η mT := one_le_severalCount _ _
  have hNη : 4 * (η : ℝ) ≤ severalCount η mT * mT := four_mul_le_severalCount_mul hmT
  generalize severalCount η mT = N at hN hNη ⊢
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  /-- Step 1. Write $L=\log(8N/\zeta)>0$ and let $s_0=8NL/(np_{\rm lower})$ be the second
  term in the maximum. For $s_j=2^js_0$, $j\ge0$, divide each interval extending a distance
  $2s_j$ to the left or right of $z_\ast$ into $2N$ intervals of length $s_j/N$: these are
  $I_{j,k}=[z_\ast+ks_j/N,z_\ast+(k+1)s_j/N]$ for the $4N$ integers $-2N\le k<2N$. Retain
  each closed subinterval that lies in $I$. -/
  set L : ℝ := Real.log (8 * N / ζ) with hL
  have h8N : 1 < 8 * N / ζ := by
    rw [lt_div_iff₀ hζ]
    linarith
  have hLpos : 0 < L := Real.log_pos h8N
  set s0 : ℝ := 8 * N * L / (n * pl) with hs0
  have hs0pos : 0 < s0 := by positivity
  set F : Finset ℤ := Finset.Ico (-(2 * (N : ℤ))) (2 * (N : ℤ)) with hF
  set K : ℕ → ℤ → Set (ι → ℝ) := fun j k =>
    constStates ι (Icc (zstar + k * (2 ^ j * s0 / N)) (zstar + (k + 1) * (2 ^ j * s0 / N)))
    with hK
  set R : ℕ → ℤ → Prop := fun j k =>
    lo ≤ zstar + k * (2 ^ j * s0 / N) ∧ zstar + (k + 1) * (2 ^ j * s0 / N) ≤ hi with hR
  /-- Step 2. By \texttt{eq:constant-law}, the mean count of constant training inputs in a
  retained interval is at least $np_{\rm lower}s_j/N=2^j\cdot8L$. -/
  have hKmass : ∀ j k, R j k → pl * (2 ^ j * s0 / N) ≤ Ptrain.real (K j k) := by
    intro j k hRjk
    have hδ0 : (0 : ℝ) < 2 ^ j * s0 / N := by positivity
    have h := hmass (zstar + k * (2 ^ j * s0 / N)) (zstar + (k + 1) * (2 ^ j * s0 / N))
      hRjk.1 (by linarith) hRjk.2
    calc pl * (2 ^ j * s0 / N) = pl * ((zstar + (k + 1) * (2 ^ j * s0 / N)) -
          (zstar + k * (2 ^ j * s0 / N))) := by ring
      _ ≤ Ptrain.real (K j k) := h
  have hmassG : ∀ j, ∀ k ∈ F, R j k → 2 ^ j * (8 * L) ≤ n * Ptrain.real (K j k) := by
    intro j k _ hRjk
    calc (2 : ℝ) ^ j * (8 * L) = n * (pl * (2 ^ j * s0 / N)) := by
          rw [hs0]
          field_simp
      _ ≤ n * Ptrain.real (K j k) := by
          gcongr
          exact hKmass j k hRjk
  /-- Step 3. The binomial lower tail bound at half the mean bounds the probability of a
  count below half the mean by $\exp(-np_{\rm lower}s_j/(8N))=(\zeta/(8N))^{2^j}$. The union
  of the failures over the $4N$ intervals and all $j\ge0$ has probability at most
  $4N\sum_{j\ge0}(\zeta/(8N))^{j+1}\le\zeta$ (\texttt{lem:tm-sample-count-dyadic}). This
  event uses no learned quantity. -/
  have hcard : (F.card : ℝ) = 4 * N := by
    rw [hF, Int.card_Ico]
    have h : (2 * (N : ℤ) - -(2 * (N : ℤ))).toNat = 4 * N := by omega
    rw [h]
    push_cast
    ring
  have hζG : F.card * (Real.exp (-L) / (1 - Real.exp (-L))) ≤ ζ := by
    have hq : Real.exp (-L) = ζ / (8 * N) := by
      rw [hL, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hq1 : ζ / (8 * N) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h1 : 0 < 1 - ζ / (8 * N) := by linarith
    have h2 : 4 * (N : ℝ) * (ζ / (8 * N)) = ζ / 2 := by
      field_simp
      ring
    rw [hcard, hq, ← mul_div_assoc, div_le_iff₀ h1, h2]
    nlinarith
  obtain ⟨A, hAm, hAP, hA⟩ := ProbabilityTheory.exists_event_forall_count_ge_half n Ptrain F K
    (fun j k => measurableSet_constStates_Icc _ _) R hLpos hmassG hζG
  refine ⟨A, hAm, hAP, fun S hS Φhat Yhat hhat hfix hlip => ?_⟩
  /-- Step 4. Fix a sample in the event and a model. By \texttt{eq:order-limit} the limit
  exists and equals $m=|c-z_\ast|$ for a scalar fixed point $c$, which lies in $I$; the
  claim on test laws is \texttt{lem:lt-test-risk-limsup}. If $m<s_0$, the second term in the
  maximum covers it. -/
  have hIab : Icc lo hi ⊆ Icc a b := Icc_subset_Icc hlo hhi
  obtain ⟨m, hmG, hT⟩ := eq_order_limit hstar hhat (hIab hzI) hY
  obtain ⟨c, ⟨hcab, hcfix⟩, hcm⟩ := hmG.1
  have hcm' : |c - zstar| = m := hcm
  have hm0 : 0 ≤ m := hcm' ▸ abs_nonneg _
  have hcI : c ∈ Icc lo hi := hfix c hcab hcfix
  refine ⟨m, hmG, hT, ?_, fun Ptest _ hC => (limsup_risk_le_sq hT hm0 Ptest hC).2⟩
  rcases lt_or_ge m s0 with hlt | hge
  · exact le_max_of_le_right hlt.le
  · /-- Step 5. If $d_c=m\ge s_0$, choose $j$ with $s_j\le d_c<2s_j$. On the event, every
    retained interval at scale $j$ contains at least $np_{\rm lower}s_j/(2N)$ constant
    training inputs, and \texttt{lem:lt-several-scale} gives
    $d_c^3\le16N\widehat L_n[\widehat\Phi]/(p_{\rm lower}m_T^2)$. -/
    refine le_max_of_le_left (le_rpow_third_of_pow_three_le hm0 ?_)
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := m / s0) (y := 2)
      (by rw [le_div_iff₀ hs0pos]; linarith) one_lt_two
    have hs1 : 2 ^ j * s0 ≤ m := by rwa [le_div_iff₀ hs0pos] at hj1
    have hs2 : m < 2 * (2 ^ j * s0) := by
      rw [div_lt_iff₀ hs0pos, pow_succ] at hj2
      linarith
    rw [← hcm'] at hs1 hs2 ⊢
    refine several_one_scale hn S hN hNη hmT hpl (fun c hc => hhat.map_const c (hIab hc))
      (fun c hc => hstar.map_const c (hIab hc)) hlip hzI hcI hcfix (hm c hcI)
      (s := 2 ^ j * s0) (by positivity) hs1 hs2 ?_
    intro k hk1 hk2 hklo hkhi
    have hcnt := hA S hS j k (Finset.mem_Ico.2 ⟨hk1, hk2⟩) ⟨hklo, hkhi⟩
    have hKm := hKmass j k ⟨hklo, hkhi⟩
    calc n * pl * (2 ^ j * s0 / N) / 2 = n * (pl * (2 ^ j * s0 / N)) / 2 := by ring
      _ ≤ n * Ptrain.real (K j k) / 2 := by gcongr
      _ ≤ _ := hcnt

end Order

end LongTime
