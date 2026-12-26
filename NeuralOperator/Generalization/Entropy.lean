import NeuralOperator.Setting.Entropy
import NeuralOperator.Picard.Covering
import FoML.Generalization.Dudley

/-!
# The entropy-integral form of the Rademacher terms (paragraph "A more explicit form")

Theorem module for the paragraph "A more explicit form" of Section 5 of the paper: the
Rademacher terms of Theorem 5.1 are bounded by Dudley entropy integrals, with explicit
constants.

## Statements

* `empRademacher_le_entropyIntegral` (Dudley's bound for the trajectory-normalized block
  Rademacher complexity): if `|b| ≤ M` on the sample and `log N(𝓑, d_{S,2}, ε) ≤ H(ε)` for
  `ε > 0`, then `R̂_S(𝓑) ≤ (12 / √n) ∫_0^{2M} √(H(ε)) dε`.
  `empRademacher_le_entropyIntegral_of_le` is the same bound with any upper limit `D ≥ M / 2`
  (the proof only integrates up to `M / 2`).
* `empRademacher_b_le_entropyIntegral` (display after "the full-information Rademacher term
  satisfies"): `R̂^{Ω_eq} ≤ (12 / √n) 𝓘_Ω` with
  `𝓘_Ω = ∫_0^{2M} √(H_Ω((1 - δ) ε)) dε = P.entropyIntegral H 1`, for every depth `ℓ` and every
  sample. The universal constant `c` of the paper is `1`.
* `empRademacher_bObs_le_entropyIntegral`: the finite-observation analogue
  `R̂_m^{Ω_eq} ≤ (12 / √n) 𝓘_{Ω,m}`, with the product distance and the entropy integral of
  `NeuralOperator.Setting.Entropy`.

Auxiliary statements: `empRademacherPt_eq_foml` (the pointwise block Rademacher complexity is
the one-sided empirical Rademacher complexity of the library FoML for the `n q` points taken as
one sample), `foml_coveringNumber_le` (FoML's open-ball covering number at radius `x` is at most
the closed-ball covering number `N(𝓑, d_{S,2}, ε')` for `ε' < x`), `empCoveringNumber_ne_top`
(a class that is bounded on the sample has finite empirical covering numbers),
`empRademacherPt_le_add` (Dudley's bound before the limit), `empRademacher_le_of_coveringNumber_le`
(transfer of the bound along a covering-number reduction),
`edist_bObs_le_obsParamEDist`, `empCoveringNumber_bObs_le` (Lipschitz dependence of the
finite-observation class on `(ω, E)` and the resulting covering-number reduction),
`separableSpace_of_coveringNumber_ne_top`, `PicardSystem.separableSpace_param`,
`PicardSystem.separableSpace_param_of_obs`,
`PicardSystem.isUniformlySeparable_of_obsParamCoveringNumber_ne_top` (finite covering numbers
imply the separability hypotheses of Theorem 5.1; for the reconstruction class when `C_S > 0`).

## Deviations from the paper

* **Explicit constants.** `≲` is `≤` with the constant `12` of Dudley's entropy integral (as
  proved in FoML), and `c = 1` in `𝓘_Ω`.
* **No discretization error.** FoML's bound is `4ε + (12 / √N) ∫_ε^{c/2} √(log N^{open}(x)) dx`
  for one sample of size `N = n q`, with open balls. The mismatch between open and closed
  balls costs a factor `1 + t` in the scale, and the bound of this file follows by `t → 0`,
  `ε → 0`; no monotonicity of the entropy bound `H` is needed.
* **Hypotheses added.** (1) The integrand `ε ↦ √(H(ε))` of the entropy integral is
  interval-integrable (otherwise the integral is `0` in Lean and the statement is false).
  (2) In the two statements for the Picard classes, every covering number of the parameter
  space at a positive radius is finite: an infinite covering number has entropy `log 0 = 0` in
  Lean. For the empirical covering numbers of a bounded class this is automatic
  (`empCoveringNumber_ne_top`).
* **Hypotheses removed.** `n, q ≥ 1` and nonemptiness of the class are not needed (the
  degenerate cases are trivial), only `M ≥ 0`; the class has to be bounded on the sample only.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace NeuralOperator

/-! ### The block sample as one sample of size `n q` -/

section Flat

variable {V Z ι : Type*} {n q : ℕ}

/-- The `n q` points `(a_i, z_{i,j})` of a block sample as one sample of size `n q`. -/
def flatSample (S : BlockSample n q V Z) : Fin (n * q) → V × Z :=
  fun k => ((S (finProdFinEquiv.symm k).1).1,
    (S (finProdFinEquiv.symm k).1).2 (finProdFinEquiv.symm k).2)

/-- A class of functions of `(a, z)` as a class of functions on the product. -/
def flatClass (b : ι → V → Z → ℝ) : ι → V × Z → ℝ :=
  fun i x => b i x.1 x.2

/-- A sum over the `n q` flattened indices is the double sum over blocks and queries. -/
theorem sum_flat (g : Fin n × Fin q → ℝ) :
    ∑ k : Fin (n * q), g (finProdFinEquiv.symm k) = ∑ i : Fin n, ∑ j : Fin q, g (i, j) := by
  rw [Equiv.sum_comp finProdFinEquiv.symm g, Fintype.sum_prod_type]

/-- The bijection between Booleans and FoML's signs `{-1, 1} ⊂ ℤ`: `true ↦ 1`,
`false ↦ -1`. -/
def signOfBool : Bool ≃ ({-1, 1} : Finset ℤ) where
  toFun s := if s then ⟨1, by simp⟩ else ⟨-1, by simp⟩
  invFun x := decide (x.val = 1)
  left_inv s := by cases s <;> simp
  right_inv x := by
    obtain ⟨x, hx⟩ := x
    simp only [Int.reduceNeg, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp

theorem coe_signOfBool (s : Bool) : ((signOfBool s : ℤ) : ℝ) = boolSign s := by
  cases s <;> simp [signOfBool]

/-- The bijection between the block sign patterns `σ_{i,j}` and FoML's sign patterns of
length `n q`. -/
def blockSignsEquiv (n q : ℕ) : (Fin n → Fin q → Bool) ≃ Signs (n * q) :=
  (Equiv.curry (Fin n) (Fin q) Bool).symm.trans (Equiv.arrowCongr finProdFinEquiv signOfBool)

theorem coe_blockSignsEquiv (σ : Fin n → Fin q → Bool) (k : Fin (n * q)) :
    ((blockSignsEquiv n q σ k : ℤ) : ℝ) =
      boolSign (σ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) :=
  coe_signOfBool _

/-- The pointwise block Rademacher complexity is FoML's one-sided empirical Rademacher
complexity of the `n q` points `(a_i, z_{i,j})` taken as one sample. -/
@[blueprint "lem:no-rademacher-flat"
  (title := /-- The block Rademacher complexity as a Rademacher complexity of $nq$ points -/)
  (statement := /-- For a class $\mathcal B$ and a block sample
    $\mathcal S=\{(a_i,\{z_{i,j}\}_{j=1}^q)\}_{i=1}^n$, the pointwise empirical Rademacher
    complexity $\widehat{\mathfrak R}^{\rm pt}_{\mathcal S}(\mathcal B)$ is the (one-sided)
    empirical Rademacher complexity of $\mathcal B$, as a class of functions on
    $\mathcal X\times Q_T$, on the sample of the $nq$ points $(a_i,z_{i,j})$:
    \[
      \widehat{\mathfrak R}^{\rm pt}_{\mathcal S}(\mathcal B)
      =\mathbb E_\sigma\Bigl[\sup_{b\in\mathcal B}\frac1{nq}\sum_{k=1}^{nq}\sigma_k b(x_k)\Bigr].
    \]

    \emph{Formalization.} The right-hand side is the definition of the library FoML (signs in
    $\{-1,1\}\subset\mathbb Z$, sample indexed by $\{1,\dots,nq\}$). -/)]
theorem empRademacherPt_eq_foml (b : ι → V → Z → ℝ) (S : BlockSample n q V Z) :
    empRademacherPt b S =
      empiricalRademacherComplexity_without_abs (n * q) (flatClass b) (flatSample S) := by
  /-- Reindex the $nq$ pairs $(i,j)$ by $\{1,\dots,nq\}$ and identify the sign patterns
  $(\sigma_{i,j})$ with the sign vectors of length $nq$; both sides are averages over
  $2^{nq}$ sign patterns of the same suprema. -/
  unfold empRademacherPt empiricalRademacherComplexity_without_abs
  rw [Signs.card, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  refine Fintype.sum_equiv (blockSignsEquiv n q) _ _ fun σ => ?_
  congr 1
  funext i
  unfold rademacherSum
  rw [Nat.cast_mul]
  congr 1
  rw [← sum_flat (fun p => boolSign (σ p.1 p.2) * b i (S p.1).1 ((S p.1).2 p.2))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coe_blockSignsEquiv]
  rfl

/-- The pointwise block Rademacher complexity of a class bounded by `M ≥ 0` on the sample is
at most `M` (also for an empty class, and for `n q = 0`). -/
theorem empRademacherPt_le (b : ι → V → Z → ℝ) (S : BlockSample n q V Z) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ k i j, |b k (S i).1 ((S i).2 j)| ≤ M) : empRademacherPt b S ≤ M := by
  have hcard : (Fintype.card (Fin n → Fin q → Bool) : ℝ) = 2 ^ (n * q) := by
    rw [Fintype.card_congr (blockSignsEquiv n q), Signs.card]
    norm_num
  have hpos : (0 : ℝ) < 2 ^ (n * q) := by positivity
  unfold empRademacherPt
  rw [inv_mul_le_iff₀ hpos]
  calc ∑ σ : Fin n → Fin q → Bool, ⨆ i : ι, rademacherSum σ (b i) S
      ≤ ∑ _σ : Fin n → Fin q → Bool, M :=
        Finset.sum_le_sum fun σ _ => Real.iSup_le
          (fun i => (le_abs_self _).trans (abs_rademacherSum_le σ S hM (hb i))) hM
    _ = 2 ^ (n * q) * M := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]

/-! ### The empirical metric and the covering numbers of FoML -/

/-- The distance of FoML's empirical function space of the flattened sample is the empirical
metric `d_{S,2}` of the block sample. -/
theorem dist_empiricalFunctionSpace (b : ι → V → Z → ℝ) (S : BlockSample n q V Z)
    (f g : EmpiricalFunctionSpace (flatClass b) (flatSample S)) :
    dist f g = dist (sampleVec S (b f.index)) (sampleVec S (b g.index)) := by
  rw [dist_sampleVec]
  change Real.sqrt ((1 / ((n * q : ℕ) : ℝ)) * ∑ k : Fin (n * q),
    (flatClass b f.index (flatSample S k) - flatClass b g.index (flatSample S k)) ^ 2) = _
  unfold empDist
  rw [Nat.cast_mul, one_div, ← sum_flat (fun p =>
    (b f.index (S p.1).1 ((S p.1).2 p.2) - b g.index (S p.1).1 ((S p.1).2 p.2)) ^ 2)]
  rfl

/-- The image of a class that is bounded on the sample is a bounded subset of the Euclidean
space `ℝ^{n × q}`, hence totally bounded. -/
theorem totallyBounded_empImage (b : ι → V → Z → ℝ) (S : BlockSample n q V Z) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ k i j, |b k (S i).1 ((S i).2 j)| ≤ M) :
    TotallyBounded (empImage b S) := by
  refine (isCompact_closedBall (sampleVec S (fun _ _ => (0 : ℝ))) M).totallyBounded.subset ?_
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_sampleVec]
  exact empDist_le_of_forall_abs_sub_le S hM fun i j => by simpa using hb k i j

/-- The empirical covering numbers of a class that is bounded on the sample are finite. -/
@[blueprint "lem:no-emp-covering-finite"
  (title := /-- Finiteness of the empirical covering numbers -/)
  (statement := /-- If $|b(a_i,z_{i,j})|\le M$ for all $b\in\mathcal B$ and all sample points,
    then $N(\mathcal B,d_{\mathcal S,2},\varepsilon)<\infty$ for every $\varepsilon>0$. -/)]
theorem empCoveringNumber_ne_top (b : ι → V → Z → ℝ) (S : BlockSample n q V Z) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ k i j, |b k (S i).1 ((S i).2 j)| ≤ M) {ε : ℝ≥0} (hε : 0 < ε) :
    empCoveringNumber b S ε ≠ ⊤ := by
  /-- The vectors $((nq)^{-1/2}b(a_i,z_{i,j}))_{i,j}$ lie in the closed ball of radius $M$ of
  $\mathbb R^{n\times q}$, which is compact; a totally bounded set has a finite internal
  $\varepsilon$-net. -/
  obtain ⟨C, hCs, hCfin, hC⟩ :=
    Metric.exists_finite_isCover_of_totallyBounded hε.ne' (totallyBounded_empImage b S hM hb)
  exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.2 hCfin) (hC.coveringNumber_le_encard hCs)

/-- FoML's empirical function space of a class that is bounded on the sample is totally
bounded. -/
theorem totallyBounded_empiricalFunctionSpace (b : ι → V → Z → ℝ) (S : BlockSample n q V Z)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ k i j, |b k (S i).1 ((S i).2 j)| ≤ M) :
    TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace (flatClass b) (flatSample S))) := by
  have hiso : Isometry fun f : EmpiricalFunctionSpace (flatClass b) (flatSample S) =>
      sampleVec S (b f.index) :=
    Isometry.of_dist_eq fun f g => (dist_empiricalFunctionSpace b S f g).symm
  have h := totallyBounded_preimage hiso.isUniformInducing (totallyBounded_empImage b S hM hb)
  refine h.subset fun f _ => ?_
  exact Set.mem_range_self f.index

/-- FoML's covering number (open balls) at radius `x` is at most the empirical covering number
(closed balls, centers in the class) at any radius `ε' < x`. -/
@[blueprint "lem:no-covering-open-closed"
  (title := /-- Open-ball and closed-ball covering numbers -/)
  (statement := /-- Let $N^{\circ}(\mathcal B,d_{\mathcal S,2},x)$ be the smallest number of
    open $d_{\mathcal S,2}$-balls of radius $x$ with centers in $\mathcal B$ that cover
    $\mathcal B$ (the covering number of the library FoML, for the $nq$ sample points). For
    $0\le\varepsilon'<x$,
    $N^{\circ}(\mathcal B,d_{\mathcal S,2},x)\le N(\mathcal B,d_{\mathcal S,2},\varepsilon')$. -/)]
theorem foml_coveringNumber_le [Nonempty ι] (b : ι → V → Z → ℝ) (S : BlockSample n q V Z)
    (hTB : TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace (flatClass b) (flatSample S))))
    {x : ℝ} {ε' : ℝ≥0} (h : (ε' : ℝ) < x) :
    ((_root_.coveringNumber hTB x : ℕ) : ℕ∞) ≤ empCoveringNumber b S ε' := by
  /-- Let $C$ be a finite internal closed $\varepsilon'$-net of the image of the class in
  $\mathbb R^{n\times q}$ (an infinite one gives nothing to prove). Choose for every point of
  $C$ a member of the class with these values on the sample. Since the map
  $b\mapsto((nq)^{-1/2}b(a_i,z_{i,j}))_{i,j}$ is an isometry for $d_{\mathcal S,2}$ and a
  closed $\varepsilon'$-ball is contained in the open $x$-ball with the same center, the
  chosen functions are the centers of an open $x$-cover with at most $|C|$ elements. -/
  classical
  have hx : 0 < x := ε'.coe_nonneg.trans_lt h
  refine le_iInf fun C => le_iInf fun hCs => le_iInf fun hC => ?_
  by_cases hfin : C.Finite
  swap
  · rw [Set.Infinite.encard_eq hfin]
    exact le_top
  have hpre : ∀ c ∈ C, ∃ i, sampleVec S (b i) = c := fun c hc => hCs hc
  choose! g hg using hpre
  let t : Finset (EmpiricalFunctionSpace (flatClass b) (flatSample S)) :=
    hfin.toFinset.image fun c => ⟨g c⟩
  have ht : (Set.univ : Set (EmpiricalFunctionSpace (flatClass b) (flatSample S))) ⊆
      ⋃ y ∈ t, Metric.ball y x := by
    intro f _
    have hf := Metric.isCover_iff_subset_iUnion_closedBall.1 hC (Set.mem_range_self f.index)
    simp only [Set.mem_iUnion, exists_prop, Metric.mem_closedBall] at hf
    obtain ⟨c, hcC, hfc⟩ := hf
    refine Set.mem_iUnion₂.2 ⟨⟨g c⟩, Finset.mem_image.2 ⟨c, hfin.mem_toFinset.2 hcC, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_empiricalFunctionSpace, hg c hcC]
    exact hfc.trans_lt h
  have h1 := _root_.coveringNumber_le_card_of_cover hTB hx t ht
  calc ((_root_.coveringNumber hTB x : ℕ) : ℕ∞) ≤ (t.card : ℕ∞) := by exact_mod_cast h1
    _ ≤ (hfin.toFinset.card : ℕ∞) := by exact_mod_cast Finset.card_image_le
    _ = C.encard := (hfin.encard_eq_coe_toFinset_card).symm

/-! ### Dudley's entropy integral for the block Rademacher complexity -/

theorem entropyIntegral_nonneg (H : ℝ → ℝ) {D : ℝ} (hD : 0 ≤ D) : 0 ≤ entropyIntegral H D :=
  intervalIntegral.integral_nonneg hD fun _ _ => Real.sqrt_nonneg _

/-- Monotonicity of `log N` for covering numbers converted to real numbers: if `a ≤ b < ∞` in
`ℕ∞`, then `log a ≤ log b` (also for `a = 0`, where `log 0 = 0`). -/
theorem log_toNat_le_log_toNat {a b : ℕ∞} (h : a ≤ b) (hb : b ≠ ⊤) :
    Real.log (a.toNat : ℝ) ≤ Real.log (b.toNat : ℝ) := by
  have hnat : a.toNat ≤ b.toNat := ENat.toNat_le_toNat h hb
  rcases Nat.eq_zero_or_pos a.toNat with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hnat)

/-- Dudley's bound before the limit: for `0 < t < M / 2`,
`R̂^pt_S(𝓑) ≤ 4 t + (12 / √(n q)) (1 + t) ∫_0^D √(H(ε)) dε`. -/
@[blueprint "lem:no-dudley-pre"
  (title := /-- Dudley's bound with a discretization error -/)
  (statement := /-- Let $\mathcal B$ be a nonempty class with $|b(a_i,z_{i,j})|\le M$ on the
    sample, $M>0$, $n,q\ge1$, $D\ge M/2$, and let $\mathcal H$ satisfy
    $\log N(\mathcal B,d_{\mathcal S,2},\varepsilon)\le\mathcal H(\varepsilon)$ for
    $0<\varepsilon\le D$, with $\sqrt{\mathcal H}$ integrable on $[0,D]$. Then for
    $0<t<M/2$,
    \[
      \widehat{\mathfrak R}^{\rm pt}_{\mathcal S}(\mathcal B)
      \le 4t+\frac{12}{\sqrt{nq}}(1+t)\int_0^{D}\sqrt{\mathcal H(\varepsilon)}\,d\varepsilon .
    \] -/)]
theorem empRademacherPt_le_add [Nonempty ι] (b : ι → V → Z → ℝ) (S : BlockSample n q V Z)
    (hn : 0 < n) (hq : 0 < q) {M : ℝ} (hM : 0 < M)
    (hb : ∀ k i j, |b k (S i).1 ((S i).2 j)| ≤ M) {H : ℝ → ℝ} {D : ℝ} (hD : M / 2 ≤ D)
    (hH : ∀ ε, 0 < ε → ε ≤ D → empEntropy b S ε ≤ H ε)
    (hint : IntervalIntegrable (fun ε => √(H ε)) volume 0 D)
    {t : ℝ} (ht : 0 < t) (htM : t < M / 2) :
    empRademacherPt b S ≤
      4 * t + 12 / √((n * q : ℕ) : ℝ) * ((1 + t) * entropyIntegral H D) := by
  /-- Step 1 (Dudley's entropy integral, from FoML). The $nq$ points $(a_i,z_{i,j})$ are one
  sample of size $N=nq$ (Lemma \ref{lem:no-rademacher-flat}), the class is totally bounded
  for $d_{\mathcal S,2}$ and has empirical $L^2$ norms $\le M$. Dudley's bound with
  discretization level $t$ gives
  $\widehat{\mathfrak R}^{\rm pt}_{\mathcal S}(\mathcal B)
    \le 4t+\frac{12}{\sqrt N}\int_t^{M/2}\sqrt{\log N^{\circ}(\mathcal B,d_{\mathcal S,2},x)}\,dx$
  with open-ball covering numbers. -/
  have hNq : 0 < n * q := Nat.mul_pos hn hq
  have hTB := totallyBounded_empiricalFunctionSpace b S hM.le hb
  have hNorm : ∀ h : ι, empiricalNorm (flatSample S) (flatClass b h) ≤ M := fun h =>
    empiricalNorm_le_of_abs_le hNq (flatSample S) (flatClass b h) hM.le fun k => hb h _ _
  have hdudley := dudley_entropy_integral_bound (F := flatClass b) (S := flatSample S)
    ht hTB hNq hNorm htM
  rw [← empRademacherPt_eq_foml] at hdudley
  set θ : ℝ := (1 + t)⁻¹ with hθdef
  have h1t : 0 < 1 + t := by linarith
  have hθ : 0 < θ := inv_pos.2 h1t
  have hθ1 : θ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hθinv : θ⁻¹ = 1 + t := inv_inv _
  have htle : t ≤ M / 2 := htM.le
  have hsub : Set.uIcc (θ * t) (θ * (M / 2)) ⊆ Set.uIcc 0 D := by
    rw [Set.uIcc_of_le (by gcongr), Set.uIcc_of_le (by linarith)]
    refine Set.Icc_subset_Icc (by positivity) ?_
    calc θ * (M / 2) ≤ 1 * (M / 2) := by gcongr
      _ ≤ D := by linarith
  have hint' : IntervalIntegrable (fun x => √(H (θ * x))) volume t (M / 2) := by
    have := (hint.mono_set hsub).comp_mul_left (c := θ)
    simpa [mul_div_cancel_left₀ _ hθ.ne'] using this
  /-- Step 2 (open and closed balls). Put $\theta:=1/(1+t)<1$. For $x\in[t,M/2]$, by
  Lemma \ref{lem:no-covering-open-closed} and the finiteness of the empirical covering
  numbers,
  $\log N^{\circ}(\mathcal B,d_{\mathcal S,2},x)
    \le\log N(\mathcal B,d_{\mathcal S,2},\theta x)\le\mathcal H(\theta x)$. -/
  have hpt : ∀ x ∈ Set.Icc t (M / 2),
      √(Real.log (_root_.coveringNumber hTB x)) ≤ √(H (θ * x)) := by
    intro x hx
    have hxpos : 0 < x := ht.trans_le hx.1
    have hθx : 0 < θ * x := mul_pos hθ hxpos
    have hlt : ((θ * x).toNNReal : ℝ) < x := by
      rw [Real.coe_toNNReal _ hθx.le]
      calc θ * x < 1 * x := by gcongr
        _ = x := one_mul x
    have hle := foml_coveringNumber_le b S hTB hlt
    have hfin := empCoveringNumber_ne_top b S hM.le hb (Real.toNNReal_pos.2 hθx)
    have hlog := log_toNat_le_log_toNat hle hfin
    rw [ENat.toNat_natCast] at hlog
    refine Real.sqrt_le_sqrt (hlog.trans (hH (θ * x) hθx ?_))
    calc θ * x ≤ 1 * (M / 2) := by gcongr; exact hx.2
      _ ≤ D := by linarith
  have hmono : (∫ x in t..(M / 2), √(Real.log (_root_.coveringNumber hTB x))) ≤
      ∫ x in t..(M / 2), √(H (θ * x)) := by
    by_cases hi : IntervalIntegrable (fun x => √(Real.log (_root_.coveringNumber hTB x)))
        volume t (M / 2)
    · exact intervalIntegral.integral_mono_on htle hi hint' hpt
    · rw [intervalIntegral.integral_undef hi]
      exact intervalIntegral.integral_nonneg htle fun _ _ => Real.sqrt_nonneg _
  /-- Step 3 (change of variables). Since the integrand is nonnegative and
  $[\theta t,\theta M/2]\subset[0,D]$,
  $\int_t^{M/2}\sqrt{\mathcal H(\theta x)}\,dx
    =\theta^{-1}\int_{\theta t}^{\theta M/2}\sqrt{\mathcal H(u)}\,du
    \le(1+t)\int_0^{D}\sqrt{\mathcal H(u)}\,du$. -/
  have hscale : (∫ x in t..(M / 2), √(H (θ * x))) ≤ (1 + t) * entropyIntegral H D := by
    rw [intervalIntegral.integral_comp_mul_left (fun u => √(H u)) hθ.ne', hθinv, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ h1t.le
    refine intervalIntegral.integral_mono_interval (by positivity) (by gcongr) ?_
      (Filter.Eventually.of_forall fun u => Real.sqrt_nonneg _) hint
    calc θ * (M / 2) ≤ 1 * (M / 2) := by gcongr
      _ ≤ D := by linarith
  refine hdudley.trans ?_
  have hc : 0 ≤ 12 / √((n * q : ℕ) : ℝ) := by positivity
  gcongr
  exact hmono.trans hscale

/-- **Dudley's entropy integral for the trajectory-normalized block Rademacher complexity**,
with an arbitrary upper limit `D ≥ M / 2`:
`R̂_S(𝓑) ≤ (12 / √n) ∫_0^D √(H(ε)) dε`. -/
@[blueprint "lem:no-dudley"
  (title := /-- Dudley's entropy integral for the block Rademacher complexity -/)
  (statement := /-- Dudley's entropy integral gives
    $\widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal B)\lesssim
      n^{-1/2}\int_0^{2M}\sqrt{\log N(\mathcal B,d_{\mathcal S,2},\varepsilon)}\,d\varepsilon$.

    \emph{Formalization.} Let $M\ge0$, let $|b(a_i,z_{i,j})|\le M$ for all $b\in\mathcal B$ and
    all sample points, let $D\ge M/2$, and let $\mathcal H$ satisfy
    $\log N(\mathcal B,d_{\mathcal S,2},\varepsilon)\le\mathcal H(\varepsilon)$ for
    $0<\varepsilon\le D$, with $\varepsilon\mapsto\sqrt{\mathcal H(\varepsilon)}$ integrable on
    $[0,D]$. Then
    \[
      \widehat{\mathfrak R}_{\mathcal S}(\mathcal B)
      \le\frac{12}{\sqrt n}\int_0^{D}\sqrt{\mathcal H(\varepsilon)}\,d\varepsilon .
    \]
    The constant is $12$, there is no discretization error, the class may be empty and
    $n$, $q$ may be $0$; no monotonicity of $\mathcal H$ is assumed. The upper limit $M/2$
    suffices. -/)]
theorem empRademacher_le_entropyIntegral_of_le (b : ι → V → Z → ℝ) (S : BlockSample n q V Z)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ k i j, |b k (S i).1 ((S i).2 j)| ≤ M) {H : ℝ → ℝ} {D : ℝ}
    (hD : M / 2 ≤ D)
    (hH : ∀ ε, 0 < ε → ε ≤ D → empEntropy b S ε ≤ H ε)
    (hint : IntervalIntegrable (fun ε => √(H ε)) volume 0 D) :
    empRademacher b S ≤ 12 / √(n : ℝ) * entropyIntegral H D := by
  have hD0 : 0 ≤ D := le_trans (by positivity) hD
  have hI : 0 ≤ entropyIntegral H D := entropyIntegral_nonneg H hD0
  have hRHS : 0 ≤ 12 / √(n : ℝ) * entropyIntegral H D := by positivity
  have hq0 : 0 ≤ √(q : ℝ) := Real.sqrt_nonneg _
  /-- Step 1 (degenerate cases). If the class is empty, or $n=0$, or $q=0$, or $M=0$, the
  class is bounded by $0$ on the sample, so
  $\widehat{\mathfrak R}_{\mathcal S}(\mathcal B)\le0$, and the right-hand side is
  nonnegative. -/
  have hdeg : (∀ k i j, |b k (S i).1 ((S i).2 j)| ≤ 0) → empRademacher b S ≤
      12 / √(n : ℝ) * entropyIntegral H D := fun h0 =>
    (mul_nonpos_of_nonneg_of_nonpos hq0 (empRademacherPt_le b S le_rfl h0)).trans hRHS
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact hdeg fun k => isEmptyElim k
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hdeg fun k i => i.elim0
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact hdeg fun k i j => j.elim0
  rcases hM.eq_or_lt with rfl | hMpos
  · exact hdeg hb
  /-- Step 2 (limit). Let $I:=\int_0^{D}\sqrt{\mathcal H}$ and $c:=12/\sqrt{nq}$. By
  Lemma \ref{lem:no-dudley-pre},
  $\widehat{\mathfrak R}^{\rm pt}_{\mathcal S}(\mathcal B)\le cI+(4+cI)t$ for every
  $0<t<M/2$; let $t\to0$. -/
  set c : ℝ := 12 / √((n * q : ℕ) : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : empRademacherPt b S ≤ c * entropyIntegral H D := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hK : 0 < 4 + c * entropyIntegral H D := by positivity
    set t : ℝ := min (M / 4) (η / (4 + c * entropyIntegral H D)) with ht
    have htpos : 0 < t := lt_min (by positivity) (by positivity)
    have htM : t < M / 2 := (min_le_left _ _).trans_lt (by linarith)
    have htη : (4 + c * entropyIntegral H D) * t ≤ η := by
      calc (4 + c * entropyIntegral H D) * t
          ≤ (4 + c * entropyIntegral H D) * (η / (4 + c * entropyIntegral H D)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
        _ = η := mul_div_cancel₀ _ hK.ne'
    have h := empRademacherPt_le_add b S hn hq hMpos hb hD hH hint htpos htM
    calc empRademacherPt b S ≤ 4 * t + c * ((1 + t) * entropyIntegral H D) := h
      _ = c * entropyIntegral H D + (4 + c * entropyIntegral H D) * t := by ring
      _ ≤ c * entropyIntegral H D + η := by linarith
  /-- Step 3 (normalization). Multiply by $\sqrt q$:
  $\widehat{\mathfrak R}_{\mathcal S}(\mathcal B)
    =\sqrt q\,\widehat{\mathfrak R}^{\rm pt}_{\mathcal S}(\mathcal B)
    \le\sqrt q\cdot\frac{12}{\sqrt{nq}}I=\frac{12}{\sqrt n}I$. -/
  have hsq : √(q : ℝ) * c = 12 / √(n : ℝ) := by
    have hqpos : 0 < √(q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hq)
    have hnpos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [hc, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg n)]
    field_simp
  calc empRademacher b S = √(q : ℝ) * empRademacherPt b S := rfl
    _ ≤ √(q : ℝ) * (c * entropyIntegral H D) := mul_le_mul_of_nonneg_left hpt hq0
    _ = 12 / √(n : ℝ) * entropyIntegral H D := by rw [← mul_assoc, hsq]

/-- **Dudley's entropy integral for the trajectory-normalized block Rademacher complexity**:
`R̂_S(𝓑) ≤ (12 / √n) ∫_0^{2M} √(H(ε)) dε` for a class bounded by `M` on the sample and an
entropy bound `H` of the class in the empirical metric. -/
@[blueprint "lem:no-dudley"
  (statement := /-- The form of the paper, with the upper limit $2M$: if
    $|b(a_i,z_{i,j})|\le M$ on the sample, $M\ge0$,
    $\log N(\mathcal B,d_{\mathcal S,2},\varepsilon)\le\mathcal H(\varepsilon)$ for
    $\varepsilon>0$, and $\sqrt{\mathcal H}$ is integrable on $[0,2M]$, then
    \[
      \widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal B)
      \le\frac{12}{\sqrt n}\int_0^{2M}\sqrt{\mathcal H(\varepsilon)}\,d\varepsilon .
    \] -/)]
theorem empRademacher_le_entropyIntegral (b : ι → V → Z → ℝ) (S : BlockSample n q V Z) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ k i j, |b k (S i).1 ((S i).2 j)| ≤ M) {H : ℝ → ℝ}
    (hH : ∀ ε, 0 < ε → empEntropy b S ε ≤ H ε)
    (hint : IntervalIntegrable (fun ε => √(H ε)) volume 0 (2 * M)) :
    empRademacher b S ≤ 12 / √(n : ℝ) * entropyIntegral H (2 * M) := by
  /-- Apply the bound with the upper limit $D=2M\ge M/2$. -/
  exact empRademacher_le_entropyIntegral_of_le b S hM hb (by linarith) (fun ε hε _ => hH ε hε)
    hint

/-- Transfer of Dudley's bound along a covering-number reduction: if the empirical covering
numbers of the class are dominated by covering numbers `Ncov` of a parameter space at the scale
`κ ε`, and `H` bounds the entropy `log Ncov`, then
`R̂_S(𝓑) ≤ (12 / √n) ∫_0^{2M} √(H(κ ε)) dε`. -/
@[blueprint "lem:no-dudley-param"
  (title := /-- Dudley's bound through a covering-number reduction -/)
  (statement := /-- Let $|b(a_i,z_{i,j})|\le M$ on the sample, $M\ge0$, $\kappa>0$, and let
    $N_\Theta:[0,\infty)\to\mathbb N\cup\{\infty\}$ be such that
    $N(\mathcal B,d_{\mathcal S,2},\varepsilon)\le N_\Theta(\varepsilon')$ whenever
    $\varepsilon'\le\kappa\varepsilon$, with $N_\Theta(\varepsilon)<\infty$ and
    $\log N_\Theta(\varepsilon)\le\mathcal H(\varepsilon)$ for $\varepsilon>0$. If
    $\varepsilon\mapsto\sqrt{\mathcal H(\kappa\varepsilon)}$ is integrable on $[0,2M]$, then
    \[
      \widehat{\mathfrak R}_{\mathcal S}(\mathcal B)
      \le\frac{12}{\sqrt n}\int_0^{2M}\sqrt{\mathcal H(\kappa\varepsilon)}\,d\varepsilon .
    \] -/)]
theorem empRademacher_le_of_coveringNumber_le (b : ι → V → Z → ℝ) (S : BlockSample n q V Z)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ k i j, |b k (S i).1 ((S i).2 j)| ≤ M)
    {Ncov : ℝ≥0 → ℕ∞} {κ : ℝ} (hκ : 0 < κ)
    (hcov : ∀ ε ε' : ℝ≥0, (ε' : ℝ) ≤ κ * ε → empCoveringNumber b S ε ≤ Ncov ε')
    (hfin : ∀ ε : ℝ≥0, 0 < ε → Ncov ε ≠ ⊤) {H : ℝ → ℝ}
    (hH : ∀ ε : ℝ, 0 < ε → Real.log ((Ncov ε.toNNReal).toNat : ℝ) ≤ H ε)
    (hint : IntervalIntegrable (fun ε => √(H (κ * ε))) volume 0 (2 * M)) :
    empRademacher b S ≤ 12 / √(n : ℝ) * entropyIntegral (fun ε => H (κ * ε)) (2 * M) := by
  /-- For $\varepsilon>0$,
  $\log N(\mathcal B,d_{\mathcal S,2},\varepsilon)\le\log N_\Theta(\kappa\varepsilon)
    \le\mathcal H(\kappa\varepsilon)$ (the logarithm is monotone on the finite covering
  numbers); apply Lemma \ref{lem:no-dudley} to the entropy bound
  $\varepsilon\mapsto\mathcal H(\kappa\varepsilon)$. -/
  refine empRademacher_le_entropyIntegral b S hM hb (fun ε hε => ?_) hint
  have hκε : 0 < κ * ε := mul_pos hκ hε
  have hle : empCoveringNumber b S ε.toNNReal ≤ Ncov (κ * ε).toNNReal := by
    refine hcov _ _ ?_
    rw [Real.coe_toNNReal _ hκε.le, Real.coe_toNNReal _ hε.le]
  exact (log_toNat_le_log_toNat hle (hfin _ (Real.toNNReal_pos.2 hκε))).trans (hH _ hκε)

end Flat

/-! ### The Picard classes -/

section Picard

variable {Ω V U Z A : Type*} [PseudoMetricSpace V] [MetricSpace U] (P : PicardSystem Ω V U Z)
  {n q : ℕ}

/-- `𝓘_Ω` with the constant `c = 1`: `P.entropyIntegral H 1 = ∫_0^{2M} √(H((1 - δ) ε)) dε`. -/
theorem PicardSystem.entropyIntegral_one (H : ℝ → ℝ) :
    P.entropyIntegral H 1 =
      NeuralOperator.entropyIntegral (fun ε => H ((1 - (P.δ : ℝ)) * ε)) (2 * P.M) := by
  simp only [PicardSystem.entropyIntegral, one_mul]

theorem PicardSystem.entropyIntegral_one_nonneg (H : ℝ → ℝ) : 0 ≤ P.entropyIntegral H 1 :=
  NeuralOperator.entropyIntegral_nonneg _ (mul_nonneg zero_le_two P.M_nonneg)

theorem PicardSystem.obsEntropyIntegral_nonneg (H : ℝ → ℝ) : 0 ≤ P.obsEntropyIntegral H :=
  NeuralOperator.entropyIntegral_nonneg _ (mul_nonneg zero_le_two P.M_nonneg)

/-- **The full-information Rademacher term**: `R̂^{Ω_eq} ≤ (12 / √n) 𝓘_Ω` with
`𝓘_Ω = ∫_0^{2M} √(H_Ω((1 - δ) ε)) dε`, for every depth `ℓ` and every sample. -/
@[blueprint "lem:no-rademacher-param-entropy"
  (title := /-- Entropy bound of the full-information Rademacher term -/)
  (statement := /-- If
    $\log N(\Omega_{\rm eq},d_\Omega,\varepsilon)\le\mathcal H_\Omega(\varepsilon)$,
    then, by applying the Rademacher-complexity estimate of [Sonoda2025depth] to the
    abstract Picard transition class and using the contraction property in
    Assumption~\ref{ass:contraction}, the full-information Rademacher term satisfies
    \[
      \widehat{\mathfrak R}^{\Omega_{\rm eq}}\lesssim \frac1{\sqrt n}\int_0^{2M}
        \sqrt{\mathcal H_\Omega(c(1-\delta)\varepsilon)}\,d\varepsilon,
    \]
    where $c>0$ is a universal constant. In particular, this upper bound is independent of the
    Picard depth $\ell$.

    \emph{Formalization.} Assume that $N(\Omega_{\rm eq},d_\Omega,\varepsilon)<\infty$ and
    $\log N(\Omega_{\rm eq},d_\Omega,\varepsilon)\le\mathcal H_\Omega(\varepsilon)$ for every
    $\varepsilon>0$, and that
    $\varepsilon\mapsto\sqrt{\mathcal H_\Omega((1-\delta)\varepsilon)}$ is integrable on
    $[0,2M]$. Then for every $\ell$ and every sample
    \[
      \widehat{\mathfrak R}^{\Omega_{\rm eq}}\le\frac{12}{\sqrt n}\,\mathcal I_\Omega,\qquad
      \mathcal I_\Omega=\int_0^{2M}\sqrt{\mathcal H_\Omega((1-\delta)\varepsilon)}\,d\varepsilon:
    \]
    the constants are $12$ and $c=1$. The finiteness of the covering numbers is necessary in
    the formal statement (the entropy of an infinite covering number is $\log 0=0$ there);
    no monotonicity of $\mathcal H_\Omega$ is assumed. -/)]
theorem empRademacher_b_le_entropyIntegral (ℓ : ℕ) (S : BlockSample n q V Z) {H : ℝ → ℝ}
    (hfin : ∀ ε : ℝ≥0, 0 < ε → P.paramCoveringNumber ε ≠ ⊤)
    (hH : ∀ ε : ℝ, 0 < ε → P.paramEntropy ε ≤ H ε)
    (hint : IntervalIntegrable (fun ε => √(H ((1 - (P.δ : ℝ)) * ε))) volume 0 (2 * P.M)) :
    empRademacher (fun ω => P.b ω ℓ) S ≤ 12 / √(n : ℝ) * P.entropyIntegral H 1 := by
  /-- The class $\mathcal B^{\Omega_{\rm eq}}_\ell$ is bounded by $M$, and by the
  covering-number reduction (Lemma \ref{lem:no-covering-reduction}),
  $N(\mathcal B^{\Omega_{\rm eq}}_\ell,d_{\mathcal S,2},\varepsilon)
    \le N(\Omega_{\rm eq},d_\Omega,\varepsilon')$ whenever
  $\varepsilon'\le(1-\delta)\varepsilon$, for every $\ell$. Apply
  Lemma \ref{lem:no-dudley-param} with $\kappa=1-\delta$. -/
  have hδ : 0 < 1 - (P.δ : ℝ) := sub_pos.2 (NNReal.coe_lt_one.2 P.δ_lt_one)
  rw [P.entropyIntegral_one]
  exact empRademacher_le_of_coveringNumber_le (fun ω => P.b ω ℓ) S P.M_nonneg
    (fun ω i j => P.abs_eval_le _ _) hδ
    (fun ε ε' h => empCoveringNumber_b_le_of_le P ℓ S h) hfin hH hint

/-- The values of the finite-observation Picard models of two pairs `(ω, E)`, `(ω', E')` differ
by at most `(1 - δ^ℓ) / (1 - δ) · d_{Ω,m}((ω,E),(ω',E'))`. -/
@[blueprint "lem:no-picard-class-lipschitz-obs"
  (title := /-- Lipschitz dependence of the finite-observation class on the parameters -/)
  (statement := /-- Under Assumption \ref{ass:contraction}, for all
    $(\omega,E),(\omega',E')\in\Omega_{\rm eq}\times\mathcal E_m$, $\ell$, $a$ and $z\in Q_T$,
    \[
      |b_{\omega,E,\ell}(a,z)-b_{\omega',E',\ell}(a,z)|
      \le\frac{1-\delta^\ell}{1-\delta}\,
        d_{\Omega,m}\bigl((\omega,E),(\omega',E')\bigr),\qquad
      d_{\Omega,m}=d_\Omega(\omega,\omega')+C_S\sup_a\|E(a)-E'(a)\|_{L^\infty(D)} .
    \] -/)]
theorem edist_bObs_le_obsParamEDist (𝓔 : Set (A → V)) (i i' : Ω × 𝓔) (ℓ : ℕ) (a : A) (z : Z) :
    edist (P.bObs i.1 i.2.val ℓ a z) (P.bObs i'.1 i'.2.val ℓ a z) ≤
      ENNReal.ofReal ((1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ))) * P.obsParamEDist 𝓔 i i' := by
  /-- By the triangle inequality,
  $|b_{\omega,E,\ell}(a,z)-b_{\omega',E',\ell}(a,z)|
    \le|b_{\omega,\ell}(E(a),z)-b_{\omega',\ell}(E(a),z)|
    +|b_{\omega',\ell}(E(a),z)-b_{\omega',\ell}(E'(a),z)|$. The first term is at most
  $\frac{1-\delta^\ell}{1-\delta}d_\Omega(\omega,\omega')$
  (Lemma \ref{lem:no-picard-class-lipschitz}) and the second at most
  $\frac{1-\delta^\ell}{1-\delta}C_S\|E(a)-E'(a)\|$
  (Lemma \ref{lem:no-picard-init-lipschitz}). -/
  have hg := P.geomFactor_nonneg ℓ
  have h1 : edist (P.b i.1 ℓ (i.2.val a) z) (P.b i'.1 ℓ (i.2.val a) z) ≤
      ENNReal.ofReal ((1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ))) * P.paramEDist i.1 i'.1 :=
    edist_b_le_paramEDist P i.1 i'.1 ℓ (i.2.val a) z
  have h2 : edist (P.b i'.1 ℓ (i.2.val a) z) (P.b i'.1 ℓ (i'.2.val a) z) ≤
      ENNReal.ofReal ((1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ))) *
        (P.CS * ⨆ a, edist (i.2.val a) (i'.2.val a)) := by
    have h := abs_b_sub_le_init P i'.1 ℓ (i.2.val a) (i'.2.val a) z
    calc edist (P.b i'.1 ℓ (i.2.val a) z) (P.b i'.1 ℓ (i'.2.val a) z)
        = ENNReal.ofReal |P.b i'.1 ℓ (i.2.val a) z - P.b i'.1 ℓ (i'.2.val a) z| := by
          rw [edist_dist, Real.dist_eq]
      _ ≤ ENNReal.ofReal ((1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) *
            ((P.CS : ℝ) * dist (i.2.val a) (i'.2.val a))) := ENNReal.ofReal_le_ofReal h
      _ = ENNReal.ofReal ((1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ))) *
            (P.CS * edist (i.2.val a) (i'.2.val a)) := by
          rw [ENNReal.ofReal_mul hg, ENNReal.ofReal_mul P.CS.coe_nonneg,
            ENNReal.ofReal_coe_nnreal, ← edist_dist]
      _ ≤ ENNReal.ofReal ((1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ))) *
            (P.CS * ⨆ a, edist (i.2.val a) (i'.2.val a)) := by
          gcongr
          exact le_iSup (fun a => edist (i.2.val a) (i'.2.val a)) a
  calc edist (P.bObs i.1 i.2.val ℓ a z) (P.bObs i'.1 i'.2.val ℓ a z)
      ≤ edist (P.b i.1 ℓ (i.2.val a) z) (P.b i'.1 ℓ (i.2.val a) z) +
          edist (P.b i'.1 ℓ (i.2.val a) z) (P.b i'.1 ℓ (i'.2.val a) z) := edist_triangle _ _ _
    _ ≤ ENNReal.ofReal ((1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ))) * P.paramEDist i.1 i'.1 +
          ENNReal.ofReal ((1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ))) *
            (P.CS * ⨆ a, edist (i.2.val a) (i'.2.val a)) := add_le_add h1 h2
    _ = ENNReal.ofReal ((1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ))) * P.obsParamEDist 𝓔 i i' := by
        rw [PicardSystem.obsParamEDist, mul_add]

/-- **Covering-number reduction for the finite-observation class**: if
`(1 - δ^ℓ) / (1 - δ) · ε' ≤ ε`, then
`N(𝓑_{m,ℓ}, d_{S,2}, ε) ≤ N(Ω_eq × 𝓔_m, d_{Ω,m}, ε')`. -/
@[blueprint "lem:no-covering-reduction-obs"
  (title := /-- Covering-number reduction, finite observations -/)
  (statement := /-- Under Assumption \ref{ass:contraction}, for every sample of observed
    inputs, every $\ell$ and every $\varepsilon>0$,
    \[
      N(\mathcal B^{\Omega_{\rm eq}}_{m,\ell},d_{\mathcal S,2},\varepsilon)
      \le N\Bigl(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m},
        \frac{(1-\delta)\varepsilon}{1-\delta^\ell}\Bigr)
      \le N\bigl(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m},
        (1-\delta)\varepsilon\bigr).
    \]

    \emph{Formalization.} If $\frac{1-\delta^\ell}{1-\delta}\varepsilon'\le\varepsilon$ then
    $N(\mathcal B^{\Omega_{\rm eq}}_{m,\ell},d_{\mathcal S,2},\varepsilon)
      \le N(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m},\varepsilon')$. -/)]
theorem empCoveringNumber_bObs_le (𝓔 : Set (A → V)) (ℓ : ℕ) (S : BlockSample n q A Z)
    {ε ε' : ℝ≥0} (h : (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * ε' ≤ ε) :
    empCoveringNumber (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) S ε ≤
      P.obsParamCoveringNumber 𝓔 ε' := by
  /-- The map $(\omega,E)\mapsto\bigl((nq)^{-1/2}b_{\omega,E,\ell}(a_i,z_{i,j})\bigr)_{i,j}$ is
  $\frac{1-\delta^\ell}{1-\delta}$-Lipschitz from $d_{\Omega,m}$ to the Euclidean
  distance (Lemma \ref{lem:no-picard-class-lipschitz-obs}; $d_{\mathcal S,2}$ is at most the
  sup distance), and the image of a net under a Lipschitz map is a net
  (Lemma \ref{lem:no-covering-lipschitz-image}). -/
  have hc := P.geomFactor_nonneg ℓ
  have hF : LipschitzWith (Real.toNNReal ((1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ))))
      (fun i : P.ObsParam 𝓔 => sampleVec S
        (P.bObs ((P.toObsParam 𝓔).symm i).1 ((P.toObsParam 𝓔).symm i).2.val ℓ)) :=
    fun i i' => edist_sampleVec_le S fun a z =>
      edist_bObs_le_obsParamEDist P 𝓔 ((P.toObsParam 𝓔).symm i) ((P.toObsParam 𝓔).symm i') ℓ a z
  have hK : Real.toNNReal ((1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ))) * ε' ≤ ε := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hc]
    exact h
  have himg : empImage (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) S =
      (fun i : P.ObsParam 𝓔 => sampleVec S
        (P.bObs ((P.toObsParam 𝓔).symm i).1 ((P.toObsParam 𝓔).symm i).2.val ℓ)) '' Set.univ := by
    rw [Set.image_univ]
    rfl
  rw [empCoveringNumber, himg]
  exact coveringNumber_image_le_of_lipschitzWith hF hK Set.univ

/-- **Covering-number reduction for the finite-observation class, independent of the depth**:
if `ε' ≤ (1 - δ) ε`, then `N(𝓑_{m,ℓ}, d_{S,2}, ε) ≤ N(Ω_eq × 𝓔_m, d_{Ω,m}, ε')` for every
`ℓ`. -/
@[blueprint "lem:no-covering-reduction-obs"
  (statement := /-- The depth-independent form:
    $N(\mathcal B^{\Omega_{\rm eq}}_{m,\ell},d_{\mathcal S,2},\varepsilon)
      \le N(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m},\varepsilon')$ whenever
    $\varepsilon'\le(1-\delta)\varepsilon$. -/)]
theorem empCoveringNumber_bObs_le_of_le (𝓔 : Set (A → V)) (ℓ : ℕ) (S : BlockSample n q A Z)
    {ε ε' : ℝ≥0} (h : (ε' : ℝ) ≤ (1 - (P.δ : ℝ)) * ε) :
    empCoveringNumber (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) S ε ≤
      P.obsParamCoveringNumber 𝓔 ε' := by
  /-- Since $0\le\frac{1-\delta^\ell}{1-\delta}\le\frac1{1-\delta}$, the hypothesis gives
  $\frac{1-\delta^\ell}{1-\delta}\varepsilon'\le\varepsilon$; apply the reduction. -/
  refine empCoveringNumber_bObs_le P 𝓔 ℓ S ?_
  calc (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * ε'
      ≤ (1 - (P.δ : ℝ) ^ ℓ) / (1 - (P.δ : ℝ)) * ((1 - (P.δ : ℝ)) * ε) :=
        mul_le_mul_of_nonneg_left h (P.geomFactor_nonneg ℓ)
    _ ≤ ε := P.geomFactor_mul_le ℓ ε.coe_nonneg

/-- **The finite-observation Rademacher term**: `R̂_m^{Ω_eq} ≤ (12 / √n) 𝓘_{Ω,m}` with
`𝓘_{Ω,m} = ∫_0^{2M} √(H_{Ω,m}((1 - δ) ε)) dε`, for every depth `ℓ` and every sample of observed
inputs (in the theorems: `S.mapInput obs`). -/
@[blueprint "lem:no-rademacher-param-entropy-obs"
  (title := /-- Entropy bound of the finite-observation Rademacher term -/)
  (statement := /-- For the finite-observation class, one obtains similarly
    $\widehat{\mathfrak R}_{m}^{\Omega_{\rm eq}}\lesssim \mathcal I_{\Omega,m}/\sqrt n$, where
    $\mathcal I_{\Omega,m}$ is the entropy integral on $\Omega_{\rm eq}\times\mathcal E_m$
    defined in Appendix D (Definition \ref{def:no-entropy-integral-obs}). This bound is
    also independent of $\ell$.

    \emph{Formalization.} Let $d_{\Omega,m}$ be the pseudometric of
    Definition \ref{def:no-obs-param-dist} on
    $\Omega_{\rm eq}\times\mathcal E_m$. Assume that
    $N(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m},\varepsilon)<\infty$ and
    $\log N(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m},\varepsilon)
      \le\mathcal H_{\Omega,m}(\varepsilon)$ for every $\varepsilon>0$, and that
    $\varepsilon\mapsto\sqrt{\mathcal H_{\Omega,m}((1-\delta)\varepsilon)}$ is integrable on
    $[0,2M]$. Then for every $\ell$ and every sample of observed inputs
    \[
      \widehat{\mathfrak R}_{m}^{\Omega_{\rm eq}}\le\frac{12}{\sqrt n}\,\mathcal I_{\Omega,m},
      \qquad\mathcal I_{\Omega,m}
        =\int_0^{2M}\sqrt{\mathcal H_{\Omega,m}((1-\delta)\varepsilon)}\,d\varepsilon .
    \] -/)]
theorem empRademacher_bObs_le_entropyIntegral (𝓔 : Set (A → V)) (ℓ : ℕ)
    (S : BlockSample n q A Z) {H : ℝ → ℝ}
    (hfin : ∀ ε : ℝ≥0, 0 < ε → P.obsParamCoveringNumber 𝓔 ε ≠ ⊤)
    (hH : ∀ ε : ℝ, 0 < ε → P.obsParamEntropy 𝓔 ε ≤ H ε)
    (hint : IntervalIntegrable (fun ε => √(H ((1 - (P.δ : ℝ)) * ε))) volume 0 (2 * P.M)) :
    empRademacher (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) S ≤
      12 / √(n : ℝ) * P.obsEntropyIntegral H := by
  /-- The class $\mathcal B^{\Omega_{\rm eq}}_{m,\ell}$ is bounded by $M$, and by
  Lemma \ref{lem:no-covering-reduction-obs},
  $N(\mathcal B^{\Omega_{\rm eq}}_{m,\ell},d_{\mathcal S,2},\varepsilon)
    \le N(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m},\varepsilon')$ whenever
  $\varepsilon'\le(1-\delta)\varepsilon$, for every $\ell$. Apply
  Lemma \ref{lem:no-dudley-param} with $\kappa=1-\delta$. -/
  have hδ : 0 < 1 - (P.δ : ℝ) := sub_pos.2 (NNReal.coe_lt_one.2 P.δ_lt_one)
  exact empRademacher_le_of_coveringNumber_le (fun i : Ω × 𝓔 => P.bObs i.1 i.2.val ℓ) S
    P.M_nonneg (fun i _ _ => P.abs_eval_le _ _) hδ
    (fun ε ε' h => empCoveringNumber_bObs_le_of_le P 𝓔 ℓ S h) hfin hH hint

/-! ### Separability from finite covering numbers -/

/-- A pseudo-extended-metric space whose covering numbers at all positive radii are finite is
separable. -/
@[blueprint "lem:no-separable-of-covering"
  (title := /-- Finite covering numbers imply separability -/)
  (statement := /-- Let $(X,d)$ be a pseudo-metric space (distances in $[0,\infty]$) with
    $N(X,d,\varepsilon)<\infty$ for every $\varepsilon>0$. Then $X$ is separable. In
    particular, the separability hypotheses of Theorem \ref{thm:generalization} follow from the
    finiteness of the covering numbers that is assumed in the entropy bounds. -/)]
theorem separableSpace_of_coveringNumber_ne_top {X : Type*} [PseudoEMetricSpace X]
    (h : ∀ ε : ℝ≥0, 0 < ε → Metric.coveringNumber ε (Set.univ : Set X) ≠ ⊤) :
    TopologicalSpace.SeparableSpace X := by
  /-- A finite $r$-net with $r<\varepsilon$ is a finite cover by open $\varepsilon$-balls, so
  $X$ is totally bounded, and a totally bounded pseudo-metric space is separable. -/
  rw [← TopologicalSpace.isSeparable_univ_iff]
  refine TotallyBounded.isSeparable ?_
  rw [EMetric.totallyBounded_iff]
  intro ε hε
  obtain ⟨r, hr0, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hr0' : 0 < r := by exact_mod_cast hr0
  obtain ⟨C, -, hCfin, hC, -⟩ := Metric.exists_set_encard_eq_coveringNumber (h r hr0')
  refine ⟨C, hCfin, fun x hx => ?_⟩
  have hx' := Metric.isCover_iff_subset_iUnion_closedEBall.1 hC hx
  simp only [Set.mem_iUnion, exists_prop, Metric.mem_closedEBall] at hx'
  obtain ⟨y, hyC, hxy⟩ := hx'
  exact Set.mem_iUnion₂.2 ⟨y, hyC, lt_of_le_of_lt hxy hrε⟩

/-- If the covering numbers of `(Ω_eq, d_Ω)` are finite, then `(Ω_eq, d_Ω)` is separable: the
separability hypothesis of Theorem 5.1 (i) follows from the entropy hypothesis. -/
@[blueprint "lem:no-param-separable-of-covering"
  (title := /-- Finite covering numbers imply separability of the parameter space -/)
  (statement := /-- If $N(\Omega_{\rm eq},d_\Omega,\varepsilon)<\infty$ for every
    $\varepsilon>0$, then $(\Omega_{\rm eq},d_\Omega)$ is separable: the separability
    hypothesis of the formal Theorem \ref{thm:generalization} (i) follows from the entropy
    hypothesis. -/)]
theorem PicardSystem.separableSpace_param
    (hfin : ∀ ε : ℝ≥0, 0 < ε → P.paramCoveringNumber ε ≠ ⊤) :
    TopologicalSpace.SeparableSpace P.Param :=
  separableSpace_of_coveringNumber_ne_top hfin

/-- The covering numbers of `(Ω_eq, d_Ω)` are at most those of the product parameter space
(for a nonempty class of reconstruction maps): the projection is `1`-Lipschitz and onto. -/
@[blueprint "lem:no-param-covering-le-obs"
  (statement := /-- If $\mathcal E_m\neq\emptyset$, then
    $N(\Omega_{\rm eq},d_\Omega,\varepsilon)
      \le N(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m},\varepsilon)$ for every
    $\varepsilon\ge0$: the projection $(\omega,E)\mapsto\omega$ is $1$-Lipschitz and
    onto. -/)]
theorem PicardSystem.paramCoveringNumber_le_obsParamCoveringNumber {𝓔 : Set (A → V)}
    (h𝓔 : 𝓔.Nonempty) (ε : ℝ≥0) :
    P.paramCoveringNumber ε ≤ P.obsParamCoveringNumber 𝓔 ε := by
  have hF : LipschitzWith 1
      (fun i : P.ObsParam 𝓔 => P.toParam ((P.toObsParam 𝓔).symm i).1) := fun i i' => by
    rw [ENNReal.coe_one, one_mul]
    exact le_self_add
  have himg : (Set.univ : Set P.Param) =
      (fun i : P.ObsParam 𝓔 => P.toParam ((P.toObsParam 𝓔).symm i).1) '' Set.univ := by
    obtain ⟨E₀, hE₀⟩ := h𝓔
    rw [Set.image_univ]
    exact (Set.range_eq_univ.2 fun ω =>
      ⟨P.toObsParam 𝓔 (P.toParam.symm ω, ⟨E₀, hE₀⟩), rfl⟩).symm
  rw [PicardSystem.paramCoveringNumber, himg]
  exact coveringNumber_image_le_of_lipschitzWith hF (by simp) Set.univ

/-- If the covering numbers of the product parameter space are finite (and the class of
reconstruction maps is nonempty), then `(Ω_eq, d_Ω)` is separable. -/
@[blueprint "lem:no-param-separable-of-covering"
  (statement := /-- If $\mathcal E_m\neq\emptyset$ and
    $N(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m},\varepsilon)<\infty$ for
    every $\varepsilon>0$, then $(\Omega_{\rm eq},d_\Omega)$ is separable. -/)]
theorem PicardSystem.separableSpace_param_of_obs {𝓔 : Set (A → V)} (h𝓔 : 𝓔.Nonempty)
    (hfin : ∀ ε : ℝ≥0, 0 < ε → P.obsParamCoveringNumber 𝓔 ε ≠ ⊤) :
    TopologicalSpace.SeparableSpace P.Param :=
  P.separableSpace_param fun ε hε =>
    ne_top_of_le_ne_top (hfin ε hε) (P.paramCoveringNumber_le_obsParamCoveringNumber h𝓔 ε)

/-- If the covering numbers of the product parameter space are finite and `C_S > 0` (as in the
paper), the class of reconstruction maps is separable for the uniform distance: the second
separability hypothesis of Theorem 5.1 (ii) follows from the entropy hypothesis. -/
@[blueprint "lem:no-uniformly-separable-of-covering"
  (title := /-- Finite covering numbers imply separability of the reconstruction class -/)
  (statement := /-- If $C_S>0$, $\Omega_{\rm eq}\neq\emptyset$ and
    $N(\Omega_{\rm eq}\times\mathcal E_m,d_{\Omega,m},\varepsilon)<\infty$ for
    every $\varepsilon>0$, then $\mathcal E_m$ is separable for the uniform distance
    $\sup_a\|E(a)-E'(a)\|_{L^\infty(D)}$. -/)]
theorem PicardSystem.isUniformlySeparable_of_obsParamCoveringNumber_ne_top [Nonempty Ω]
    {𝓔 : Set (A → V)} (hCS : 0 < P.CS)
    (hfin : ∀ ε : ℝ≥0, 0 < ε → P.obsParamCoveringNumber 𝓔 ε ≠ ⊤) :
    IsUniformlySeparable 𝓔 := by
  /-- The product space is separable (Lemma \ref{lem:no-separable-of-covering}); let $D_0$ be
  a countable dense subset and $\mathcal D$ the set of the second components of its points.
  Given $E\in\mathcal E_m$ and $\varepsilon>0$, fix $\omega$ and choose
  $(\omega',E')\in D_0$ with
  $d_{\Omega,m}((\omega,E),(\omega',E'))<C_S\varepsilon$; then
  $C_S\sup_a\|E(a)-E'(a)\|\le C_S\varepsilon$. -/
  have : TopologicalSpace.SeparableSpace (P.ObsParam 𝓔) :=
    separableSpace_of_coveringNumber_ne_top hfin
  obtain ⟨D₀, hD₀c, hD₀d⟩ := TopologicalSpace.exists_countable_dense (P.ObsParam 𝓔)
  refine ⟨(fun i : P.ObsParam 𝓔 => ((P.toObsParam 𝓔).symm i).2.val) '' D₀, ?_, hD₀c.image _, ?_⟩
  · rintro _ ⟨i, -, rfl⟩
    exact ((P.toObsParam 𝓔).symm i).2.property
  · intro E hE ε hε
    have ω : Ω := Classical.arbitrary Ω
    have hCS' : (0 : ℝ) < P.CS := NNReal.coe_pos.2 hCS
    have hr : 0 < (P.CS : ℝ) * ε := mul_pos hCS' hε
    obtain ⟨i', hi'D, hi'⟩ := EMetric.mem_closure_iff.1
      (hD₀d (P.toObsParam 𝓔 (ω, ⟨E, hE⟩))) _ (ENNReal.ofReal_pos.2 hr)
    refine ⟨_, ⟨i', hi'D, rfl⟩, fun a => ?_⟩
    have h1 : (P.CS : ℝ≥0∞) * edist (E a) (((P.toObsParam 𝓔).symm i').2.val a) ≤
        ENNReal.ofReal ((P.CS : ℝ) * ε) :=
      calc (P.CS : ℝ≥0∞) * edist (E a) (((P.toObsParam 𝓔).symm i').2.val a)
          ≤ P.CS * ⨆ a, edist (E a) (((P.toObsParam 𝓔).symm i').2.val a) := by
            gcongr
            exact le_iSup (fun a => edist (E a) (((P.toObsParam 𝓔).symm i').2.val a)) a
        _ ≤ P.obsParamEDist 𝓔 (ω, ⟨E, hE⟩) ((P.toObsParam 𝓔).symm i') := le_add_self
        _ ≤ ENNReal.ofReal ((P.CS : ℝ) * ε) := hi'.le
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul P.CS.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff hr.le] at h1
    exact le_of_mul_le_mul_left h1 hCS'

end Picard

end NeuralOperator
