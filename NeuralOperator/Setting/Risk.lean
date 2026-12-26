import NeuralOperator.Setting.Picard

/-!
# Population and empirical risks, implementation and reconstruction errors

Definition module for Sections 3.2, 3.3 and the first paragraph of Section 5 of the paper: the
data distribution, the trajectory-block sample, the squared loss, the ideal risk `L`
(`eq:ideal-risk`), the empirical risk `L̂_{n,q}`, the finite-observation risks
(`eq:clean-risk`, `eq:empirical-observed-risk`) and the lift, the implementation errors
`ε_imp`, `ε_imp^m`, the reconstruction error `ε_rec²(m)`, and empirical risk minimizers.

## Encoding

* A *predictor* is a function `V → Z → ℝ`, `(u₀, z) ↦ Γ(u₀)(z)`: the paper's operator model
  `Γ : U₀ → U_M` enters the risks only through its values at query points. The target is a
  function `g : V → Z → ℝ` (in the applications `g = P.solutionEval ω_*`, that is
  `𝒢_* = 𝒢_{ω_*}`).
* `ν : Measure V` is the law of the initial data (the paper's `Π`; the name `Π` is a reserved
  token in Lean) and `μ : Measure Z` the law of the query points. `V` and `Z` carry arbitrary
  `MeasurableSpace` structures: nothing links them to the
  metric of `V`, and all measurability is stated as hypotheses of the theorems (joint
  measurability `Measurable (Function.uncurry f)` of the functions `(u₀, z) ↦ f u₀ z`).
* A sample is `BlockSample n q V Z = Fin n → V × (Fin q → Z)`: `n` blocks
  `(u_{0,i}, z_{i,1}, …, z_{i,q})`. Its law `blockMeasure ν μ n q` is the product measure
  `(Π ⊗ μ^{⊗q})^{⊗n}`.
* Classes of predictors are families `b : ι → V → Z → ℝ` indexed by a parameter type `ι`
  (`ι = Ω` or `ι = Ω × 𝓔`). Empirical risk minimizers are parameters (`IsApproxERM`, `IsERM`),
  and an implementation embedding is a second family `embed : ι → V → Z → ℝ` on the same index
  type.

## Deviations from the paper

* **The loss.** The paper uses the clipped squared loss
  `ℓ_{Λ_clip}(a, y) = min{|a - y|², Λ_clip}`, `Λ_clip ≥ 4M²`, in the empirical risks and the
  plain squared loss in the ideal risk, and notes that the two agree for `a, y ∈ [-M, M]`.
  Here the loss is the squared loss `sqLoss` in both risks; `clippedSqLoss` is the paper's
  loss, and `clippedSqLoss_eq_sqLoss`, `empRisk_eq_clipped`, `empRiskObs_eq_clipped` show
  that the empirical risks are those of the paper when predictors and targets take values in
  `[-M, M]`, which every theorem assumes.
* **Predictors.** The paper extends the ideal risk to predictors `Γ : U₀ → {f : Q_T → ℝ}` for
  which `(u₀, z) ↦ Γ(u₀)(z)` is measurable and square integrable, and assumes that the lifts
  `Γ_m^↑` are of this kind. Here `risk` is defined for every function `V → Z → ℝ`, and the
  theorems assume joint measurability and values in `[-M, M]` (hence square integrability).
* **The support `U₀` of `Π`.** The paper takes `Π` supported on a Sobolev ball
  `U₀ ⊂ U_{0,R}`. Here `Π` is any probability measure on `V` (the paper's `U_{0,R}`); the set
  `U₀` is an explicit argument only where it is used (Section 6).
* **`embed` is indexed by parameters**, not by the functions `b_{ω,ℓ}`:
  `implError` is a supremum over the index type.
* **Junk values.** `risk` is a Bochner integral: it is `0` when the integrand is not
  integrable. `integrable_sqLoss` shows integrability for jointly measurable functions with
  values in `[-M, M]`; the theorems carry these hypotheses. `implError` is a real supremum; it
  is bounded when the predictors take values in `[-M, M]` (`bddAbove_implError`).
  `recErrorSqInf` is a real infimum of integrals: the theorems that use it assume that the
  class of reconstruction maps is nonempty and that every integrand is integrable.
* **Finite observations.** The observation space `A` is an arbitrary type (the paper's `ℝ^m`),
  and the observation map `obs : V → A` an arbitrary map (the paper's `P_m`; see `sensorMap`
  for the concrete one).
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace NeuralOperator

variable {V Z A ι : Type*}

/-! ### The squared loss -/

/-- The squared loss `ℓ(r, y) = (r - y)²` of a prediction `r` against a target value `y`. -/
@[blueprint "def:no-sq-loss"
  (title := /-- Squared loss -/)
  (statement := /-- The loss is the squared loss $\ell(r,y):=|r-y|^2$. On $[-M,M]^2$ it takes
    values in $[0,4M^2]$ and is $4M$-Lipschitz in $r$.

    \emph{Formalization.} The paper uses the clipped squared loss
    $\ell_{\Lambda_{\mathrm{clip}}}$ (Definition \ref{def:no-clipped-loss}) in the empirical
    risks and the plain squared loss in the ideal risk. Both risks are defined here with the
    squared loss; the two losses agree for predictions and targets in $[-M,M]$
    (Lemma \ref{lem:no-clipped-loss-eq}), which every theorem assumes. -/)]
def sqLoss (r y : ℝ) : ℝ := (r - y) ^ 2

theorem sqLoss_nonneg (r y : ℝ) : 0 ≤ sqLoss r y := sq_nonneg _

theorem sqLoss_le {M r y : ℝ} (hr : |r| ≤ M) (hy : |y| ≤ M) : sqLoss r y ≤ 4 * M ^ 2 := by
  have h1 := abs_le.1 hr
  have h2 := abs_le.1 hy
  unfold sqLoss
  nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem abs_sqLoss_sub_le {M r r' y : ℝ} (hr : |r| ≤ M) (hr' : |r'| ≤ M) (hy : |y| ≤ M) :
    |sqLoss r y - sqLoss r' y| ≤ 4 * M * |r - r'| := by
  have h : sqLoss r y - sqLoss r' y = (r - r') * (r + r' - 2 * y) := by unfold sqLoss; ring
  have h1 := abs_le.1 hr
  have h2 := abs_le.1 hr'
  have h3 := abs_le.1 hy
  rw [h, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;> linarith

/-- The clipped squared loss `ℓ_Λ(r, y) = min{(r - y)², Λ}` of the paper (`Λ = Λ_clip`). -/
@[blueprint "def:no-clipped-loss"
  (title := /-- Clipped squared loss -/)
  (statement := /-- The clipped squared loss is defined by
    $\ell_{\Lambda_{\mathrm{clip}}}(a,y)
      := \min\bigl\{|a-y|^2,\Lambda_{\mathrm{clip}}\bigr\}$ with
    $\Lambda_{\mathrm{clip}}\ge 4M^2$.

    \emph{Formalization.} The threshold $\Lambda_{\mathrm{clip}}$ is an argument; the
    condition $\Lambda_{\mathrm{clip}}\ge4M^2$ is a hypothesis of
    Lemma \ref{lem:no-clipped-loss-eq}. -/)]
def clippedSqLoss (Λ r y : ℝ) : ℝ := min (sqLoss r y) Λ

/-- For predictions and targets in `[-M, M]` and `Λ ≥ 4M²`, the clipped squared loss is the
squared loss. -/
@[blueprint "lem:no-clipped-loss-eq"
  (title := /-- The clipped loss on the range of the predictors -/)
  (statement := /-- For $a,y\in[-M,M]$, we have
    $\ell_{\Lambda_{\mathrm{clip}}}(a,y)=|a-y|^2$.
    Thus, when predictions and target values lie in $[-M,M]$,
    the empirical and population risks use the same squared loss.

    \emph{Formalization.} $\Lambda_{\mathrm{clip}}\ge4M^2$, $|a|\le M$ and $|y|\le M$ are
    the hypotheses. -/)]
theorem clippedSqLoss_eq_sqLoss {Λ M r y : ℝ} (hΛ : 4 * M ^ 2 ≤ Λ) (hr : |r| ≤ M)
    (hy : |y| ≤ M) : clippedSqLoss Λ r y = sqLoss r y := by
  /-- $|a-y|^2\le4M^2\le\Lambda_{\mathrm{clip}}$, so the minimum is $|a-y|^2$. -/
  exact min_eq_left ((sqLoss_le hr hy).trans hΛ)

/-! ### Population risk -/

section Population

variable [MeasurableSpace V] [MeasurableSpace Z]

/-- The ideal population risk
`L[Γ] = 𝔼_{u₀ ∼ Π, z ∼ μ} |Γ(u₀)(z) - 𝒢_*(u₀)(z)|²` of a predictor `Γ` against the target `g`
(`eq:ideal-risk`). It is a Bochner integral (`0` if the integrand is not integrable). -/
@[blueprint "eq:ideal-risk"
  (title := /-- Ideal population risk -/)
  (statement := /-- Let $\Gamma:U_0\to U_M$ be a candidate operator model for the target
    solution operator $\mathcal G_{\ast}:U_0\to U_M$. Let $\mu$ be a probability measure on
    $Q_T$ describing the distribution of output query points, and let the initial data $u_0$
    be sampled from a probability measure $\Pi$. We define the ideal population risk by
    \[
      L[\Gamma]:=\mathbb E_{u_0\sim\Pi, z\sim\mu}
        \left[\left|\Gamma(u_0)(z)-\mathcal G_{\ast}(u_{0})(z)\right|^2\right].
    \]

    We extend this definition to predictors $\Gamma:U_0\to\{f:Q_T\to\mathbb R\}$ for which
    $(u_0,z)\mapsto\Gamma(u_0)(z)$ is measurable and square integrable with respect to
    $\Pi\otimes\mu$.

    \emph{Formalization.} $\Gamma$ and $\mathcal G_\ast$ enter through the functions
    $(u_0,z)\mapsto\Gamma(u_0)(z)$ and $(u_0,z)\mapsto\mathcal G_\ast(u_0)(z)$ on
    $U_{0,R}\times Q_T$, and $\Pi$ is a probability measure on $U_{0,R}$. The risk is defined
    for all such functions, as an integral that is $0$ when the integrand is not integrable;
    measurability and integrability are hypotheses of the theorems (joint measurability and
    values in $[-M,M]$). -/)]
noncomputable def risk (ν : Measure V) (μ : Measure Z) (g Γ : V → Z → ℝ) : ℝ :=
  ∫ p : V × Z, sqLoss (Γ p.1 p.2) (g p.1 p.2) ∂(ν.prod μ)

theorem risk_nonneg (ν : Measure V) (μ : Measure Z) (g Γ : V → Z → ℝ) : 0 ≤ risk ν μ g Γ :=
  integral_nonneg fun _ => sqLoss_nonneg _ _

/-- For jointly measurable predictor and target with values in `[-M, M]`, the integrand of the
risk is integrable: under these hypotheses `risk` is a genuine expectation. -/
theorem integrable_sqLoss (ν : Measure V) (μ : Measure Z) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {g Γ : V → Z → ℝ} {M : ℝ} (hΓ : Measurable (Function.uncurry Γ))
    (hg : Measurable (Function.uncurry g)) (hΓM : ∀ v z, |Γ v z| ≤ M) (hgM : ∀ v z, |g v z| ≤ M) :
    Integrable (fun p : V × Z => sqLoss (Γ p.1 p.2) (g p.1 p.2)) (ν.prod μ) := by
  have hmeas : Measurable fun p : V × Z => sqLoss (Γ p.1 p.2) (g p.1 p.2) :=
    (hΓ.sub hg).pow_const 2
  refine Integrable.mono' (integrable_const (4 * M ^ 2)) hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sqLoss_nonneg _ _)]
  exact sqLoss_le (hΓM _ _) (hgM _ _)

/-- The risk of `[-M, M]`-valued functions is at most `4M²` (also when the integrand is not
integrable, in which case the risk is `0`). -/
theorem risk_le (ν : Measure V) (μ : Measure Z) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {g Γ : V → Z → ℝ} {M : ℝ} (hΓM : ∀ v z, |Γ v z| ≤ M) (hgM : ∀ v z, |g v z| ≤ M) :
    risk ν μ g Γ ≤ 4 * M ^ 2 := by
  by_cases h : Integrable (fun p : V × Z => sqLoss (Γ p.1 p.2) (g p.1 p.2)) (ν.prod μ)
  · calc risk ν μ g Γ ≤ ∫ _ : V × Z, 4 * M ^ 2 ∂(ν.prod μ) :=
          integral_mono h (integrable_const _) fun p => sqLoss_le (hΓM _ _) (hgM _ _)
      _ = 4 * M ^ 2 := by simp
  · rw [risk, integral_undef h]
    positivity

end Population

/-! ### Trajectory blocks and the empirical risk -/

/-- A trajectory-level sample: `n` blocks `(u_{0,i}, z_{i,1}, …, z_{i,q})`, each consisting of
an initial datum and `q` query points. -/
@[blueprint "def:no-block-sample"
  (title := /-- Trajectory blocks -/)
  (statement := /-- A trajectory-level sample consists of $n$ trajectory blocks
    $(u_{0,i},z_{i,1},\ldots,z_{i,q})$, $i=1,\dots,n$: an initial datum and $q$ query points
    $z_{i,j}\in Q_T$. -/)]
abbrev BlockSample (n q : ℕ) (V Z : Type*) : Type _ :=
  Fin n → V × (Fin q → Z)

namespace BlockSample

variable {n q : ℕ}

/-- The input `u_{0,i}` of the `i`-th block. -/
def input (S : BlockSample n q V Z) (i : Fin n) : V := (S i).1

/-- The `j`-th query point `z_{i,j}` of the `i`-th block. -/
def query (S : BlockSample n q V Z) (i : Fin n) (j : Fin q) : Z := (S i).2 j

/-- The sample with observed inputs `a_i = obs(u_{0,i})` and the same query points: the
paper's `S_{n,q}^{P_m(U₀)}` for `obs = P_m`. -/
def mapInput (obs : V → A) (S : BlockSample n q V Z) : BlockSample n q A Z :=
  fun i => (obs (S i).1, (S i).2)

@[simp]
theorem input_mapInput (obs : V → A) (S : BlockSample n q V Z) (i : Fin n) :
    (S.mapInput obs).input i = obs (S.input i) := rfl

@[simp]
theorem query_mapInput (obs : V → A) (S : BlockSample n q V Z) (i : Fin n) (j : Fin q) :
    (S.mapInput obs).query i j = S.query i j := rfl

end BlockSample

/-- The law of the sample: i.i.d. trajectory blocks
`(u_{0,i}, z_{i,1}, …, z_{i,q}) ∼ Π ⊗ μ^{⊗q}`, `i = 1, …, n`. -/
@[blueprint "def:no-block-measure"
  (title := /-- Law of the sample -/)
  (statement := /-- The trajectory blocks are i.i.d.:
    $(u_{0,i},z_{i,1},\ldots,z_{i,q})\sim \Pi\otimes\mu^{\otimes q}$, $i=1,\dots,n$, where
    $\Pi$ is the law of the initial data and $\mu$ the law of the query points. The law of the
    sample is the product measure $(\Pi\otimes\mu^{\otimes q})^{\otimes n}$. -/)]
noncomputable def blockMeasure [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    (μ : Measure Z) (n q : ℕ) : Measure (BlockSample n q V Z) :=
  Measure.pi fun _ : Fin n => ν.prod (Measure.pi fun _ : Fin q => μ)

instance [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V) (μ : Measure Z)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (n q : ℕ) :
    IsProbabilityMeasure (blockMeasure ν μ n q) := by
  unfold blockMeasure
  infer_instance

/-- The empirical risk
`L̂_{n,q}[Γ] = (1/n) ∑_i (1/q) ∑_j |Γ(u_{0,i})(z_{i,j}) - 𝒢_*(u_{0,i})(z_{i,j})|²`
of a predictor `Γ` against the target `g` on the sample `S`. -/
@[blueprint "def:no-emp-risk"
  (title := /-- Empirical risk -/)
  (statement := /-- Given i.i.d. trajectory blocks
    $(u_{0,i},z_{i,1},\ldots,z_{i,q})\sim \Pi\otimes\mu^{\otimes q}$,
    the corresponding empirical risk is defined by
    \[
    \widehat L_{n,q}[\Gamma]
    :=
    \frac1n\sum_{i=1}^n\frac1q\sum_{j=1}^q
    \ell_{\Lambda_{\mathrm{clip}}}
    \left(
    \Gamma(u_{0,i})(z_{i,j}),
    \mathcal G_{\ast}(u_{0,i})(z_{i,j})
    \right),
    \]
    where $\ell_{\Lambda_{\mathrm{clip}}}$ is the clipped squared loss
    (Definition \ref{def:no-clipped-loss}).

    \emph{Formalization.} The loss is the squared loss: for predictions and targets in
    $[-M,M]$ and $\Lambda_{\mathrm{clip}}\ge4M^2$ this is the empirical risk of the paper
    (Lemma \ref{lem:no-emp-risk-clipped}). -/)]
noncomputable def empRisk {n q : ℕ} (g Γ : V → Z → ℝ) (S : BlockSample n q V Z) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (q : ℝ)⁻¹ * ∑ j : Fin q,
    sqLoss (Γ (S i).1 ((S i).2 j)) (g (S i).1 ((S i).2 j))

theorem empRisk_nonneg {n q : ℕ} (g Γ : V → Z → ℝ) (S : BlockSample n q V Z) :
    0 ≤ empRisk g Γ S := by
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) <| Finset.sum_nonneg fun i _ =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) <| Finset.sum_nonneg fun j _ =>
      sqLoss_nonneg _ _

/-- For a predictor and a target with values in `[-M, M]` and `Λ ≥ 4M²`, the empirical risk
with the clipped squared loss (the paper's `L̂_{n,q}`) is `empRisk`. -/
@[blueprint "lem:no-emp-risk-clipped"
  (title := /-- The empirical risk with the clipped loss -/)
  (statement := /-- If $|\Gamma(u_0)(z)|\le M$ and $|\mathcal G_\ast(u_0)(z)|\le M$ for all
    $u_0$, $z$, and $\Lambda_{\mathrm{clip}}\ge4M^2$, then the empirical risk
    $\widehat L_{n,q}[\Gamma]$ with the clipped squared loss equals the empirical risk with
    the squared loss, on every sample. -/)]
theorem empRisk_eq_clipped {n q : ℕ} {g Γ : V → Z → ℝ} {Λ M : ℝ} (hΛ : 4 * M ^ 2 ≤ Λ)
    (hΓ : ∀ v z, |Γ v z| ≤ M) (hg : ∀ v z, |g v z| ≤ M) (S : BlockSample n q V Z) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (q : ℝ)⁻¹ * ∑ j : Fin q,
      clippedSqLoss Λ (Γ (S i).1 ((S i).2 j)) (g (S i).1 ((S i).2 j)) = empRisk g Γ S := by
  simp only [empRisk, clippedSqLoss_eq_sqLoss hΛ (hΓ _ _) (hg _ _)]

/-! ### Finite observations -/

/-- The lift `Γ_m^↑(u₀)(z) = Γ_m(P_m u₀, z)` of a finite-observation model
`Γ_m : A → Z → ℝ` along the observation map `obs = P_m`. -/
@[blueprint "def:no-lift"
  (title := /-- Lift of a finite-observation model -/)
  (statement := /-- The lift of a finite-observation model
    $\Gamma_m:\mathbb R^m\times Q_T\to\mathbb R$ is the predictor
    $\Gamma_m^\uparrow:U_0\to\{f:Q_T\to\mathbb R\}$,
    $\Gamma_m^\uparrow(u_0)(z) := \Gamma_m(P_m u_0,z)$. We assume that
    $(u_0,z)\mapsto\Gamma_m^\uparrow(u_0)(z)$ is measurable and square integrable with respect
    to $\Pi\otimes\mu$.

    \emph{Formalization.} The lift is defined for every $\Gamma_m$ and every observation map;
    measurability and boundedness are hypotheses of the theorems. -/)]
def lift (obs : V → A) (Γm : A → Z → ℝ) : V → Z → ℝ :=
  fun v z => Γm (obs v) z

/-- The finite-observation population risk
`L_m[Γ_m] = 𝔼_{u₀ ∼ Π, z ∼ μ} |Γ_m(P_m u₀, z) - 𝒢_*(u₀)(z)|²` (`eq:clean-risk`). -/
@[blueprint "eq:clean-risk"
  (title := /-- Finite-observation population risk -/)
  (statement := /-- For a finite-observation model
    $\Gamma_m:\mathbb R^m\times Q_T\to\mathbb R$, the finite-observation population risk is
    defined by
    \[
      L_{m}[\Gamma_m]:=\mathbb E_{u_0\sim\Pi, z\sim\mu}
        \left[\left|\Gamma_m(P_m u_0,z)-\mathcal G_{\ast}(u_{0})(z)\right|^2\right].
    \] -/)]
noncomputable def riskObs [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V) (μ : Measure Z)
    (obs : V → A) (g : V → Z → ℝ) (Γm : A → Z → ℝ) : ℝ :=
  ∫ p : V × Z, sqLoss (Γm (obs p.1) p.2) (g p.1 p.2) ∂(ν.prod μ)

/-- The finite-observation empirical risk
`L̂_{m,n,q}[Γ_m] = (1/n) ∑_i (1/q) ∑_j |Γ_m(P_m u_{0,i}, z_{i,j}) - 𝒢_*(u_{0,i})(z_{i,j})|²`
(`eq:empirical-observed-risk`). -/
@[blueprint "eq:empirical-observed-risk"
  (title := /-- Finite-observation empirical risk -/)
  (statement := /-- The finite-observation empirical risk is defined by
    \[
      \widehat L_{m, n,q}[\Gamma_m]:=\frac1n\sum_{i=1}^n\frac1q\sum_{j=1}^q
        \ell_{\Lambda_{\mathrm{clip}}}\left(\Gamma_m(P_m u_{0,i},z_{i,j}),
        \mathcal G_{\ast}(u_{0,i})(z_{i,j})\right).
    \]

    \emph{Formalization.} The loss is the squared loss: for predictions and targets in
    $[-M,M]$ and $\Lambda_{\mathrm{clip}}\ge4M^2$ this is the empirical risk of the paper
    (Lemma \ref{lem:no-emp-risk-obs-clipped}). -/)]
noncomputable def empRiskObs {n q : ℕ} (obs : V → A) (g : V → Z → ℝ) (Γm : A → Z → ℝ)
    (S : BlockSample n q V Z) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (q : ℝ)⁻¹ * ∑ j : Fin q,
    sqLoss (Γm (obs (S i).1) ((S i).2 j)) (g (S i).1 ((S i).2 j))

/-- For a finite-observation model and a target with values in `[-M, M]` and `Λ ≥ 4M²`, the
finite-observation empirical risk with the clipped squared loss (the paper's `L̂_{m,n,q}`) is
`empRiskObs`. -/
@[blueprint "lem:no-emp-risk-obs-clipped"
  (title := /-- The finite-observation empirical risk with the clipped loss -/)
  (statement := /-- If $|\Gamma_m(a,z)|\le M$ and $|\mathcal G_\ast(u_0)(z)|\le M$ for all
    $a$, $u_0$, $z$, and $\Lambda_{\mathrm{clip}}\ge4M^2$, then the finite-observation
    empirical risk $\widehat L_{m,n,q}[\Gamma_m]$ with the clipped squared loss equals the one
    with the squared loss, on every sample. -/)]
theorem empRiskObs_eq_clipped {n q : ℕ} {obs : V → A} {g : V → Z → ℝ} {Γm : A → Z → ℝ}
    {Λ M : ℝ} (hΛ : 4 * M ^ 2 ≤ Λ) (hΓ : ∀ a z, |Γm a z| ≤ M) (hg : ∀ v z, |g v z| ≤ M)
    (S : BlockSample n q V Z) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (q : ℝ)⁻¹ * ∑ j : Fin q,
      clippedSqLoss Λ (Γm (obs (S i).1) ((S i).2 j)) (g (S i).1 ((S i).2 j)) =
        empRiskObs obs g Γm S := by
  simp only [empRiskObs, clippedSqLoss_eq_sqLoss hΛ (hΓ _ _) (hg _ _)]

/-- `L[Γ_m^↑] = L_m[Γ_m]`: the finite-observation risk is the ideal risk of the lift. -/
@[blueprint "lem:no-risk-lift"
  (statement := /-- $L[\Gamma_m^\uparrow] = L_{m}[\Gamma_m]$. This identity identifies the
    finite-observation risk with the restriction of the continuum-level risk to lifted,
    sensor-dependent models.

    \emph{Formalization.} The two sides are the same integral, for every $\Gamma_m$ (no
    measurability or integrability hypothesis). -/)]
theorem risk_lift [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V) (μ : Measure Z)
    (obs : V → A) (g : V → Z → ℝ) (Γm : A → Z → ℝ) :
    risk ν μ g (lift obs Γm) = riskObs ν μ obs g Γm := by
  /-- Both sides are the same integral. -/
  rfl

/-- `L̂_{n,q}[Γ_m^↑] = L̂_{m,n,q}[Γ_m]`. -/
theorem empRisk_lift {n q : ℕ} (obs : V → A) (g : V → Z → ℝ) (Γm : A → Z → ℝ)
    (S : BlockSample n q V Z) : empRisk g (lift obs Γm) S = empRiskObs obs g Γm S :=
  rfl

/-! ### Implementation errors -/

/-- The implementation error `ε_imp = sup_ω |L[embed ω] - L[b_ω]|` of an implementation
embedding `embed` of the class `b`, both indexed by the same parameter type. A real supremum:
see `bddAbove_implError`. -/
@[blueprint "def:no-impl-error"
  (title := /-- Implementation error -/)
  (statement := /-- Let $\mathfrak N_{\ell} \subset \{\Gamma : U_0 \to U_M\}$ and let
    $\operatorname{embed}:\mathcal B^{\Omega_{\rm eq}}_{\ell}\to\mathfrak N_{\ell}$ be an
    implementation embedding from the abstract Picard class into the implementation class.
    Define the implementation error by
    $\varepsilon_{\rm imp}:=\sup_{b\in\mathcal B^{\Omega_{\rm eq}}_{\ell}}
      |L[\operatorname{embed} b]-L[b]|$.

    \emph{Formalization.} The class and the embedding are families indexed by the parameter
    $\omega$ (the embedding of the torus example is defined through $F$, and
    $\omega\mapsto b_{\omega,\ell}$ is not injective), and the supremum is over the
    parameters. -/)]
noncomputable def implError [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    (μ : Measure Z) (g : V → Z → ℝ) (b embed : ι → V → Z → ℝ) : ℝ :=
  ⨆ i, |risk ν μ g (embed i) - risk ν μ g (b i)|

/-- The finite-observation implementation error
`ε_imp^m = sup_{(ω,E)} |L_m[embed_m (ω,E)] - L_m[b_{ω,E}]|`. -/
@[blueprint "def:no-impl-error-obs"
  (title := /-- Finite-observation implementation error -/)
  (statement := /-- Let
    $\mathfrak N_{m,\ell}\subset\{\Gamma_m : \mathbb R^m \times Q_T \to \mathbb R\}$ and let
    $\operatorname{embed}_m:\mathcal B^{\Omega_{\rm eq}}_{m,\ell}\to\mathfrak N_{m,\ell}$ be an
    implementation embedding. Define
    $\varepsilon_{\rm imp}^{m}:=\sup_{b\in\mathcal B^{\Omega_{\rm eq}}_{m,\ell}}
      |L_m[\operatorname{embed}_m b]-L_m[b]|$.

    \emph{Formalization.} The class and the embedding are indexed by the pairs
    $(\omega,E)$. -/)]
noncomputable def implErrorObs [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    (μ : Measure Z) (obs : V → A) (g : V → Z → ℝ) (b embed : ι → A → Z → ℝ) : ℝ :=
  ⨆ i, |riskObs ν μ obs g (embed i) - riskObs ν μ obs g (b i)|

theorem implError_lift [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V) (μ : Measure Z)
    (obs : V → A) (g : V → Z → ℝ) (b embed : ι → A → Z → ℝ) :
    implError ν μ g (fun i => lift obs (b i)) (fun i => lift obs (embed i)) =
      implErrorObs ν μ obs g b embed :=
  rfl

/-- The supremum defining `implError` is bounded when the target, the class and the embedded
predictors take values in `[-M, M]`: every risk lies in `[0, 4M²]`. -/
theorem bddAbove_implError [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V) (μ : Measure Z)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {g : V → Z → ℝ} {b embed : ι → V → Z → ℝ}
    {M : ℝ} (hg : ∀ v z, |g v z| ≤ M) (hb : ∀ i v z, |b i v z| ≤ M)
    (hembed : ∀ i v z, |embed i v z| ≤ M) :
    BddAbove (Set.range fun i => |risk ν μ g (embed i) - risk ν μ g (b i)|) := by
  refine ⟨4 * M ^ 2, ?_⟩
  rintro _ ⟨i, rfl⟩
  have h1 := risk_nonneg ν μ g (embed i)
  have h2 := risk_nonneg ν μ g (b i)
  have h3 := risk_le ν μ (hembed i) hg
  have h4 := risk_le ν μ (hb i) hg
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `L[embed ω] ≤ L[b_ω] + ε_imp` for `[-M, M]`-valued functions. -/
theorem risk_embed_le_add_implError [MeasurableSpace V] [MeasurableSpace Z] (ν : Measure V)
    (μ : Measure Z) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {g : V → Z → ℝ}
    {b embed : ι → V → Z → ℝ} {M : ℝ} (hg : ∀ v z, |g v z| ≤ M) (hb : ∀ i v z, |b i v z| ≤ M)
    (hembed : ∀ i v z, |embed i v z| ≤ M) (i : ι) :
    risk ν μ g (embed i) ≤ risk ν μ g (b i) + implError ν μ g b embed := by
  have h := le_ciSup (bddAbove_implError ν μ hg hb hembed) i
  have h' := le_abs_self (risk ν μ g (embed i) - risk ν μ g (b i))
  unfold implError
  linarith

/-! ### Reconstruction error -/

/-- The squared reconstruction error `𝔼_{u₀ ∼ Π} ‖E(P_m u₀) - u₀‖²` of one reconstruction map
`E : A → V`. A Bochner integral: the theorems assume integrability of the integrand. -/
@[blueprint "def:no-rec-error-fixed"
  (title := /-- Reconstruction error of a reconstruction map -/)
  (statement := /-- For a reconstruction map $E:\mathbb R^m\to U_{0}$, its squared
    reconstruction error is
    $\mathbb E_{u_0\sim\Pi}[\|E(P_m u_0)-u_0\|_{L^\infty(D)}^2]$. -/)]
noncomputable def recErrorSq [MeasurableSpace V] [PseudoMetricSpace V] (ν : Measure V)
    (obs : V → A) (E : A → V) : ℝ :=
  ∫ v, dist (E (obs v)) v ^ 2 ∂ν

/-- The reconstruction error
`ε_rec²(m) = inf_{E ∈ 𝓔_m} 𝔼_{u₀ ∼ Π} ‖E(P_m u₀) - u₀‖²` of a class `𝓔` of reconstruction
maps. A real infimum over the subtype `↥𝓔` (bounded below by `0`). -/
@[blueprint "def:no-rec-error"
  (title := /-- Reconstruction error -/)
  (statement := /-- The reconstruction error is defined by
    $\varepsilon_{\rm rec}^2(m):=\inf_{E\in\mathcal E_m}
      \mathbb E_{u_0\sim\Pi}[\|E(P_m u_0)-u_0\|_{L^\infty(D)}^2]$. -/)]
noncomputable def recErrorSqInf [MeasurableSpace V] [PseudoMetricSpace V] (ν : Measure V)
    (obs : V → A) (𝓔 : Set (A → V)) : ℝ :=
  ⨅ E : 𝓔, recErrorSq ν obs E

theorem recErrorSq_nonneg [MeasurableSpace V] [PseudoMetricSpace V] (ν : Measure V)
    (obs : V → A) (E : A → V) : 0 ≤ recErrorSq ν obs E :=
  integral_nonneg fun _ => sq_nonneg _

theorem recErrorSqInf_le [MeasurableSpace V] [PseudoMetricSpace V] (ν : Measure V)
    (obs : V → A) {𝓔 : Set (A → V)} {E : A → V} (hE : E ∈ 𝓔) :
    recErrorSqInf ν obs 𝓔 ≤ recErrorSq ν obs E :=
  ciInf_le ⟨0, by rintro _ ⟨E', rfl⟩; exact recErrorSq_nonneg ν obs E'⟩ (⟨E, hE⟩ : 𝓔)

/-! ### Empirical risk minimizers -/

/-- `i` is an `η`-approximate empirical risk minimizer over the class `b` indexed by `ι`:
`L̂_{n,q}[b_i] ≤ L̂_{n,q}[b_{i'}] + η` for every parameter `i'`. The minimizer is a parameter,
not a function. -/
@[blueprint "def:no-approx-erm"
  (title := /-- Approximate empirical risk minimizer -/)
  (statement := /-- Let $\eta\ge0$. A parameter $\widehat\omega$ is an $\eta$-approximate
    empirical risk minimizer over the class $\{b_\omega\}$ on the sample if
    $\widehat L_{n,q}[b_{\widehat\omega}]\le \widehat L_{n,q}[b_{\omega}]+\eta$ for every
    $\omega$. For $\eta=0$ this is
    $\widehat b_{\ell}\in\operatorname*{argmin}_{b\in\mathcal B^{\Omega_{\rm eq}}_{\ell}}
      \widehat L_{n,q}[b]$. -/)]
def IsApproxERM {n q : ℕ} (g : V → Z → ℝ) (b : ι → V → Z → ℝ) (S : BlockSample n q V Z)
    (η : ℝ) (i : ι) : Prop :=
  ∀ i', empRisk g (b i) S ≤ empRisk g (b i') S + η

/-- `i` is an empirical risk minimizer over the class `b` indexed by `ι`:
`b_i ∈ argmin_{b ∈ 𝓑} L̂_{n,q}[b]`. -/
@[blueprint "def:no-erm"
  (title := /-- Empirical risk minimizer -/)
  (statement := /-- A parameter $\widehat\omega$ is an empirical risk minimizer over the class
    $\{b_\omega\}$ on the sample if
    $b_{\widehat\omega}\in\operatorname*{argmin}_{b}\widehat L_{n,q}[b]$, that is
    $\widehat L_{n,q}[b_{\widehat\omega}]\le \widehat L_{n,q}[b_{\omega}]$ for every
    $\omega$. -/)]
def IsERM {n q : ℕ} (g : V → Z → ℝ) (b : ι → V → Z → ℝ) (S : BlockSample n q V Z)
    (i : ι) : Prop :=
  ∀ i', empRisk g (b i) S ≤ empRisk g (b i') S

theorem isApproxERM_zero_iff {n q : ℕ} {g : V → Z → ℝ} {b : ι → V → Z → ℝ}
    {S : BlockSample n q V Z} {i : ι} : IsApproxERM g b S 0 i ↔ IsERM g b S i := by
  simp [IsApproxERM, IsERM]

theorem IsERM.isApproxERM {n q : ℕ} {g : V → Z → ℝ} {b : ι → V → Z → ℝ}
    {S : BlockSample n q V Z} {i : ι} (h : IsERM g b S i) {η : ℝ} (hη : 0 ≤ η) :
    IsApproxERM g b S η i :=
  fun i' => (h i').trans (le_add_of_nonneg_right hη)

/-! ### Separability of a class -/

/-- A class `b` indexed by `ι` is separable in the sup norm: a countable set of parameters is
dense for the uniform distance between the functions. This makes the suprema over the class
measurable. -/
@[blueprint "def:no-sup-separable"
  (title := /-- Sup-norm separable class -/)
  (statement := /-- A class $\{b_i:\mathcal X\times Q_T\to\mathbb R\}_{i\in I}$ is separable in
    the sup norm if there is a countable $D\subset I$ such that for every $i\in I$ and
    $\varepsilon>0$ there is $i'\in D$ with
    $\sup_{a,z}|b_i(a,z)-b_{i'}(a,z)|\le\varepsilon$. Then
    $\sup_{i\in I}$ of a quantity depending continuously on the values of $b_i$ equals
    $\sup_{i\in D}$, which is measurable. -/)]
def IsSupSeparable (b : ι → V → Z → ℝ) : Prop :=
  ∃ D : Set ι, D.Countable ∧ ∀ i, ∀ ε > (0 : ℝ), ∃ i' ∈ D, ∀ v z, |b i v z - b i' v z| ≤ ε

theorem isSupSeparable_of_countable [Countable ι] (b : ι → V → Z → ℝ) : IsSupSeparable b :=
  ⟨Set.univ, Set.countable_univ, fun i ε hε => ⟨i, Set.mem_univ i, fun v z => by simpa using hε.le⟩⟩

/-- A class `𝓔` of reconstruction maps `A → V` is separable for the uniform distance
`sup_a ‖E(a) - E'(a)‖`: a countable subclass is dense. Together with separability of
`(Ω_eq, d_Ω)` it makes the finite-observation Picard class sup-norm separable. -/
@[blueprint "def:no-uniformly-separable"
  (title := /-- Separable class of reconstruction maps -/)
  (statement := /-- A class $\mathcal E_m\subset\{E:\mathbb R^m\to U_{0,R}\}$ of reconstruction
    maps is separable for the uniform distance if there is a countable
    $\mathcal D\subset\mathcal E_m$ such that for every $E\in\mathcal E_m$ and
    $\varepsilon>0$ there is $E'\in\mathcal D$ with
    $\sup_{a}\|E(a)-E'(a)\|_{L^\infty(D)}\le\varepsilon$. -/)]
def IsUniformlySeparable [PseudoMetricSpace V] (𝓔 : Set (A → V)) : Prop :=
  ∃ D : Set (A → V), D ⊆ 𝓔 ∧ D.Countable ∧
    ∀ E ∈ 𝓔, ∀ ε > (0 : ℝ), ∃ E' ∈ D, ∀ a, dist (E a) (E' a) ≤ ε

theorem isUniformlySeparable_of_countable [PseudoMetricSpace V] {𝓔 : Set (A → V)}
    (h : 𝓔.Countable) : IsUniformlySeparable 𝓔 :=
  ⟨𝓔, subset_rfl, h, fun E hE ε hε => ⟨E, hE, fun a => by simpa using hε.le⟩⟩

end NeuralOperator
