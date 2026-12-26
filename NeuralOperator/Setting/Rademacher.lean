import NeuralOperator.Setting.Risk

/-!
# Empirical Rademacher complexities, the empirical `L²` metric and entropy integrals

Definition module for the second paragraph of Section 5 and the paragraph "A more explicit
form" of the paper: the pointwise empirical Rademacher complexity `R̂^pt_S(𝓑)`, its
trajectory-normalized version `R̂_S(𝓑) = √q · R̂^pt_S(𝓑)`, the empirical metric `d_{S,2}`, the
covering numbers `N(𝓑, d_{S,2}, ε)` and the entropy integrals.

## Encoding

* A class is a family `b : ι → 𝒳 → Z → ℝ` indexed by parameters; the sample is a
  `BlockSample n q 𝒳 Z`. For the finite-observation class the sample is `S.mapInput P_m`.
* The expectation over the Rademacher variables `σ_{i,j}` is the uniform average over the
  `2^{nq}` sign patterns `σ : Fin n → Fin q → Bool` (`boolSign true = 1`, `boolSign false = -1`).
  Only Mathlib is used; the comparison with the Rademacher complexity of the library FoML is a
  lemma of a theorem module.
* `d_{S,2}` is realized as the Euclidean distance of the vectors
  `sampleVec S b = ((nq)^{-1/2} b(a_i, z_{i,j}))_{i,j}` (`dist_sampleVec`), so that
  `N(𝓑, d_{S,2}, ε)` is Mathlib's covering number of the set `empImage b S` of these vectors
  (`empCoveringNumber`): no sample-dependent metric on functions is needed. The covering number
  is internal (centers in the class), with closed balls.

## Junk values

* `empRademacherPt` contains a real supremum over the class. It is a genuine supremum when the
  class is nonempty and uniformly bounded on the sample (`bddAbove_rademacherSum`); theorems
  assume `|b i a z| ≤ M`.
* `empEntropy` and `PicardSystem.paramEntropy` are `log` of a covering number converted to a
  real number: they are `0` when the covering number is infinite. Theorems that use them assume
  finiteness of the covering numbers.
* `entropyIntegral` is an interval integral: `0` when the integrand is not interval-integrable.
  Theorems that use it assume `IntervalIntegrable`.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace NeuralOperator

variable {V Z ι : Type*} {n q : ℕ}

/-! ### Rademacher complexities -/

/-- The sign `±1` of a Boolean: `true ↦ 1`, `false ↦ -1`. A uniformly distributed Boolean gives
a Rademacher variable. -/
def boolSign (s : Bool) : ℝ := if s then 1 else -1

@[simp] theorem boolSign_true : boolSign true = 1 := rfl

@[simp] theorem boolSign_false : boolSign false = -1 := rfl

theorem abs_boolSign (s : Bool) : |boolSign s| = 1 := by cases s <;> simp

@[simp]
theorem boolSign_not (s : Bool) : boolSign (!s) = -boolSign s := by cases s <;> simp

/-- The Rademacher sum `(1/(nq)) ∑_{i,j} σ_{i,j} f(a_i, z_{i,j})` of a function `f` on the
sample `S`, for a sign pattern `σ`. -/
noncomputable def rademacherSum (σ : Fin n → Fin q → Bool) (f : V → Z → ℝ)
    (S : BlockSample n q V Z) : ℝ :=
  ((n : ℝ) * q)⁻¹ * ∑ i : Fin n, ∑ j : Fin q, boolSign (σ i j) * f (S i).1 ((S i).2 j)

/-- The pointwise empirical Rademacher complexity
`R̂^pt_S(𝓑) = 𝔼_σ sup_{b ∈ 𝓑} (1/(nq)) ∑_{i,j} σ_{i,j} b(a_i, z_{i,j})` of the class
`b : ι → V → Z → ℝ` on the block sample `S`: the average over all sign patterns of the supremum
of the Rademacher sums. -/
@[blueprint "def:no-rademacher-pt"
  (title := /-- Pointwise empirical Rademacher complexity -/)
  (statement := /-- Let $\mathcal X$ be an input space and let
    $\mathcal B\subset\{b:\mathcal X\times Q_T\to\mathbb R\}$. For a trajectory-level sample
    $\mathcal S_{n,q}^{\mathcal X}=\{(a_i,\{z_{i,j}\}_{j=1}^q)\}_{i=1}^n$, define the pointwise
    empirical Rademacher complexity by
    \[
      \widehat{\mathfrak R}^{\rm pt}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal B)
      :=\mathbb E_\sigma\left[\sup_{b\in\mathcal B}\frac1{nq}\sum_{i=1}^n\sum_{j=1}^q
        \sigma_{i,j} b(a_i,z_{i,j})\right],
    \]
    where $\{\sigma_{i,j}:1\le i\le n,1\le j\le q\}$ are independent Rademacher variables.

    \emph{Formalization.} $\mathbb E_\sigma$ is the average over the $2^{nq}$ sign patterns,
    and the class is a family indexed by its parameters. -/)]
noncomputable def empRademacherPt (b : ι → V → Z → ℝ) (S : BlockSample n q V Z) : ℝ :=
  ((2 : ℝ) ^ (n * q))⁻¹ * ∑ σ : Fin n → Fin q → Bool, ⨆ i : ι, rademacherSum σ (b i) S

/-- The trajectory-normalized empirical Rademacher complexity
`R̂_S(𝓑) = √q · R̂^pt_S(𝓑) = 𝔼_σ sup_{b ∈ 𝓑} (1/(n√q)) ∑_{i,j} σ_{i,j} b(a_i, z_{i,j})`.
The paper's `R̂^{Ω_eq}` is `empRademacher (fun ω => P.b ω ℓ) S`, and `R̂_m^{Ω_eq}` is
`empRademacher (fun i : Ω × 𝓔 => P.bObs i.1 i.2 ℓ) (S.mapInput P_m)`. -/
@[blueprint "def:no-rademacher"
  (title := /-- Trajectory-normalized empirical Rademacher complexity -/)
  (statement := /-- In the bounds we use the trajectory-normalized version
    \[
      \widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal B)
      :=\sqrt q\,\widehat{\mathfrak R}^{\rm pt}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal B)
      =\mathbb E_\sigma\left[\sup_{b\in\mathcal B}\frac1{n\sqrt q}\sum_{i=1}^n\sum_{j=1}^q
        \sigma_{i,j} b(a_i,z_{i,j})\right].
    \]
    We use the following shorthand:
    $\widehat{\mathfrak R}^{\Omega_{\rm eq}}
      :=\widehat{\mathfrak R}_{\mathcal S_{n,q}^{U_0}}(\mathcal B^{\Omega_{\rm eq}}_{\ell})$ and
    $\widehat{\mathfrak R}_{m}^{\Omega_{\rm eq}}
      :=\widehat{\mathfrak R}_{\mathcal S_{n,q}^{P_m(U_0)}}(\mathcal B^{\Omega_{\rm eq}}_{m,\ell})$,
    with $\nu_{U_0}=\Pi$ and $\nu_{P_m(U_0)}=(P_m)_{\#}\Pi$. -/)]
noncomputable def empRademacher (b : ι → V → Z → ℝ) (S : BlockSample n q V Z) : ℝ :=
  √(q : ℝ) * empRademacherPt b S

/-- The Rademacher sums of a class that is bounded by `M` on the sample are bounded by `M`
(for `M ≥ 0`), so the supremum in `empRademacherPt` is a genuine supremum. -/
theorem abs_rademacherSum_le (σ : Fin n → Fin q → Bool) {f : V → Z → ℝ}
    (S : BlockSample n q V Z) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i j, |f (S i).1 ((S i).2 j)| ≤ M) :
    |rademacherSum σ f S| ≤ M := by
  have hsum : |∑ i : Fin n, ∑ j : Fin q, boolSign (σ i j) * f (S i).1 ((S i).2 j)| ≤
      (n : ℝ) * q * M := by
    calc |∑ i : Fin n, ∑ j : Fin q, boolSign (σ i j) * f (S i).1 ((S i).2 j)|
        ≤ ∑ i : Fin n, |∑ j : Fin q, boolSign (σ i j) * f (S i).1 ((S i).2 j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (q : ℝ) * M := by
          refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j : Fin q, |boolSign (σ i j) * f (S i).1 ((S i).2 j)|
              ≤ ∑ _j : Fin q, M := Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_boolSign, one_mul]; exact hf i j
            _ = (q : ℝ) * M := by simp
      _ = (n : ℝ) * q * M := by simp [mul_assoc]
  have hnq : 0 ≤ (n : ℝ) * q := by positivity
  rw [rademacherSum, abs_mul, abs_of_nonneg (inv_nonneg.2 hnq)]
  rcases hnq.eq_or_lt with h | h
  · rw [← h]; simpa using hM
  · rw [inv_mul_le_iff₀ h]; exact hsum

theorem bddAbove_rademacherSum (σ : Fin n → Fin q → Bool) {b : ι → V → Z → ℝ}
    (S : BlockSample n q V Z) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ k i j, |b k (S i).1 ((S i).2 j)| ≤ M) :
    BddAbove (Set.range fun k : ι => rademacherSum σ (b k) S) :=
  ⟨M, by rintro _ ⟨k, rfl⟩; exact (le_abs_self _).trans (abs_rademacherSum_le σ S hM (hb k))⟩

/-! ### The empirical `L²` metric and its covering numbers -/

/-- The empirical pointwise metric
`d_{S,2}(b, b') = ((1/(nq)) ∑_{i,j} |b(a_i, z_{i,j}) - b'(a_i, z_{i,j})|²)^{1/2}`. -/
@[blueprint "def:no-emp-dist"
  (title := /-- Empirical pointwise metric -/)
  (statement := /-- The empirical pointwise metric is
    \[
      d_{\mathcal S,2}(b,b'):=\left(\frac1{nq}\sum_{i=1}^n\sum_{j=1}^q
        |b(a_i,z_{i,j})-b'(a_i,z_{i,j})|^2\right)^{1/2}.
    \] -/)]
noncomputable def empDist (S : BlockSample n q V Z) (f f' : V → Z → ℝ) : ℝ :=
  √(((n : ℝ) * q)⁻¹ * ∑ i : Fin n, ∑ j : Fin q,
    (f (S i).1 ((S i).2 j) - f' (S i).1 ((S i).2 j)) ^ 2)

/-- The normalized vector of values `((nq)^{-1/2} f(a_i, z_{i,j}))_{i,j}` of a function on the
sample, in the Euclidean space `ℝ^{n × q}`. The Euclidean distance of two such vectors is
`d_{S,2}` (`dist_sampleVec`). -/
noncomputable def sampleVec (S : BlockSample n q V Z) (f : V → Z → ℝ) :
    EuclideanSpace ℝ (Fin n × Fin q) :=
  WithLp.toLp 2 fun p => (√((n : ℝ) * q))⁻¹ * f (S p.1).1 ((S p.1).2 p.2)

/-- `d_{S,2}` is the Euclidean distance of the normalized vectors of values. -/
theorem dist_sampleVec (S : BlockSample n q V Z) (f f' : V → Z → ℝ) :
    dist (sampleVec S f) (sampleVec S f') = empDist S f f' := by
  have hnq : 0 ≤ (n : ℝ) * q := by positivity
  rw [EuclideanSpace.dist_eq, empDist, Fintype.sum_prod_type, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sampleVec, Real.dist_eq]
  rw [← mul_sub, sq_abs, mul_pow, inv_pow, Real.sq_sqrt hnq]

/-- The set of normalized vectors of values of a class on the sample: the class `𝓑` as a subset
of `(ℝ^{n × q}, ‖·‖₂)`, isometric to `(𝓑, d_{S,2})`. -/
noncomputable def empImage (b : ι → V → Z → ℝ) (S : BlockSample n q V Z) :
    Set (EuclideanSpace ℝ (Fin n × Fin q)) :=
  Set.range fun i => sampleVec S (b i)

/-- The covering number `N(𝓑, d_{S,2}, ε)` of a class in the empirical metric, with values in
`ℕ∞`: the smallest number of members of the class whose closed `d_{S,2}`-balls of radius `ε`
cover the class. -/
@[blueprint "def:no-emp-covering"
  (title := /-- Empirical covering number -/)
  (statement := /-- $N(\mathcal B,d_{\mathcal S,2},\varepsilon)$ is the smallest number of
    elements $b_1,\dots,b_N\in\mathcal B$ such that every $b\in\mathcal B$ satisfies
    $d_{\mathcal S,2}(b,b_k)\le\varepsilon$ for some $k$ (possibly $\infty$).

    \emph{Formalization.} The class is mapped isometrically into $\mathbb R^{n\times q}$ by
    $b\mapsto((nq)^{-1/2}b(a_i,z_{i,j}))_{i,j}$, and the covering number is that of the
    image. -/)]
noncomputable def empCoveringNumber (b : ι → V → Z → ℝ) (S : BlockSample n q V Z) (ε : ℝ≥0) : ℕ∞ :=
  Metric.coveringNumber ε (empImage b S)

/-- The metric entropy `log N(𝓑, d_{S,2}, ε)` (`0` when the covering number is infinite, and
for `ε < 0` the radius is `0`). -/
@[blueprint "def:no-emp-entropy"
  (statement := /-- The empirical metric entropy of a class is
    $\varepsilon\mapsto\log N(\mathcal B,d_{\mathcal S,2},\varepsilon)$. -/)]
noncomputable def empEntropy (b : ι → V → Z → ℝ) (S : BlockSample n q V Z) (ε : ℝ) : ℝ :=
  Real.log ((empCoveringNumber b S ε.toNNReal).toNat : ℝ)

/-! ### Entropy integrals -/

/-- The entropy integral `∫_0^D √(H(ε)) dε` of an entropy bound `H`. Dudley's entropy integral
of a class on a sample is `entropyIntegral (empEntropy b S) (2 * M)`. -/
@[blueprint "def:no-entropy-integral"
  (title := /-- Entropy integral -/)
  (statement := /-- For a function $\mathcal H:(0,\infty)\to[0,\infty)$ (an upper bound of a
    metric entropy) and $D>0$, the entropy integral is
    $\int_0^{D}\sqrt{\mathcal H(\varepsilon)}\,d\varepsilon$.
    Dudley's entropy integral gives
    $\widehat{\mathfrak R}_{\mathcal S_{n,q}^{\mathcal X}}(\mathcal B)\lesssim
      n^{-1/2}\int_0^{2M}\sqrt{\log N(\mathcal B,d_{\mathcal S,2},\varepsilon)}\,d\varepsilon$. -/)]
noncomputable def entropyIntegral (H : ℝ → ℝ) (D : ℝ) : ℝ :=
  ∫ ε in (0 : ℝ)..D, √(H ε)

namespace PicardSystem

variable {Ω U : Type*} [PseudoMetricSpace V] [MetricSpace U] (P : PicardSystem Ω V U Z)

/-- The metric entropy `log N(Ω_eq, d_Ω, ε)` of the parameter space (`0` when the covering
number is infinite). -/
@[blueprint "def:no-param-entropy"
  (statement := /-- The metric entropy of the parameter space is
    $\varepsilon\mapsto\log N(\Omega_{\rm eq},d_\Omega,\varepsilon)$; an entropy bound is a
    function $\mathcal H_\Omega$ with
    $\log N(\Omega_{\rm eq},d_\Omega,\varepsilon)\le\mathcal H_\Omega(\varepsilon)$. -/)]
noncomputable def paramEntropy (ε : ℝ) : ℝ :=
  Real.log ((P.paramCoveringNumber ε.toNNReal).toNat : ℝ)

/-- The full-information entropy integral
`𝓘_Ω = ∫_0^{2M} √(H_Ω(c (1 - δ) ε)) dε` for an entropy bound `H_Ω` of `(Ω_eq, d_Ω)` and a
constant `c > 0`. -/
@[blueprint "def:no-entropy-integral-param"
  (title := /-- Full-information entropy integral -/)
  (statement := /-- If
    $\log N(\Omega_{\rm eq},d_\Omega,\varepsilon)\le\mathcal H_\Omega(\varepsilon)$,
    the full-information entropy integral is
    $\mathcal I_{\Omega}
    :=\int_0^{2M}\sqrt{\mathcal H_\Omega(c(1-\delta)\varepsilon)}\,d\varepsilon$,
    where $c>0$ is a constant. -/)]
noncomputable def entropyIntegral (H : ℝ → ℝ) (c : ℝ) : ℝ :=
  NeuralOperator.entropyIntegral (fun ε => H (c * (1 - P.δ) * ε)) (2 * P.M)

end PicardSystem

end NeuralOperator
