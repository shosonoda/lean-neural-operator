import NeuralOperator.Torus.FNO
import NeuralOperator.ToMathlib.TorusSobolev
import NeuralOperator.ToMathlib.FejerHolder
import NeuralOperator.ToMathlib.TorusHeatSmoothing

/-!
# Sobolev initial data on the torus: definitions (Section 7, Appendix F.1)

Definition module for the set of initial data of Section 7 of the paper,

  `U₀ = {u₀ ∈ H^{s₀}(𝕋^d) : ‖u₀‖_{H^{s₀}} ≤ R₀} ⊂ U_{0,R}`,   `s₀ > d / 2`,

and for the constant `C_{γ,d,s₀}` of the explicit Fourier truncation rate
(`prop:F:fourier-rate`). It imports the definition module of the Picard-type FNO and the three
general modules whose definitions it uses (the Sobolev ball, the constant of the Fejér rate, the
constant of the Hölder smoothing estimate of the heat semigroup), and no theorem module of the
torus example. The statements about these objects are in
`NeuralOperator/Torus/FourierRate.lean` and `NeuralOperator/Torus/ParameterScaling.lean`.

## Encoding

* **`U₀`** is `sobolevData d R s₀ R₀`, the set of the elements `u₀` of `U_{0,R}`
  (`InitialData (UnitAddTorus (Fin d)) R`, the closed ball of radius `R` of `C(𝕋^d)`) whose
  underlying function belongs to the Sobolev ball `UnitAddTorus.sobolevBall s₀ R₀`
  (`NeuralOperator/ToMathlib/TorusSobolev.lean`, where the normalization of the `H^s` norm on the
  unit torus is discussed): the Sobolev ball **intersected with** `U_{0,R}`.
* **The inclusion `U₀ ⊂ U_{0,R}`** is an assumption of the paper (a condition on `R₀`). By the
  Sobolev embedding `‖f‖_∞ ≤ C_∞(d, s₀) ‖f‖_{H^{s₀}}` it holds as soon as
  `sobolevSupConst (Fin d) s₀ * R₀ ≤ R`; then `sobolevData` is the whole Sobolev ball
  (`image_val_sobolevData`, `exists_mem_sobolevData_of_mem_sobolevBall`). Without this condition
  the theorems hold for the intersection, so the condition is not a hypothesis of any theorem.
* **Compactness.** For `s₀ > d / 2` the set `sobolevData d R s₀ R₀` is a compact subset of
  `U_{0,R}` (`isCompact_sobolevData`): the hypothesis `IsCompact U₀` of the theorems of
  `NeuralOperator/Torus/Implementation.lean` is satisfied by the paper's `U₀`.
* **The constant** `fourierRateConst d s₀ γ` is the paper's `C_{γ,d,s₀}`:

    `C_{γ,d,s₀} = C_γ · d · max (C^{Sob}_{γ,d,s₀}, C^{heat}_{γ,d} / (1 - γ/2))`,

  with `C_γ = fejerMomentConst γ = 1 + 1/(2(1-γ))` (Fejér rate for Hölder functions),
  `C^{Sob} = sobolevHolderConst (Fin d) s₀ γ` (Sobolev embedding `H^{s₀} ⊂ C^{0,γ}`) and
  `C^{heat} = heatHolderConst (Fin d) γ = 2 d π^{γ/2}` (Hölder smoothing of the heat semigroup);
  `1/(1 - γ/2)` comes from `∫₀ᵗ (t - τ)^{-γ/2} dτ = t^{1-γ/2} / (1 - γ/2)`. It is nonnegative
  for `γ < 1` and positive for `d ≥ 1`, `0 < γ < 1`, `γ < s₀ - d/2`; for `d = 0` the torus is a
  point and the constant is `0`.
-/

open Set Metric
open scoped NNReal

namespace NeuralOperator

namespace Torus

/-! ### The Sobolev ball of initial data -/

/-- The set of initial data `U₀ = {u₀ ∈ H^{s₀}(𝕋^d) : ‖u₀‖_{H^{s₀}} ≤ R₀}` of Section 7, as a
subset of `U_{0,R}`: the elements of `U_{0,R}` that belong to the Sobolev ball of order `s₀`
and radius `R₀`. -/
@[blueprint "def:torus-sobolev-data"
  (title := /-- Sobolev ball of initial data -/)
  (statement := /-- Let $s_0>d/2$ and
    \[
      U_0:=\{u_0\in H^{s_0}(\mathbb T^d):\|u_0\|_{H^{s_0}}\le R_0\}\subset U_{0,R}.
    \]

    \emph{Formalization.} $U_0$ is the set of the $u_0\in U_{0,R}$ (continuous functions with
    $\|u_0\|_{L^\infty(\mathbb T^d)}\le R$) that belong to the Sobolev ball of order $s_0$ and
    radius $R_0$ of the unit torus (Definition \ref{def:torus-sobolev-ball}): the Sobolev ball
    intersected with $U_{0,R}$. The inclusion $U_0\subset U_{0,R}$, which the paper assumes,
    holds when $C_\infty(d,s_0)R_0\le R$ (Lemma \ref{lem:torus-sobolev-data-inclusion}); it is
    not a hypothesis of the theorems, which hold for the intersection. The definition is made
    for all real $s_0$, $R_0$, $R$; the set is empty if $R_0<0$ or $R<0$. -/)]
def sobolevData (d : ℕ) (R s₀ R₀ : ℝ) : Set (InitialData (UnitAddTorus (Fin d)) R) :=
  {u₀ | u₀.val ∈ UnitAddTorus.sobolevBall s₀ R₀}

section SobolevData

variable {d : ℕ} {R s₀ R₀ : ℝ}

@[blueprint "lem:torus-sobolev-data-mem"
  (title := /-- Membership in the Sobolev ball of initial data -/)
  (statement := /-- An element $u_0\in U_{0,R}$ belongs to $U_0$ if and only if the function
    $u_0$ belongs to the Sobolev ball of order $s_0$ and radius $R_0$. -/)]
theorem mem_sobolevData_iff {u₀ : InitialData (UnitAddTorus (Fin d)) R} :
    u₀ ∈ sobolevData d R s₀ R₀ ↔ u₀.val ∈ UnitAddTorus.sobolevBall s₀ R₀ := Iff.rfl

/-- The radius of a nonempty Sobolev ball of initial data is nonnegative. -/
@[blueprint "lem:torus-sobolev-data-radius-nonneg"
  (statement := /-- If $U_0$ is nonempty, then $R_0\ge0$. -/)]
theorem nonneg_of_mem_sobolevData {u₀ : InitialData (UnitAddTorus (Fin d)) R}
    (hu₀ : u₀ ∈ sobolevData d R s₀ R₀) : 0 ≤ R₀ :=
  UnitAddTorus.nonneg_of_mem_sobolevBall hu₀

/-- The elements of `U₀` are the elements of the Sobolev ball of sup norm at most `R`. -/
@[blueprint "lem:torus-sobolev-data-image"
  (title := /-- The Sobolev ball of initial data as a set of functions -/)
  (statement := /-- As a set of functions, $U_0$ is the intersection of the Sobolev ball of
    order $s_0$ and radius $R_0$ with the ball $\{f\in C(\mathbb T^d):\|f\|_\infty\le R\}$. -/)]
theorem image_val_sobolevData_eq_inter :
    Subtype.val '' sobolevData d R s₀ R₀ =
      UnitAddTorus.sobolevBall s₀ R₀ ∩ closedBall (0 : C(UnitAddTorus (Fin d), ℝ)) R := by
  ext f
  constructor
  · rintro ⟨u₀, hu₀, rfl⟩
    exact ⟨hu₀, u₀.property⟩
  · rintro ⟨hf, hfR⟩
    exact ⟨⟨f, hfR⟩, hf, rfl⟩

/-- **The inclusion `U₀ ⊂ U_{0,R}`**: if `C_∞(d, s₀) R₀ ≤ R` (and `s₀ > d/2`), every element of
the Sobolev ball of radius `R₀` has sup norm at most `R`, so it is (the function of) an element
of `sobolevData d R s₀ R₀`. -/
@[blueprint "lem:torus-sobolev-data-inclusion"
  (title := /-- The inclusion $U_0\subset U_{0,R}$ -/)
  (statement := /-- Let $s_0>d/2$ and $C_\infty(d,s_0)R_0\le R$, where
    $C_\infty(d,s_0)=\bigl(\sum_{\xi\in\mathbb Z^d}(1+|\xi|^2)^{-s_0}\bigr)^{1/2}$ is the constant
    of the Sobolev embedding $H^{s_0}(\mathbb T^d)\subset C(\mathbb T^d)$
    (Lemma \ref{lem:torus-sobolev-sup}). Then every $f$ in the Sobolev ball of order $s_0$
    and radius $R_0$ satisfies $\|f\|_{L^\infty(\mathbb T^d)}\le R$: the inclusion
    $U_0=\{u_0\in H^{s_0}(\mathbb T^d):\|u_0\|_{H^{s_0}}\le R_0\}\subset U_{0,R}$ assumed in
    Section 7 holds, and the set $U_0$ of the formalization is the whole Sobolev ball. -/)]
theorem exists_mem_sobolevData_of_mem_sobolevBall (hs : (d : ℝ) / 2 < s₀)
    (hR : UnitAddTorus.sobolevSupConst (Fin d) s₀ * R₀ ≤ R) {f : C(UnitAddTorus (Fin d), ℝ)}
    (hf : f ∈ UnitAddTorus.sobolevBall s₀ R₀) :
    ∃ u₀ ∈ sobolevData d R s₀ R₀, u₀.val = f := by
  /-- By the Sobolev embedding, $\|f\|_\infty\le C_\infty(d,s_0)R_0\le R$, so $f\in U_{0,R}$. -/
  have hs' : (Fintype.card (Fin d) : ℝ) / 2 < s₀ := by rwa [Fintype.card_fin]
  have h1 := UnitAddTorus.norm_le_of_mem_sobolevBall hs' hf
  exact ⟨⟨f, mem_closedBall_zero_iff.2 (h1.trans hR)⟩, hf, rfl⟩

/-- Under the condition `C_∞(d, s₀) R₀ ≤ R`, the set `sobolevData d R s₀ R₀` is the whole
Sobolev ball, as a set of functions. -/
@[blueprint "lem:torus-sobolev-data-eq-ball"
  (title := /-- The Sobolev ball of initial data is the whole Sobolev ball -/)
  (statement := /-- If $s_0>d/2$ and $C_\infty(d,s_0)R_0\le R$, then, as a set of
    functions, $U_0$ is the Sobolev ball of order $s_0$ and radius $R_0$. -/)]
theorem image_val_sobolevData (hs : (d : ℝ) / 2 < s₀)
    (hR : UnitAddTorus.sobolevSupConst (Fin d) s₀ * R₀ ≤ R) :
    Subtype.val '' sobolevData d R s₀ R₀ = UnitAddTorus.sobolevBall s₀ R₀ := by
  refine Subset.antisymm ?_ fun f hf => ?_
  · rintro _ ⟨u₀, hu₀, rfl⟩
    exact hu₀
  · obtain ⟨u₀, hu₀, rfl⟩ := exists_mem_sobolevData_of_mem_sobolevBall hs hR hf
    exact ⟨u₀, hu₀, rfl⟩

/-- **Compactness of `U₀`**: for `s₀ > d/2` the Sobolev ball of initial data is a compact
subset of `U_{0,R}` (the compact Sobolev embedding `H^{s₀}(𝕋^d) ⋐ C(𝕋^d)`). -/
@[blueprint "lem:torus-sobolev-data-compact"
  (title := /-- Compactness of the Sobolev ball of initial data -/)
  (statement := /-- Let $s_0>d/2$. Then
    $U_0=\{u_0\in H^{s_0}(\mathbb T^d):\|u_0\|_{H^{s_0}}\le R_0\}$ (intersected with
    $U_{0,R}$) is a compact subset of $U_{0,R}$ for the sup norm: ``$U_0$ is compact in
    $C(\mathbb T^d)$'' in the proof of Theorem \ref{thm:torus-implementation-error}. No
    condition on $R$ and $R_0$ is needed. -/)]
theorem isCompact_sobolevData (hs : (d : ℝ) / 2 < s₀) (R R₀ : ℝ) :
    IsCompact (sobolevData d R s₀ R₀) := by
  /-- The Sobolev ball is compact in $C(\mathbb T^d)$ (Lemma \ref{lem:torus-sobolev-compact}),
  and $U_{0,R}$ is a closed subset of $C(\mathbb T^d)$
  (Definition \ref{def:no-compact-initial-data}). -/
  have hs' : (Fintype.card (Fin d) : ℝ) / 2 < s₀ := by rwa [Fintype.card_fin]
  exact isCompact_initialData_of_isCompact R (UnitAddTorus.isCompact_sobolevBall hs' R₀)

/-- Non-vacuity: the zero function belongs to `U₀` for all `R, R₀ ≥ 0`. -/
@[blueprint "lem:torus-sobolev-data-zero"
  (title := /-- The Sobolev ball of initial data is nonempty -/)
  (statement := /-- For $R\ge0$ and $R_0\ge0$, the zero function belongs to $U_0$. -/)]
theorem zero_mem_sobolevData (d : ℕ) (s₀ : ℝ) {R R₀ : ℝ} (hR : 0 ≤ R) (hR₀ : 0 ≤ R₀) :
    (⟨0, mem_closedBall_self hR⟩ : InitialData (UnitAddTorus (Fin d)) R) ∈
      sobolevData d R s₀ R₀ :=
  UnitAddTorus.zero_mem_sobolevBall s₀ hR₀

/-- Non-vacuity: the constant functions `c` with `|c| ≤ min R R₀` belong to `U₀`, so `U₀` is
not reduced to the zero function when `R, R₀ > 0`. -/
@[blueprint "lem:torus-sobolev-data-const"
  (title := /-- Constants in the Sobolev ball of initial data -/)
  (statement := /-- For every real $c$ with $|c|\le R$ and $|c|\le R_0$, the
    constant function $c$ belongs to $U_0$; in particular $U_0$ contains nonzero functions
    when $R,R_0>0$. -/)]
theorem const_mem_sobolevData (d : ℕ) (s₀ : ℝ) {R R₀ c : ℝ} (hcR : |c| ≤ R) (hcR₀ : |c| ≤ R₀) :
    ∃ u₀ ∈ sobolevData d R s₀ R₀, u₀.val = ContinuousMap.const (UnitAddTorus (Fin d)) c := by
  have h1 : ContinuousMap.const (UnitAddTorus (Fin d)) c ∈
      closedBall (0 : C(UnitAddTorus (Fin d), ℝ)) R := by
    rw [mem_closedBall_zero_iff, ContinuousMap.norm_le _ ((abs_nonneg c).trans hcR)]
    intro x
    rw [ContinuousMap.const_apply, Real.norm_eq_abs]
    exact hcR
  exact ⟨⟨_, h1⟩, UnitAddTorus.sobolevBall_mono s₀ hcR₀ (UnitAddTorus.const_mem_sobolevBall s₀ c),
    rfl⟩

end SobolevData

/-! ### The constant of the explicit Fourier truncation rate -/

/-- The constant `C_{γ,d,s₀}` of the explicit Fourier truncation rate (`prop:F:fourier-rate`):
`C_γ · d · max (C^{Sob}_{γ,d,s₀}, C^{heat}_{γ,d} / (1 - γ/2))`. -/
@[blueprint "def:torus-fourier-rate-const"
  (title := /-- Constant of the explicit Fourier truncation rate -/)
  (statement := /-- For $0<\gamma<\min\{s_0-d/2,1\}$ put
    \[
      C_{\gamma,d,s_0}:=C_\gamma\,d\,
      \max\Bigl\{C^{\rm Sob}_{\gamma,d,s_0},\ \frac{C^{\rm heat}_{\gamma,d}}{1-\gamma/2}\Bigr\},
    \]
    where $C_\gamma=1+\frac1{2(1-\gamma)}$ is the constant of the Fej\'er rate for H\"older
    functions (Definition \ref{def:fejer-holder-moment-const}),
    $C^{\rm Sob}_{\gamma,d,s_0}=2(\pi\sqrt d)^\gamma
      \bigl(\sum_{\xi\in\mathbb Z^d}(1+|\xi|^2)^{-(s_0-\gamma)}\bigr)^{1/2}$
    is the constant of the Sobolev embedding $H^{s_0}\subset C^{0,\gamma}$
    (Definition \ref{def:torus-sobolev-holder-const}) and
    $C^{\rm heat}_{\gamma,d}=2d\,\pi^{\gamma/2}$ is the constant of the H\"older smoothing
    estimate of the heat semigroup (Definition \ref{def:torus-heat-holder-const}). This is the
    constant $C_{\gamma,d,s_0}$ of Proposition \ref{prop:F:fourier-rate}, in the normalization
    of the unit torus; it depends on $\gamma$, $d$ and $s_0$ only. -/)]
noncomputable def fourierRateConst (d : ℕ) (s₀ γ : ℝ) : ℝ :=
  UnitAddTorus.fejerMomentConst γ * d *
    max (UnitAddTorus.sobolevHolderConst (Fin d) s₀ γ)
      (UnitAddTorus.heatHolderConst (Fin d) γ / (1 - γ / 2))

@[blueprint "lem:torus-fourier-rate-const-nonneg"
  (title := /-- The constant of the Fourier truncation rate is nonnegative -/)
  (statement := /-- For $\gamma<1$ and all $d\ge0$, $s_0\in\mathbb R$,
    $C_{\gamma,d,s_0}\ge0$. -/)]
theorem fourierRateConst_nonneg (d : ℕ) (s₀ : ℝ) {γ : ℝ} (hγ1 : γ < 1) :
    0 ≤ fourierRateConst d s₀ γ :=
  mul_nonneg (mul_nonneg (UnitAddTorus.fejerMomentConst_pos hγ1).le (Nat.cast_nonneg d))
    (le_max_of_le_left (UnitAddTorus.sobolevHolderConst_nonneg s₀ γ))

/-- The constant of the Fourier truncation rate is positive in dimension `d ≥ 1` (for `d = 0`
the torus is a point and the constant is `0`). -/
@[blueprint "lem:torus-fourier-rate-const-pos"
  (title := /-- The constant of the Fourier truncation rate is positive -/)
  (statement := /-- For $d\ge1$ and $\gamma<1$ (in particular for
    $0<\gamma<\min\{s_0-d/2,1\}$), $C_{\gamma,d,s_0}>0$. For $d=0$ the torus is a point and
    $C_{\gamma,0,s_0}=0$. -/)]
theorem fourierRateConst_pos {d : ℕ} (hd : 0 < d) (s₀ : ℝ) {γ : ℝ} (hγ1 : γ < 1) :
    0 < fourierRateConst d s₀ γ := by
  /-- $C_\gamma\ge1$, $d\ge1$, and $C^{\rm heat}_{\gamma,d}/(1-\gamma/2)
  =2d\,\pi^{\gamma/2}/(1-\gamma/2)>0$. -/
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : 0 < UnitAddTorus.heatHolderConst (Fin d) γ / (1 - γ / 2) := by
    refine div_pos ?_ (by linarith)
    rw [UnitAddTorus.heatHolderConst, Fintype.card_fin]
    positivity
  exact mul_pos (mul_pos (UnitAddTorus.fejerMomentConst_pos hγ1) hd')
    (lt_max_of_lt_right h1)

/-- The first of the two constants in `fourierRateConst` (initial data). -/
@[blueprint "lem:torus-fourier-rate-const-ge-sobolev"
  (statement := /-- For $\gamma<1$,
    $C_\gamma\,d\,C^{\rm Sob}_{\gamma,d,s_0}\le C_{\gamma,d,s_0}$. -/)]
theorem fejerMomentConst_mul_sobolevHolderConst_le (d : ℕ) (s₀ : ℝ) {γ : ℝ} (hγ1 : γ < 1) :
    UnitAddTorus.fejerMomentConst γ * d * UnitAddTorus.sobolevHolderConst (Fin d) s₀ γ ≤
      fourierRateConst d s₀ γ :=
  mul_le_mul_of_nonneg_left (le_max_left _ _)
    (mul_nonneg (UnitAddTorus.fejerMomentConst_pos hγ1).le (Nat.cast_nonneg d))

/-- The second of the two constants in `fourierRateConst` (Duhamel term). -/
@[blueprint "lem:torus-fourier-rate-const-ge-heat"
  (statement := /-- For $\gamma<1$,
    $C_\gamma\,d\,C^{\rm heat}_{\gamma,d}/(1-\gamma/2)\le C_{\gamma,d,s_0}$. -/)]
theorem fejerMomentConst_mul_heatHolderConst_le (d : ℕ) (s₀ : ℝ) {γ : ℝ} (hγ1 : γ < 1) :
    UnitAddTorus.fejerMomentConst γ * d *
        (UnitAddTorus.heatHolderConst (Fin d) γ / (1 - γ / 2)) ≤
      fourierRateConst d s₀ γ :=
  mul_le_mul_of_nonneg_left (le_max_right _ _)
    (mul_nonneg (UnitAddTorus.fejerMomentConst_pos hγ1).le (Nat.cast_nonneg d))

end Torus

end NeuralOperator
