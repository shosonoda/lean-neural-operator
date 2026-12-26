import NeuralOperator.Torus.Defs
import NeuralOperator.ToMathlib.FejerKernel
import NeuralOperator.ToMathlib.PiecewiseAffine

/-!
# The Picard-type Fourier neural operator on the torus: definitions (Appendix F.2)

Definition module for the Picard-type Fourier neural operator of
Definition `def:F:picard-type-fno`: the Fejér approximation `S_N(t) = P_N e^{tΔ}` of the heat
semigroup, the approximate Picard map `𝒯^N_{ρ,u₀}`, the iterates `u^{(j)}_{N,ρ}[u₀]`, the operator
`Γ^FNO_{N,ℓ,ρ}`, the implementation class `𝔑^FNO_{N,ℓ,H}(M,L)`, the embedding
`embed_{N,η}` and the Fourier truncation error `a_N(ℓ)`. It imports the definition module of
the torus example and two `ToMathlib` modules (the Fejér operator, shallow ReLU networks), and no
theorem module of the library. The statements about these objects are in
`NeuralOperator/Torus/Implementation.lean`.

## Encoding

* **The Fejér operator** `P_N` (the tensor-product Fejér mean, `Fejer_proj`) is
  `UnitAddTorus.fejerCutoff (Fin d) N` on the unit torus
  (`NeuralOperator/ToMathlib/FejerKernel.lean`, where the normalization is discussed), and
  **the Fejér approximation of the heat semigroup** is
  `truncatedHeatSemigroup d N t = P_N ∘ e^{tΔ}`, a bounded operator on `C(𝕋^d)` for every real
  `t` (`truncated_heat_semigroup`; the Lean names keep the word "truncated" of the label).
  `truncatedDuhamel d N` is `𝒦_N[g](t) = ∫₀ᵗ S_N(t - τ) g(τ) dτ`.
* **ReLU networks and their size.** The paper does not define the size `H(ρ)` of a
  one-dimensional ReLU network. Here a network is a `ShallowReLU H`
  (`NeuralOperator/ToMathlib/PiecewiseAffine.lean`): one hidden layer of width `H`,
  `ρ(x) = c₀ + ∑ₖ aₖ max(wₖ x + bₖ, 0)`, and **the size is the width `H`**. "Size at most `H`"
  is "width `H`": a network of width `K ≤ H` is a network of width `H` with `H - K` zero
  units (`ShallowReLU.exists_eval_eq_of_le`, `reluClass_mono`).
* **The class `𝒩^ReLU_{H,M,L}`** is `reluClass H M L`, the set of networks `ρ : ShallowReLU H`
  with `ρ(0) = 0` and `Lip_{[-M,M]}(ρ) ≤ L`. The two conditions on a function `ℝ → ℝ` are
  `nonlinClass M L` (a set of functions on `ℝ`; nothing is required outside `[-M, M]`).
* **The network is not clamped** (`rem_clip`): `ρ(v)(τ, y) = ρ(v(τ, y))` with `ρ : ℝ → ℝ`
  itself, as in the paper, and not with the clamped extension used for `F ∈ 𝓕_{M,L}`.
* **The approximate Picard map** `approxPicardMap d N ρ u₀ : U_M → U_M` is
  `Duhamel.picardBall (truncatedHeatSemigroup d N) (superposition ρ) M u₀`
  (`eq:F:approx-picard-map`), for an arbitrary function `ρ : ℝ → ℝ`. **Values in `U_M`.** The
  paper proves in `rem_clip` that `𝒯^N_{ρ,u₀}` maps `U_M` into itself under `key_para`. The
  definition is total and does not use this: `Duhamel.picardBall` returns its argument when
  the Duhamel expression is not a continuous function of time with sup norm at most `M`
  (which can happen only if `key_para` fails or `ρ ∉ nonlinClass M L`). Under `key_para` and
  `ρ ∈ nonlinClass M L` it has the Duhamel form (`Torus.approxPicardMap_apply`, in
  `NeuralOperator/Torus/Implementation.lean`), so the FNO of the paper is not changed.
* **The FNO** `fno d N ℓ hM ρ : U_{0,R} → U_M` is the `ℓ`-th iterate `fnoIterate` from `0`
  (`def:F:picard-type-fno`, `PFNO`), defined on all of `U_{0,R} ⊇ U₀`; `hM : 0 ≤ M` is needed
  for `0 ∈ U_M`. `fnoPredictor` is the scalar predictor `(u₀, z) ↦ Γ^FNO(u₀)(z)`, the form in
  which the risk is evaluated, and `fnoClass` is the implementation class
  `𝔑^FNO_{N,ℓ,H}(M,L)` as a set of maps `U_{0,R} → U_M`.
* **The embedding** (`eq:F:embed-N-eta-thm74-corrected`). The paper fixes one representative
  `F` for each predictor `b = b_{F,ℓ}` and "chooses" a network `ρ_F` for it. Here the choice of
  the networks is a family `ρF : 𝓕_{M,L} → ShallowReLU H` (a hypothesis of the theorems, with
  `IsReLUApprox L η F (ρF F)` for all `F`), and
  `fnoEmbed d N ℓ hM ρF F = fnoPredictor d N ℓ hM (ρF F)` is indexed by all `F`, not by the
  function `b_{F,ℓ}` (`F ↦ b_{F,ℓ}` is not injective) and without a choice of representatives:
  the embedding of the paper is the restriction of this family to the chosen representatives,
  so a bound for all `F` is a bound for every choice.
* **The Fourier truncation error** `fourierError d h U₀ ℓ N` is the supremum
  `sup_{G ∈ 𝓕_{M,L}} sup_{u₀ ∈ U₀} ‖u^{(ℓ)}_{N,G,u₀} - u^{(ℓ)}_{G,u₀}‖_{L^∞(Q_T)}` of
  `eq:F:fourier-error-recursion` (the paper's `d_{N,ℓ}`, which is at most the paper's
  `a_N(ℓ)` of `eq:F:a-N-ell-definition`). It is the smallest admissible `a_N(ℓ)`, it does not
  depend on `η` or on the choice of `ρ_F`, and it is a supremum of numbers in `[0, 2M]`, so
  the real-valued `⨆` is the true supremum (`Torus.bddAbove_fourierError`).
* **`U₀`** is any subset of `U_{0,R}`; compactness (`IsCompact U₀`) is a hypothesis of the
  convergence `a_N(ℓ) → 0` only (`isCompact_initialData_of_isCompact` gives examples).
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal

namespace NeuralOperator

namespace Torus

/-! ### The Fejér approximation of the heat semigroup -/

/-- The Fejér approximation `S_N(t) = P_N e^{tΔ}` of the heat semigroup on `C(𝕋^d)`
(`truncated_heat_semigroup`): the Fourier multiplier `𝔪_N(ξ) e^{-t|ξ|²}`, supported in `Λ_N`. -/
@[blueprint "truncated_heat_semigroup"
  (title := /-- Fej\'er approximation of the heat semigroup -/)
  (statement := /-- We define the Fej\'er approximation of the heat semigroup by
    \[
      S_N(t)f:=P_Ne^{t\Delta_{\mathbb T^d}}f
      =\sum_{\xi\in\Lambda_N}\mathfrak m_N(\xi)e^{-t|\xi|^2}
        \langle\overline e_\xi,f\rangle_{\mathbb T^d}e_\xi .
    \]

    \emph{Formalization.} $S_N(t)$ is the composition of the Fej\'er operator $P_N$ and the
    heat semigroup, a bounded operator on $C(\mathbb T^d,\mathbb R)$ for every real $t$; the
    multiplier form is Lemma \ref{lem:tm-fejer-heat-characters}. -/)]
noncomputable def truncatedHeatSemigroup (d N : ℕ) (t : ℝ) :
    C(UnitAddTorus (Fin d), ℝ) →L[ℝ] C(UnitAddTorus (Fin d), ℝ) :=
  (UnitAddTorus.fejerCutoff (Fin d) N).comp (UnitAddTorus.heatSemigroup (Fin d) t)

@[blueprint "truncated_heat_semigroup"
  (statement := /-- (Formula.) $S_N(t)f=P_N(e^{t\Delta_{\mathbb T^d}}f)$. -/)]
theorem truncatedHeatSemigroup_apply (d N : ℕ) (t : ℝ) (f : C(UnitAddTorus (Fin d), ℝ)) :
    truncatedHeatSemigroup d N t f =
      UnitAddTorus.fejerCutoff (Fin d) N (UnitAddTorus.heatSemigroup (Fin d) t f) := rfl

/-- The truncated Duhamel operator `𝒦_N[g](t) = ∫₀ᵗ S_N(t - τ) g(τ) dτ`. -/
@[blueprint "def:no-truncated-duhamel"
  (title := /-- Truncated Duhamel operator -/)
  (statement := /-- For $g\in C([0,T];C(\mathbb T^d))$, define
    \[
      \mathcal K_N[g](t):=\int_0^tS_N(t-\tau)g(\tau)\,d\tau .
    \]
    Thus, $\mathcal K_N$ retains only finitely many spatial Fourier modes, while the time
    variable remains continuous. The operators $P_N$, $S_N(t)$ and $\mathcal K_N$ preserve
    real-valued functions.

    \emph{Formalization.} A Bochner integral in $C(\mathbb T^d,\mathbb R)$, for
    $g:\mathbb R\to C(\mathbb T^d,\mathbb R)$; the functions are real-valued from the
    start. -/)]
noncomputable def truncatedDuhamel (d N : ℕ) (g : ℝ → C(UnitAddTorus (Fin d), ℝ)) (t : ℝ) :
    C(UnitAddTorus (Fin d), ℝ) :=
  Duhamel.duhamelIntegral (truncatedHeatSemigroup d N) g t

@[blueprint "def:no-truncated-duhamel"
  (statement := /-- (Formula.) $\mathcal K_N[g](t)=\int_0^tS_N(t-\tau)g(\tau)\,d\tau$. -/)]
theorem truncatedDuhamel_eq (d N : ℕ) (g : ℝ → C(UnitAddTorus (Fin d), ℝ)) (t : ℝ) :
    truncatedDuhamel d N g t = ∫ τ in (0 : ℝ)..t, truncatedHeatSemigroup d N (t - τ) (g τ) := rfl

/-! ### The classes of one-dimensional nonlinearities and of ReLU networks -/

/-- The admissible one-dimensional nonlinearities of the Picard-type FNO: functions
`ρ : ℝ → ℝ` with `ρ(0) = 0` and `Lip_{[-M,M]}(ρ) ≤ L`. Nothing is required outside
`[-M, M]`. -/
@[blueprint "def:no-nonlin-class"
  (title := /-- Admissible nonlinearities -/)
  (statement := /-- A function $\rho:\mathbb R\to\mathbb R$ is an admissible nonlinearity
    (for $M$ and $L$) if
    \[
      \rho(0)=0,\quad{\rm Lip}_{[-M,M]}(\rho)\le L .
    \]
    No condition is imposed outside $[-M,M]$. -/)]
def nonlinClass (M : ℝ) (L : ℝ≥0) : Set (ℝ → ℝ) :=
  {ρ | ρ 0 = 0 ∧ LipschitzOnWith L ρ (Icc (-M) M)}

/-- The class `𝒩^ReLU_{H,M,L}` of one-dimensional ReLU networks of size (width) `H` with
`ρ(0) = 0` and `Lip_{[-M,M]}(ρ) ≤ L`. -/
@[blueprint "def:no-relu-class"
  (title := /-- The class of ReLU networks -/)
  (statement := /-- Let $H\in\mathbb N$. We denote by $\mathcal N_{H,M,L}^{\rm ReLU}$ the
    class of one-dimensional ReLU networks $\rho:\mathbb R\to\mathbb R$ with size at most $H$
    such that
    \[
      \rho(0)=0,\quad{\rm Lip}_{[-M,M]}(\rho)\le L .
    \]
    Only the network $\rho$ is trainable in the Picard-type FNO below; $\mathfrak m_N$ and
    $e^{-t|\xi|^2}$ are fixed by the PDE structure.

    \emph{Formalization.} The paper does not define the size. Here a network has one hidden
    layer, $\rho(x)=c_0+\sum_{k=1}^Ha_k\max\{w_kx+b_k,0\}$, and its size is the width $H$;
    a network of width $K\le H$ is a network of width $H$ (zero units), so ``size at most
    $H$'' is ``width $H$''. -/)]
def reluClass (H : ℕ) (M : ℝ) (L : ℝ≥0) : Set (ShallowReLU H) :=
  {ρ | ρ.eval ∈ nonlinClass M L}

section Classes

variable {M : ℝ} {L : ℝ≥0}

@[blueprint "def:no-nonlin-class"
  (statement := /-- (Membership.) $\rho$ is admissible iff $\rho(0)=0$ and $\rho$ is
    $L$-Lipschitz on $[-M,M]$. -/)]
theorem mem_nonlinClass_iff {ρ : ℝ → ℝ} :
    ρ ∈ nonlinClass M L ↔ ρ 0 = 0 ∧ LipschitzOnWith L ρ (Icc (-M) M) := Iff.rfl

@[blueprint "def:no-relu-class"
  (statement := /-- (Membership.) $\rho\in\mathcal N_{H,M,L}^{\rm ReLU}$ iff $\rho(0)=0$ and
    $\rho$ is $L$-Lipschitz on $[-M,M]$. -/)]
theorem mem_reluClass_iff {H : ℕ} {ρ : ShallowReLU H} :
    ρ ∈ reluClass H M L ↔ ρ.eval 0 = 0 ∧ LipschitzOnWith L ρ.eval (Icc (-M) M) := Iff.rfl

/-- An admissible nonlinearity is continuous on `[-M, M]`. -/
@[blueprint "def:no-nonlin-class"
  (statement := /-- (Continuity.) Every admissible nonlinearity is continuous on $[-M,M]$. -/)]
theorem continuousOn_of_mem_nonlinClass {ρ : ℝ → ℝ} (hρ : ρ ∈ nonlinClass M L) :
    ContinuousOn ρ (Icc (-M) M) :=
  hρ.2.continuousOn

/-- The clamped extension of `F ∈ 𝓕_{M,L}` is an admissible nonlinearity. -/
@[blueprint "def:no-nonlin-class"
  (statement := /-- (The class $\mathcal F_{M,L}$.) For $F\in\mathcal F_{M,L}$ the clamped
    extension $\overline F$ is an admissible nonlinearity. -/)]
theorem extend_mem_nonlinClass {F : C(Icc (-M) M, ℝ)} (hF : F ∈ lipClass M L) :
    extend F ∈ nonlinClass M L :=
  ⟨extend_zero hF, (lipschitzWith_extend hF.2).lipschitzOnWith⟩

/-- The class of ReLU networks is monotone in the width, as a class of functions: "size at most
`H`" is "width `H`". -/
@[blueprint "def:no-relu-class"
  (statement := /-- (Monotonicity in the size.) If $H\le H'$, every function of a network in
    $\mathcal N_{H,M,L}^{\rm ReLU}$ is the function of a network in
    $\mathcal N_{H',M,L}^{\rm ReLU}$. -/)]
theorem reluClass_mono {H H' : ℕ} (hH : H ≤ H') {ρ : ShallowReLU H} (hρ : ρ ∈ reluClass H M L) :
    ∃ ρ' : ShallowReLU H', ρ' ∈ reluClass H' M L ∧ ρ'.eval = ρ.eval := by
  obtain ⟨ρ', hρ'⟩ := ShallowReLU.exists_eval_eq_of_le hH ρ
  refine ⟨ρ', ?_, hρ'⟩
  rw [reluClass, mem_ofPred_eq, hρ']
  exact hρ

/-- The restriction of a function `ρ : ℝ → ℝ` to `[-M, M]` as an element of `C([-M, M])`
(total definition: `0` if `ρ` is not continuous on `[-M, M]`). -/
@[blueprint "def:no-nonlin-restrict"
  (title := /-- Restriction of a nonlinearity -/)
  (statement := /-- For $\rho:\mathbb R\to\mathbb R$ continuous on $[-M,M]$, the restriction
    $\rho|_{[-M,M]}\in C([-M,M])$. If $\rho$ is an admissible nonlinearity, then
    $\rho|_{[-M,M]}\in\mathcal F_{M,L}$: this is the sense of ``$\rho_F\in\mathcal F_{M,L}$ on
    $[-M,M]$'' in the proof of Theorem \ref{thm:F:implementation-error-restated}. (In Lean the
    definition is total: it is $0$ if $\rho$ is not continuous on $[-M,M]$.) -/)]
noncomputable def restrictNonlin (M : ℝ) (ρ : ℝ → ℝ) : C(Icc (-M) M, ℝ) :=
  open Classical in
  if h : ContinuousOn ρ (Icc (-M) M) then ⟨(Icc (-M) M).domRestrict ρ, h.domRestrict⟩ else 0

@[blueprint "def:no-nonlin-restrict"
  (statement := /-- (Values.) If $\rho$ is continuous on $[-M,M]$, then
    $\rho|_{[-M,M]}(x)=\rho(x)$ for $x\in[-M,M]$. -/)]
theorem restrictNonlin_apply {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc (-M) M)) (x : Icc (-M) M) :
    restrictNonlin M ρ x = ρ x := by
  rw [restrictNonlin, dite_eq_left hρ]
  rfl

/-- The restriction of an admissible nonlinearity to `[-M, M]` belongs to `𝓕_{M,L}`. -/
@[blueprint "def:no-nonlin-restrict"
  (statement := /-- (The class.) If $\rho$ is an admissible nonlinearity, then
    $\rho|_{[-M,M]}\in\mathcal F_{M,L}$. -/)]
theorem restrictNonlin_mem_lipClass {ρ : ℝ → ℝ} (hρ : ρ ∈ nonlinClass M L) :
    restrictNonlin M ρ ∈ lipClass M L := by
  have hc := continuousOn_of_mem_nonlinClass hρ
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [restrictNonlin_apply hc, hx]
    exact hρ.1
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [restrictNonlin_apply hc, restrictNonlin_apply hc]
    exact hρ.2.dist_le_mul x x.property y y.property

/-- On `[-M, M]`, the clamped extension of the restriction of `ρ` is `ρ`. -/
@[blueprint "def:no-nonlin-restrict"
  (statement := /-- (Extension of the restriction.) If $\rho$ is continuous on $[-M,M]$, then
    $\overline{\rho|_{[-M,M]}}(r)=\rho(r)$ for $r\in[-M,M]$. -/)]
theorem extend_restrictNonlin {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc (-M) M)) {r : ℝ}
    (hr : r ∈ Icc (-M) M) : extend (restrictNonlin M ρ) r = ρ r := by
  rw [extend_of_mem _ hr, restrictNonlin_apply hρ]

end Classes

/-! ### Two networks (non-vacuity) -/

/-- The zero network of width `H`. -/
@[blueprint "def:no-relu-class"
  (statement := /-- (Example.) The zero network of width $H$: all weights, biases and
    coefficients are $0$. -/)]
def zeroReLU (H : ℕ) : ShallowReLU H := ⟨0, 0, 0, 0⟩

@[simp]
theorem zeroReLU_eval (H : ℕ) (x : ℝ) : (zeroReLU H).eval x = 0 := by
  simp [zeroReLU, ShallowReLU.eval]

/-- Non-vacuity: the zero network belongs to `𝒩^ReLU_{H,M,L}` for all `H`, `M`, `L`. -/
@[blueprint "def:no-relu-class"
  (statement := /-- (Non-vacuity.) The zero network belongs to
    $\mathcal N^{\mathrm{ReLU}}_{H,M,L}$ for all $H$, $M$, $L$. -/)]
theorem zeroReLU_mem_reluClass (H : ℕ) (M : ℝ) (L : ℝ≥0) : zeroReLU H ∈ reluClass H M L := by
  refine ⟨zeroReLU_eval H 0, ?_⟩
  have h : (zeroReLU H).eval = fun _ => (0 : ℝ) := funext (zeroReLU_eval H)
  rw [h]
  exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.weaken zero_le

/-- The network `x ↦ max(x, 0) - max(-x, 0) = x` of width `2`. -/
@[blueprint "def:no-relu-class"
  (statement := /-- (Example.) The network $x\mapsto\max(x,0)-\max(-x,0)=x$ of width $2$. -/)]
def idReLU : ShallowReLU 2 := ⟨![1, -1], 0, ![1, -1], 0⟩

@[simp]
theorem idReLU_eval (x : ℝ) : idReLU.eval x = x := by
  simp only [idReLU, ShallowReLU.eval, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.zero_apply, add_zero, zero_add, one_mul, neg_mul]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (by linarith : -x ≤ 0)]
    ring
  · rw [max_eq_right hx, max_eq_left (by linarith : 0 ≤ -x)]
    ring

/-- Non-vacuity: the identity network belongs to `𝒩^ReLU_{2,M,1}` (the FNO of the linear
equation `∂ₜ u - Δ u = u`). -/
@[blueprint "def:no-relu-class"
  (statement := /-- (Non-vacuity.) The identity network belongs to
    $\mathcal N^{\mathrm{ReLU}}_{2,M,1}$ for every $M$: the class contains a nonzero
    nonlinearity (the linear reaction term $F(u)=u$). -/)]
theorem idReLU_mem_reluClass (M : ℝ) : idReLU ∈ reluClass 2 M 1 := by
  refine ⟨idReLU_eval 0, ?_⟩
  have h : idReLU.eval = fun x => x := funext idReLU_eval
  rw [h]
  exact LipschitzWith.id.lipschitzOnWith

/-! ### The approximate Picard map and the Picard-type FNO -/

/-- The approximate Picard map
`𝒯^N_{ρ,u₀}[v](t) = S_N(t) u₀ + 𝒦_N[ρ(v)](t)` on `U_M` (`eq:F:approx-picard-map`), for any
function `ρ : ℝ → ℝ`. Total definition: under `key_para` and `ρ ∈ nonlinClass M L` it has this
Duhamel form (`Torus.approxPicardMap_apply`). -/
@[blueprint "eq:F:approx-picard-map"
  (title := /-- Approximate Picard map -/)
  (statement := /-- For $\rho\in\mathcal N_{H,M,L}^{\rm ReLU}$ and $u_0\in U_{0,R}$, define
    the approximate Picard map by
    \[
      \mathcal T^N_{\rho,u_0}[v](t):=S_N(t)u_0+\mathcal K_N[\rho(v)](t),
    \]
    where $\rho(v)(\tau,y):=\rho(v(\tau,y))$.

    \emph{Formalization.} Defined for every $\rho:\mathbb R\to\mathbb R$ (not clamped) as a
    map $U_M\to U_M$ by a total definition: if the right-hand side is not a continuous
    function of $t$ with sup norm at most $M$, the value is a junk value. Under
    \eqref{key_para} and for admissible $\rho$ this does not happen
    (Remark \ref{rem_clip}). -/)]
noncomputable def approxPicardMap (d N : ℕ) {R M T : ℝ} (ρ : ℝ → ℝ)
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) (u : SolutionSpace (UnitAddTorus (Fin d)) T M) :
    SolutionSpace (UnitAddTorus (Fin d)) T M :=
  Duhamel.picardBall (truncatedHeatSemigroup d N) (Duhamel.superposition ρ) M u₀.val u

/-- The iterates `u^{(j)}_{N,ρ}[u₀]` of the Picard-type FNO: `u^{(0)} = 0`,
`u^{(j+1)} = 𝒯^N_{ρ,u₀}[u^{(j)}]`. -/
@[blueprint "def:F:picard-type-fno"
  (title := /-- Picard-type Fourier neural operator -/)
  (statement := /-- Let $N,\ell,H\in\mathbb N$ and $\rho\in\mathcal N_{H,M,L}^{\rm ReLU}$.
    For $u_0\in U_{0,R}$, define
    \[
      u^{(0)}_{N,\rho}[u_0]:=0,\quad
      u^{(j+1)}_{N,\rho}[u_0]:=\mathcal T^N_{\rho,u_0}\left[u^{(j)}_{N,\rho}[u_0]\right],
      \quad j=0,\cdots,\ell-1.
    \]
    That is,
    \[
      u^{(j+1)}_{N,\rho}[u_0](t)=S_N(t)u_0
        +\mathcal K_N\left[\rho\left(u^{(j)}_{N,\rho}[u_0]\right)\right](t).
    \]
    The $\ell$-step Picard-type Fourier neural operator
    $\Gamma^{\rm FNO}_{N,\ell,\rho}:U_0\to U_M$ is defined by
    \[
      \Gamma^{\rm FNO}_{N,\ell,\rho}(u_0):=u^{(\ell)}_{N,\rho}[u_0].
    \]
    The corresponding implementation class is
    \[
      \mathfrak N^{\rm FNO}_{N,\ell,H}(M,L)
      :=\left\{\Gamma^{\rm FNO}_{N,\ell,\rho}:\rho\in\mathcal N_{H,M,L}^{\rm ReLU}\right\}
    \]
    as a class of maps from $U_0$ to $U_M$.

    \emph{Formalization.} The iterates are defined for every function
    $\rho:\mathbb R\to\mathbb R$ and every $u_0\in U_{0,R}$ (so that the same definition
    serves for $\rho_F$ and for $G\in\mathcal F_{M,L}$), with values in $U_M$. -/)]
noncomputable def fnoIterate (d N : ℕ) {R M T : ℝ} (hM : 0 ≤ M) (ρ : ℝ → ℝ) (j : ℕ)
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) : SolutionSpace (UnitAddTorus (Fin d)) T M :=
  (approxPicardMap d N ρ u₀)^[j] (SolutionSpace.zero T hM)

section Iterate

variable (d N : ℕ) {R M T : ℝ} (hM : 0 ≤ M)

@[blueprint "def:F:picard-type-fno"
  (statement := /-- (Initial iterate.) $u^{(0)}_{N,\rho}[u_0]=0$. -/)]
theorem fnoIterate_zero (ρ : ℝ → ℝ) (u₀ : InitialData (UnitAddTorus (Fin d)) R) :
    fnoIterate d N (T := T) hM ρ 0 u₀ = SolutionSpace.zero T hM := rfl

@[blueprint "def:F:picard-type-fno"
  (statement := /-- (Recursion.)
    $u^{(j+1)}_{N,\rho}[u_0]=\mathcal T^N_{\rho,u_0}[u^{(j)}_{N,\rho}[u_0]]$. -/)]
theorem fnoIterate_succ (ρ : ℝ → ℝ) (j : ℕ) (u₀ : InitialData (UnitAddTorus (Fin d)) R) :
    fnoIterate d N (T := T) hM ρ (j + 1) u₀ =
      approxPicardMap d N ρ u₀ (fnoIterate d N hM ρ j u₀) :=
  Function.iterate_succ_apply' _ _ _

end Iterate

/-- The `ℓ`-step Picard-type Fourier neural operator `Γ^FNO_{N,ℓ,ρ} : U_{0,R} → U_M` of a
ReLU network `ρ` (`PFNO`). -/
@[blueprint "PFNO"
  (title := /-- The $\ell$-step Picard-type FNO -/)
  (statement := /-- The $\ell$-step Picard-type Fourier neural operator
    $\Gamma^{\rm FNO}_{N,\ell,\rho}:U_0\to U_M$ is defined by
    \[
      \Gamma^{\rm FNO}_{N,\ell,\rho}(u_0):=u^{(\ell)}_{N,\rho}[u_0].
    \]

    \emph{Formalization.} $\rho$ is a one-hidden-layer ReLU network of width $H$; the
    operator is defined on $U_{0,R}\supset U_0$ with values in $U_M$. -/)]
noncomputable def fno (d N ℓ : ℕ) {R M T : ℝ} (hM : 0 ≤ M) {H : ℕ} (ρ : ShallowReLU H) :
    InitialData (UnitAddTorus (Fin d)) R → SolutionSpace (UnitAddTorus (Fin d)) T M :=
  fnoIterate d N hM ρ.eval ℓ

/-- The implementation class `𝔑^FNO_{N,ℓ,H}(M,L) = {Γ^FNO_{N,ℓ,ρ} : ρ ∈ 𝒩^ReLU_{H,M,L}}`, as a
set of maps `U_{0,R} → U_M`. -/
@[blueprint "def:no-fno-class"
  (title := /-- Implementation class of the Picard-type FNO -/)
  (statement := /-- The implementation class is
    \[
      \mathfrak N^{\rm FNO}_{N,\ell,H}(M,L)
      :=\left\{\Gamma^{\rm FNO}_{N,\ell,\rho}:\rho\in\mathcal N_{H,M,L}^{\rm ReLU}\right\}
    \]
    as a class of maps from $U_0$ to $U_M$ (in Lean: from $U_{0,R}$ to $U_M$). -/)]
noncomputable def fnoClass (d N ℓ H : ℕ) {R M T : ℝ} (hM : 0 ≤ M) (L : ℝ≥0) :
    Set (InitialData (UnitAddTorus (Fin d)) R → SolutionSpace (UnitAddTorus (Fin d)) T M) :=
  (fun ρ : ShallowReLU H => fno d N ℓ hM ρ) '' reluClass H M L

/-- The scalar predictor `(u₀, z) ↦ Γ^FNO_{N,ℓ,ρ}(u₀)(z)` of the Picard-type FNO, `z ∈ Q_T`. -/
@[blueprint "def:no-fno-predictor"
  (title := /-- Predictor of the Picard-type FNO -/)
  (statement := /-- The predictor of the Picard-type FNO is
    $(u_0,z)\mapsto\Gamma^{\rm FNO}_{N,\ell,\rho}(u_0)(z)$, $u_0\in U_{0,R}$, $z\in Q_T$:
    the function whose risk $L[\Gamma^{\rm FNO}_{N,\ell,\rho}]$ is evaluated. It takes values
    in $[-M,M]$. -/)]
noncomputable def fnoPredictor (d N ℓ : ℕ) {R M T : ℝ} (hM : 0 ≤ M) {H : ℕ} (ρ : ShallowReLU H)
    (u₀ : InitialData (UnitAddTorus (Fin d)) R) (z : QuerySpace (UnitAddTorus (Fin d)) T) : ℝ :=
  (fno d N ℓ hM ρ u₀).eval z

section Predictor

variable (d N ℓ : ℕ) {R M T : ℝ} (hM : 0 ≤ M) {H : ℕ}

@[blueprint "PFNO"
  (statement := /-- (Depth $0$.) $\Gamma^{\rm FNO}_{N,0,\rho}(u_0)=0$. -/)]
theorem fno_zero (ρ : ShallowReLU H) (u₀ : InitialData (UnitAddTorus (Fin d)) R) :
    fno d N 0 (T := T) hM ρ u₀ = SolutionSpace.zero T hM := rfl

@[blueprint "PFNO"
  (statement := /-- (Recursion in the depth.)
    $\Gamma^{\rm FNO}_{N,\ell+1,\rho}(u_0)
      =\mathcal T^N_{\rho,u_0}[\Gamma^{\rm FNO}_{N,\ell,\rho}(u_0)]$. -/)]
theorem fno_succ (ρ : ShallowReLU H) (u₀ : InitialData (UnitAddTorus (Fin d)) R) :
    fno d N (ℓ + 1) (T := T) hM ρ u₀ = approxPicardMap d N ρ.eval u₀ (fno d N ℓ hM ρ u₀) :=
  fnoIterate_succ d N hM ρ.eval ℓ u₀

/-- The FNO predictor takes values in `[-M, M]` (for every network: the values lie in `U_M`
by construction). -/
@[blueprint "def:no-fno-predictor"
  (statement := /-- (Bound.) $|\Gamma^{\rm FNO}_{N,\ell,\rho}(u_0)(z)|\le M$ for all $u_0$ and
    $z$. -/)]
theorem abs_fnoPredictor_le (ρ : ShallowReLU H) (u₀ : InitialData (UnitAddTorus (Fin d)) R)
    (z : QuerySpace (UnitAddTorus (Fin d)) T) : |fnoPredictor d N ℓ hM ρ u₀ z| ≤ M :=
  SolutionSpace.abs_eval_le _ z

/-- Every FNO of a network in `𝒩^ReLU_{H,M,L}` belongs to the implementation class. -/
@[blueprint "def:no-fno-class"
  (statement := /-- (Membership.) $\Gamma^{\rm FNO}_{N,\ell,\rho}\in
    \mathfrak N^{\rm FNO}_{N,\ell,H}(M,L)$ for $\rho\in\mathcal N_{H,M,L}^{\rm ReLU}$. -/)]
theorem fno_mem_fnoClass {L : ℝ≥0} {ρ : ShallowReLU H} (hρ : ρ ∈ reluClass H M L) :
    fno d N ℓ (R := R) (T := T) hM ρ ∈ fnoClass d N ℓ H hM L :=
  mem_image_of_mem _ hρ

/-- Non-vacuity: the implementation class is nonempty (it contains the FNO of the zero
network). -/
@[blueprint "def:no-fno-class"
  (statement := /-- (Non-vacuity.) The class of Picard-type FNOs is nonempty: it contains the
    operator of the zero network. -/)]
theorem fnoClass_nonempty (L : ℝ≥0) :
    (fnoClass d N ℓ H (R := R) (T := T) hM L).Nonempty :=
  ⟨_, fno_mem_fnoClass d N ℓ hM (zeroReLU_mem_reluClass H M L)⟩

end Predictor

/-! ### The embedding -/

/-- `ρ` is a ReLU approximation of `F` within `η` on `[-M, M]` in the class `𝒩^ReLU_{H,M,L}`
(`eq:F:rho-F-approx`). -/
@[blueprint "eq:F:rho-F-approx"
  (title := /-- ReLU approximation of a nonlinearity -/)
  (statement := /-- A one-dimensional ReLU network $\rho_F$ approximates
    $F\in C([-M,M])$ within $\eta$ if
    \[
      \|F-\rho_F\|_{L^\infty([-M,M])}\le\eta,\quad\rho_F(0)=0,\quad
      {\rm Lip}_{[-M,M]}(\rho_F)\le L .
    \]

    \emph{Formalization.} $\rho_F$ has one hidden layer of width $H$:
    $\rho_F\in\mathcal N^{\rm ReLU}_{H,M,L}$ and $|F(x)-\rho_F(x)|\le\eta$ for
    $x\in[-M,M]$. -/)]
structure IsReLUApprox {H : ℕ} {M : ℝ} (L : ℝ≥0) (η : ℝ) (F : C(Icc (-M) M, ℝ))
    (ρ : ShallowReLU H) : Prop where
  /-- `ρ ∈ 𝒩^ReLU_{H,M,L}`: `ρ(0) = 0` and `Lip_{[-M,M]}(ρ) ≤ L`. -/
  mem : ρ ∈ reluClass H M L
  /-- `‖F - ρ‖_{L^∞([-M,M])} ≤ η`. -/
  approx : ∀ x : Icc (-M) M, |F x - ρ.eval x| ≤ η

/-- Non-vacuity: the zero network approximates `F = 0` within `0`. -/
example (H : ℕ) (M : ℝ) (L : ℝ≥0) :
    IsReLUApprox L 0 (0 : C(Icc (-M) M, ℝ)) (zeroReLU H) where
  mem := zeroReLU_mem_reluClass H M L
  approx x := by simp

/-- Non-vacuity: the identity network approximates `F(r) = r` within `0`, with `L = 1`. -/
example (M : ℝ) :
    IsReLUApprox 1 0 (⟨Subtype.val, continuous_subtypeVal⟩ : C(Icc (-M) M, ℝ)) idReLU where
  mem := idReLU_mem_reluClass M
  approx x := by simp

/-- The width `2 max(1, ⌈M L / (2 η)⌉) + 1` of the ReLU networks that approximate every
`F ∈ 𝓕_{M,L}` within `η` on `[-M, M]` (`eq:F:rho-F-size`); it is at most
`3 (1 + M L / η)` (`ShallowReLU.approx_width_le`). -/
@[blueprint "def:no-relu-width"
  (title := /-- Width of the approximating networks -/)
  (statement := /-- For $M,L\ge0$ and $\eta>0$ put
    \[
      H(M,L,\eta):=2\max\{1,\lceil ML/(2\eta)\rceil\}+1\le3\,(1+ML\eta^{-1}) .
    \]
    This is the width of the ReLU networks $\rho_F$ of
    Theorem \ref{thm:F:implementation-error-restated}: the piecewise linear interpolation of $F$
    on the uniform grid of $[-M,M]$ with $2\max\{1,\lceil ML/(2\eta)\rceil\}$ cells is a
    network with one hidden layer of this width. It gives the universal constant $C=3$ of
    \texttt{eq:F:rho-F-size}. -/)]
noncomputable def reluWidth (M : ℝ) (L : ℝ≥0) (η : ℝ) : ℕ :=
  2 * max 1 ⌈M * L / (2 * η)⌉₊ + 1

/-- The implementation embedding `embed_{N,η}(b_{F,ℓ}) = Γ^FNO_{N,ℓ,ρ_F}`
(`eq:F:embed-N-eta-thm74-corrected`), for a family `F ↦ ρ_F` of networks, as a family of
predictors indexed by `F ∈ 𝓕_{M,L}`. -/
@[blueprint "eq:F:embed-N-eta-thm74-corrected"
  (title := /-- Implementation embedding of the Picard-type FNO -/)
  (statement := /-- Using the same representatives and ReLU networks as in
    Theorem \ref{thm:F:implementation-error-restated}, define
    \[
      \operatorname{embed}_{N,\eta}\left(b_{F,\ell}\right)
      :=\Gamma^{\rm FNO}_{N,\ell,\rho_F} .
    \]

    \emph{Formalization.} The paper fixes one representative $F$ for each predictor
    $b=b_{F,\ell}$ (the map $F\mapsto b_{F,\ell}$ is not injective). Here the choice of the
    networks is a family $F\mapsto\rho_F$ of networks of one width $H$, and the embedding is
    the family of predictors
    $F\mapsto\bigl((u_0,z)\mapsto\Gamma^{\rm FNO}_{N,\ell,\rho_F}(u_0)(z)\bigr)$ indexed by
    all $F\in\mathcal F_{M,L}$, without a choice of representatives: the embedding of the
    paper is the restriction of this family to the chosen representatives. -/)]
noncomputable def fnoEmbed (d N ℓ : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} (hM : 0 ≤ M) {H : ℕ}
    (ρF : lipClass M L → ShallowReLU H) (F : lipClass M L) :
    InitialData (UnitAddTorus (Fin d)) R → QuerySpace (UnitAddTorus (Fin d)) T → ℝ :=
  fnoPredictor d N ℓ hM (ρF F)

/-! ### The Fourier truncation error -/

/-- The Fourier truncation error
`a_N(ℓ) = sup_{G ∈ 𝓕_{M,L}} sup_{u₀ ∈ U₀} ‖u^{(ℓ)}_{N,G,u₀} - u^{(ℓ)}_{G,u₀}‖_{L^∞(Q_T)}`:
the distance between the truncated and the exact Picard iterates with the same nonlinearity
`G`, uniformly over the class and over `U₀` (`eq:F:fourier-error-recursion`). It does not
depend on `η` or on the networks `ρ_F`. -/
@[blueprint "eq:F:a-N-ell-definition"
  (title := /-- Fourier truncation error -/)
  (statement := /-- For $G\in\mathcal F_{M,L}$ let $u^{(j)}_{N,G,u_0}$ be the truncated
    Picard iterates
    $u^{(0)}_{N,G,u_0}:=0$, $u^{(j+1)}_{N,G,u_0}:=\mathcal T^N_{G,u_0}[u^{(j)}_{N,G,u_0}]$
    (\texttt{eq:F:truncated-picard-G}), and define
    \[
      a_N(\ell):=\sup_{G\in\mathcal F_{M,L}}\sup_{u_0\in U_0}
      \left\|u^{(\ell)}_{N,G,u_0}-u^{(\ell)}_{G,u_0}\right\|_{L^\infty(Q_T)} .
    \]

    \emph{Formalization.} The paper calls this supremum $d_{N,\ell}$ and defines
    $a_N(\ell):=\sum_{j=0}^{\ell-1}\delta^{\ell-1-j}(\alpha_N+\beta_{N,j})\ge d_{N,\ell}$;
    only $d_{N,\ell}\to0$ and the bound by $d_{N,\ell}$ are used, so the formalization takes
    $a_N(\ell):=d_{N,\ell}$, the smallest admissible sequence. It depends on
    $d,R,M,L,T,U_0,\ell,N$ only: not on $\eta$ and not on the choice of the networks
    $\rho_F$. $G$ acts through its clamped extension, and the supremum is over a family of
    numbers in $[0,2M]$. -/)]
noncomputable def fourierError (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}
    (h : KeyPara R M L T δ) (U₀ : Set (InitialData (UnitAddTorus (Fin d)) R)) (ℓ N : ℕ) : ℝ :=
  ⨆ p : lipClass M L × U₀,
    dist (fnoIterate d N h.M_nonneg (extend p.1.val) ℓ p.2.val)
      ((picardSystem d h).iterate p.1 ℓ p.2.val)

/-! ### Compact sets of initial data (non-vacuity) -/

/-- The elements of `U_{0,R}` that belong to a compact subset `K` of `C(𝕋^d)` form a compact
subset of `U_{0,R}`: examples of the hypothesis `IsCompact U₀` (the paper's `U₀` is the
Sobolev ball `{‖u₀‖_{H^{s₀}} ≤ R₀}`, `s₀ > d/2`, which is of this form when it is closed in
`C(𝕋^d)`). -/
@[blueprint "def:no-compact-initial-data"
  (title := /-- Compact sets of initial data -/)
  (statement := /-- If $\mathcal K\subset C(\mathbb T^d)$ is compact, then
    $U_0:=\{u_0\in U_{0,R}:u_0\in\mathcal K\}$ is a compact subset of $U_{0,R}$. The paper
    takes $U_0=\{u_0\in H^{s_0}(\mathbb T^d):\|u_0\|_{H^{s_0}}\le R_0\}\subset U_{0,R}$ with
    $s_0>d/2$, which is compact in $C(\mathbb T^d)$ by the compact Sobolev embedding. In the
    formalization the set of initial data is any compact $U_0\subset U_{0,R}$; no Sobolev
    space is defined. -/)]
theorem isCompact_initialData_of_isCompact {d : ℕ} (R : ℝ)
    {K : Set C(UnitAddTorus (Fin d), ℝ)} (hK : IsCompact K) :
    IsCompact {u₀ : InitialData (UnitAddTorus (Fin d)) R | u₀.val ∈ K} :=
  (isClosed_closedBall.isClosedEmbedding_subtypeVal).isCompact_preimage hK

/-- Non-vacuity: a compact set of initial data that is not a singleton, the constants of
absolute value at most `R`. -/
example {d : ℕ} (R : ℝ) :
    IsCompact {u₀ : InitialData (UnitAddTorus (Fin d)) R |
      u₀.val ∈ (fun c : ℝ => ContinuousMap.const (UnitAddTorus (Fin d)) c) '' Icc (-R) R} :=
  isCompact_initialData_of_isCompact R
    ((isCompact_Icc).image (ContinuousMap.continuous_const'))

end Torus

end NeuralOperator
