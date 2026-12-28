import LongTime.Setting.OrderRisk
import LongTime.PicardGrid.Defs
import LongTime.AllenCahn.Defs

/-!
# The Allen–Cahn example on the grid (definitions)

Definition module for `thm:ac-zeros` (entry and limiting error) and `cor:ac-data` (larger
test amplitudes) of the draft, and for the explicit constant of the direct bound. It imports
definition modules only. The state space is the space `ι → ℝ` of grid functions (`ι` finite
and nonempty) with the maximum norm and the pointwise order; the constant function `c 𝟏` is
`fun _ => c`.

## Encoding

* **Sign.** The draft fixes `σ ∈ {-1, 1}`. Here `σ : ℝ`, and the statements assume
  `σ = 1 ∨ σ = -1`. The equilibrium is `u_* = σ 𝟏`, written `fun _ => σ`.
* **Input class.** `signedBox ι σ a b` is the draft's
  `C_σ = {u₀ : a 𝟏 ≤ σ u₀ ≤ b 𝟏}`. The draft intersects with `U₀ = {‖u‖ ≤ R_in}` and asks
  `b ≤ R_in`; this only serves to make `C_σ ⊆ U₀`, and `U₀` does not appear here.
* **Signed coordinates.** `signedReaction σ ρ` is the draft's `f(c) = σ ρ(σ c)`, and
  `signConj σ Φ` is the map `w ↦ σ Φ(σ w)` (the map `Φ` in the coordinates `w = σ u`). The
  learned scalar map `\hat Y_T` is `scalarPicardMap τ (signedReaction σ ρ) M K`.
* **The learned map** is `picardMap S B ρ M K` for two matrices `S`, `B` on the grid.
  `ACModelCondition S B τ ρ M K σ a b L` collects the conditions of `thm:ac-zeros` on it:
  the entrywise properties of the pair `(S_τ, 𝓑_τ)` that the order results use, `τ > 0`,
  `M, K ≥ 1`, the sign condition `f(a) ≥ 0 ≥ f(b)`, a Lipschitz bound `L` of `f` on `[a, b]`
  (any bound, not the least one) and the matrix test `2 M L 𝓑_τ ≤ S_τ` entrywise. Nothing is
  assumed on `ρ` outside the signed interval `{σ c : c ∈ [a, b]}`.
* **The true map** enters through a hypothesis. `ACGridFlow Φstar T a b` records the three
  properties of the exact time-`T` map of the grid equation `u' = -A_h u + u - u^3` that the
  proofs use: oddness, order preservation on the box `{a 𝟏 ≤ w ≤ b 𝟏}`, and the scalar flow
  `Y_T` (`acFlow T`) on constants. The exact map has them: see `acGridFlow` in
  `LongTime/AllenCahn/GridFlow.lean`.
* **Training law.** `acUniformConst ι` is the law of `c 𝟏` for `c` uniform on `[-3/2, 3/2]`,
  and `ACTrainingLaw P` says that the measure `P` dominates half of it: this is the draft's
  "with probability `1/2` draw a constant uniformly on `[-3/2, 3/2]`, otherwise use any law".
* **Constants.** `acDataCount T` is the integer `N = ⌈4 (e^{1/2} + e^T) / m_T⌉` of the
  explicit constant for the direct bound, and `acDataConst T` is an explicit value of the
  constant `C_T'` of `cor:ac-data`.
-/

open MeasureTheory
open scoped ENNReal NNReal Matrix

namespace LongTime

variable {ι : Type*}

/-- The input class `C_σ = {u₀ : a 𝟏 ≤ σ u₀ ≤ b 𝟏}` of the Allen–Cahn example. -/
@[blueprint "def:lt-signed-box"
  (statement := /-- Fix $\sigma\in\{-1,1\}$ and $0<a<1<b\le R_{\rm in}$. Let $\mathbf 1$
  denote the constant function one and set
  \[
   u_\ast=\sigma\mathbf 1,\quad
   \mathcal C_\sigma=\{u_0\in U_0:a\mathbf 1\le\sigma u_0\le b\mathbf 1\}.
  \]

  \emph{Formalization.} $\mathcal C_\sigma=\{u_0:a\mathbf 1\le\sigma u_0\le b\mathbf 1\}$ in
  the space of real grid functions, for real $\sigma,a,b$. The condition $u_0\in U_0$ is
  dropped: $b\le R_{\rm in}$ only serves to make $\mathcal C_\sigma\subseteq U_0$. -/)]
def signedBox (ι : Type*) (σ a b : ℝ) : Set (ι → ℝ) :=
  {u | σ • u ∈ Set.Icc (fun _ : ι => a) (fun _ => b)}

/-- The reaction in signed coordinates: `f(c) = σ ρ(σ c)`. -/
@[blueprint "def:lt-signed-reaction"
  (statement := /-- Use signed coordinates $w=\sigma u$ and write
  \[
   f(c)=\sigma\rho(\sigma c).
  \]
  This change of sign does not require an odd $\rho$. -/)]
def signedReaction (σ : ℝ) (ρ : ℝ → ℝ) (c : ℝ) : ℝ := σ * ρ (σ * c)

/-- A self-map of the space of grid functions in signed coordinates `w = σ u`:
`w ↦ σ Φ(σ w)`. -/
@[blueprint "def:lt-sign-conj"
  (statement := /-- For a map $\Phi$ of grid functions and $\sigma\in\{-1,1\}$, the map
  $\Phi$ in the signed coordinates $w=\sigma u$ is
  \[
   \Phi^{\sigma}(w)=\sigma\,\Phi(\sigma w).
  \]
  -/)]
def signConj (σ : ℝ) (Φ : (ι → ℝ) → (ι → ℝ)) (w : ι → ℝ) : ι → ℝ := σ • Φ (σ • w)

/-- The properties of the exact time-`T` map `Φstar` of the grid Allen–Cahn equation
`u' = -A_h u + u - u^3` that the proofs of `thm:ac-zeros` and `cor:ac-data` use: it is odd
on the box `{a 𝟏 ≤ w ≤ b 𝟏}`, it preserves the pointwise order there, and it maps the
constant `c 𝟏`, `c ∈ [a, b]`, to `Y_T(c) 𝟏`, where `Y_T = acFlow T` is the scalar flow of
`y' = y - y^3`.

For the exact grid flow these follow from the oddness of the reaction `c - c^3` (the flow is
odd on the whole space), from the comparison principle and from the scalar equation for
constant states; the draft obtains them from its proposition on the true flow of a scalar
reaction–diffusion equation (`prop:rd-true`). The exact time-`T` map of the grid equation
satisfies them for every `T ≥ 0` (`acGridFlow` in `LongTime/AllenCahn/GridFlow.lean`), and so
does the pointwise map `u ↦ Y_T ∘ u`, the grid flow without diffusion
(see `LongTime/AllenCahn/Main.lean`). -/
@[blueprint "def:lt-ac-grid-flow"
  (statement := /-- Let $\Phi_\ast$ be a map of grid functions, $T\ge0$ and $0<a\le1\le b$.
  We say that $\Phi_\ast$ \emph{acts as the Allen--Cahn flow on
  $\{a\mathbf 1\le w\le b\mathbf 1\}$} if, for all $w,w'$ with
  $a\mathbf 1\le w,w'\le b\mathbf 1$ and all $c\in[a,b]$,
  \[
   \Phi_\ast(-w)=-\Phi_\ast(w),\qquad
   w\le w'\ \Rightarrow\ \Phi_\ast(w)\le\Phi_\ast(w'),\qquad
   \Phi_\ast(c\mathbf 1)=Y_T(c)\mathbf 1 .
  \]
  These are the properties of the exact time-$T$ map of the grid equation
  $u'=-A_hu+u-u^3$ given by the oddness of the reaction, the comparison principle and the
  scalar equation $y'=y-y^3$ for constant states. The draft obtains them from
  \texttt{prop:rd-true}. The true map enters the statements about the Allen--Cahn example
  through this hypothesis. The exact time-$T$ map of the grid equation satisfies it
  (\texttt{lem:lt-ac-grid-flow-instance}), and so does the pointwise map
  $u\mapsto Y_T\circ u$, the grid flow without diffusion. -/)]
structure ACGridFlow (Φstar : (ι → ℝ) → (ι → ℝ)) (T a b : ℝ) : Prop where
  /-- `Φstar` is odd on the box. -/
  map_neg : ∀ w ∈ Set.Icc (fun _ : ι => a) (fun _ => b), Φstar (-w) = -Φstar w
  /-- `Φstar` preserves order on the box. -/
  monotoneOn : MonotoneOn Φstar (Set.Icc (fun _ => a) (fun _ => b))
  /-- Constants are mapped to constants through the scalar Allen–Cahn flow. -/
  map_const : ∀ c ∈ Set.Icc a b, Φstar (fun _ => c) = fun _ => acFlow T c

/-- The conditions of `thm:ac-zeros` on the Picard-type grid model `picardMap S B ρ M K`,
for the sign `σ` and the interval `[a, b]` of signed values: the pair `(S, B)` has
nonnegative entries, `S 𝟏 = 𝟏`, `B 𝟏 = τ 𝟏` with `τ > 0`, `M, K ≥ 1`, the signed reaction
`f(c) = σ ρ(σ c)` satisfies `f(a) ≥ 0 ≥ f(b)` and is `L`-Lipschitz on `[a, b]`, and the
matrix test `2 M L B ≤ S` holds entrywise. -/
@[blueprint "def:lt-ac-model-condition"
  (statement := /-- For the grid model \texttt{def:fno-picard} with reaction $\rho$, let
  $f(c)=\sigma\rho(\sigma c)$ and $L_\rho=\operatorname{Lip}_{[a,b]}(f)$. The conditions of
  \texttt{thm:ac-zeros} are
  \[
   f(a)\ge0\ge f(b),\quad 2ML_\rho\mathcal B_\tau\le S_\tau
  \]
  with the matrix inequality taken entrywise.

  \emph{Formalization.} The conditions are: $S_\tau,\mathcal B_\tau\ge0$ entrywise,
  $S_\tau\mathbf 1=\mathbf 1$, $\mathcal B_\tau\mathbf 1=\tau\mathbf 1$, $\tau>0$,
  $M\ge1$, $K\ge1$, $f(a)\ge0\ge f(b)$, $f$ is $L$-Lipschitz on $[a,b]$ for a finite
  constant $L$ (any Lipschitz bound, in place of the least one), and
  $2ML\mathcal B_\tau\le S_\tau$ entrywise. Nothing is assumed on $\rho$ outside
  $\{\sigma c:c\in[a,b]\}$. -/)]
structure ACModelCondition [Fintype ι] (S B : Matrix ι ι ℝ) (τ : ℝ) (ρ : ℝ → ℝ) (M K : ℕ)
    (σ a b : ℝ) (L : ℝ≥0) : Prop where
  /-- The entries of `S` are nonnegative. -/
  S_nonneg : ∀ x y, 0 ≤ S x y
  /-- The entries of `B` are nonnegative. -/
  B_nonneg : ∀ x y, 0 ≤ B x y
  /-- `S` preserves constants. -/
  S_one : S *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1
  /-- `B` multiplies constants by `τ`. -/
  B_one : B *ᵥ (fun _ => (1 : ℝ)) = fun _ => τ
  /-- The internal step is positive. -/
  τ_pos : 0 < τ
  /-- There is at least one internal step. -/
  one_le_M : 1 ≤ M
  /-- There is at least one Picard iteration. -/
  one_le_K : 1 ≤ K
  /-- The signed reaction points inward at the left endpoint. -/
  sign_left : 0 ≤ signedReaction σ ρ a
  /-- The signed reaction points inward at the right endpoint. -/
  sign_right : signedReaction σ ρ b ≤ 0
  /-- The signed reaction is `L`-Lipschitz on `[a, b]`. -/
  lipschitz : LipschitzOnWith L (signedReaction σ ρ) (Set.Icc a b)
  /-- The matrix test `2 M L B ≤ S`, entrywise. -/
  matrix_test : ∀ x y, 2 * (M : ℝ) * L * B x y ≤ S x y

/-- The law of the constant state `c 𝟏` for `c` uniform on `[-3/2, 3/2]`: the image of the
normalized Lebesgue measure of `[-3/2, 3/2]` under `c ↦ c 𝟏`. -/
@[blueprint "def:lt-ac-uniform-const"
  (statement := /-- Let $\lambda$ be the Lebesgue measure on $[-3/2,3/2]$ and
  $\kappa(c)=c\mathbf 1$. The law of a constant drawn uniformly on $[-3/2,3/2]$ is
  \[
   \Pi_{\rm unif}=\kappa_\#\big(\tfrac13\lambda\big).
  \]
  -/)]
noncomputable def acUniformConst (ι : Type*) : Measure (ι → ℝ) :=
  Measure.map (fun c : ℝ => fun _ : ι => c)
    ((3⁻¹ : ℝ≥0∞) • volume.restrict (Set.Icc (-(3 / 2) : ℝ) (3 / 2)))

/-- The training law of `cor:ac-data`: with probability `1/2` a constant drawn uniformly on
`[-3/2, 3/2]`, otherwise any law. As a condition on the measure `P`: it dominates half of
the uniform law on constants. -/
@[blueprint "def:lt-ac-training-law"
  (statement := /-- With probability $1/2$, draw a constant uniformly on $[-3/2,3/2]$.
  Otherwise use any law on $U_0$.

  \emph{Formalization.} A measure $\Pi_{\rm train}$ on the grid functions is such a mixture
  if and only if
  \[
   \Pi_{\rm train}\ge\tfrac12\,\Pi_{\rm unif},
  \]
  where $\Pi_{\rm unif}$ is the law of $c\mathbf 1$ for $c$ uniform on $[-3/2,3/2]$
  (\texttt{def:lt-ac-uniform-const}); this is the hypothesis on the training law. The other
  component need not be carried by $U_0$. -/)]
def ACTrainingLaw (P : Measure (ι → ℝ)) : Prop :=
  (2⁻¹ : ℝ≥0∞) • acUniformConst ι ≤ P

/-- The Lipschitz bound `η_I = e^{1/2} + e^T` of `\hat Y_T - Y_T` used in the explicit
constant for the direct bound, as a nonnegative real. -/
@[blueprint "def:lt-ac-lip-const"
  (statement := /-- For real $T$, $\eta_I=e^{\frac12}+e^T$. Under the conditions of
  \texttt{thm:ac-zeros}, $\operatorname{Lip}(\widehat Y_T-Y_T)\le\eta_I$ on the signed
  interval (\texttt{lem:lt-ac-diff-lip}). -/)]
noncomputable def acLipConst (T : ℝ) : ℝ≥0 :=
  ⟨Real.exp (1 / 2) + Real.exp T, by positivity⟩

/-- The integer `N = ⌈4 (e^{1/2} + e^T) / m_T⌉` of the explicit constant for the direct
bound, with `m_T = acDisplacementConst T`. It is the integer `severalCount η_I m_T` of
`prop:several` for `η_I = e^{1/2} + e^T`; the maximum with `1` in `severalCount` is not
active for `T > 0`, since then `m_T < 1`. -/
@[blueprint "def:lt-ac-data-count"
  (statement := /-- For $T>0$, with $m_T=2Y_T(1/2)-1$,
  \[
   N=\left\lceil\frac{4(e^{\frac{1}{2}}+e^T)}{m_T}\right\rceil .
  \]
  This is the integer $N$ of \texttt{prop:several} for $\eta_I=e^{\frac12}+e^T$. -/)]
noncomputable def acDataCount (T : ℝ) : ℕ :=
  severalCount (Real.exp (1 / 2) + Real.exp T) (acDisplacementConst T)

/-- An explicit value of the constant `C_T'` of `cor:ac-data`:
`C_T' = max {(96 N / m_T^2)^{1/3}, 48 N log (16 N) / log 2}` with `N = acDataCount T` and
`m_T = acDisplacementConst T`. It depends on `T` only. -/
@[blueprint "def:lt-ac-data-const"
  (statement := /-- With $m_T=2Y_T(1/2)-1$ and
  $N=\lceil4(e^{\frac12}+e^T)/m_T\rceil$,
  \[
   C_T'=\max\left\{\left(\frac{96N}{m_T^2}\right)^{\frac13},\,
   \frac{48N\log(16N)}{\log 2}\right\}.
  \]
  It depends only on $T$. -/)]
noncomputable def acDataConst (T : ℝ) : ℝ :=
  max ((96 * acDataCount T / acDisplacementConst T ^ 2) ^ (1 / 3 : ℝ))
    (48 * acDataCount T * Real.log (16 * acDataCount T) / Real.log 2)

end LongTime
