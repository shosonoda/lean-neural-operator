import LongTime.Setting.Rollout

/-!
# Training on constant inputs (definitions)

Definition module for `thm:order-risk` and `prop:several` of the draft (appendix on
additional remarks: training on constant inputs, and the empirical bound for several learned
fixed points). It imports no theorem module. The setting is the order setting of
`LongTime/Setting/Rollout.lean`: grid functions `ι → ℝ` with the maximum norm, the constant
function `c 𝟏` is `fun _ => c`.

* `constStates ι B` is the set `{c 𝟏 : c ∈ B}` of constant states with value in `B ⊆ ℝ`.
* `ConstantMass P lo hi p` is the mass condition `eq:constant-law` of the draft on the
  training law `P`, for the interval `I = [lo, hi]` and the constant `p = p_lower`. The draft
  asks `P {c 𝟏 : c ∈ B} ≥ p |B|` for all Borel sets `B ⊆ I`; the definition asks it for the
  closed intervals `B = [s, t] ⊆ I` only, which is all that the proofs use (and is implied by
  the draft's condition).
* `orderRiskConst η p mT` is the constant `C_I = max {1, (η_I + p_lower^{-1/2}) / m_T}` of
  `thm:order-risk`.
* `severalCount η mT` is the integer `N = max {1, ⌈4 η_I / m_T⌉}` of `prop:several`.

The number `m_T` of the draft is the infimum of `|Y_T(c) - c| / |c - z_*|` over
`c ∈ I \ {z_*}`. The theorems take any `mT > 0` with `mT |c - z_*| ≤ |Y_T(c) - c|` on `I` as
a hypothesis, so `orderRiskConst` and `severalCount` have `mT` as an argument.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace LongTime

/-- The set `{c 𝟏 : c ∈ B}` of constant grid functions with value in `B`. -/
@[blueprint "def:lt-const-states"
  (statement := /-- For a set $B\subseteq\mathbb R$,
  $\{c\mathbf 1:c\in B\}$ is the set of constant grid functions with value in $B$. -/)]
def constStates (ι : Type*) (B : Set ℝ) : Set (ι → ℝ) :=
  (fun c : ℝ => fun _ : ι => c) '' B

/-- The mass condition `eq:constant-law` of the draft on a training law `P`: constant inputs
with value in a closed subinterval `[s, t]` of `I = [lo, hi]` have probability at least
`p (t - s)`. -/
@[blueprint "eq:constant-law"
  (statement := /-- Let $I\subseteq[a,b]$ be a closed interval. Suppose that for all Borel
  $B\subseteq I$,
  \[
   \Pi_{\mathrm{train}}(\{c\mathbf 1:c\in B\})\ge p_{\mathrm{lower}}|B|
  \]
  for some $p_{\mathrm{lower}}>0$.

  In Lean the condition is asked for the closed intervals $B=[s,t]\subseteq I=[l,h]$ only:
  $\Pi_{\mathrm{train}}(\{c\mathbf 1:s\le c\le t\})\ge p_{\mathrm{lower}}(t-s)$ for
  $l\le s\le t\le h$. This is implied by the condition for all Borel sets, and it is all that
  the proofs use. -/)]
def ConstantMass {ι : Type*} (P : Measure (ι → ℝ)) (lo hi p : ℝ) : Prop :=
  ∀ s t : ℝ, lo ≤ s → s ≤ t → t ≤ hi → p * (t - s) ≤ P.real (constStates ι (Set.Icc s t))

/-- The constant `C_I = max {1, (η_I + p_lower^{-1/2}) / m_T}` of `thm:order-risk`. -/
@[blueprint "def:lt-order-risk-const"
  (statement := /-- For $\eta_I\ge0$, $p_{\mathrm{lower}}>0$ and $m_T>0$,
  \[
   C_I=\max\left\{1,\frac{\eta_I+p_{\mathrm{lower}}^{-\frac{1}{2}}}{m_T}\right\}.
  \]
  -/)]
noncomputable def orderRiskConst (η p mT : ℝ) : ℝ :=
  max 1 ((η + 1 / Real.sqrt p) / mT)

/-- The integer `N = max {1, ⌈4 η_I / m_T⌉}` of `prop:several`. -/
@[blueprint "def:lt-several-count"
  (statement := /-- For $\eta_I\ge0$ and $m_T>0$,
  \[
   N=\max\left\{1,\left\lceil\frac{4\eta_I}{m_T}\right\rceil\right\}.
  \]
  -/)]
noncomputable def severalCount (η mT : ℝ) : ℕ :=
  max 1 ⌈4 * η / mT⌉₊

end LongTime
