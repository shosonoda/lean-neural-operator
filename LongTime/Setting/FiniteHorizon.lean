import LongTime.Setting.Rollout

/-!
# States visited before entry and the least training mass of balls (definitions)

Definition module for the appendix of the draft on risks at a finite horizon and on entry
from one-step data. It imports no theorem module.

* `visitedSet Φstar C J₀` is the draft's `K = ⋃_{j < J₀} Φ_*^j(C)`: the true states visited
  from the input class `C` before step `J₀`.
* `infBallMass P K r` is the draft's `p(r) = inf_{u ∈ K} P(B_r(u))`, an infimum in `ℝ≥0∞`
  (for `K = ∅` it is `⊤`; statements that divide by it handle this case).

The laws `Π_j = (Φ_*^j)_# Π_test` of the true states are written `Ptest.map Φstar^[j]` and
the one-step risk `L[Φ, Π]` against a law `Π` is `risk Φ Φstar Π 1`
(`LongTime/Setting/Rollout.lean`); no new definition is needed for them.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace LongTime

variable {U : Type*}

/-- The set `K = ⋃_{j < J₀} Φ_*^j(C)` of the true states visited from the input class `C`
before step `J₀`. -/
@[blueprint "def:lt-visited-set"
  (statement := /-- For $\mathcal C\subseteq U_0$ and an integer $J_0\ge0$,
  \[
   \mathcal K=\bigcup_{j=0}^{J_0-1}\Phi_\ast^j(\mathcal C)
  \]
  is the set of the true states visited from $\mathcal C$ before step $J_0$ (empty for
  $J_0=0$). -/)]
def visitedSet (Φstar : U → U) (C : Set U) (J₀ : ℕ) : Set U :=
  ⋃ j < J₀, Φstar^[j] '' C

/-- The least mass `p(r) = inf_{u ∈ K} P(B_r(u))` that the measure `P` gives to the open
balls of radius `r` about the points of `K`, as an extended nonnegative real. -/
@[blueprint "def:lt-inf-ball-mass"
  (statement := /-- For a law $\Pi$ on $U_0$, a set $\mathcal K\subseteq U_0$ and a radius
  $r$,
  \[
   p(r)=\inf_{u\in\mathcal K}\Pi(B_r(u))\in[0,\infty],
  \]
  where $B_r(u)$ is the open ball in $U_0$ (the infimum of the empty family is
  $\infty$). -/)]
noncomputable def infBallMass [PseudoMetricSpace U] [MeasurableSpace U] (P : Measure U)
    (K : Set U) (r : ℝ) : ℝ≥0∞ :=
  ⨅ u ∈ K, P (ball u r)

end LongTime
