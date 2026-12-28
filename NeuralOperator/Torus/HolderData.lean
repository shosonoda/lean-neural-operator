import NeuralOperator.Torus.Defs
import NeuralOperator.ToMathlib.TorusHolder

/-!
# The Hölder ball of initial data on the torus: definition (Remark F.13)

Definition module for the common compact set of the long-time rollout of Remark
`rem:F:oracle-long-time-local-error` (Remark F.13 of the paper),

  `K = {v ∈ U_{0,R} : [v]_{C^{0,γ}} ≤ B}`.

It imports the definitions of the torus example and the general module that defines Hölder
functions on the torus (`UnitAddTorus.IsHolder`), and no theorem module of the torus example.
The statements about `K` are in `NeuralOperator/Torus/RolloutHolder.lean`.
-/

open Set Metric

namespace NeuralOperator

namespace Torus

/-- The Hölder ball of initial data `K = {v ∈ U_{0,R} : [v]_{C^{0,γ}} ≤ B}`. -/
@[blueprint "def:torus-holder-data"
  (title := /-- H\"older ball of initial data -/)
  (statement := /-- For $\gamma,B\in\mathbb R$ let
    \[
      K:=\{v\in U_{0,R}:[v]_{C^{0,\gamma}}\le B\} .
    \]

    \emph{Formalization.} $K$ is the set of the $v\in U_{0,R}$ (continuous functions with
    $\|v\|_{L^\infty(\mathbb T^d)}\le R$) that are $\gamma$-H\"older with constant $B$ on the
    unit torus (Definition \ref{def:torus-holder}:
    $|v(x)-v(y)|\le B\|x-y\|^\gamma$ with the sup-norm distance of $(\mathbb R/\mathbb Z)^d$).
    The paper uses $\mathbb R^d/(2\pi\mathbb Z)^d$ with the Euclidean distance; the two
    seminorms differ by a factor that depends on $d$ and $\gamma$ only. -/)]
def holderData (d : ℕ) (R γ B : ℝ) : Set (InitialData (UnitAddTorus (Fin d)) R) :=
  {v | UnitAddTorus.IsHolder B γ v.val}

end Torus

end NeuralOperator
