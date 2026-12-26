import NeuralOperator.Setting.Picard
import NeuralOperator.Setting.Risk
import NeuralOperator.Setting.Rademacher
import NeuralOperator.Setting.Rollout
import NeuralOperator.Setting.Entropy
import NeuralOperator.ToMathlib.ContractingIterate
import NeuralOperator.ToMathlib.BallContraction
import NeuralOperator.ToMathlib.MonotoneIterate
import NeuralOperator.ToMathlib.BernoulliTail
import NeuralOperator.ToMathlib.Khintchine
import NeuralOperator.ToMathlib.PiecewiseAffine
import NeuralOperator.ToMathlib.LipschitzEntropy
import NeuralOperator.ToMathlib.DuhamelOperator
import NeuralOperator.ToMathlib.TorusHeatKernel
import NeuralOperator.ToMathlib.TorusHolder
import NeuralOperator.ToMathlib.FejerHolder
import NeuralOperator.ToMathlib.TorusHeatSmoothing
import NeuralOperator.ToMathlib.TorusSobolev
import NeuralOperator.ToMathlib.FejerKernel
import NeuralOperator.ToFoML.VectorContraction
import NeuralOperator.Picard.WellPosed
import NeuralOperator.Picard.Truncation
import NeuralOperator.Picard.Covering
import NeuralOperator.Picard.Semilinear
import NeuralOperator.Torus.Defs
import NeuralOperator.Torus.Contraction
import NeuralOperator.Torus.FNO
import NeuralOperator.Torus.Implementation
import NeuralOperator.Torus.Rademacher
import NeuralOperator.Torus.Generalization
import NeuralOperator.Torus.SobolevData
import NeuralOperator.Torus.FourierRate
import NeuralOperator.Torus.ParameterScaling
import NeuralOperator.Torus.RolloutDefs
import NeuralOperator.Torus.Rollout
import NeuralOperator.Rollout.Blockwise
import NeuralOperator.Generalization.UniformDeviation
import NeuralOperator.Generalization.Main
import NeuralOperator.Generalization.Entropy
import NeuralOperator.Generalization.Scaling

/-!
# NeuralOperator

Root module of the library `NeuralOperator`: the formalization of
"Generalization Error Bounds for Picard-Type Operator Learning in Nonlinear Parabolic PDEs"
(NeurIPS 2026, camera-ready version; arXiv:2605.10277). It imports every module of the
library; add each new module here.

Layout: `Setting/*` and `Torus/Defs`, `Torus/FNO` are definition modules
and import no theorem module (`Torus/SobolevData` holds two more definitions with their basic
lemmas); `ToMathlib/*` and `ToFoML/*` hold general-purpose lemmas that
do not depend on the rest of the library.
-/
