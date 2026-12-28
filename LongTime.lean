import LongTime.Setting.Rollout
import LongTime.PicardGrid.Defs
import LongTime.Deterministic.Propagation
import LongTime.Deterministic.Local
import LongTime.Stat.LocalBound
import LongTime.Stat.Late
import LongTime.Stat.Direct
import LongTime.Stat.Uniform
import LongTime.Setting.FiniteHorizon
import LongTime.Stat.FiniteHorizon
import LongTime.Stat.Transfer
import LongTime.Setting.Dyadic
import LongTime.Stat.Dyadic
import LongTime.Order.Limit
import LongTime.Setting.OrderRisk
import LongTime.Order.Risk
import LongTime.PicardGrid.Equivalence
import LongTime.PicardGrid.Order
import LongTime.PicardGrid.Norms
import LongTime.PicardGrid.Contract
import LongTime.PicardGrid.Stability
import LongTime.PicardGrid.Cover
import LongTime.Grid.Defs
import LongTime.Grid.Heat
import LongTime.Grid.Flow
import LongTime.AllenCahn.Defs
import LongTime.AllenCahn.Scalar
import LongTime.Setting.AllenCahn
import LongTime.AllenCahn.Main
import LongTime.AllenCahn.GridFlow
import LongTime.Setting.AllenCahnTime
import LongTime.AllenCahn.Time

/-!
# LongTime

Root module of the library `LongTime`: the formalization of the draft on long-time
prediction with learned solution operators (the second manuscript). The Lean sources and the
blueprint of this library are published together with `NeuralOperator`; the draft itself
is not. It imports every module of the library; add each new module here.

Layout: `Setting/*`, `PicardGrid/Defs`, `PicardGrid/Norms`, `AllenCahn/Defs` and `Grid/Defs`
are definition modules and import no theorem module. `LongTime` may import the
general-purpose modules `NeuralOperator.ToMathlib.*`; nothing in `NeuralOperator` imports
`LongTime`.
-/
