import LongTime.Setting.Rollout
import LongTime.PicardGrid.Defs
import LongTime.Deterministic.Propagation
import LongTime.Deterministic.Local
import LongTime.Stat.LocalBound
import LongTime.Stat.Late
import LongTime.Stat.Direct
import LongTime.Order.Limit
import LongTime.PicardGrid.Equivalence
import LongTime.PicardGrid.Order

/-!
# LongTime

Root module of the library `LongTime`: the formalization of the draft on long-time
prediction with learned solution operators (the second manuscript). The Lean sources and the
blueprint of this library are published together with `NeuralOperator`; the draft itself
is not. It imports every module of the library; add each new module here.

Layout: `Setting/*` and `PicardGrid/Defs` are definition modules and import
no theorem module. `LongTime` may import the general-purpose modules
`NeuralOperator.ToMathlib.*`; nothing in `NeuralOperator` imports `LongTime`.
-/
