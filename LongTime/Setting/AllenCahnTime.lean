import LongTime.Setting.AllenCahn

/-!
# Time outside the sampled interval in the Allen–Cahn example (definitions)

Definition module for `prop:ac-time` of the draft (time outside the sampled interval) and for
the displays `eq:ac-d`, `eq:ac-radius`, `eq:ac-transient` and `eq:time` around it. It imports
definition modules only. The setting is the one of `LongTime/Setting/AllenCahn.lean` with
`[a, b] = [1/2, 2]`: signed coordinates `w = σ u`, the learned scalar map `\hat Y_T` (a
function `Yhat : ℝ → ℝ`), the sampled interval `I = [1/2, 3/2]` and the factor
`δ_I = e^{-3T/4}`.

## Encoding

* **Entry step.** `acEntryStep Yhat` is the draft's
  `J_I = min {j ≥ 0 : \hat Y_T^j(2) ∈ I}`, the first step at which the orbit of the upper
  endpoint `2` under the learned scalar map lies in `I`. The draft sets `min ∅ = ∞`; here the
  infimum of the empty set of natural numbers is `0`, so the value is meaningful only when
  the orbit reaches `I`. The statements that use it prove `∃ j, Yhat^[j] 2 ∈ I` first.
* **The bound `Q_J`.** `acTimeBound T Qinf k` is
  `(1/2) δ_I^k + Q_∞ (1 - δ_I^k)` with `δ_I = e^{-3T/4}`, as a function of `k = J - J_I` and
  of the number `Q_∞`; `Q_J` of the draft is `acTimeBound T Q_∞ (J - J_I)` for `J ≥ J_I`.
* **The bound `D_n`.** `acScalarBound η ε` is
  `D_n = inf_{0 < r ≤ 1/2} (η_I r + √(6/r) ε_n)`, as a function of the Lipschitz bound `η_I`
  and of `ε_n`. It is an infimum of real numbers, used for `η, ε ≥ 0` only (the family is
  then bounded below by `0`; an infimum of a family that is not bounded below is `0` in
  Lean).
* **The constant `C_T`.** `acTimeConst η T` is `(η_I + √6) / (1 - δ_I)`; the draft's
  `C_T = (e^{1/2} + e^T + √6) / (1 - e^{-3T/4})` is `acTimeConst (e^{1/2} + e^T) T`. It is
  used for `T > 0` (for `T = 0` the denominator vanishes).
-/

open Set

namespace LongTime

/-- The entry step `J_I = min {j ≥ 0 : \hat Y_T^j(2) ∈ I}`, `I = [1/2, 3/2]`: the first step
at which the orbit of the upper endpoint `2` under the learned scalar map `Yhat` lies in the
sampled interval. If the orbit never reaches `I` the value is `0` (the infimum of the empty
set of natural numbers). -/
@[blueprint "def:lt-ac-entry-step"
  (statement := /-- Let $I=[1/2,3/2]$ and let $\widehat Y_T$ be the learned scalar map,
  $\widehat Y_T(c)\mathbf 1=\sigma\Phi_\rho(\sigma c\mathbf 1)$. Set
  \[
   J_I=\min\{j\ge0:\widehat Y_T^{\,j}(2)\in I\},\quad \min\varnothing=\infty .
  \]
  This is the first step when the upper endpoint reaches $I$.

  \emph{Formalization.} $J_I$ is a natural number, defined for every map
  $\widehat Y_T:\mathbb R\to\mathbb R$ as the infimum of the set
  $\{j:\widehat Y_T^{\,j}(2)\in I\}$ of natural numbers. If this set is empty the value is
  $0$, not $\infty$: the statements that use $J_I$ first prove that the set is nonempty. -/)]
noncomputable def acEntryStep (Yhat : ℝ → ℝ) : ℕ :=
  sInf {j : ℕ | Yhat^[j] 2 ∈ Icc (1 / 2 : ℝ) (3 / 2)}

/-- The bound `Q_J = (1/2) δ_I^k + Q_∞ (1 - δ_I^k)` of `prop:ac-time`, with
`δ_I = e^{-3T/4}`, as a function of the number of steps `k = J - J_I` after the entry step
and of the limit `Q_∞`. -/
@[blueprint "def:lt-ac-time-bound"
  (statement := /-- Set $\delta_I=e^{-\frac{3T}{4}}$. For a real $Q_\infty$ and an integer
  $k\ge0$,
  \[
   Q(k)=\frac{1}{2}\delta_I^{k}+Q_\infty(1-\delta_I^{k}) .
  \]
  The bound $Q_J$ of \texttt{prop:ac-time} is $Q(J-J_I)$ for $J\ge J_I$. -/)]
noncomputable def acTimeBound (T Qinf : ℝ) (k : ℕ) : ℝ :=
  1 / 2 * Real.exp (-(3 * T / 4)) ^ k + Qinf * (1 - Real.exp (-(3 * T / 4)) ^ k)

/-- The bound `D_n = inf_{0 < r ≤ 1/2} (η_I r + √(6/r) ε_n)` of `eq:ac-d` on the distance of
the learned scalar map to the scalar flow on `I`, as a function of the Lipschitz bound `η_I`
and of `ε_n`. -/
@[blueprint "def:lt-ac-scalar-bound"
  (statement := /-- For $\eta_I\ge0$ and $\varepsilon_n\ge0$,
  \[
   D_n:=\inf_{0<r\le\frac{1}{2}}\left(\eta_I r+\sqrt{\frac{6}{r}}\,\varepsilon_n\right).
  \]

  \emph{Formalization.} The infimum of a set of real numbers, as a function of two real
  arguments $\eta_I$ and $\varepsilon_n$. For $\eta_I,\varepsilon_n\ge0$ the set is nonempty
  and bounded below by $0$; the statements assume this. -/)]
noncomputable def acScalarBound (η ε : ℝ) : ℝ :=
  sInf ((fun r : ℝ => η * r + Real.sqrt (6 / r) * ε) '' Ioc 0 (1 / 2))

/-- The constant `C_T = (η_I + √6) / (1 - δ_I)`, `δ_I = e^{-3T/4}`, of `eq:ac-transient`, as
a function of the Lipschitz bound `η_I` and of `T`. -/
@[blueprint "def:lt-ac-time-const"
  (statement := /-- For $\eta_I\ge0$ and $T>0$, with $\delta_I=e^{-\frac{3T}{4}}$,
  \[
   C_T=\frac{\eta_I+\sqrt6}{1-\delta_I} .
  \]
  For the grid model, $\eta_I=e^{\frac{1}{2}}+e^T$ and
  $C_T=(e^{\frac{1}{2}}+e^T+\sqrt6)/(1-e^{-\frac{3T}{4}})$. -/)]
noncomputable def acTimeConst (η T : ℝ) : ℝ :=
  (η + Real.sqrt 6) / (1 - Real.exp (-(3 * T / 4)))

/-! ### Unfolding lemmas -/

/-- If the orbit of `2` reaches `I`, it lies in `I` at the entry step. -/
@[blueprint "claim:lt-ac-entry-step-mem"
  (statement := /-- If $\widehat Y_T^{\,j}(2)\in I$ for some $j\ge0$, then
  $\widehat Y_T^{\,J_I}(2)\in I$: the minimum in the definition of $J_I$
  (\texttt{def:lt-ac-entry-step}) is attained. -/)]
theorem acEntryStep_mem {Yhat : ℝ → ℝ} (h : ∃ j, Yhat^[j] 2 ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    Yhat^[acEntryStep Yhat] 2 ∈ Icc (1 / 2 : ℝ) (3 / 2) :=
  Nat.sInf_mem (s := {j : ℕ | Yhat^[j] 2 ∈ Icc (1 / 2 : ℝ) (3 / 2)}) h

/-- The entry step is at most every step at which the orbit of `2` lies in `I`. -/
@[blueprint "claim:lt-ac-entry-step-le"
  (statement := /-- If $\widehat Y_T^{\,j}(2)\in I$, then $J_I\le j$
  (\texttt{def:lt-ac-entry-step}). -/)]
theorem acEntryStep_le {Yhat : ℝ → ℝ} {j : ℕ} (h : Yhat^[j] 2 ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    acEntryStep Yhat ≤ j :=
  Nat.sInf_le h

/-- `Q(0) = 1/2`. -/
@[blueprint "claim:lt-ac-time-bound-zero"
  (statement := /-- $Q(0)=1/2$ (\texttt{def:lt-ac-time-bound}). -/)]
theorem acTimeBound_zero (T Qinf : ℝ) : acTimeBound T Qinf 0 = 1 / 2 := by
  simp [acTimeBound]

/-- The recursion of the bound: `Q(k + 1) = δ_I Q(k) + Q_∞ (1 - δ_I)`. -/
@[blueprint "claim:lt-ac-time-bound-succ"
  (statement := /-- For every integer $k\ge0$,
  $Q(k+1)=\delta_IQ(k)+Q_\infty(1-\delta_I)$ (\texttt{def:lt-ac-time-bound}). -/)]
theorem acTimeBound_succ (T Qinf : ℝ) (k : ℕ) :
    acTimeBound T Qinf (k + 1) =
      Real.exp (-(3 * T / 4)) * acTimeBound T Qinf k +
        Qinf * (1 - Real.exp (-(3 * T / 4))) := by
  simp only [acTimeBound, pow_succ]
  ring

/-- The bound as a perturbation of its limit: `Q(k) = Q_∞ + (1/2 - Q_∞) δ_I^k`. -/
@[blueprint "claim:lt-ac-time-bound-eq"
  (statement := /-- For every integer $k\ge0$,
  $Q(k)=Q_\infty+(\frac12-Q_\infty)\delta_I^{k}$ (\texttt{def:lt-ac-time-bound}). -/)]
theorem acTimeBound_eq (T Qinf : ℝ) (k : ℕ) :
    acTimeBound T Qinf k = Qinf + (1 / 2 - Qinf) * Real.exp (-(3 * T / 4)) ^ k := by
  simp only [acTimeBound]
  ring

end LongTime
