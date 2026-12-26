import NeuralOperator.Setting.Rollout
import NeuralOperator.Torus.Defs

/-!
# Long-time rollout of the Picard-type FNO on the torus: definitions (Appendix F.6)

Definition module for the appendix section `app:F:long-time-fno`: the terminal trace
`ψ(u) = u(T)` and the pointwise clipping `𝒫_R` on the torus. It imports the definition modules
of the abstract rollout (`NeuralOperator/Setting/Rollout.lean`) and of the torus example
(`NeuralOperator/Torus/Defs.lean`), and no theorem module of the library. The statements are in
`NeuralOperator/Torus/Rollout.lean`.

## Encoding

The paper repeats, for the torus, the definitions of Section 6: `Φ_* = ψ ∘ 𝒢_*`, the
admissible set `U₀^{[κ]}`, the states `v_j`, `v̂_j`, the approximate transition
`Φ̂ = 𝒫_R ∘ ψ ∘ Γ̂`, the block-wise risk `L_j^block`, the set `𝒱_κ(Γ̂)` and the local error
`ε_loc^{[κ]}`. They are not defined again: they are the abstract definitions of
`NeuralOperator/Setting/Rollout.lean` for

* the torus Picard system `P := Torus.picardSystem d h` (so `𝒢_* = P.solution Fstar` for the
  true nonlinearity `Fstar : lipClass M L`),
* the terminal trace `τ := Torus.torusTrace d h` defined here, and
* a local model `Γ̂ : InitialData 𝕋^d R → SolutionSpace 𝕋^d T M` (for the Picard-type FNO:
  `Torus.fno d N ℓ h.M_nonneg ρ`).

That is: `P.trueTransition τ Fstar` (`Φ_*`), `P.trueState τ Fstar j` (`v_j`),
`P.admissibleSet τ Fstar U₀ κ` (`U₀^{[κ]}`), `PicardSystem.learnedTransition τ Γ̂` (`Φ̂`),
`PicardSystem.learnedState τ Γ̂ j` (`v̂_j`), `P.condLaw τ Fstar ν U₀ κ` (`Π_κ`),
`P.blockRisk τ Fstar ν μ U₀ κ Γ̂ j` (`L_j^block[Γ̂]`), `P.rolloutStates τ Fstar U₀ κ Γ̂`
(`𝒱_κ(Γ̂)`) and `P.localError τ Fstar U₀ κ Γ̂` (`ε_loc^{[κ]}`, with values in `ℝ≥0∞`).

`Torus.torusTrace d h` is the terminal trace of the concrete carrier
(`NeuralOperator.terminalTrace`) for `X = 𝕋^d`: `ψ(u) = u(T) ∈ C(𝕋^d)`, the inclusion
`U_{0,R} ⊂ C(𝕋^d)` and the pointwise clipping `𝒫_R : C(𝕋^d) → U_{0,R}`, with `L_ψ = 1`. The
ambient space of the terminal values is `C(𝕋^d)` (the paper: `ψ : U_M → C(𝕋^d)`).
-/

open Set Metric
open scoped NNReal ENNReal

namespace NeuralOperator

namespace Torus

variable (d : ℕ) {R M : ℝ} {L : ℝ≥0} {T : ℝ} {δ : ℝ≥0}

/-- The terminal trace of the torus: `ψ(u) = u(T) ∈ C(𝕋^d)` on `U_M`, the inclusion
`U_{0,R} ⊂ C(𝕋^d)` and the pointwise clipping `𝒫_R : C(𝕋^d) → U_{0,R}`; `L_ψ = 1`. -/
@[blueprint "def:no-torus-rollout-trace"
  (title := /-- Terminal trace and clipping on the torus -/)
  (statement := /-- The terminal trace map
    \[
      \psi:U_M\to C(\mathbb T^d),\quad\psi(u):=u(T),
    \]
    and the pointwise clipping map $\mathcal P_R:C(\mathbb T^d)\to U_{0,R}$,
    \[
      (\mathcal P_Rf)(x):=\max\{-R,\min\{f(x),R\}\} .
    \]
    The exact local time-$T$ transition is $\Phi_\ast:=\psi\circ\mathcal G_\ast$, with
    $\mathcal G_\ast=\mathcal G_{F_\ast}$, $F_\ast\in\mathcal F_{M,L}$.

    \emph{Formalization.} Under \eqref{key_para} (which gives $T\ge0$ and $R\ge0$), this is
    the terminal trace of Section 6 on the carrier
    $(U_{0,R},U_M)=(\{u_0\in C(\mathbb T^d):\|u_0\|\le R\},
      \{u\in C([0,T];C(\mathbb T^d)):\|u\|\le M\})$ with ambient space $C(\mathbb T^d)$ and
    $L_\psi=1$. The objects $\Phi_\ast$, $U_0^{[\kappa]}$, $v_j$, $\widehat v_j$,
    $L_j^{\rm block}$, $\mathcal V_\kappa$ and $\varepsilon_{\rm loc}^{[\kappa]}$ of the torus
    are those of Section 6 for the torus Picard system and this terminal trace. -/)]
def torusTrace (h : KeyPara R M L T δ) :
    TerminalTrace (InitialData (UnitAddTorus (Fin d)) R)
      (SolutionSpace (UnitAddTorus (Fin d)) T M) C(UnitAddTorus (Fin d), ℝ) :=
  terminalTrace (UnitAddTorus (Fin d)) M h.T_nonneg h.R_nonneg

section Trace

variable (h : KeyPara R M L T δ)

@[blueprint "def:no-torus-rollout-trace"
  (statement := /-- (Terminal trace.) $\psi(u)=u(T)$ for $u\in U_M$. -/)]
theorem torusTrace_ψ (u : SolutionSpace (UnitAddTorus (Fin d)) T M) :
    (torusTrace d h).ψ u = u.val ⟨T, h.T_nonneg, le_rfl⟩ := rfl

@[blueprint "def:no-torus-rollout-trace"
  (statement := /-- (Inclusion.) The inclusion $U_{0,R}\subset C(\mathbb T^d)$. -/)]
theorem torusTrace_incl (v : InitialData (UnitAddTorus (Fin d)) R) :
    (torusTrace d h).incl v = v.val := rfl

@[blueprint "def:no-torus-rollout-trace"
  (statement := /-- (Clipping.) $(\mathcal P_Rf)(x)=\max\{-R,\min\{f(x),R\}\}$ for
    $f\in C(\mathbb T^d)$ and $x\in\mathbb T^d$. -/)]
theorem torusTrace_clip_apply (f : C(UnitAddTorus (Fin d), ℝ)) (x : UnitAddTorus (Fin d)) :
    ((torusTrace d h).clip f).val x = max (-R) (min (f x) R) := rfl

@[blueprint "def:no-torus-rollout-trace"
  (statement := /-- (Lipschitz constant.) $L_\psi=1$. -/)]
theorem torusTrace_Lψ : (torusTrace d h).Lψ = 1 := rfl

/-- The exact transition of the torus: `Φ_*(v) = 𝒢_*(v)(T)`. -/
@[blueprint "def:no-torus-rollout-trace"
  (statement := /-- (Exact transition.) $\Phi_\ast(v)=\mathcal G_{F_\ast}(v)(T)$ for
    $v\in U_{0,R}$. -/)]
theorem trueTransition_eq (Fstar : lipClass M L) (v : InitialData (UnitAddTorus (Fin d)) R) :
    (picardSystem d h).trueTransition (torusTrace d h) Fstar v =
      ((picardSystem d h).solution Fstar v).val ⟨T, h.T_nonneg, le_rfl⟩ := rfl

/-- **The approximate rollout transition** (`eq:F:approx-rollout-transition`):
`Φ̂ = 𝒫_R ∘ ψ ∘ Γ̂`, that is `Φ̂(v)(x) = max(-R, min(Γ̂(v)(T)(x), R))`. -/
@[blueprint "eq:F:approx-rollout-transition"
  (title := /-- Approximate rollout transition of the Picard-type FNO -/)
  (statement := /-- The approximate rollout transition induced by the Picard-type FNO is
    \[
      \widehat\Phi^{\rm FNO}_{N,\ell,\eta}
      :=\mathcal P_R\circ\psi\circ\widehat\Gamma^{\rm FNO}_{N,\ell,\eta},
    \]
    and the approximate states are $\widehat v_0:=u_0$,
    $\widehat v_{j+1}:=\widehat\Phi^{\rm FNO}_{N,\ell,\eta}(\widehat v_j)$. The clipping is
    used only to keep the next input state inside $U_{0,R}$. It is not an output clipping
    layer in the local Picard-type FNO; the local FNO itself is already $U_M$-valued by
    \eqref{eq:F:approx-picard-self-map}.

    \emph{Formalization.} For every local model $\widehat\Gamma:U_{0,R}\to U_M$ the
    approximate transition of Section 6 with the terminal trace of the torus is
    $\widehat\Phi(v)(x)=\max\{-R,\min\{\widehat\Gamma(v)(T)(x),R\}\}$. -/)]
theorem learnedTransition_apply
    (Γhat : InitialData (UnitAddTorus (Fin d)) R → SolutionSpace (UnitAddTorus (Fin d)) T M)
    (v : InitialData (UnitAddTorus (Fin d)) R) (x : UnitAddTorus (Fin d)) :
    (PicardSystem.learnedTransition (torusTrace d h) Γhat v).val x =
      max (-R) (min ((Γhat v).val ⟨T, h.T_nonneg, le_rfl⟩ x) R) := rfl

end Trace

end Torus

end NeuralOperator
