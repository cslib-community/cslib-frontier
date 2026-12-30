/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.NativeBridge
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.RouterBurst
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Emulation
import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose

/-!
# Adaptive UC Composition in the Push Runtime

If `π` push-emulates `φ` for every initial corruption schedule, then the adaptive hybrid protocol
`ρ` calling `π` push-emulates `ρ` calling `φ`. One `.corrupt i` query corrupts party `i` in `ρ` and
in its subroutine together (`UC.composeAdaptive`), unlike in the static-wiring theorem
`PushEmulates.compose`, whose hybrid and subroutine have separate network ports. Hypotheses and
conclusions quantify over all native push adversaries and environments.

The proof transports the hypothesis to the pull model, composes there, and transports back, using
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/Emulation.lean`. The module also extends the
modular corruption router of
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/RouterBurst.lean` from embedded pull
participants to native ones.

## Model and scope

All results are original library infrastructure (no cited theorem) in the statistical,
unbounded-local-computation, call-bounded, single-token push runtime and the snapshot
adaptive-corruption model of `UC.Adaptive`. One subroutine
instance is replaced, and `ViewStableOnCorrupt` is required of `ρ`, `π`, and `φ` (vacuous for
`.erasing` protocols). This is not the PPT ITM composition theorem of [Canetti2020].

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.PushEmulatesWithin.composeAdaptive`,
  `PushEmulates.composeAdaptive`: concrete and asymptotic adaptive composition.
* `Cslib.Crypto.Protocols.UC.TypedPush.PushEmulates.composeAdaptive_trans`: replacing a subroutine
  in a hybrid realization of `ψ`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_adaptiveRouter_eq_execSystem`: the
  separated router and inner protocol run like the routed protocol for native participants.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §6.1 (composition) and §7.1
  (adaptive corruption), as background only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped NNReal

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ Viewρ View₁ View₂ : Type}

/-! ### Composition theorems -/

section Compose

variable {mode : UC.CorruptionMode}
  {ρ : UC.AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
  {π : UC.AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
  {φ : UC.AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂} {pρ : Polynomial ℕ}

/-- **Concrete adaptive composition in the push runtime.** Replacing the subroutine `φ` by `π` in a
`pρ`-bounded adaptive hybrid `ρ` keeps push emulation. The error is that of the subroutine for the
dummy adversary, at the budget of the environment that absorbs the adversary and `ρ`. -/
theorem PushEmulatesWithin.composeAdaptive (hρ_view : ρ.ViewStableOnCorrupt)
    (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt) (hρ : ρ.PolyBounded pρ)
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : ∀ C₀, PushEmulatesWithin (adaptivePushProtocol mode π C₀) (adaptivePushProtocol mode φ C₀)
      g ε) (C₀ : ℕ → Finset (Fin n)) :
    PushEmulatesWithin (adaptivePushProtocol mode (UC.composeAdaptive ρ π) C₀)
      (adaptivePushProtocol mode (UC.composeAdaptive ρ φ) C₀)
      ((UC.compSimPoly (pushPullAdvPoly g + 1)).comp
        (Polynomial.X + pushPullAdvPoly Polynomial.X))
      (fun pA pZ => ε 0 (UC.absorbAdaptiveCheckPoly
        (UC.absorbPoly (pushPullEnvPoly pZ) (pushPullAdvPoly pA)) pρ)) :=
  pushEmulatesWithin_of_adaptiveEmulatesWithin
    ((adaptiveEmulatesDummyWithin_of_pushEmulatesDummyWithin fun C₁ =>
      (h C₁).pushEmulatesDummyWithin).compose hρ_view hπ_view hφ_view hρ).emulatesWithin C₀

/-- **Asymptotic adaptive composition in the push runtime.** Replacing the subroutine `φ` by `π` in
a polynomially bounded adaptive hybrid `ρ` keeps push emulation. -/
theorem PushEmulates.composeAdaptive (hρ_view : ρ.ViewStableOnCorrupt)
    (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt) (hρ : ρ.PolyBounded pρ)
    (h : ∀ C₀, PushEmulates (adaptivePushProtocol mode π C₀) (adaptivePushProtocol mode φ C₀))
    (C₀ : ℕ → Finset (Fin n)) :
    PushEmulates (adaptivePushProtocol mode (UC.composeAdaptive ρ π) C₀)
      (adaptivePushProtocol mode (UC.composeAdaptive ρ φ) C₀) :=
  pushEmulates_of_adaptiveEmulates (((adaptiveEmulates_iff_pushEmulates mode π φ).mpr h).compose
    hρ_view hπ_view hφ_view hρ) C₀

/-- **Adaptive realization through a hybrid.** If `ρ` calling `φ` realizes `ψ` and `π` realizes `φ`,
then `ρ` calling `π` realizes `ψ`. -/
theorem PushEmulates.composeAdaptive_trans {NetQ' NetR' View' : Type}
    {ψ : UC.AdaptiveProtocol n In Out NetQ' NetR' View'} (hρ_view : ρ.ViewStableOnCorrupt)
    (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt) (hρ : ρ.PolyBounded pρ)
    (h : ∀ C₀, PushEmulates (adaptivePushProtocol mode π C₀) (adaptivePushProtocol mode φ C₀))
    (hψ : ∀ C₀, PushEmulates (adaptivePushProtocol mode (UC.composeAdaptive ρ φ) C₀)
      (adaptivePushProtocol mode ψ C₀)) (C₀ : ℕ → Finset (Fin n)) :
    PushEmulates (adaptivePushProtocol mode (UC.composeAdaptive ρ π) C₀)
      (adaptivePushProtocol mode ψ C₀) :=
  (PushEmulates.composeAdaptive hρ_view hπ_view hφ_view hρ h C₀).trans (hψ C₀)

end Compose

/-! ### Modular corruption routing for native participants -/

section Routed

variable {View AIn AOut : Type}

/-- **Modular routing for native participants.** Splitting a routed adaptive protocol into the
corruption router and the unrouted inner protocol keeps the output law of `run`, for every native
push adversary and environment, once the split system gets three times the fuel. -/
theorem eval_run_plugSystem_adaptiveRouter_eq_execSystem (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View) (C₀ : ℕ → Finset (Fin n)) (κ : ℕ)
    (A : PushComponent (adaptiveAdvSig n In Out NetQ NetR View AIn AOut))
    (Z : EnvComponent (adaptiveEnvSig n In Out AIn AOut)) {m tA f₁ f₂ : ℕ}
    (hZ : Z.EmitBounded m) (hA : A.CascadeBounded (pushAdvCascadeSpec ..) tA)
    (hf₁ : pushExecFuel m tA ≤ f₁) (hf₂ : 3 * pushExecFuel m tA ≤ f₂) (aux : List Bool) :
    (run (plugSystem (protoHoleCtx A Z)
        ((adaptiveRouterCtx mode (C₀ κ)).plugSub (adaptiveInnerSub P κ (C₀ κ)))) aux f₂).eval =
      (run (execSystem (adaptivePushProtocol mode P C₀ κ) A Z) aux f₁).eval := by
  have h0 := eval_run_execSystem_none_eq_zero (adaptivePushProtocol mode P C₀ κ) A Z hZ hA le_rfl
    aux
  rw [eval_run_eq_of_none_eq_zero _ aux h0 hf₁]
  rw [eval_run_execSystem_eq_plug_proto] at h0 ⊢
  exact eval_run_eq_of_burstSim_none_eq_zero
    (stepBurstSimPlugSystemAdaptiveRouter (protoHoleCtx A Z) mode P κ (C₀ κ)).toBurstSim aux
    (exists_init_coupling_plugSystem_adaptiveRouter (protoHoleCtx A Z) mode P κ (C₀ κ) aux) h0 hf₂

end Routed

/-! ### Inline non-vacuity witness under adaptive corruption -/

section Witness

/-- One party echoes its input, and the network port returns `r`. -/
private def echoProto {NR : Type} (r : NR) : UC.AdaptiveProtocol 1 Bool Bool Unit NR Unit where
  machine _ :=
    { State := Unit
      init := pure ()
      handle
        | .inl (_, b), s => pure (some b, s)
        | .inr (), s => pure (r, s) }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

private def addBit : UC.AdaptiveNetR Bool Unit Unit → UC.AdaptiveNetR Bool Bool Unit
  | .party o => .party o
  | .corrupt c => .corrupt c
  | .net () => .net true

private def addBitSim (C₀ : ℕ → Finset (Fin 1)) :
    UC.AdaptiveAdversary 1 Bool Bool Unit Unit Unit (UC.AdaptiveNetQ 1 Bool Unit)
      (UC.AdaptiveNetR Bool Bool Unit) where
  initial := C₀
  machine _ :=
    { State := Unit
      init := pure ()
      handle := fun q s => ProbOracleComp.query (spec := UC.netSpec (UC.AdaptiveNetQ 1 Bool Unit)
        (UC.AdaptiveNetR Bool Unit Unit)) q >>= fun r => pure (addBit r, s) }

private theorem echoProto_adaptiveEmulates :
    UC.AdaptiveEmulatesDummyWithin .adaptive (echoProto true) (echoProto ()) 1 (fun _ _ => 0) := by
  refine fun C₀ => ⟨addBitSim C₀, fun κ => ⟨.pure _ _, fun q s => ?_⟩, fun Z _ _ κ z => ?_⟩
  · exact ((OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by simp)
  · have h : (UC.adaptiveExec .adaptive (echoProto true)
        (UC.adaptiveDummyAdversary C₀ Unit Bool) Z κ z).eval =
        (UC.adaptiveExec .adaptive (echoProto ()) (addBitSim C₀) Z κ z).eval := by
      rw [UC.adaptiveExec_dummyAdversary]
      refine UC.Machine.eval_run_map_state _ (UC.adaptiveExecMachine .adaptive (echoProto ())
        (addBitSim C₀) κ) (fun s => s.2) ?_ (fun q s => ?_) _
      · simp [UC.adaptiveExecMachine, UC.Machine.comp, UC.liftAdaptiveAdversary,
          UC.Machine.liftRight, UC.adaptiveRouter, echoProto, addBitSim]
      · obtain ⟨⟨⟩, rs⟩ := s
        rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | nq)
        · refine Eq.trans ?_ (congrArg (Functor.map _) (UC.adaptiveExecMachine_handle_inl_party
            .adaptive (echoProto ()) (addBitSim C₀) κ i x () rs)).symm
          by_cases hi : i ∈ rs.corrupted
          · refine (ite_eq_left hi).trans ?_
            rw [ite_eq_left hi]
            rfl
          · refine (ite_eq_right hi).trans ?_
            rw [ite_eq_right hi]
            rfl
        · rfl
        · by_cases hi : i ∈ rs.corrupted <;>
            uc_norm [UC.adaptiveExecMachine, UC.Machine.comp, UC.liftAdaptiveAdversary,
              UC.Machine.liftRight, UC.adaptiveRouter, echoProto, addBitSim, addBit, StateT.run, hi,
              ↓reduceIte, Equiv.prodAssoc_apply]
        · rfl
        · rfl
    rw [UC.adaptiveAdvantage, h, Game.advantage_self]

/-- The hybrid forwards the negated input of each party to the subroutine. -/
private def negHybrid : UC.AdaptiveHybridProtocol 1 Bool Bool Unit Unit Bool Bool Unit where
  machine _ :=
    { State := Unit
      init := pure ()
      handle
        | .inl (i, b), s => ProbOracleComp.query (spec := UC.partySpec 1 Bool Bool) (i, !b) >>=
            fun o => pure (o, s)
        | .inr (), s => pure ((), s) }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

/-- Adaptive composition applies with zero error to subroutines with different network reply types
(`Bool` and `Unit`) under a hybrid that calls them. -/
private example (C₀ : ℕ → Finset (Fin 1)) :
    PushEmulates
      (adaptivePushProtocol .adaptive (UC.composeAdaptive negHybrid (echoProto true)) C₀)
      (adaptivePushProtocol .adaptive (UC.composeAdaptive negHybrid (echoProto ())) C₀) := by
  have hρ : negHybrid.PolyBounded 1 := by
    refine fun κ => ⟨.pure _ _, fun q s => ?_⟩
    rcases q with ⟨i, b⟩ | _
    · exact ((OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by simp)
    · exact .pure _ _
  have h := pushEmulatesWithin_of_adaptiveEmulatesWithin echoProto_adaptiveEmulates.emulatesWithin
  exact (PushEmulatesWithin.composeAdaptive (.of_erasing rfl) (.of_erasing rfl) (.of_erasing rfl)
    hρ h C₀).pushEmulates fun _ _ => negligible_zero

end Witness

end Cslib.Crypto.Protocols.UC.TypedPush
