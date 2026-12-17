/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Unified
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.GhostKernel
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Real-Side Unified Flagged Coupling and Until-Bad Bound for Verifiable `2HashDH` UC VOPRF

This module couples the function-table real execution `voprfRealFnHandler` (`Model.lean`) of
`voprfReal` to the `isReal = true` branch of
`OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k true)` (`Unified.lean`) for every
static corruption set `C : Finset (Fin 2)` (`eval_voprfRealFn_eq_unified`), and derives:

* Exact `0`-error UC execution equality whenever both parties are corrupted (`C = {0, 1}`):
  `eval_exec_voprf_of_bothCorrupt`.
* The universal until-bad advantage bound `advantage_voprf_le_bad`, bounding real-vs-ideal UC
  distinguishing advantage across arbitrary static corruption sets `C : Finset (Fin 2)` by
  `Game.succProbability` of the unified `FlagBad` event via `voprfUnified_identicalUntilBad` and
  `ProbOracleComp.IdenticalUntilBad`.

These results are original local-model couplings in `cslib-frontier`'s call-bounded, pull-based,
static-corruption, programmable-RO UC port model (mirroring
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.RealUnified`); no cited theorem is claimed.
Concrete corrupted-server Fiat–Shamir DLEQ soundness (`0 ∈ C`) and honest-server ZK programming
collision bounds (`0 ∉ C`) are proved in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Security`.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.eval_voprfRealFn_eq_unified`: for every `C`, `d`, and `k`,
  `voprfRealFnHandler` matches `withBadFlag (voprfUnifiedStep F outBits κ C d k true)` in output
  law.
* `Cslib.Crypto.Protocols.UC.VOPRF.eval_exec_voprf_of_bothCorrupt`: exact real/ideal UC execution
  equality when both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`).
* `Cslib.Crypto.Protocols.UC.VOPRF.advantage_voprf_le_bad`: universal bound on real-vs-ideal UC
  distinguishing advantage by the unified `FlagBad` success probability.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 4.7 (`IdenticalUntilBad`) and Sections 11.6.3 / 19.5.2: background for the until-bad
  difference framework (no cited theorem is claimed).
* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified):
  verifiable `2HashDH` VOPRF background.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: static-corruption UC execution.
* IETF RFC 9497 (2023), mode `0x01` (VOPRF; locator not verified): protocol background.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

/-! ### Dropping `used` and bad flags on the `isReal = true` unified branch -/

open Classical in
private noncomputable def voprfUnifiedNoUsedRO (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (roQ : VOPRFROQuery F) (s : VOPRFUnifiedState F d) :
    PMF (VOPRFROValue × VOPRFUnifiedState F d) :=
  match roQ with
  | .hashGroup d' x =>
    if F.encDesc d' == F.encDesc d then
      (stepH1Fn F d x s.h1).map fun (t, h1') =>
        (.groupElem (F.encode d (t • F.generator d)), { s with h1 := h1' })
    else
      (stepVROOtherFn F outBits κ (.hashGroup d' x) s.roOther).map fun (v, ro') =>
        (v, { s with roOther := ro' })
  | .hashChal d' tr =>
    if F.encDesc d' == F.encDesc d then
      (stepVHChalFn F d tr s.hChal).map fun (cz, hc') =>
        (.chal cz.val, { s with hChal := hc' })
    else
      (stepVROOtherFn F outBits κ (.hashChal d' tr) s.roOther).map fun (v, ro') =>
        (v, { s with roOther := ro' })
  | .hashOut x u => match s.h2 (x, u) with
    | some y => PMF.pure (.digest y, s)
    | none =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        if F.isElem (d, u) then
          (stepH1Fn F d x s.h1).bind fun (t, h1') =>
            (stepTableFn outBits κ (some (unblindWord F d (.ofUnit t) u), x) s.table).map
              fun (y, tab') => (.digest y, { s with
                h1 := h1', table := tab', h2 := Function.update s.h2 (x, u) (some y) })
        else
          (dyadicSample outBits κ).eval.map fun y =>
            (.digest y, { s with h2 := Function.update s.h2 (x, u) (some y) })
      else if (0 : Fin 2) ∉ C then
        (stepH1Fn F d x s.h1).bind fun (t, h1') =>
          if u == F.encode d ((k * (t : ZMod (F.order d))) • F.generator d) then
            (stepTableFn outBits κ (none, x) s.table).map fun (y, tab') =>
              (.digest y, { s with
                h1 := h1', table := tab', h2 := Function.update s.h2 (x, u) (some y) })
          else
            (dyadicSample outBits κ).eval.map fun y =>
              (.digest y, { s with h1 := h1', h2 := Function.update s.h2 (x, u) (some y) })
      else
        (dyadicSample outBits κ).eval.map fun y =>
          (.digest y, { s with h2 := Function.update s.h2 (x, u) (some y) })

open Classical in
private noncomputable def voprfUnifiedNoUsed (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) :
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      StateT (VOPRFUnifiedState F d) PMF (VOPRFExecSpec F q)
  | .inr (.inr (.inl (.deliverToServer a))), s =>
    match s.committedKey with
    | none => PMF.pure (.inr (.inl .ack), s)
    | some pk =>
      if allowVDeliverToServer F C d s.serverUsed s.allowed s.resp
          (s.pending.map fun p => F.encode d (p.2 • F.generator d)) a then
        let b := F.smul (d, k.val, a)
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
          (stepVHChalFn F d (dleqCommitTranscript F d pk a b r) s.hChal).map fun (cz, hc') =>
            (.inr (.inl .ack), { s with
              serverUsed := s.serverUsed + 1
              resp := some
                { evalElem := b, proof := { chal := cz.val, resp := dleqRespond F d r cz k } }
              hChal := hc' })
      else PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl (.deliverToClient resp))), s =>
    match s.committedKey, s.pending with
    | some pk, some (inp, rSim) =>
      if allowVDeliverToClient F C d s.resp resp then
        let tr := dleqVerifyTranscript F d pk (F.encode d (rSim • F.generator d))
          resp.evalElem resp.proof
        (stepVHChalFn F d tr s.hChal).bind fun (cz, hc') =>
          let s₁ := { s with hChal := hc' }
          if cz.val == resp.proof.chal then
            let tag := if (0 : Fin 2) ∈ C then
              some (unblindWord F d (.ofUnit rSim) resp.evalElem) else none
            (stepTableFn outBits κ (tag, inp) s₁.table).map fun (y, tab') =>
              (.inr (.inl .ack), { s₁ with
                pending := none
                resp := if (0 : Fin 2) ∈ C then s₁.resp else none
                ready := some y
                table := tab' })
          else PMF.pure (.inr (.inl .ack), s₁)
      else PMF.pure (.inr (.inl .ack), s)
    | _, _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inr (.inl (i, roQ)))), s =>
    if i ∈ C then
      (voprfUnifiedNoUsedRO F outBits κ C d k roQ s).map fun (v, s') =>
        (.inr (.inr (.inl (some v))), s')
    else PMF.pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr (.inr roQ))), s =>
    (voprfUnifiedNoUsedRO F outBits κ C d k roQ s).map fun (v, s') => (.inr (.inr (.inr v)), s')
  | q, s => voprfUnifiedUnflagged F outBits κ C d k true q s

private theorem voprfUnifiedROStep_true_drop_used (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (roQ : VOPRFROQuery F) (s : VOPRFUnifiedState F d) :
    ((voprfUnifiedROStep F outBits κ C d k true roQ s).map (Prod.map id Prod.fst)).map
        (Prod.map id fun s' : VOPRFUnifiedState F d => { s' with used := 0 }) =
      voprfUnifiedNoUsedRO F outBits κ C d k roQ { s with used := 0 } := by
  cases roQ with
  | hashGroup d' x =>
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true <;>
      simp [voprfUnifiedROStep, voprfUnifiedNoUsedRO, hdd, PMF.map_comp, Function.comp_def]
  | hashChal d' tr =>
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true
    · simp only [voprfUnifiedROStep, voprfUnifiedNoUsedRO, hdd, ↓reduceIte, PMF.map_comp]
      rw [← stepVHChalFlagged_map_fst F C d tr s.hChal, PMF.map_comp]; rfl
    · simp [voprfUnifiedROStep, voprfUnifiedNoUsedRO, hdd, PMF.map_comp, Function.comp_def]
  | hashOut x u =>
    simp only [voprfUnifiedROStep, voprfUnifiedNoUsedRO]
    cases s.h2 (x, u) with
    | some _ => simp [PMF.pure_map]
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · by_cases he : F.isElem (d, u) = true <;>
          simp [h01, he, PMF.map_bind, PMF.map_comp, Function.comp_def]
      · by_cases h0 : (0 : Fin 2) ∉ C
        · simp only [h0, false_and, not_false_eq_true, ↓reduceIte, PMF.map_bind, PMF.map_comp,
            Function.comp_def]
          congr 1; funext ⟨t, h1'⟩
          by_cases hu : (u == F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)) = true
          · by_cases hc : (1 : Fin 2) ∈ C ∧ s.used < s.allowed <;>
              simp [hu, hc, PMF.map_comp, Function.comp_def]
          · simp [hu, PMF.map_comp, Function.comp_def]
        · simp [h01, h0, PMF.map_comp, Function.comp_def]

private theorem voprfUnifiedUnflagged_true_drop_used (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    {α : Type} (P : ProbOracleComp (VOPRFExecSpec F) α) :
    (ProbOracleComp.runWith (voprfUnifiedUnflagged F outBits κ C d k true) P
        (voprfInitUnifiedState F C d k)).map Prod.fst =
      (ProbOracleComp.runWith (voprfUnifiedNoUsed F outBits κ C d k) P
        (voprfInitUnifiedState F C d k)).map Prod.fst := by
  let zeroUsed : VOPRFUnifiedState F d → VOPRFUnifiedState F d := fun s => { s with used := 0 }
  have hinit : zeroUsed (voprfInitUnifiedState F C d k) = voprfInitUnifiedState F C d k := by
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp [zeroUsed, voprfInitUnifiedState, h0]
  conv_rhs => rw [← hinit]
  refine ProbOracleComp.runWith_map_fst_of_represent _ _ zeroUsed (fun q s => ?_) P
    (voprfInitUnifiedState F C d k)
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · by_cases hi : i ∈ C
    · simp [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, hi, zeroUsed]
    · by_cases h0 : i = 0
      · subst h0
        cases x <;>
          simp [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, hi, zeroUsed, pmf_norm]
      · cases x with
        | eval inp =>
          cases hp : s.pending <;>
            simp [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, hi, h0, hp,
              zeroUsed, pmf_norm]
        | params | poll | serverEval _ | allow =>
          simp [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, hi, h0, zeroUsed]
  · simp [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, zeroUsed]
  · cases netQ with
    | readParams | readBlinded | readResponse =>
      simp [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, zeroUsed]
    | registerKey pk =>
      simp only [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, zeroUsed]
      split_ifs <;> simp
    | deliverToServer a =>
      simp only [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, zeroUsed]
      cases hpk : s.committedKey with
      | none => simp [hpk]
      | some pk =>
        split_ifs
        · simp only [PMF.map_bind]
          congr 1; funext r
          cases hc : s.hChal (dleqCommitTranscript F d pk a (F.smul (d, k.val, a)) r) <;>
            simp [stepVHChalFn, RandomOracle.answer_of_none, RandomOracle.answer_of_some, hc,
              PMF.map_comp, Function.comp_def]
        · simp [hpk]
    | deliverToClient resp =>
      simp only [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, zeroUsed]
      cases hpk : s.committedKey with
      | none => simp [hpk]
      | some pk =>
        cases hp : s.pending with
        | none => simp [hpk, hp]
        | some p =>
          rcases p with ⟨inp, rSim⟩
          by_cases hallow : allowVDeliverToClient F C d s.resp resp = true
          · simp only [hallow, ↓reduceIte]
            by_cases h0 : (0 : Fin 2) ∈ C
            · by_cases hu : (unblindWord F d (.ofUnit rSim) resp.evalElem == pk) = true
              · have hueq : unblindWord F d (.ofUnit rSim) resp.evalElem = pk := beq_iff_eq.mp hu
                simp only [h0, hu, ↓reduceIte]
                rw [← stepVHChalFlagged_map_fst F C d _ s.hChal, PMF.bind_map, PMF.map_bind,
                  PMF.map_bind]
                congr 1; funext ⟨⟨cz, hc'⟩, badH⟩
                simp only [Function.comp_apply]
                by_cases hch : (cz.val == resp.proof.chal) = true <;>
                  simp [hch, hueq, PMF.map_comp, Function.comp_def, PMF.pure_map]
              · simp only [h0, hu, Bool.false_eq_true, ↓reduceIte]
                rw [← stepVHChalFlagged_map_fst F C d _ s.hChal, PMF.bind_map, PMF.map_bind,
                  PMF.map_bind]
                congr 1; funext ⟨⟨cz, hc'⟩, badH⟩
                simp only [Function.comp_apply]
                by_cases hch : (cz.val == resp.proof.chal) = true <;>
                  simp [hch, PMF.map_comp, Function.comp_def, PMF.pure_map]
            · simp only [h0, ↓reduceIte]
              rw [← stepVHChalFlagged_map_fst F C d _ s.hChal, PMF.bind_map, PMF.map_bind,
                PMF.map_bind]
              congr 1; funext ⟨⟨cz, hc'⟩, badH⟩
              simp only [Function.comp_apply]
              by_cases hch : (cz.val == resp.proof.chal) = true <;>
                simp [hch, PMF.map_comp, Function.comp_def, PMF.pure_map]
          · simp [hallow, hpk, hp]
  · by_cases hi : i ∈ C
    · simp only [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, hi, ↓reduceIte,
        PMF.map_comp]
      have := congrArg (PMF.map fun p => ((.inr (.inr (.inl (some p.1))) :
        RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)), p.2))
        (voprfUnifiedROStep_true_drop_used F outBits κ C d k roQ s)
      simpa only [PMF.map_comp, Function.comp_def, Prod.map, id_eq] using this
    · simp [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, hi, zeroUsed]
  · simp only [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, PMF.map_comp]
    have := congrArg (PMF.map fun p => ((.inr (.inr (.inr p.1)) :
      RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)), p.2))
      (voprfUnifiedROStep_true_drop_used F outBits κ C d k roQ s)
    simpa only [PMF.map_comp, Function.comp_def, Prod.map, id_eq] using this

/-! ### Ghost state, `VRealUInv`, kernel `vRealUKernel`, and `voprfRealFnHandler` unfoldings -/

private structure VRealGhost (F : DecodablePrimeOrderGroupFamily) : Type where
  st : VOPRFProtoState F × (VOPRFROQuery F → Option VOPRFROValue)
  h2Xs : List (List Bool) := []
  directH2 : List Bool × List Bool → Option ℕ := fun _ => none

private def vNeedsH1 (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (d : F.Desc)
    (u : List Bool) : Prop :=
  (0 : Fin 2) ∉ C ∨ ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, u) = true)

open Classical in
private noncomputable def vRealGhostUpdate (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (roQ : VOPRFROQuery F) (v : VOPRFROValue)
    (st' : VOPRFProtoState F × (VOPRFROQuery F → Option VOPRFROValue)) (g : VRealGhost F) :
    VRealGhost F :=
  match roQ, v with
  | .hashOut x u, .digest y =>
    { st := st'
      h2Xs := if vNeedsH1 F C d u then x :: g.h2Xs else g.h2Xs
      directH2 := Function.update g.directH2 (x, u) (some y) }
  | _, _ => { g with st := st' }

private noncomputable def vRealGhostNext (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) :
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      VOPRFExecSpec F q → VOPRFProtoState F × (VOPRFROQuery F → Option VOPRFROValue) →
      VRealGhost F → VRealGhost F
  | .inr (.inr (.inr (.inl (i, roQ)))), .inr (.inr (.inl (some v))), st', g =>
    if i ∈ C then vRealGhostUpdate F C d roQ v st' g else { g with st := st' }
  | .inr (.inr (.inr (.inr roQ))), .inr (.inr (.inr v)), st', g =>
    vRealGhostUpdate F C d roQ v st' g
  | _, _, st', g => { g with st := st' }

private theorem vRealGhostNext_st (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (r : VOPRFExecSpec F q) (st' : VOPRFProtoState F × (VOPRFROQuery F → Option VOPRFROValue))
    (g : VRealGhost F) : (vRealGhostNext F C d q r st' g).st = st' := by
  rcases q with _ | (_ | (_ | (⟨i, roQ⟩ | roQ)))
  · rfl
  · rfl
  · rfl
  · rcases r with _ | (_ | (opt | _)) <;> try rfl
    cases opt with
    | none => rfl
    | some v =>
      dsimp only [vRealGhostNext]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]; cases roQ <;> cases v <;> rfl
      · simp only [hi, ↓reduceIte]
  · rcases r with _ | (_ | (_ | v)) <;> try rfl
    cases roQ <;> cases v <;> rfl

private noncomputable def vRealGhostHandler (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) :
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      StateT (VRealGhost F) PMF (VOPRFExecSpec F q) :=
  fun q g => (voprfRealFnHandler F outBits κ C q g.st).map fun (r, st') =>
    (r, vRealGhostNext F C d q r st' g)

private noncomputable def vRealH1Of (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : VOPRFROQuery F → Option VOPRFROValue) (x : List Bool) : Option (ZMod (F.order d))ˣ :=
  (ro (.hashGroup d x)).bind fun
    | .groupElem w =>
      (F.decode d w).bind
        (open Classical in
          Function.extend (fun t : (ZMod (F.order d))ˣ => t • F.generator d)
            some (fun _ => none))
    | _ => none

private def vRealHChalOf (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : VOPRFROQuery F → Option VOPRFROValue) (tr : DLEQTranscript) :
    Option (ZMod (F.order d)) :=
  (ro (.hashChal d tr)).bind fun
    | .chal c => some (c : ZMod (F.order d))
    | _ => none

private theorem vRealH1Of_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : VOPRFROQuery F → Option VOPRFROValue) (x : List Bool) (t : (ZMod (F.order d))ˣ)
    (h : ro (.hashGroup d x) = some (.groupElem (F.encode d (t • F.generator d)))) :
    vRealH1Of F d ro x = some t := by
  classical
  have hinj : Function.Injective (fun t : (ZMod (F.order d))ˣ => t • F.generator d) :=
    fun _ _ h => Units.val_injective (F.smul_generator_injective d h)
  simp [vRealH1Of, h, F.decode_encode, hinj.extend_apply]

private theorem vRealH1Of_update_other (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : VOPRFROQuery F → Option VOPRFROValue) {q : VOPRFROQuery F}
    (hq : ∀ x, q ≠ .hashGroup d x) (v : Option VOPRFROValue) :
    vRealH1Of F d (open Classical in Function.update ro q v) = vRealH1Of F d ro := by
  classical
  funext x
  simp [vRealH1Of, Function.update_of_ne (Ne.symm (hq x))]

private theorem vRealH1Of_update_hashOut (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : VOPRFROQuery F → Option VOPRFROValue) (x u : List Bool) (v : Option VOPRFROValue) :
    vRealH1Of F d (open Classical in Function.update ro (.hashOut x u) v) = vRealH1Of F d ro :=
  vRealH1Of_update_other F d ro (fun _ h => by cases h) v

private theorem vRealH1Of_update_hashChal (F : DecodablePrimeOrderGroupFamily) (d d' : F.Desc)
    (ro : VOPRFROQuery F → Option VOPRFROValue) (tr : DLEQTranscript) (v : Option VOPRFROValue) :
    vRealH1Of F d (open Classical in Function.update ro (.hashChal d' tr) v) = vRealH1Of F d ro :=
  vRealH1Of_update_other F d ro (fun _ h => by cases h) v

private theorem vRealHChalOf_chal (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : VOPRFROQuery F → Option VOPRFROValue) (tr : DLEQTranscript) (cz : ZMod (F.order d))
    (h : ro (.hashChal d tr) = some (.chal cz.val)) :
    vRealHChalOf F d ro tr = some cz := by
  simp [vRealHChalOf, h]

private theorem vRealHChalOf_update_other (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : VOPRFROQuery F → Option VOPRFROValue) {q : VOPRFROQuery F}
    (hq : ∀ tr, q ≠ .hashChal d tr) (v : Option VOPRFROValue) :
    vRealHChalOf F d (open Classical in Function.update ro q v) = vRealHChalOf F d ro := by
  classical
  funext tr
  simp [vRealHChalOf, Function.update_of_ne (Ne.symm (hq tr))]

private structure VRealUInv (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (d : F.Desc)
    (k : ZMod (F.order d)) (g : VRealGhost F) : Prop where
  desc_eq : g.st.1.desc = d
  key_eq : (0 : Fin 2) ∉ C → g.st.1.key = k.val
  pubKey_honest : (0 : Fin 2) ∉ C → g.st.1.pubKey = some (F.encode d (k • F.generator d))
  pubKey_corrupt : (0 : Fin 2) ∈ C → ∀ pk, g.st.1.pubKey = some pk → F.isElem (d, pk) = true
  serverCorrupt_resp : (0 : Fin 2) ∈ C → g.st.1.serverResp = none
  clientCorrupt_pending : (1 : Fin 2) ∈ C → g.st.1.clientPending = none
  h1_inv : ∀ x v, g.st.2 (.hashGroup d x) = some v →
    ∃ t : (ZMod (F.order d))ˣ, v = .groupElem (F.encode d (t • F.generator d))
  hChal_inv : ∀ tr v, g.st.2 (.hashChal d tr) = some v →
    ∃ ch : ZMod (F.order d), v = .chal ch.val
  directH2_inv : ∀ x u y, g.directH2 (x, u) = some y →
    g.st.2 (.hashOut x u) = some (.digest y) ∧ (vNeedsH1 F C d u → x ∈ g.h2Xs)
  h2_inv : ∀ x u v, g.st.2 (.hashOut x u) = some v →
    ∃ y, v = .digest y ∧
      (g.directH2 (x, u) = some y ∨
        ((0 : Fin 2) ∉ C ∧ ∃ t : (ZMod (F.order d))ˣ, vRealH1Of F d g.st.2 x = some t ∧
          u = F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)) ∨
        ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, u) = true ∧
          (vRealH1Of F d g.st.2 x).isSome = true))
  pending_inv : ∀ sess, g.st.1.clientPending = some sess →
    ∃ r : (ZMod (F.order d))ˣ, sess.blind = .ofUnit r ∧
      ∃ t : (ZMod (F.order d))ˣ, vRealH1Of F d g.st.2 sess.input = some t ∧
        sess.blindedMsg = F.encode d ((r * t) • F.generator d)
  honest_resp : ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C) → ∀ resp, g.st.1.serverResp = some resp →
    ∃ sess r t, g.st.1.clientPending = some sess ∧ sess.blind = .ofUnit r ∧
      vRealH1Of F d g.st.2 sess.input = some t ∧
      resp.evalElem = F.encode d ((k * ((r * t : (ZMod (F.order d))ˣ) : ZMod (F.order d))) •
        F.generator d)

open Classical in
private noncomputable def vRealToUnified (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) (g : VRealGhost F)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ) : VOPRFUnifiedState F d where
  committedKey := g.st.1.pubKey
  allowed := g.st.1.allowed
  used := 0
  serverUsed := g.st.1.used
  pending := g.st.1.clientPending.map fun sess =>
    (sess.input, decodeUnit F d sess.blind * (h1' sess.input).getD 1)
  resp := g.st.1.serverResp
  ready := g.st.1.clientReady
  h1 := h1'
  h2 := g.directH2
  hChal := vRealHChalOf F d g.st.2
  roOther q := match q with
    | .hashGroup d' x =>
      if F.encDesc d' == F.encDesc d then none else g.st.2 (.hashGroup d' x)
    | .hashChal d' tr =>
      if F.encDesc d' == F.encDesc d then none else g.st.2 (.hashChal d' tr)
    | .hashOut _ _ => none
  table key := match key with
    | (some w, x) =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, w) = true then
        (h1' x).bind fun t =>
          (g.st.2 (.hashOut x (blindWord F d (.ofUnit t) w))).bind fun
            | .digest y => some y | _ => none
      else none
    | (none, x) =>
      if (0 : Fin 2) ∉ C then
        (h1' x).bind fun t =>
          (g.st.2 (.hashOut x (F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)))).bind
            fun | .digest y => some y | _ => none
      else none

private noncomputable def vRealUKernel (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) (g : VRealGhost F) : PMF (VOPRFUnifiedState F d) :=
  (preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).map (vRealToUnified F C d k g)

/-! ### Unfoldings of `voprfRealFnHandler` on multi-step queries -/

private theorem voprfRealFnHandler_inl_serverEval (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (hi : (0 : Fin 2) ∉ C)
    (inp : List Bool) (p : VOPRFProtoState F) (ro : VOPRFROQuery F → Option VOPRFROValue) :
    voprfRealFnHandler F outBits κ C (.inl (0, .serverEval inp)) (p, ro) =
      (stepVROFn F outBits κ (.hashGroup p.desc inp) ro).bind fun (v₁, ro₁) =>
        (stepVROFn F outBits κ
            (.hashOut inp (F.smul (p.desc, p.key, extractVGroupElem (some v₁)))) ro₁).map
          fun (v₂, ro₂) => (some (.value (extractVDigest (some v₂))), (p, ro₂)) := by
  simp only [voprfRealFnHandler, voprfHybridHandle, callVRO, fnVPartyRO, hi, ↓reduceIte,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    Equiv.prodAssoc, Equiv.coe_fn_mk, pmf_norm, ← PMF.bind_pure_comp]

private theorem voprfRealFnHandler_inl_eval_none (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (hi : (1 : Fin 2) ∉ C)
    (inp : List Bool) {p : VOPRFProtoState F} (hp : p.clientPending = none)
    (ro : VOPRFROQuery F → Option VOPRFROValue) :
    voprfRealFnHandler F outBits κ C (.inl (1, .eval inp)) (p, ro) =
      (stepVROFn F outBits κ (.hashGroup p.desc inp) ro).bind fun (v, ro') =>
        (PMF.uniformOfFintype (ZMod (F.order p.desc))ˣ).map fun r =>
          (none, ({ p with
            clientPending := some {
              input := inp, blind := .ofUnit r,
              blindedMsg := blindWord F p.desc (.ofUnit r) (extractVGroupElem (some v)) },
            clientReady := none }, ro')) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [voprfRealFnHandler, voprfHybridHandle, callVRO, fnVPartyRO, hi, h10, hp, ↓reduceIte,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, ProbComp.eval_uniform, Equiv.prodAssoc, Equiv.coe_fn_mk,
    pmf_norm, ← PMF.bind_pure_comp]

private theorem allowVDeliverToServer_honest {F : DecodablePrimeOrderGroupFamily}
    {C : Finset (Fin 2)} {d : F.Desc} {u a : ℕ} {sr : Option VOPRFServerResp}
    {bl : Option (List Bool)} {w : List Bool}
    (h : allowVDeliverToServer F C d u a sr bl w = true) :
    (0 : Fin 2) ∉ C ∧ F.isElem (d, w) = true := by
  simp only [allowVDeliverToServer, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.2⟩

private theorem allowVDeliverToClient_parts {F : DecodablePrimeOrderGroupFamily}
    {C : Finset (Fin 2)} {d : F.Desc} {sr : Option VOPRFServerResp} {resp : VOPRFServerResp}
    (h : allowVDeliverToClient F C d sr resp = true) :
    (1 : Fin 2) ∉ C ∧ ((0 : Fin 2) ∉ C → sr = some resp) ∧
      F.isElem (d, resp.evalElem) = true := by
  simp only [allowVDeliverToClient, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, fun h0 => by simpa [h0, beq_iff_eq] using h.1.2, h.2⟩

private theorem voprfRealFnHandler_net_deliverServer (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (a : List Bool)
    {p : VOPRFProtoState F} {pk : List Bool} (hpk : p.pubKey = some pk)
    (hallow : allowVDeliverToServer F C p.desc p.used p.allowed p.serverResp
      (p.clientPending.map (·.blindedMsg)) a = true)
    (ro : VOPRFROQuery F → Option VOPRFROValue) :
    voprfRealFnHandler F outBits κ C (.inr (.inr (.inl (.deliverToServer a)))) (p, ro) =
      let b := F.smul (p.desc, p.key, a)
      (PMF.uniformOfFintype (ZMod (F.order p.desc))).bind fun r =>
        (stepVROFn F outBits κ (.hashChal p.desc (dleqCommitTranscript F p.desc pk a b r)) ro).map
          fun (v, ro') =>
            let c := extractVChal (some v)
            let sResp := dleqRespond F p.desc r (c : ZMod (F.order p.desc))
              (p.key : ZMod (F.order p.desc))
            (.inr (.inl .ack), ({ p with
              serverResp := some { evalElem := b, proof := { chal := c, resp := sResp } }
              used := p.used + 1 }, ro')) := by
  have h0 : (0 : Fin 2) ∉ C := (allowVDeliverToServer_honest hallow).1
  simp only [voprfRealFnHandler, voprfHybridHandle, callVRO, fnVPartyRO, hpk, hallow, h0,
    ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ProbComp.eval_uniform, pmf_norm,
    ← PMF.bind_pure_comp]

private theorem voprfRealFnHandler_net_deliverClient (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (resp : VOPRFServerResp)
    {p : VOPRFProtoState F} {pk : List Bool} {sess : ClientSession}
    (hpk : p.pubKey = some pk) (hp : p.clientPending = some sess)
    (hallow : allowVDeliverToClient F C p.desc p.serverResp resp = true)
    (ro : VOPRFROQuery F → Option VOPRFROValue) :
    voprfRealFnHandler F outBits κ C (.inr (.inr (.inl (.deliverToClient resp)))) (p, ro) =
      let tr := dleqVerifyTranscript F p.desc pk sess.blindedMsg resp.evalElem resp.proof
      (stepVROFn F outBits κ (.hashChal p.desc tr) ro).bind fun (vc, ro₁) =>
        if (some vc == some (.chal resp.proof.chal)) = true then
          (stepVROFn F outBits κ
              (.hashOut sess.input (unblindWord F p.desc sess.blind resp.evalElem)) ro₁).map
            fun (vy, ro₂) =>
              (.inr (.inl .ack), ({ p with
                serverResp := if (0 : Fin 2) ∈ C then p.serverResp else none
                clientPending := none
                clientReady := some (extractVDigest (some vy)) }, ro₂))
        else PMF.pure (.inr (.inl .ack), (p, ro₁)) := by
  have h1 : (1 : Fin 2) ∉ C := (allowVDeliverToClient_parts hallow).1
  simp only [voprfRealFnHandler, voprfHybridHandle, callVRO, fnVPartyRO, hpk, hp, hallow, h1,
    ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, pmf_norm]
  congr 1; funext ⟨vc, ro₁⟩
  by_cases hch : (some vc == some (.chal resp.proof.chal)) = true <;>
    simp [hch, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, fnVPartyRO, h1, pmf_norm, ← PMF.bind_pure_comp]

/-! ### Support and structural lemmas for `vRealToUnified` -/

private theorem stepVROFn_hashGroup_mem (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (ro : VOPRFROQuery F → Option VOPRFROValue)
    (hroInv : ∀ x v, ro (.hashGroup d x) = some v →
      ∃ t : (ZMod (F.order d))ˣ, v = .groupElem (F.encode d (t • F.generator d)))
    (x : List Bool) {v : VOPRFROValue} {ro' : VOPRFROQuery F → Option VOPRFROValue}
    (hmem : (v, ro') ∈ (stepVROFn F outBits κ (.hashGroup d x) ro).support) :
    ∃ t : (ZMod (F.order d))ˣ,
      v = .groupElem (F.encode d (t • F.generator d)) ∧ vRealH1Of F d ro' x = some t := by
  classical
  cases hro : ro (.hashGroup d x) with
  | some v₀ =>
    rw [stepVROFn, RandomOracle.answer_of_some _ ro (.hashGroup d x) v₀ hro] at hmem
    supp_cases hmem
    obtain ⟨t, ht⟩ := hroInv _ _ hro
    exact ⟨t, ht, vRealH1Of_encode F d _ x t (by simpa [ht] using hro)⟩
  | none =>
    rw [stepVROFn, RandomOracle.answer_of_none _ ro (.hashGroup d x) hro] at hmem
    supp_cases hmem [voprfROSample, sampleUnitElem] with ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl, rfl⟩
    exact ⟨t, rfl, vRealH1Of_encode F d _ x t (by simp)⟩

private theorem stepVROFn_hashChal_mem (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (ro : VOPRFROQuery F → Option VOPRFROValue)
    (hroInv : ∀ tr v, ro (.hashChal d tr) = some v → ∃ cz : ZMod (F.order d), v = .chal cz.val)
    (tr : DLEQTranscript) {v : VOPRFROValue} {ro' : VOPRFROQuery F → Option VOPRFROValue}
    (hmem : (v, ro') ∈ (stepVROFn F outBits κ (.hashChal d tr) ro).support) :
    ∃ cz : ZMod (F.order d), v = .chal cz.val ∧ vRealHChalOf F d ro' tr = some cz := by
  classical
  cases hro : ro (.hashChal d tr) with
  | some v₀ =>
    rw [stepVROFn, RandomOracle.answer_of_some _ ro (.hashChal d tr) v₀ hro] at hmem
    supp_cases hmem
    obtain ⟨cz, hcz⟩ := hroInv _ _ hro
    exact ⟨cz, hcz, vRealHChalOf_chal F d _ tr cz (by simpa [hcz] using hro)⟩
  | none =>
    rw [stepVROFn, RandomOracle.answer_of_none _ ro (.hashChal d tr) hro] at hmem
    supp_cases hmem [voprfROSample] with ⟨_, ⟨cz, rfl⟩, rfl, rfl⟩
    exact ⟨cz, rfl, vRealHChalOf_chal F d _ tr cz (by simp)⟩

private theorem vRealToUnified_update_h1 (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    {h1' : List Bool → Option (ZMod (F.order d))ˣ}
    (hm : h1' ∈ (preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).support)
    {x : List Bool} (hx : h1' x = none) (t : (ZMod (F.order d))ˣ)
    (dec : DecidableEq (List Bool)) :
    { vRealToUnified F C d k g h1' with h1 := @Function.update _ _ dec h1' x (some t) } =
      vRealToUnified F C d k g (@Function.update _ _ dec h1' x (some t)) := by
  classical
  have ⟨hkeep, hdom⟩ :=
    @RandomOracle.mem_support_answerList _ _ instDecidableEqList _ g.h2Xs
      (vRealH1Of F d g.st.2) _ hm
  have hnoH2 : ∀ u, vNeedsH1 F C d u → g.st.2 (.hashOut x u) = none := by
    intro u hneed
    cases hro : g.st.2 (.hashOut x u) with
    | none => rfl
    | some v =>
      obtain ⟨y, rfl, hdir | ⟨-, t₀, ht₀, -⟩ | ⟨-, -, -, hs⟩⟩ := hinv.h2_inv x u v hro
      · have := hdom x ((hinv.directH2_inv x u y hdir).2 hneed); simp [hx] at this
      · have := hkeep x t₀ ht₀; simp [hx] at this
      · cases h0 : vRealH1Of F d g.st.2 x with
        | none => simp [h0] at hs
        | some t₀ => have := hkeep x t₀ h0; simp [hx] at this
  refine VOPRFUnifiedState.ext rfl rfl rfl rfl ?_ rfl rfl rfl rfl rfl rfl ?_
  · cases hp : g.st.1.clientPending with
    | none => simp [vRealToUnified, hp]
    | some sess =>
      obtain ⟨r, -, t₀, ht₀, -⟩ := hinv.pending_inv sess hp
      have hne : sess.input ≠ x := fun h => by
        subst h; have := hkeep sess.input t₀ ht₀; simp [hx] at this
      simp [vRealToUnified, hp, Function.update, hne]
  · funext ⟨tag, x'⟩
    by_cases hxx : x' = x
    · subst hxx
      cases tag with
      | none =>
        by_cases h0 : (0 : Fin 2) ∉ C
        · simp [vRealToUnified, Function.update, h0, hx, hnoH2 _ (Or.inl h0)]
        · simp [vRealToUnified, h0]
      | some w =>
        by_cases hc : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, w) = true
        · have hw' := isElem_blindWord F d (.ofUnit t) hc.2.2
          simp [vRealToUnified, Function.update, hc, hx, hnoH2 _ (Or.inr ⟨hc.1, hc.2.1, hw'⟩)]
        · simp [vRealToUnified, hc]
    · cases tag <;> simp [vRealToUnified, Function.update, hxx]

private theorem stepH1Fn_support_v (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (x : List Bool) (h1 : List Bool → Option (ZMod (F.order d))ˣ)
    {t : (ZMod (F.order d))ˣ} {h1' : List Bool → Option (ZMod (F.order d))ˣ}
    (hm : (t, h1') ∈ (stepH1Fn F d x h1).support) : h1' x = some t := by
  classical
  cases hx : h1 x with
  | some t₀ =>
    rw [stepH1Fn, RandomOracle.answer_of_some _ h1 x t₀ hx] at hm
    supp_cases hm; exact hx
  | none =>
    rw [stepH1Fn, RandomOracle.answer_of_none _ h1 x hx] at hm
    supp_cases hm; simp

private theorem stepH1Fn_vRealToUnified (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : VRealGhost F)
    (hinv : VRealUInv F C d k g) {h1' : List Bool → Option (ZMod (F.order d))ˣ}
    (hm : h1' ∈ (preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).support)
    (x : List Bool) {β : Type}
    (cont : (ZMod (F.order d))ˣ → VOPRFUnifiedState F d → PMF β) :
    (stepH1Fn F d x (vRealToUnified F C d k g h1').h1).bind (fun (t, h1'') =>
        cont t { vRealToUnified F C d k g h1' with h1 := h1'' }) =
      (stepH1Fn F d x h1').bind fun (t, h1'') =>
        cont t (vRealToUnified F C d k g h1'') := by
  classical
  have hh1 : (vRealToUnified F C d k g h1').h1 = h1' := rfl
  rw [hh1]
  cases hx : h1' x with
  | some t =>
    simp only [stepH1Fn, RandomOracle.answer_of_some _ h1' x t hx, PMF.pure_bind]; rfl
  | none =>
    simp only [stepH1Fn, RandomOracle.answer_of_none _ h1' x hx, PMF.bind_map, Function.comp_def]
    congr 1; funext t
    rw [vRealToUnified_update_h1 F C d k g hinv hm hx t _]

open Classical in
private theorem vRealToUnified_table_update_hashOut_ne (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : VRealGhost F)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ) (x u : List Bool) (y : ℕ)
    (tag' : Option (List Bool)) (x' : List Bool)
    (hnone : (0 : Fin 2) ∉ C → tag' = none → ∀ t', h1' x' = some t' →
      (VOPRFROQuery.hashOut x' (F.encode d ((k * (t' : ZMod (F.order d))) • F.generator d)) :
        VOPRFROQuery F) ≠ .hashOut x u)
    (hsome : ∀ w, (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, w) = true →
      tag' = some w → ∀ t', h1' x' = some t' →
      (VOPRFROQuery.hashOut x' (blindWord F d (.ofUnit t') w) : VOPRFROQuery F) ≠
        .hashOut x u) :
    (vRealToUnified F C d k { g with st := (g.st.1,
        Function.update g.st.2 (.hashOut x u) (some (.digest y))) } h1').table (tag', x') =
      (vRealToUnified F C d k g h1').table (tag', x') := by
  cases tag' with
  | none =>
    by_cases h0 : (0 : Fin 2) ∉ C
    · simp only [vRealToUnified, h0]
      cases hx' : h1' x' with
      | none => rfl
      | some t' => simp [Function.update_of_ne (hnone h0 rfl t' hx')]
    · simp [vRealToUnified, h0]
  | some w =>
    by_cases hc : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, w) = true
    · simp only [vRealToUnified, hc]
      cases hx' : h1' x' with
      | none => rfl
      | some t' => simp [Function.update_of_ne (hsome w hc rfl t' hx')]
    · simp [vRealToUnified, hc]

private theorem vRealToUnified_update_ro_hashOut (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : VRealGhost F)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ) (x u : List Bool) (y : ℕ)
    (h1x : ∀ t, h1' x = some t →
      ((0 : Fin 2) ∉ C → u ≠ F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)) ∧
      ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C → F.isElem (d, u) = false)) :
    vRealToUnified F C d k { g with st := (g.st.1, open Classical in
        Function.update g.st.2 (.hashOut x u) (some (.digest y))) } h1' =
      vRealToUnified F C d k g h1' := by
  classical
  refine VOPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
  · exact vRealHChalOf_update_other F d g.st.2 (fun _ h => by cases h) _
  · funext q; cases q <;> simp [vRealToUnified]
  · funext ⟨tag', x'⟩
    refine vRealToUnified_table_update_hashOut_ne F C d k g h1' x u y tag' x'
      (fun h0 _ t' hx' h => by cases h; exact (h1x t' hx').1 h0 rfl)
      (fun w hc _ t' hx' h => by
        cases h
        have h1 := isElem_blindWord F d (.ofUnit t') hc.2.2
        have h2 := (h1x t' hx').2 ⟨hc.1, hc.2.1⟩
        simp [h1] at h2)

private theorem vRealToUnified_update_ro_table (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : VRealGhost F)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ) (x u : List Bool) (t : (ZMod (F.order d))ˣ)
    (ht : h1' x = some t) (y : ℕ) (tag : Option (List Bool))
    (htag : ((0 : Fin 2) ∉ C ∧ tag = none ∧
        u = F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)) ∨
      ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, u) = true ∧
        tag = some (unblindWord F d (.ofUnit t) u)))
    (dec : DecidableEq (Option (List Bool) × List Bool)) :
    { vRealToUnified F C d k g h1' with
        table := @Function.update _ _ dec (vRealToUnified F C d k g h1').table (tag, x) (some y) } =
      vRealToUnified F C d k { g with st := (g.st.1, open Classical in
        Function.update g.st.2 (.hashOut x u) (some (.digest y))) } h1' := by
  classical
  refine VOPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
  · exact (vRealHChalOf_update_other F d g.st.2 (fun _ h => by cases h) _).symm
  · funext q; cases q <;> simp [vRealToUnified]
  · funext ⟨tag', x'⟩
    by_cases hk : (tag', x') = (tag, x)
    · cases hk
      rcases htag with ⟨h0, rfl, rfl⟩ | ⟨h0, h1, hu, rfl⟩
      · simp [Function.update, vRealToUnified, h0, ht]
      · simp [Function.update, vRealToUnified, h0, h1, isElem_unblindWord F d (.ofUnit t) hu, ht,
          blindWord_unblindWord F d t hu]
    · simp only [Function.update, hk, ↓reduceDIte]
      refine (vRealToUnified_table_update_hashOut_ne F C d k g h1' x u y tag' x'
        (fun h0 htag' t' _ h => by
          cases h
          rcases htag with ⟨_, rfl, _⟩ | ⟨h0', -⟩
          · rw [htag'] at hk; exact hk rfl
          · exact h0 h0')
        (fun w hc hw t' hx' h => by
          cases h
          rcases htag with ⟨h0', -⟩ | ⟨_, _, hu, rfl⟩
          · exact h0' hc.1
          · have ht' : t' = t := Option.some.inj (hx'.symm.trans ht)
            subst ht'
            rw [hw] at hk
            exact hk (Prod.ext (congrArg some (unblindWord_blindWord F d t' hc.2.2).symm)
              rfl))).symm

/-! ### Invariant preservation helpers on `voprfRO` queries -/

private theorem vRealU_keep_ro_hashGroup (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d d' : F.Desc) (k : ZMod (F.order d)) (x : List Bool)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    {v : VOPRFROValue} {ro' : VOPRFROQuery F → Option VOPRFROValue}
    (hm : (v, ro') ∈ (stepVROFn F outBits κ (.hashGroup d' x) g.st.2).support) :
    VRealUInv F C d k { g with st := (g.st.1, ro') } := by
  classical
  cases hro : g.st.2 (.hashGroup d' x) with
  | some v₀ =>
    rw [stepVROFn, RandomOracle.answer_of_some _ g.st.2 (.hashGroup d' x) v₀ hro] at hm
    supp_cases hm; exact hinv
  | none =>
    rw [stepVROFn, RandomOracle.answer_of_none _ g.st.2 (.hashGroup d' x) hro] at hm
    simp only [voprfROSample, sampleUnitElem, ProbComp.eval_uniform, pmf_norm] at hm
    supp_cases hm with ⟨t, -, heq⟩
    cases heq
    have hkeep : ∀ x' t', vRealH1Of F d g.st.2 x' = some t' →
        vRealH1Of F d (Function.update g.st.2 (.hashGroup d' x)
          (some (.groupElem (F.encode d' (t • F.generator d'))))) x' = some t' := by
      intro x' t' ht'
      by_cases hq : (VOPRFROQuery.hashGroup d x' : VOPRFROQuery F) = .hashGroup d' x
      · cases hq; simp [vRealH1Of, hro] at ht'
      · simp only [vRealH1Of, Function.update_of_ne hq]; exact ht'
    refine { hinv with
      h1_inv := fun x' v' h => by
        dsimp only at h
        by_cases hq : (VOPRFROQuery.hashGroup d x' : VOPRFROQuery F) = .hashGroup d' x
        · cases hq; simp only [Function.update_self, Option.some.injEq] at h; exact ⟨t, h.symm⟩
        · rw [Function.update_of_ne hq] at h; exact hinv.h1_inv x' v' h
      hChal_inv := fun tr v' h => by
        dsimp only at h
        rw [Function.update_of_ne (by intro h'; cases h')] at h
        exact hinv.hChal_inv tr v' h
      directH2_inv := fun x' u' y h => by
        dsimp only
        rw [Function.update_of_ne (by intro h'; cases h')]
        exact hinv.directH2_inv x' u' y h
      h2_inv := fun x' u' v' h => by
        dsimp only at h
        rw [Function.update_of_ne (by intro h'; cases h')] at h
        obtain ⟨y, rfl, h1 | ⟨h0, t', ht', hu⟩ | ⟨h0, h1', hu, hs⟩⟩ := hinv.h2_inv x' u' v' h
        · exact ⟨y, rfl, Or.inl h1⟩
        · exact ⟨y, rfl, Or.inr (Or.inl ⟨h0, t', hkeep _ _ ht', hu⟩)⟩
        · cases h0r : vRealH1Of F d g.st.2 x' with
          | none => simp [h0r] at hs
          | some t' => exact ⟨y, rfl, Or.inr (Or.inr ⟨h0, h1', hu, by rw [hkeep _ _ h0r]; rfl⟩)⟩
      pending_inv := fun sess hp => by
        obtain ⟨r, hr, t', ht', hm'⟩ := hinv.pending_inv sess hp
        exact ⟨r, hr, t', hkeep _ _ ht', hm'⟩
      honest_resp := fun h01 resp hr => by
        obtain ⟨sess, r, t', hp, hr', ht', hb'⟩ := hinv.honest_resp h01 resp hr
        exact ⟨sess, r, t', hp, hr', hkeep _ _ ht', hb'⟩ }

private theorem vRealU_keep_ro_hashChal (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d d' : F.Desc) (k : ZMod (F.order d)) (tr : DLEQTranscript)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    {v : VOPRFROValue} {ro' : VOPRFROQuery F → Option VOPRFROValue}
    (hm : (v, ro') ∈ (stepVROFn F outBits κ (.hashChal d' tr) g.st.2).support) :
    VRealUInv F C d k { g with st := (g.st.1, ro') } := by
  classical
  cases hro : g.st.2 (.hashChal d' tr) with
  | some v₀ =>
    rw [stepVROFn, RandomOracle.answer_of_some _ g.st.2 (.hashChal d' tr) v₀ hro] at hm
    supp_cases hm; exact hinv
  | none =>
    rw [stepVROFn, RandomOracle.answer_of_none _ g.st.2 (.hashChal d' tr) hro] at hm
    simp only [voprfROSample, ProbComp.eval_uniform, pmf_norm] at hm
    supp_cases hm with ⟨cz, -, heq⟩
    cases heq
    have h1eq := vRealH1Of_update_hashChal F d d' g.st.2 tr (some (.chal cz.val))
    refine { hinv with
      h1_inv := fun x' v' h => by
        dsimp only at h
        rw [Function.update_of_ne (by intro h'; cases h')] at h
        exact hinv.h1_inv x' v' h
      hChal_inv := fun tr' v' h => by
        dsimp only at h
        by_cases hq : (VOPRFROQuery.hashChal d tr' : VOPRFROQuery F) = .hashChal d' tr
        · cases hq; simp only [Function.update_self, Option.some.injEq] at h; exact ⟨cz, h.symm⟩
        · rw [Function.update_of_ne hq] at h; exact hinv.hChal_inv tr' v' h
      directH2_inv := fun x' u' y h => by
        dsimp only
        rw [Function.update_of_ne (by intro h'; cases h')]
        exact hinv.directH2_inv x' u' y h
      h2_inv := fun x' u' v' h => by
        dsimp only at h ⊢
        rw [Function.update_of_ne (by intro h'; cases h')] at h
        rw [h1eq]; exact hinv.h2_inv x' u' v' h
      pending_inv := fun sess hp => by dsimp only; rw [h1eq]; exact hinv.pending_inv sess hp
      honest_resp := fun h01 resp hr => by
        dsimp only; rw [h1eq]; exact hinv.honest_resp h01 resp hr }

open Classical in
private theorem vRealU_keep_ro_hashOut_none_direct (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) (y : ℕ) :
    VRealUInv F C d k (vRealGhostUpdate F C d (.hashOut x u) (.digest y)
      (g.st.1, Function.update g.st.2 (.hashOut x u) (some (.digest y))) g) := by
  have h1eq := vRealH1Of_update_hashOut F d g.st.2 x u (some (.digest y))
  simp only [vRealGhostUpdate]
  refine { hinv with
    h1_inv := fun x' v' h => by
      dsimp only at h
      rw [Function.update_of_ne (by intro h'; cases h')] at h
      exact hinv.h1_inv x' v' h
    hChal_inv := fun tr' v' h => by
      dsimp only at h
      rw [Function.update_of_ne (by intro h'; cases h')] at h
      exact hinv.hChal_inv tr' v' h
    directH2_inv := fun x' u' y' h => by
      dsimp only at h ⊢
      by_cases hp : (x', u') = (x, u)
      · cases hp; simp only [Function.update_self, Option.some.injEq] at h; subst h
        exact ⟨by simp, fun hn => by simp [hn]⟩
      · rw [Function.update_of_ne hp] at h
        have hne : (VOPRFROQuery.hashOut x' u' : VOPRFROQuery F) ≠ .hashOut x u := by
          intro h'; cases h'; exact hp rfl
        rw [Function.update_of_ne hne]
        refine ⟨(hinv.directH2_inv _ _ _ h).1, fun hn => ?_⟩
        split_ifs
        · exact List.mem_cons_of_mem _ ((hinv.directH2_inv _ _ _ h).2 hn)
        · exact (hinv.directH2_inv _ _ _ h).2 hn
    h2_inv := fun x' u' v' h => by
      dsimp only at h ⊢
      rw [h1eq]
      by_cases hp : (x', u') = (x, u)
      · cases hp; simp only [Function.update_self, Option.some.injEq] at h; subst h
        exact ⟨y, rfl, Or.inl (by simp)⟩
      · have hne : (VOPRFROQuery.hashOut x' u' : VOPRFROQuery F) ≠ .hashOut x u := by
          intro h'; cases h'; exact hp rfl
        rw [Function.update_of_ne hne] at h
        obtain ⟨y', rfl, hor⟩ := hinv.h2_inv x' u' v' h
        refine ⟨y', rfl, hor.imp_left fun h' => ?_⟩
        rwa [Function.update_of_ne hp]
    pending_inv := fun sess hp => by dsimp only; rw [h1eq]; exact hinv.pending_inv sess hp
    honest_resp := fun h01 resp hr => by
      dsimp only; rw [h1eq]; exact hinv.honest_resp h01 resp hr }

open Classical in
private theorem vRealU_keep_ro_hashOut_none_internal (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    (hro : g.st.2 (.hashOut x u) = none) (y : ℕ)
    (hInt : ((0 : Fin 2) ∉ C ∧ ∃ t : (ZMod (F.order d))ˣ, vRealH1Of F d g.st.2 x = some t ∧
        u = F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)) ∨
      ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, u) = true ∧
        (vRealH1Of F d g.st.2 x).isSome = true)) :
    VRealUInv F C d k { g with st := (g.st.1,
      Function.update g.st.2 (.hashOut x u) (some (.digest y))) } := by
  have h1eq := vRealH1Of_update_hashOut F d g.st.2 x u (some (.digest y))
  refine { hinv with
    h1_inv := fun x' v' h => by
      dsimp only at h
      rw [Function.update_of_ne (by intro h'; cases h')] at h
      exact hinv.h1_inv x' v' h
    hChal_inv := fun tr' v' h => by
      dsimp only at h
      rw [Function.update_of_ne (by intro h'; cases h')] at h
      exact hinv.hChal_inv tr' v' h
    directH2_inv := fun x' u' y' h => by
      dsimp only at h ⊢
      have hne : (VOPRFROQuery.hashOut x' u' : VOPRFROQuery F) ≠ .hashOut x u := by
        intro h'; cases h'; rw [(hinv.directH2_inv _ _ _ h).1] at hro; cases hro
      rw [Function.update_of_ne hne]
      exact hinv.directH2_inv x' u' y' h
    h2_inv := fun x' u' v' h => by
      dsimp only at h ⊢
      rw [h1eq]
      by_cases hq : (VOPRFROQuery.hashOut x' u' : VOPRFROQuery F) = .hashOut x u
      · cases hq; simp only [Function.update_self, Option.some.injEq] at h; subst h
        exact ⟨y, rfl, Or.inr hInt⟩
      · rw [Function.update_of_ne hq] at h; exact hinv.h2_inv x' u' v' h
    pending_inv := fun sess hp => by dsimp only; rw [h1eq]; exact hinv.pending_inv sess hp
    honest_resp := fun h01 resp hr => by
      dsimp only; rw [h1eq]; exact hinv.honest_resp h01 resp hr }

private theorem vRealU_keep_ro_hashOut (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (isDirect : Bool) (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    {v : VOPRFROValue} {ro' : VOPRFROQuery F → Option VOPRFROValue}
    (hm : (v, ro') ∈ (stepVROFn F outBits κ (.hashOut x u) g.st.2).support)
    (hInt : isDirect = false →
      ((0 : Fin 2) ∉ C ∧ ∃ t : (ZMod (F.order d))ˣ, vRealH1Of F d g.st.2 x = some t ∧
        u = F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)) ∨
      ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, u) = true ∧
        (vRealH1Of F d g.st.2 x).isSome = true)) :
    VRealUInv F C d k
      (if isDirect then vRealGhostUpdate F C d (.hashOut x u) v (g.st.1, ro') g
       else { g with st := (g.st.1, ro') }) := by
  classical
  cases hro : g.st.2 (.hashOut x u) with
  | some v₀ =>
    rw [stepVROFn, RandomOracle.answer_of_some _ g.st.2 (.hashOut x u) v₀ hro] at hm
    supp_cases hm
    cases isDirect with
    | false => exact hinv
    | true =>
      obtain ⟨y, rfl, -⟩ := hinv.h2_inv x u v hro
      have hupd : Function.update g.st.2 (.hashOut x u) (some (.digest y)) = g.st.2 :=
        Function.update_eq_self_iff.mpr hro.symm
      simpa only [↓reduceIte, hupd] using
        vRealU_keep_ro_hashOut_none_direct F C d k x u g hinv y
  | none =>
    rw [stepVROFn, RandomOracle.answer_of_none _ g.st.2 (.hashOut x u) hro] at hm
    simp only [voprfROSample, pmf_norm] at hm
    supp_cases hm with ⟨y, -, heq⟩
    obtain ⟨hv, hro'⟩ := heq
    rw [hv, hro']
    cases isDirect with
    | true =>
      simpa only [↓reduceIte] using vRealU_keep_ro_hashOut_none_direct F C d k x u g hinv y
    | false =>
      simpa only [Bool.false_eq_true, ↓reduceIte] using
        vRealU_keep_ro_hashOut_none_internal F C d k x u g hinv hro y (hInt rfl)

/-! ### Step commutation (`vRealU_step_*`) -/

private theorem vRealU_step_internal_hashChal (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (tr : DLEQTranscript)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) :
    (vRealUKernel F C d k g).bind (fun e =>
        (stepVHChalFn F d tr e.hChal).map fun (cz, hc') => (cz, { e with hChal := hc' })) =
      (stepVROFn F outBits κ (.hashChal d tr) g.st.2).bind fun (v, ro') =>
        (vRealUKernel F C d k { g with st := (g.st.1, ro') }).map fun e' =>
          (((extractVChal (some v) : ℕ) : ZMod (F.order d)), e') := by
  classical
  rw [vRealUKernel, PMF.bind_map]
  cases hro : g.st.2 (.hashChal d tr) with
  | some v =>
    obtain ⟨cz, rfl⟩ := hinv.hChal_inv tr v hro
    have hch : vRealHChalOf F d g.st.2 tr = some cz := vRealHChalOf_chal F d g.st.2 tr cz hro
    rw [stepVROFn, RandomOracle.answer_of_some _ g.st.2 (.hashChal d tr) _ hro]
    simp only [Function.comp_def, vRealToUnified, stepVHChalFn,
      RandomOracle.answer_of_some (fun _ => PMF.uniformOfFintype (ZMod (F.order d)))
        (vRealHChalOf F d g.st.2) tr cz hch,
      PMF.pure_map, PMF.pure_bind, vRealUKernel, extractVChal, ZMod.natCast_zmod_val, PMF.map_comp]
    exact (PMF.bind_pure_comp _ _).symm
  | none =>
    have hch : vRealHChalOf F d g.st.2 tr = none := by simp [vRealHChalOf, hro]
    have h1eq : ∀ cz : ZMod (F.order d),
        vRealH1Of F d (Function.update g.st.2 (.hashChal d tr) (some (.chal cz.val))) =
          vRealH1Of F d g.st.2 := fun _ => vRealH1Of_update_hashChal F d d g.st.2 tr _
    have hupd : ∀ cz : ZMod (F.order d),
        vRealHChalOf F d (Function.update g.st.2 (.hashChal d tr) (some (.chal cz.val))) =
          Function.update (vRealHChalOf F d g.st.2) tr (some cz) := fun cz => by
      funext tr'
      by_cases ht : tr' = tr
      · subst ht
        rw [Function.update_self]
        exact vRealHChalOf_chal F d _ tr' cz (Function.update_self _ _ _)
      · have hne : (VOPRFROQuery.hashChal d tr' : VOPRFROQuery F) ≠ .hashChal d tr := by
          intro h; cases h; exact ht rfl
        simp [vRealHChalOf, Function.update, hne, ht]
    rw [stepVROFn, RandomOracle.answer_of_none _ g.st.2 (.hashChal d tr) hro]
    simp only [Function.comp_def, vRealToUnified, stepVHChalFn,
      RandomOracle.answer_of_none (fun _ => PMF.uniformOfFintype (ZMod (F.order d)))
        (vRealHChalOf F d g.st.2) tr hch,
      voprfROSample, ProbComp.eval_uniform, vRealUKernel, h1eq, extractVChal,
      ZMod.natCast_zmod_val, pmf_norm]
    pmf_swap with cz h1'
    congr 1
    refine Prod.ext rfl (VOPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl (hupd cz).symm
      ?_ ?_)
    · funext q
      cases q with
      | hashGroup _ _ | hashOut _ _ => simp
      | hashChal d' tr' =>
        by_cases hdd : d' = d
        · subst hdd; simp
        · have hne : (VOPRFROQuery.hashChal d' tr' : VOPRFROQuery F) ≠ .hashChal d tr := by
            intro h; cases h; exact hdd rfl
          simp [Function.update_of_ne hne]
    · funext ⟨tag, _⟩; cases tag <;> simp

private theorem vRealU_step_ro_hashChal (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d d' : F.Desc) (k : ZMod (F.order d)) (tr : DLEQTranscript)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) :
    (vRealUKernel F C d k g).bind
        (fun e => voprfUnifiedNoUsedRO F outBits κ C d k (.hashChal d' tr) e) =
      (stepVROFn F outBits κ (.hashChal d' tr) g.st.2).bind fun (v, ro') =>
        (vRealUKernel F C d k { g with st := (g.st.1, ro') }).map fun e' => (v, e') := by
  classical
  by_cases hdd : (F.encDesc d' == F.encDesc d) = true
  · have heq : d' = d := F.encDesc.injective (beq_iff_eq.mp hdd)
    subst heq
    have hch := congrArg (PMF.map fun (cz, e') => (VOPRFROValue.chal cz.val, e'))
      (vRealU_step_internal_hashChal F outBits κ C d' k tr g hinv)
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, voprfUnifiedNoUsedRO,
      beq_self_eq_true, ↓reduceIte] at hch ⊢
    refine hch.trans ?_
    peel_binds p
    obtain ⟨cz, hveq, -⟩ := stepVROFn_hashChal_mem F outBits κ d' g.st.2 hinv.hChal_inv tr p_mem
    simp [hveq, extractVChal]
  · have hne : d' ≠ d := fun h => hdd (by simp [h])
    rw [vRealUKernel, PMF.bind_map]
    simp only [voprfUnifiedNoUsedRO, hdd, Bool.false_eq_true, ↓reduceIte, Function.comp_def,
      stepVROFn, stepVROOtherFn, pmf_norm]
    cases hro : g.st.2 (.hashChal d' tr) with
    | some v =>
      rw [RandomOracle.answer_of_some _ g.st.2 (.hashChal d' tr) v hro]
      simp [vRealToUnified, hne, hro, RandomOracle.answer_of_some, vRealUKernel,
        ← PMF.bind_pure_comp, Function.comp_def]
    | none =>
      have h1eq : ∀ v, vRealH1Of F d (Function.update g.st.2 (.hashChal d' tr) (some v)) =
          vRealH1Of F d g.st.2 := fun _ => vRealH1Of_update_hashChal F d d' g.st.2 tr _
      have hceq : ∀ v, vRealHChalOf F d (Function.update g.st.2 (.hashChal d' tr) (some v)) =
          vRealHChalOf F d g.st.2 :=
        fun _ => vRealHChalOf_update_other F d g.st.2 (fun _ h => by cases h; exact hne rfl) _
      rw [RandomOracle.answer_of_none _ g.st.2 (.hashChal d' tr) hro]
      simp only [vRealToUnified, hdd, hro, Bool.false_eq_true, ↓reduceIte,
        RandomOracle.answer_of_none, vRealUKernel, h1eq, pmf_norm]
      pmf_swap with v h1'
      congr 1
      refine Prod.ext rfl (VOPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hceq v).symm ?_ ?_)
      · funext q
        cases q with
        | hashGroup _ _ | hashOut _ _ => simp
        | hashChal d'' tr'' =>
          by_cases hq : (VOPRFROQuery.hashChal d'' tr'' : VOPRFROQuery F) = .hashChal d' tr
          · cases hq; simp [hdd]
          · simp [Function.update_of_ne hq]
      · funext ⟨tag, _⟩; cases tag <;> simp

private theorem vRealU_step_ro_hashGroup_eq (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x : List Bool)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) :
    (vRealUKernel F C d k g).bind
        (fun e => voprfUnifiedNoUsedRO F outBits κ C d k (.hashGroup d x) e) =
      (stepVROFn F outBits κ (.hashGroup d x) g.st.2).bind fun (v, ro') =>
        (vRealUKernel F C d k { g with st := (g.st.1, ro') }).map fun e' => (v, e') := by
  classical
  rw [vRealUKernel, PMF.bind_map]
  simp only [voprfUnifiedNoUsedRO, beq_self_eq_true, ↓reduceIte, Function.comp_def, stepVROFn,
    voprfROSample, sampleUnitElem, pmf_norm]
  cases hro : g.st.2 (.hashGroup d x) with
  | some v =>
    obtain ⟨t, rfl⟩ := hinv.h1_inv x v hro
    have ht0 : vRealH1Of F d g.st.2 x = some t := vRealH1Of_encode F d g.st.2 x t hro
    rw [RandomOracle.answer_of_some _ g.st.2 (.hashGroup d x) _ hro]
    simp only [PMF.pure_bind, vRealUKernel, PMF.map_comp, Function.comp_def]
    peel_binds h1'
    have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 x t ht0
    simp [stepH1Fn, RandomOracle.answer_of_some _ h1' x t ht', vRealToUnified]
  | none =>
    have ht0 : vRealH1Of F d g.st.2 x = none := by simp [vRealH1Of, hro]
    have hupd : ∀ t : (ZMod (F.order d))ˣ,
        vRealH1Of F d (Function.update g.st.2 (.hashGroup d x)
          (some (.groupElem (F.encode d (t • F.generator d))))) =
        Function.update (vRealH1Of F d g.st.2) x (some t) := fun t => by
      funext x'
      by_cases hx : x' = x
      · subst hx
        rw [Function.update_self]
        exact vRealH1Of_encode F d _ x' t (Function.update_self _ _ _)
      · have hne : (VOPRFROQuery.hashGroup d x' : VOPRFROQuery F) ≠ .hashGroup d x := by
          intro h; cases h; exact hx rfl
        simp [vRealH1Of, Function.update, hne, hx]
    have hsame : ∀ h1' v, vRealToUnified F C d k { g with st := (g.st.1,
        Function.update g.st.2 (.hashGroup d x) (some v)) } h1' =
        vRealToUnified F C d k g h1' := by
      intro h1' v
      refine VOPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
      · exact vRealHChalOf_update_other F d g.st.2 (fun _ h => by cases h) _
      · funext q
        cases q with
        | hashOut _ _ | hashChal _ _ => simp [vRealToUnified]
        | hashGroup d'' x'' =>
          by_cases h1 : d'' = d
          · subst h1; simp [vRealToUnified]
          · simp [vRealToUnified, h1]
      · funext ⟨tag, _⟩; cases tag <;> simp [vRealToUnified]
    trans ((preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).bind fun h1' =>
        stepH1Fn F d x h1').map fun (t, h1'') =>
          (.groupElem (F.encode d (t • F.generator d)), vRealToUnified F C d k g h1'')
    · rw [PMF.map_bind]
      peel_binds h1'
      rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
      have htr := stepH1Fn_vRealToUnified F C d k g hinv h1'_mem x fun t s =>
        PMF.pure (VOPRFROValue.groupElem (F.encode d (t • F.generator d)), s)
      refine (congrArg (PMF.bind (stepH1Fn F d x (vRealToUnified F C d k g h1').h1))
        (funext fun ⟨_, _⟩ => rfl)).trans (htr.trans ?_)
      exact congrArg (PMF.bind (stepH1Fn F d x h1')) (funext fun ⟨_, _⟩ => rfl)
    · dsimp only [preH1, stepH1Fn]
      rw [RandomOracle.answerList_bind_answer,
        RandomOracle.answer_of_none _ g.st.2 (.hashGroup d x) hro,
        RandomOracle.answer_of_none _ _ x ht0, PMF.map_bind, PMF.bind_map]
      simp only [vRealUKernel, preH1, ProbComp.eval_uniform, pmf_norm, hupd, hsame]

private theorem vRealU_step_ro_hashGroup (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d d' : F.Desc) (k : ZMod (F.order d)) (x : List Bool)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) :
    (vRealUKernel F C d k g).bind
        (fun e => voprfUnifiedNoUsedRO F outBits κ C d k (.hashGroup d' x) e) =
      (stepVROFn F outBits κ (.hashGroup d' x) g.st.2).bind fun (v, ro') =>
        (vRealUKernel F C d k { g with st := (g.st.1, ro') }).map fun e' => (v, e') := by
  classical
  by_cases hdd : (F.encDesc d' == F.encDesc d) = true
  · have heq : d' = d := F.encDesc.injective (beq_iff_eq.mp hdd)
    subst heq
    exact vRealU_step_ro_hashGroup_eq F outBits κ C d' k x g hinv
  · have hne : d' ≠ d := fun h => hdd (by simp [h])
    rw [vRealUKernel, PMF.bind_map]
    simp only [voprfUnifiedNoUsedRO, hdd, Bool.false_eq_true, ↓reduceIte, Function.comp_def,
      stepVROFn, stepVROOtherFn, pmf_norm]
    cases hro : g.st.2 (.hashGroup d' x) with
    | some v =>
      rw [RandomOracle.answer_of_some _ g.st.2 (.hashGroup d' x) v hro]
      simp [vRealToUnified, hne, hro, RandomOracle.answer_of_some, vRealUKernel,
        ← PMF.bind_pure_comp, Function.comp_def]
    | none =>
      have h1eq : ∀ v, vRealH1Of F d (Function.update g.st.2 (.hashGroup d' x) (some v)) =
          vRealH1Of F d g.st.2 :=
        fun _ => vRealH1Of_update_other F d g.st.2 (fun _ h => by cases h; exact hne rfl) _
      have hceq : ∀ v, vRealHChalOf F d (Function.update g.st.2 (.hashGroup d' x) (some v)) =
          vRealHChalOf F d g.st.2 :=
        fun _ => vRealHChalOf_update_other F d g.st.2 (fun _ h => by cases h) _
      rw [RandomOracle.answer_of_none _ g.st.2 (.hashGroup d' x) hro]
      simp only [vRealToUnified, hdd, hro, Bool.false_eq_true, ↓reduceIte,
        RandomOracle.answer_of_none, vRealUKernel, h1eq, pmf_norm]
      pmf_swap with v h1'
      congr 1
      refine Prod.ext rfl (VOPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hceq v).symm ?_ ?_)
      · funext q
        cases q with
        | hashOut _ _ | hashChal _ _ => simp
        | hashGroup d'' x'' =>
          by_cases hq : (VOPRFROQuery.hashGroup d'' x'' : VOPRFROQuery F) = .hashGroup d' x
          · cases hq; simp [hdd]
          · simp [Function.update_of_ne hq]
      · funext ⟨tag, _⟩; cases tag <;> simp

open Classical in
private theorem vRealU_step_ro_hashOut_none_body (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (x u : List Bool) (g : VRealGhost F) (hro : g.st.2 (.hashOut x u) = none)
    (hneed : vNeedsH1 F C d u) (h1'' : List Bool → Option (ZMod (F.order d))ˣ)
    (t : (ZMod (F.order d))ˣ) (ht : h1'' x = some t) :
    (if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        (stepTableFn outBits κ (some (unblindWord F d (.ofUnit t) u), x)
          (vRealToUnified F C d k g h1'').table).map fun (y, tab') =>
            (VOPRFROValue.digest y, { vRealToUnified F C d k g h1'' with
              table := tab', h2 := Function.update g.directH2 (x, u) (some y) })
      else if u == F.encode d ((k * (t : ZMod (F.order d))) • F.generator d) then
        (stepTableFn outBits κ (none, x) (vRealToUnified F C d k g h1'').table).map
          fun (y, tab') => (VOPRFROValue.digest y, { vRealToUnified F C d k g h1'' with
            table := tab', h2 := Function.update g.directH2 (x, u) (some y) })
      else
        (dyadicSample outBits κ).eval.map fun y =>
          (VOPRFROValue.digest y, { vRealToUnified F C d k g h1'' with
            h2 := Function.update g.directH2 (x, u) (some y) })) =
      (dyadicSample outBits κ).eval.map fun y => (.digest y, vRealToUnified F C d k {
        st := (g.st.1, Function.update g.st.2 (.hashOut x u) (some (.digest y))),
        h2Xs := x :: g.h2Xs, directH2 := Function.update g.directH2 (x, u) (some y) } h1'') := by
  by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
  · have hu : F.isElem (d, u) = true := (hneed.resolve_left fun h => h h01.1).2.2
    have htn : (vRealToUnified F C d k g h1'').table
        (some (unblindWord F d (.ofUnit t) u), x) = none := by
      simp [vRealToUnified, h01.1, h01.2, isElem_unblindWord F d (.ofUnit t) hu, ht,
        blindWord_unblindWord F d t hu, hro]
    simp only [h01.1, h01.2, not_false_eq_true, and_self, ↓reduceIte, stepTableFn,
      RandomOracle.answer_of_none _ _ _ htn, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl ?_)
    exact vRealToUnified_update_ro_table F C d k
      { g with h2Xs := x :: g.h2Xs, directH2 := Function.update g.directH2 (x, u) (some y) }
      h1'' x u t ht y (some (unblindWord F d (.ofUnit t) u)) (Or.inr ⟨h01.1, h01.2, hu, rfl⟩)
      inferInstance
  · have h0 : (0 : Fin 2) ∉ C := hneed.resolve_right fun h => h01 ⟨h.1, h.2.1⟩
    by_cases hu : (u == F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)) = true
    · have hu' := beq_iff_eq.mp hu
      have htn : (vRealToUnified F C d k g h1'').table (none, x) = none := by
        simp [vRealToUnified, h0, ht, ← hu', hro]
      simp only [h01, hu, ↓reduceIte, stepTableFn, RandomOracle.answer_of_none _ _ _ htn,
        PMF.map_comp, Function.comp_def]
      refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl ?_)
      exact vRealToUnified_update_ro_table F C d k
        { g with h2Xs := x :: g.h2Xs, directH2 := Function.update g.directH2 (x, u) (some y) }
        h1'' x u t ht y none (Or.inl ⟨h0, rfl, hu'⟩) inferInstance
    · simp only [h01, hu, Bool.false_eq_true, ↓reduceIte]
      refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl ?_)
      exact (vRealToUnified_update_ro_hashOut F C d k
        { g with h2Xs := x :: g.h2Xs, directH2 := Function.update g.directH2 (x, u) (some y) }
        h1'' x u y fun t' ht' => ⟨fun _ heq => hu (by
          have : t' = t := Option.some.inj (ht'.symm.trans ht)
          subst this; simp [heq]), fun h => absurd h.1 h0⟩).symm

open Classical in
private theorem vRealU_step_ro_hashOut_none_need (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (x u : List Bool) (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    (hd2 : g.directH2 (x, u) = none) (hro : g.st.2 (.hashOut x u) = none)
    (hneed : vNeedsH1 F C d u) :
    (preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).bind
        (fun h1' => voprfUnifiedNoUsedRO F outBits κ C d k (.hashOut x u)
          (vRealToUnified F C d k g h1')) =
      (dyadicSample outBits κ).eval.bind fun y =>
        (vRealUKernel F C d k (vRealGhostUpdate F C d (.hashOut x u) (.digest y)
          (g.st.1, Function.update g.st.2 (.hashOut x u) (some (.digest y)))
          g)).map fun e' => (.digest y, e') := by
  have hro0 : ∀ y, vRealH1Of F d (Function.update g.st.2 (.hashOut x u) (some (.digest y))) =
      vRealH1Of F d g.st.2 := fun _ => vRealH1Of_update_hashOut F d g.st.2 x u _
  trans ((preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).bind fun h1' => stepH1Fn F d x h1').bind
      fun (_, h1'') => (dyadicSample outBits κ).eval.map fun y =>
        (.digest y, vRealToUnified F C d k {
          st := (g.st.1, Function.update g.st.2 (.hashOut x u) (some (.digest y))),
          h2Xs := x :: g.h2Xs, directH2 := Function.update g.directH2 (x, u) (some y) } h1'')
  · rw [PMF.bind_bind]
    peel_binds h1'
    have hh2 : (vRealToUnified F C d k g h1').h2 (x, u) = none := hd2
    rcases hneed with h0 | ⟨h0, h1, hu⟩
    · have h01 : ¬ ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C) := fun h => h0 h.1
      simp only [voprfUnifiedNoUsedRO, hh2, h0, false_and, not_false_eq_true, ↓reduceIte]
      refine (stepH1Fn_vRealToUnified F C d k g hinv h1'_mem x fun t s =>
        if u == F.encode d ((k * (t : ZMod (F.order d))) • F.generator d) then
          (stepTableFn outBits κ (none, x) s.table).map fun (y, tab') =>
            (VOPRFROValue.digest y,
              { s with table := tab', h2 := Function.update g.directH2 (x, u) (some y) })
        else
          (dyadicSample outBits κ).eval.map fun y =>
            (.digest y, { s with h2 := Function.update g.directH2 (x, u) (some y) })).trans ?_
      peel_binds p
      simpa only [h01, ↓reduceIte] using vRealU_step_ro_hashOut_none_body F outBits κ C d k x u g
        hro (Or.inl h0) p.2 p.1 (stepH1Fn_support_v F d x h1' p_mem)
    · simp only [voprfUnifiedNoUsedRO, hh2, h0, h1, hu, not_false_eq_true, and_self, ↓reduceIte]
      refine (stepH1Fn_vRealToUnified F C d k g hinv h1'_mem x fun t s =>
        (stepTableFn outBits κ (some (unblindWord F d (.ofUnit t) u), x) s.table).map
          fun (y, tab') =>
            (VOPRFROValue.digest y,
              { s with table := tab', h2 := Function.update g.directH2 (x, u) (some y) })).trans ?_
      peel_binds p
      simpa only [h0, h1, not_false_eq_true, and_self, ↓reduceIte] using
        vRealU_step_ro_hashOut_none_body F outBits κ C d k x u g hro (Or.inr ⟨h0, h1, hu⟩)
          p.2 p.1 (stepH1Fn_support_v F d x h1' p_mem)
  · dsimp only [preH1, stepH1Fn]
    rw [RandomOracle.answerList_bind_answer]
    simp only [pmf_norm, vRealGhostUpdate, vRealUKernel, hneed, ↓reduceIte,
      hro0, preH1, RandomOracle.answerList_cons]
    pmf_swap

open Classical in
private theorem vRealU_step_ro_hashOut_none (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) (hd2 : g.directH2 (x, u) = none)
    (hro : g.st.2 (.hashOut x u) = none) :
    (preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).bind
        (fun h1' => voprfUnifiedNoUsedRO F outBits κ C d k (.hashOut x u)
          (vRealToUnified F C d k g h1')) =
      (dyadicSample outBits κ).eval.bind fun y =>
        (vRealUKernel F C d k (vRealGhostUpdate F C d (.hashOut x u) (.digest y)
          (g.st.1, Function.update g.st.2 (.hashOut x u) (some (.digest y)))
          g)).map fun e' => (.digest y, e') := by
  by_cases hneed : vNeedsH1 F C d u
  · exact vRealU_step_ro_hashOut_none_need F outBits κ C d k x u g hinv hd2 hro hneed
  · have hro0 : ∀ y, vRealH1Of F d (Function.update g.st.2 (.hashOut x u) (some (.digest y))) =
        vRealH1Of F d g.st.2 := fun _ => vRealH1Of_update_hashOut F d g.st.2 x u _
    have h0 : (0 : Fin 2) ∈ C := by by_contra h; exact hneed (Or.inl h)
    have hnot01e : ∀ _ : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C, F.isElem (d, u) = false := fun h01 =>
      Bool.eq_false_iff.mpr fun he => hneed (Or.inr ⟨h01.1, h01.2, he⟩)
    simp only [vRealGhostUpdate, vRealUKernel, hneed, hro0, ↓reduceIte, PMF.map_comp,
      Function.comp_def]
    have hstep : ∀ h1',
        voprfUnifiedNoUsedRO F outBits κ C d k (.hashOut x u) (vRealToUnified F C d k g h1') =
        (dyadicSample outBits κ).eval.bind fun y =>
          PMF.pure (.digest y, vRealToUnified F C d k {
            st := (g.st.1, Function.update g.st.2 (.hashOut x u) (some (.digest y))),
            h2Xs := g.h2Xs, directH2 := Function.update g.directH2 (x, u) (some y) } h1') := by
      intro h1'
      have hh2 : (vRealToUnified F C d k g h1').h2 (x, u) = none := hd2
      simp only [voprfUnifiedNoUsedRO, hh2, h0, not_true_eq_false, ↓reduceIte]
      split_ifs with h01 he
      · simp [hnot01e ⟨h0, h01.2⟩] at he
      all_goals
        rw [← PMF.bind_pure_comp]
        congr 1; funext y; dsimp only [Function.comp_def]; congr 1
        refine Prod.ext rfl ?_
        have hno := vRealToUnified_update_ro_hashOut F C d k g h1' x u y
          fun _ _ => ⟨fun h => absurd h0 h, hnot01e⟩
        exact VOPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (congrArg VOPRFUnifiedState.hChal hno).symm
          (congrArg VOPRFUnifiedState.roOther hno).symm
          (congrArg VOPRFUnifiedState.table hno).symm
    simp only [hstep]
    pmf_swap

private theorem vRealU_step_ro_hashOut (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) :
    (vRealUKernel F C d k g).bind
        (fun e => voprfUnifiedNoUsedRO F outBits κ C d k (.hashOut x u) e) =
      (stepVROFn F outBits κ (.hashOut x u) g.st.2).bind fun (v, ro') =>
        (vRealUKernel F C d k (vRealGhostUpdate F C d (.hashOut x u) v (g.st.1, ro') g)).map
          fun e' => (v, e') := by
  classical
  rw [vRealUKernel, PMF.bind_map]
  cases hd2 : g.directH2 (x, u) with
  | some y =>
    obtain ⟨hro, hmem⟩ := hinv.directH2_inv x u y hd2
    have hupd : Function.update g.directH2 (x, u) (some y) = g.directH2 :=
      Function.update_eq_self_iff.mpr hd2.symm
    have hres : preH1 F d (if vNeedsH1 F C d u then x :: g.h2Xs else g.h2Xs)
        (vRealH1Of F d g.st.2) = preH1 F d g.h2Xs (vRealH1Of F d g.st.2) := by
      split_ifs with hn
      · exact RandomOracle.answerList_cons_of_mem _ (hmem hn) _
      · rfl
    simp only [Function.comp_def, voprfUnifiedNoUsedRO, vRealToUnified, hd2, stepVROFn,
      RandomOracle.answer_of_some _ g.st.2 (.hashOut x u) _ hro, PMF.pure_bind,
      vRealGhostUpdate, vRealUKernel, hupd, hres, PMF.map_comp]
    exact (PMF.bind_pure_comp _ _).symm
  | none =>
    cases hro : g.st.2 (.hashOut x u) with
    | none =>
      simp only [Function.comp_def, stepVROFn,
        RandomOracle.answer_of_none _ g.st.2 (.hashOut x u) hro, voprfROSample, pmf_norm]
      exact vRealU_step_ro_hashOut_none F outBits κ C d k x u g hinv hd2 hro
    | some v =>
      obtain ⟨y, rfl, hdir | hrest⟩ := hinv.h2_inv x u v hro
      · rw [hd2] at hdir; cases hdir
      · have ⟨t₀, ht₀, hbranch⟩ : ∃ t₀, vRealH1Of F d g.st.2 x = some t₀ ∧
            ∀ h1', h1' x = some t₀ →
              voprfUnifiedNoUsedRO F outBits κ C d k (.hashOut x u)
                  (vRealToUnified F C d k g h1') =
                PMF.pure (.digest y, vRealToUnified F C d k
                  (vRealGhostUpdate F C d (.hashOut x u) (.digest y) g.st g) h1') := by
          rcases hrest with ⟨h0, t₀, ht₀, huEq⟩ | ⟨h0, h1, hu, hsome⟩
          · exact ⟨t₀, ht₀, fun h1' ht' => by
              simp [voprfUnifiedNoUsedRO, vRealToUnified, vRealGhostUpdate, hd2, h0, stepH1Fn,
                stepTableFn, RandomOracle.answer_of_some, ht', ← huEq, hro]⟩
          · cases h0' : vRealH1Of F d g.st.2 x with
            | none => simp [h0'] at hsome
            | some t₀ =>
              exact ⟨t₀, rfl, fun h1' ht' => by
                simp [voprfUnifiedNoUsedRO, vRealToUnified, vRealGhostUpdate, hd2, h0, h1, hu,
                  stepH1Fn, stepTableFn, RandomOracle.answer_of_some, ht',
                  isElem_unblindWord F d (.ofUnit t₀) hu, blindWord_unblindWord F d t₀ hu, hro]⟩
        have hres : preH1 F d (if vNeedsH1 F C d u then x :: g.h2Xs else g.h2Xs)
            (vRealH1Of F d g.st.2) = preH1 F d g.h2Xs (vRealH1Of F d g.st.2) := by
          split_ifs <;> [exact RandomOracle.answerList_cons_of_some _ g.h2Xs ht₀; rfl]
        simp only [Function.comp_def, stepVROFn,
          RandomOracle.answer_of_some _ g.st.2 (.hashOut x u) _ hro, PMF.pure_bind,
          vRealGhostUpdate, vRealUKernel, hres, PMF.map_comp]
        peel_binds h1'
        exact hbranch h1' ((RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 x t₀ ht₀)

private theorem vRealU_step_internal_hashOut (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    (x u : List Bool) (t : (ZMod (F.order d))ˣ) (ht0 : vRealH1Of F d g.st.2 x = some t)
    (tag : Option (List Bool))
    (htag : ((0 : Fin 2) ∉ C ∧ tag = none ∧
        u = F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)) ∨
      ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, u) = true ∧
        tag = some (unblindWord F d (.ofUnit t) u))) :
    (vRealUKernel F C d k g).bind (fun e => (stepTableFn outBits κ (tag, x) e.table).map
        fun (y, tab') => (y, { e with table := tab' })) =
      (stepVROFn F outBits κ (.hashOut x u) g.st.2).bind fun (v, ro') =>
        (vRealUKernel F C d k { g with st := (g.st.1, ro') }).map fun e' =>
          (extractVDigest (some v), e') := by
  classical
  rw [vRealUKernel, PMF.bind_map]
  cases hro : g.st.2 (.hashOut x u) with
  | some v =>
    obtain ⟨y, rfl, -⟩ := hinv.h2_inv x u v hro
    simp only [Function.comp_def, stepVROFn,
      RandomOracle.answer_of_some _ g.st.2 (.hashOut x u) _ hro, PMF.pure_bind,
      vRealUKernel, extractVDigest, PMF.map_comp]
    peel_binds h1'
    have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 x t ht0
    rcases htag with ⟨h0, rfl, rfl⟩ | ⟨h0, h1, hu, rfl⟩
    · simp [stepTableFn, RandomOracle.answer_of_some, vRealToUnified, h0, ht', hro]
    · simp [stepTableFn, RandomOracle.answer_of_some, vRealToUnified, h0, h1,
        isElem_unblindWord F d (.ofUnit t) hu, ht', blindWord_unblindWord F d t hu, hro]
  | none =>
    have hro0 : ∀ y, vRealH1Of F d (Function.update g.st.2 (.hashOut x u) (some (.digest y))) =
        vRealH1Of F d g.st.2 := fun _ => vRealH1Of_update_hashOut F d g.st.2 x u _
    simp only [Function.comp_def, stepVROFn,
      RandomOracle.answer_of_none _ g.st.2 (.hashOut x u) hro, voprfROSample, pmf_norm,
      vRealUKernel, extractVDigest, hro0]
    trans (preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).bind fun h1' =>
        (dyadicSample outBits κ).eval.bind fun y =>
          PMF.pure (y, vRealToUnified F C d k { g with st := (g.st.1,
            Function.update g.st.2 (.hashOut x u) (some (.digest y))) } h1')
    · peel_binds h1'
      have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 x t ht0
      have htn : (vRealToUnified F C d k g h1').table (tag, x) = none := by
        rcases htag with ⟨h0, rfl, rfl⟩ | ⟨h0, h1, hu, rfl⟩
        · simp [vRealToUnified, h0, ht', hro]
        · simp [vRealToUnified, h0, h1, isElem_unblindWord F d (.ofUnit t) hu, ht',
            blindWord_unblindWord F d t hu, hro]
      simp only [stepTableFn, RandomOracle.answer_of_none _ _ _ htn, PMF.map_comp]
      peel_binds y
      exact congrArg PMF.pure
        (Prod.ext rfl (vRealToUnified_update_ro_table F C d k g h1' x u t ht' y tag htag _))
    · pmf_swap

private theorem vRealU_step_inl_serverEval (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (inp : List Bool)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) (hi : (0 : Fin 2) ∉ C) :
    (vRealUKernel F C d k g).bind
        (fun e => voprfUnifiedNoUsed F outBits κ C d k (.inl (0, .serverEval inp)) e) =
      (vRealGhostHandler F outBits κ C d (.inl (0, .serverEval inp)) g).bind fun y =>
        (vRealUKernel F C d k y.2).map fun e' => (y.1, e') := by
  classical
  simp only [voprfUnifiedNoUsed, voprfUnifiedUnflagged, voprfUnifiedStep, hi, ↓reduceIte,
    vRealGhostHandler, voprfRealFnHandler_inl_serverEval F outBits κ hi inp g.st.1 g.st.2,
    hinv.desc_eq, hinv.key_eq hi, vRealGhostNext, pmf_norm]
  have hh1 := vRealU_step_ro_hashGroup F outBits κ C d d k inp g hinv
  trans ((vRealUKernel F C d k g).bind fun e =>
      voprfUnifiedNoUsedRO F outBits κ C d k (.hashGroup d inp) e).bind
      fun (_, e₁) => (stepTableFn outBits κ (none, inp) e₁.table).map fun (y, tab') =>
        (some (VOPRFOutput.value y), { e₁ with table := tab' })
  · simp only [vRealUKernel, voprfUnifiedNoUsedRO, beq_self_eq_true, ↓reduceIte, pmf_norm]; rfl
  · rw [hh1, PMF.bind_bind]
    peel_binds p
    obtain ⟨t, hpeq, ht0⟩ := stepVROFn_hashGroup_mem F outBits κ d g.st.2 hinv.h1_inv inp p_mem
    have heval : F.smul (d, k.val, F.encode d (t • F.generator d)) =
        F.encode d ((k * (t : ZMod (F.order d))) • F.generator d) := by
      rw [F.smul_encode, ZMod.natCast_zmod_val, Units.smul_def, smul_smul]
    dsimp only [extractVGroupElem]
    rw [hpeq, heval]
    have hinv₁ := vRealU_keep_ro_hashGroup F outBits κ C d d k inp g hinv p_mem
    have hint := vRealU_step_internal_hashOut F outBits κ C d k _ hinv₁ inp _ t ht0 none
      (Or.inl ⟨hi, rfl, rfl⟩)
    simpa only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def] using
      congrArg (PMF.map fun p => (some (VOPRFOutput.value p.1), p.2)) hint

private theorem vRealU_step_inl_eval (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (inp : List Bool)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) (hi : (1 : Fin 2) ∉ C) :
    (vRealUKernel F C d k g).bind
        (fun e => voprfUnifiedNoUsed F outBits κ C d k (.inl (1, .eval inp)) e) =
      (vRealGhostHandler F outBits κ C d (.inl (1, .eval inp)) g).bind fun y =>
        (vRealUKernel F C d k y.2).map fun e' => (y.1, e') := by
  classical
  have h0 : (1 : Fin 2) ≠ 0 := by decide
  simp only [voprfUnifiedNoUsed, voprfUnifiedUnflagged, voprfUnifiedStep, h0, vRealGhostHandler,
    hi, ↓reduceIte]
  cases hp : g.st.1.clientPending with
  | some _ =>
    simp [vRealUKernel, vRealToUnified, voprfRealFnHandler, voprfHybridHandle, vRealGhostNext,
      hi, h0, hp, ProbOracleComp.runWith_pure, PMF.pure_bind, ← PMF.bind_pure_comp,
      Function.comp_def]
  | none =>
    have hfn := voprfRealFnHandler_inl_eval_none F outBits κ hi inp hp g.st.2
    rw [hinv.desc_eq] at hfn
    rw [hfn]
    simp only [vRealGhostNext, pmf_norm]
    have hh1 := vRealU_step_ro_hashGroup F outBits κ C d d k inp g hinv
    trans ((vRealUKernel F C d k g).bind fun e =>
        voprfUnifiedNoUsedRO F outBits κ C d k (.hashGroup d inp) e).bind
        (fun (_, e₁) => (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun rSim =>
          ((none : Option (VOPRFOutput F.Desc (List Bool))),
            { e₁ with pending := some (inp, rSim), ready := none }))
    · simp only [vRealUKernel, voprfUnifiedNoUsedRO, vRealToUnified, hp, Option.map_none,
        beq_self_eq_true, ↓reduceIte, pmf_norm]; rfl
    · rw [hh1, PMF.bind_bind]
      peel_binds p
      obtain ⟨t, _, ht0⟩ := stepVROFn_hashGroup_mem F outBits κ d g.st.2 hinv.h1_inv inp p_mem
      dsimp only [vRealUKernel]
      simp only [← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
      rw [PMF.bind_comm]
      relabel_uniform ← (· * t) with r
      peel_binds h1'
      have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 inp t ht0
      simp [vRealToUnified, hp, ht', decodeUnit_ofUnit]

private theorem vRealU_step_inl (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (i : Fin 2) (x : VOPRFInput)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) :
    (vRealUKernel F C d k g).bind (fun e => voprfUnifiedNoUsed F outBits κ C d k (.inl (i, x)) e) =
      (vRealGhostHandler F outBits κ C d (.inl (i, x)) g).bind fun y =>
        (vRealUKernel F C d k y.2).map fun e' => (y.1, e') := by
  by_cases hi : i ∈ C
  · simp [voprfUnifiedNoUsed, voprfUnifiedUnflagged, voprfUnifiedStep, vRealGhostHandler,
      voprfRealFnHandler, vRealGhostNext, hi, ← PMF.bind_pure_comp, Function.comp_def]
  · by_cases h0 : i = 0
    · subst h0
      cases x with
      | params | allow | eval _ | poll =>
        simp [voprfUnifiedNoUsed, voprfUnifiedUnflagged, voprfUnifiedStep, vRealGhostHandler,
          voprfRealFnHandler, voprfHybridHandle, vRealGhostNext, hi, hinv.desc_eq, vRealUKernel,
          vRealToUnified, ProbOracleComp.runWith_pure, pmf_norm, ← PMF.bind_pure_comp]
      | serverEval inp => exact vRealU_step_inl_serverEval F outBits κ C d k inp g hinv hi
    · have h1 : i = 1 := by omega
      subst h1
      cases x with
      | params | poll | serverEval _ | allow =>
        simp [voprfUnifiedNoUsed, voprfUnifiedUnflagged, voprfUnifiedStep, h0, vRealGhostHandler,
          voprfRealFnHandler, voprfHybridHandle, vRealGhostNext, hi, hinv.desc_eq, vRealUKernel,
          vRealToUnified, ProbOracleComp.runWith_pure, PMF.pure_bind, ← PMF.bind_pure_comp,
          Function.comp_def]
      | eval inp => exact vRealU_step_inl_eval F outBits κ C d k inp g hinv hi

private theorem vDeliverClient_honest_unblind (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : VRealGhost F)
    (hinv : VRealUInv F C d k g) {sess : ClientSession} (hp : g.st.1.clientPending = some sess)
    {r t : (ZMod (F.order d))ˣ} (hr : sess.blind = .ofUnit r)
    (ht : vRealH1Of F d g.st.2 sess.input = some t)
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {resp : VOPRFServerResp}
    (hresp : g.st.1.serverResp = some resp) :
    unblindWord F d (.ofUnit r) resp.evalElem =
      F.encode d ((k * (t : ZMod (F.order d))) • F.generator d) := by
  obtain ⟨sess', r', t', hp', hr', ht0', hbEq⟩ := hinv.honest_resp ⟨h0, h1⟩ resp hresp
  have hse : sess' = sess := Option.some.inj (hp'.symm.trans hp)
  subst hse
  have hr_eq : r' = r := by
    have := congrArg (decodeUnit F d) (hr'.symm.trans hr)
    simpa only [decodeUnit_ofUnit] using this
  have hte : t' = t := Option.some.inj (ht0'.symm.trans ht)
  rw [hr_eq, hte] at hbEq
  rw [hbEq, unblindWord_ofUnit_encode, Units.smul_def, smul_smul]
  congr 2
  rw [Units.val_mul, mul_left_comm _ k]
  congr 1
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private theorem vRealU_step_net_deliverServer (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (a : List Bool) (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    (hmsgEq : ∀ h1' ∈ (preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).support,
      Option.map (fun p : List Bool × (ZMod (F.order d))ˣ => F.encode d (p.2 • F.generator d))
        (vRealToUnified F C d k g h1').pending = Option.map (·.blindedMsg) g.st.1.clientPending) :
    (vRealUKernel F C d k g).bind (fun e => voprfUnifiedNoUsed F outBits κ C d k
        (.inr (.inr (.inl (.deliverToServer a)))) e) =
      (vRealGhostHandler F outBits κ C d (.inr (.inr (.inl (.deliverToServer a)))) g).bind
        fun y => (vRealUKernel F C d k y.2).map fun e' => (y.1, e') := by
  classical
  cases hpk : g.st.1.pubKey with
  | none =>
    simp [voprfUnifiedNoUsed, vRealGhostHandler, voprfRealFnHandler, voprfHybridHandle,
      vRealGhostNext, vRealUKernel, vRealToUnified, hpk, ProbOracleComp.runWith_pure,
      PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
  | some pk =>
    by_cases hallow : allowVDeliverToServer F C d g.st.1.used g.st.1.allowed g.st.1.serverResp
        (g.st.1.clientPending.map (·.blindedMsg)) a = true
    · have h0 : (0 : Fin 2) ∉ C := (allowVDeliverToServer_honest hallow).1
      have hkey : g.st.1.key = k.val := hinv.key_eq h0
      have hfn := voprfRealFnHandler_net_deliverServer F outBits κ C a hpk
        (hinv.desc_eq ▸ hallow) g.st.2
      rw [hinv.desc_eq, hkey] at hfn
      simp only [vRealGhostHandler, hfn, vRealGhostNext, PMF.map_bind, PMF.map_comp,
        PMF.bind_bind, Function.comp_def]
      trans (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        ((vRealUKernel F C d k g).bind fun e =>
          (stepVHChalFn F d (dleqCommitTranscript F d pk a (F.smul (d, k.val, a)) r) e.hChal).map
            fun (cz, hc') => (cz, { e with hChal := hc' })).map fun (cz, e') =>
          ((.inr (.inl .ack) :
              RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)),
            { e' with
              serverUsed := e'.serverUsed + 1
              resp := some
                { evalElem := F.smul (d, k.val, a),
                  proof := { chal := cz.val, resp := dleqRespond F d r cz k } } })
      · trans (preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).bind fun h1' =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
              (stepVHChalFn F d (dleqCommitTranscript F d pk a (F.smul (d, k.val, a)) r)
                (vRealHChalOf F d g.st.2)).map fun (cz, hc') =>
                ((.inr (.inl .ack) :
                    RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)),
                  { vRealToUnified F C d k g h1' with
                    serverUsed := g.st.1.used + 1
                    resp := some
                      { evalElem := F.smul (d, k.val, a),
                        proof := { chal := cz.val, resp := dleqRespond F d r cz k } }
                    hChal := hc' })
        · rw [vRealUKernel, PMF.bind_map]
          peel_binds h1'
          have hm := hmsgEq h1' h1'_mem
          simp only [Function.comp_def, voprfUnifiedNoUsed, vRealToUnified, hpk] at hm ⊢
          simp only [hm, hallow, ↓reduceIte]
        · rw [PMF.bind_comm]
          congr 1; funext r
          simp only [vRealUKernel, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
            vRealToUnified]
      · refine congrArg (PMF.bind _) (funext fun r => ?_)
        rw [vRealU_step_internal_hashChal F outBits κ C d k _ g hinv, PMF.map_bind]
        peel_binds p
        obtain ⟨cz, hveq, -⟩ := stepVROFn_hashChal_mem F outBits κ d g.st.2 hinv.hChal_inv _ p_mem
        simp only [hveq, extractVChal, ZMod.natCast_zmod_val, PMF.map_comp, Function.comp_def,
          vRealUKernel, vRealToUnified]
    · simp only [voprfUnifiedNoUsed, vRealGhostHandler, voprfRealFnHandler, voprfHybridHandle,
        vRealGhostNext, vRealUKernel, hpk, hinv.desc_eq, hallow, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind, PMF.bind_map, PMF.map_comp,
        Function.comp_def]
      peel_binds h1'
      have hm := hmsgEq h1' h1'_mem
      simp only [vRealToUnified, hpk] at hm ⊢
      simp [hm, hallow]

private theorem vRealU_step_net_deliverClient (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (resp : VOPRFServerResp) (g : VRealGhost F) (hinv : VRealUInv F C d k g) :
    (vRealUKernel F C d k g).bind (fun e => voprfUnifiedNoUsed F outBits κ C d k
        (.inr (.inr (.inl (.deliverToClient resp)))) e) =
      (vRealGhostHandler F outBits κ C d (.inr (.inr (.inl (.deliverToClient resp)))) g).bind
        fun y => (vRealUKernel F C d k y.2).map fun e' => (y.1, e') := by
  classical
  cases hpk : g.st.1.pubKey with
  | none =>
    simp [voprfUnifiedNoUsed, vRealGhostHandler, voprfRealFnHandler, voprfHybridHandle,
      vRealGhostNext, vRealUKernel, vRealToUnified, hpk, ProbOracleComp.runWith_pure,
      PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
  | some pk =>
    cases hp : g.st.1.clientPending with
    | none =>
      simp [voprfUnifiedNoUsed, vRealGhostHandler, voprfRealFnHandler, voprfHybridHandle,
        vRealGhostNext, vRealUKernel, vRealToUnified, hpk, hp, ProbOracleComp.runWith_pure,
        PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
    | some sess =>
      obtain ⟨r, hr, t, ht0, hmsg⟩ := hinv.pending_inv sess hp
      by_cases hallow : allowVDeliverToClient F C d g.st.1.serverResp resp = true
      · obtain ⟨h1, hresp_of, hfb⟩ := allowVDeliverToClient_parts hallow
        have hfn := voprfRealFnHandler_net_deliverClient F outBits κ C resp hpk hp
          (hinv.desc_eq ▸ hallow) g.st.2
        rw [hinv.desc_eq] at hfn
        simp only [vRealGhostHandler, hfn, vRealGhostNext, PMF.map_bind, PMF.bind_bind]
        let tr := dleqVerifyTranscript F d pk sess.blindedMsg resp.evalElem resp.proof
        trans ((vRealUKernel F C d k g).bind fun e =>
            (stepVHChalFn F d tr e.hChal).map fun (cz, hc') => (cz, { e with hChal := hc' })).bind
            fun (cz, e₁) =>
              if (cz.val == resp.proof.chal) = true then
                let tag := if (0 : Fin 2) ∈ C then
                  some (unblindWord F d (.ofUnit (r * t)) resp.evalElem) else none
                (stepTableFn outBits κ (tag, sess.input) e₁.table).map fun (y, tab') =>
                  ((.inr (.inl .ack) :
                      RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)),
                    { e₁ with
                      pending := none
                      resp := if (0 : Fin 2) ∈ C then e₁.resp else none
                      ready := some y
                      table := tab' })
              else PMF.pure (.inr (.inl .ack), e₁)
        · rw [vRealUKernel, PMF.bind_map, PMF.bind_bind]
          peel_binds h1'
          have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 sess.input t ht0
          simp only [Function.comp_def, voprfUnifiedNoUsed, vRealToUnified, hpk, hp,
            Option.map_some, hr, decodeUnit_ofUnit, ht', Option.getD_some, hmsg, hallow,
            ↓reduceIte, tr, PMF.bind_map]
        · rw [vRealU_step_internal_hashChal F outBits κ C d k tr g hinv, PMF.bind_bind]
          peel_binds p
          rcases p with ⟨vc, ro₁⟩
          obtain ⟨cz, hveq, -⟩ :=
            stepVROFn_hashChal_mem F outBits κ d g.st.2 hinv.hChal_inv tr p_mem
          have hbe : (some vc == some (.chal resp.proof.chal)) = (cz.val == resp.proof.chal) := by
            simp [hveq]
          rw [hbe]
          simp only [hveq, extractVChal, ZMod.natCast_zmod_val, PMF.bind_map, Function.comp_def]
          by_cases hch : (cz.val == resp.proof.chal) = true
          · simp only [hch, ↓reduceIte, PMF.bind_map, Function.comp_def]
            have hinv₁ := vRealU_keep_ro_hashChal F outBits κ C d d k tr g hinv p_mem
            have ht₁ : vRealH1Of F d ro₁ sess.input = some t := by
              cases hro : g.st.2 (.hashChal d tr) with
              | some v₀ =>
                rw [stepVROFn, RandomOracle.answer_of_some _ _ _ v₀ hro] at p_mem
                supp_cases p_mem; exact ht0
              | none =>
                rw [stepVROFn, RandomOracle.answer_of_none _ _ _ hro] at p_mem
                supp_cases p_mem [voprfROSample] with ⟨_, ⟨_, rfl⟩, _, hro₁⟩
                rw [← hro₁, vRealH1Of_update_hashChal]; exact ht0
            have htag : ((0 : Fin 2) ∉ C ∧
                  (if (0 : Fin 2) ∈ C then
                    some (unblindWord F d (.ofUnit (r * t)) resp.evalElem) else none) = none ∧
                  unblindWord F d (.ofUnit r) resp.evalElem =
                    F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)) ∨
                ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧
                  F.isElem (d, unblindWord F d (.ofUnit r) resp.evalElem) = true ∧
                  (if (0 : Fin 2) ∈ C then
                    some (unblindWord F d (.ofUnit (r * t)) resp.evalElem) else none) =
                    some (unblindWord F d (.ofUnit t)
                      (unblindWord F d (.ofUnit r) resp.evalElem))) := by
              by_cases h0 : (0 : Fin 2) ∈ C
              · right
                exact ⟨h0, h1, isElem_unblindWord F d (.ofUnit r) hfb, by
                  simp [h0, unblindWord_unblindWord F d r t hfb]⟩
              · left
                exact ⟨h0, by simp [h0],
                  vDeliverClient_honest_unblind F C d k g hinv hp hr ht0 h0 h1 (hresp_of h0)⟩
            have hint := vRealU_step_internal_hashOut F outBits κ C d k
              { g with st := (g.st.1, ro₁) } hinv₁ sess.input
              (unblindWord F d (.ofUnit r) resp.evalElem) t ht₁
              (if (0 : Fin 2) ∈ C then
                some (unblindWord F d (.ofUnit (r * t)) resp.evalElem) else none) htag
            have hwrap := congrArg (PMF.map fun (y, e') =>
              ((.inr (.inl .ack) :
                  RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)),
                { e' with
                  pending := none, resp := if (0 : Fin 2) ∈ C then e'.resp else none,
                  ready := some y })) hint
            simpa only [hr, PMF.map_bind, PMF.map_comp, Function.comp_def, vRealUKernel,
              vRealToUnified, Option.map_none] using hwrap
          · simp only [hch, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind,
              ← PMF.bind_pure_comp, Function.comp_def]
      · simp only [voprfUnifiedNoUsed, vRealGhostHandler, voprfRealFnHandler, voprfHybridHandle,
          vRealGhostNext, vRealUKernel, vRealToUnified, hpk, hp, Option.map_some, hinv.desc_eq,
          hallow, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
          PMF.pure_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
        exact PMF.bind_pure_comp _ _

private theorem vRealU_step_net (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (netQ : VOPRFNetQ)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) :
    (vRealUKernel F C d k g).bind
        (fun e => voprfUnifiedNoUsed F outBits κ C d k (.inr (.inr (.inl netQ))) e) =
      (vRealGhostHandler F outBits κ C d (.inr (.inr (.inl netQ))) g).bind fun y =>
        (vRealUKernel F C d k y.2).map fun e' => (y.1, e') := by
  classical
  have hmsgEq : ∀ h1' ∈ (preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).support,
      Option.map (fun p : List Bool × (ZMod (F.order d))ˣ => F.encode d (p.2 • F.generator d))
        (vRealToUnified F C d k g h1').pending =
      Option.map (·.blindedMsg) g.st.1.clientPending := by
    intro h1' hm
    cases hp : g.st.1.clientPending with
    | none => simp [vRealToUnified, hp]
    | some sess =>
      obtain ⟨r, hr, t, ht0, hmsg⟩ := hinv.pending_inv sess hp
      have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ hm).1 sess.input t ht0
      simp [vRealToUnified, hp, hr, decodeUnit_ofUnit, ht', hmsg]
  cases netQ with
  | deliverToServer a => exact vRealU_step_net_deliverServer F outBits κ C d k a g hinv hmsgEq
  | deliverToClient resp => exact vRealU_step_net_deliverClient F outBits κ C d k resp g hinv
  | readParams | readResponse =>
    simp only [voprfUnifiedNoUsed, voprfUnifiedUnflagged, voprfUnifiedStep, vRealGhostHandler,
      voprfRealFnHandler, voprfHybridHandle, hinv.desc_eq, vRealGhostNext,
      ProbOracleComp.runWith_pure, vRealUKernel, vRealToUnified, PMF.bind_map, PMF.pure_bind,
      PMF.map_comp, PMF.pure_map, Prod.map, id_eq, Function.comp_def]
    rw [← PMF.bind_pure_comp]; rfl
  | readBlinded =>
    simp only [voprfUnifiedNoUsed, voprfUnifiedUnflagged, voprfUnifiedStep, vRealGhostHandler,
      voprfRealFnHandler, voprfHybridHandle, vRealGhostNext, ProbOracleComp.runWith_pure,
      vRealUKernel, PMF.bind_map, PMF.pure_bind, PMF.map_comp, Function.comp_def]
    peel_binds h1'
    rw [hmsgEq h1' h1'_mem]
    simp only [vRealToUnified, PMF.pure_map, Prod.map, id_eq]
  | registerKey pk =>
    simp only [voprfUnifiedNoUsed, voprfUnifiedUnflagged, voprfUnifiedStep, vRealGhostHandler,
      voprfRealFnHandler, voprfHybridHandle, hinv.desc_eq, vRealGhostNext, vRealUKernel,
      vRealToUnified, PMF.bind_map, Function.comp_def]
    by_cases hcond : (0 : Fin 2) ∈ C ∧ g.st.1.pubKey.isNone = true ∧ F.isElem (d, pk) = true
    · simp only [hcond, and_self, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
        PMF.pure_bind, PMF.map_comp, Prod.map, id_eq, Function.comp_def]
      rw [← PMF.bind_pure_comp]; congr 1; funext x
      simp [vRealToUnified, hcond.1]
    · simp only [hcond, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind,
        PMF.map_comp, Prod.map, id_eq, Function.comp_def]
      exact PMF.bind_pure_comp _ _

private theorem vRealU_step (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) :
    (vRealUKernel F C d k g).bind (fun e => voprfUnifiedNoUsed F outBits κ C d k q e) =
      (vRealGhostHandler F outBits κ C d q g).bind fun y =>
        (vRealUKernel F C d k y.2).map fun e' => (y.1, e') := by
  have hroStep : ∀ (roQ : VOPRFROQuery F)
      (wrap : VOPRFROValue → RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)),
      (vRealUKernel F C d k g).bind (fun e =>
        (voprfUnifiedNoUsedRO F outBits κ C d k roQ e).map fun p => (wrap p.1, p.2)) =
      (stepVROFn F outBits κ roQ g.st.2).bind fun (v, ro') =>
        (vRealUKernel F C d k (vRealGhostUpdate F C d roQ v (g.st.1, ro') g)).map
          fun e' => (wrap v, e') := fun roQ wrap => by
    have hro : (vRealUKernel F C d k g).bind
          (fun e => voprfUnifiedNoUsedRO F outBits κ C d k roQ e) =
        (stepVROFn F outBits κ roQ g.st.2).bind fun (v, ro') =>
          (vRealUKernel F C d k (vRealGhostUpdate F C d roQ v (g.st.1, ro') g)).map
            fun e' => (v, e') := by
      cases roQ with
      | hashGroup d' x => exact vRealU_step_ro_hashGroup F outBits κ C d d' k x g hinv
      | hashChal d' tr => exact vRealU_step_ro_hashChal F outBits κ C d d' k tr g hinv
      | hashOut x u => exact vRealU_step_ro_hashOut F outBits κ C d k x u g hinv
    simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using
      congrArg (PMF.map fun p => (wrap p.1, p.2)) hro
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact vRealU_step_inl F outBits κ C d k i x g hinv
  · simp [voprfUnifiedNoUsed, voprfUnifiedUnflagged, voprfUnifiedStep, vRealGhostHandler,
      voprfRealFnHandler, vRealGhostNext, ← PMF.bind_pure_comp, Function.comp_def]
  · exact vRealU_step_net F outBits κ C d k netQ g hinv
  · by_cases hi : i ∈ C
    · simpa only [voprfUnifiedNoUsed, vRealGhostHandler, voprfRealFnHandler, hi, ↓reduceIte,
        vRealGhostNext, PMF.bind_map, PMF.map_comp, Function.comp_def] using
        hroStep roQ fun v => .inr (.inr (.inl (some v)))
    · simp [voprfUnifiedNoUsed, vRealGhostHandler, voprfRealFnHandler, vRealGhostNext, hi,
        ← PMF.bind_pure_comp, Function.comp_def]
  · simpa only [voprfUnifiedNoUsed, vRealGhostHandler, voprfRealFnHandler, vRealGhostNext,
      PMF.bind_map, PMF.map_comp, Function.comp_def] using hroStep roQ fun v => .inr (.inr (.inr v))

/-! ### Invariant preservation (`vRealU_keep_*`) -/

private theorem vRealU_keep_inl (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (i : Fin 2) (x : VOPRFInput)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    {r : Option (VOPRFOutput F.Desc (List Bool))}
    {st' : VOPRFProtoState F × (VOPRFROQuery F → Option VOPRFROValue)}
    (hm : (r, st') ∈ (voprfRealFnHandler F outBits κ C (.inl (i, x)) g.st).support) :
    VRealUInv F C d k { g with st := st' } := by
  by_cases hi : i ∈ C
  · simp only [voprfRealFnHandler, hi, ↓reduceIte] at hm; supp_cases hm; exact hinv
  · by_cases h0 : i = 0
    · subst h0
      cases x with
      | params | allow | eval _ | poll =>
        simp only [voprfRealFnHandler, voprfHybridHandle, hi, ↓reduceIte,
          ProbOracleComp.runWith_pure, PMF.pure_map] at hm
        supp_cases hm
        exact { hinv with serverCorrupt_resp := fun h => absurd h hi }
      | serverEval inp =>
        rw [voprfRealFnHandler_inl_serverEval F outBits κ hi inp g.st.1 g.st.2, hinv.desc_eq,
          hinv.key_eq hi] at hm
        supp_cases hm with ⟨⟨v₁, ro₁⟩, hro₁, ⟨v₂, ro₂⟩, hro₂, _, hst⟩
        rw [← hst]
        have hinv₁ := vRealU_keep_ro_hashGroup F outBits κ C d d k inp g hinv hro₁
        obtain ⟨t, rfl, ht0⟩ := stepVROFn_hashGroup_mem F outBits κ d g.st.2 hinv.h1_inv inp hro₁
        exact vRealU_keep_ro_hashOut F outBits κ C d k inp _ false _ hinv₁ hro₂ fun _ =>
          Or.inl ⟨hi, t, ht0, by
            dsimp only [extractVGroupElem]
            rw [F.smul_encode, ZMod.natCast_zmod_val, Units.smul_def, smul_smul]⟩
    · have h1 : i = 1 := by omega
      subst h1
      cases x with
      | params | poll | serverEval _ | allow =>
        simp only [voprfRealFnHandler, voprfHybridHandle, hi, h0, ↓reduceIte,
          ProbOracleComp.runWith_pure, PMF.pure_map] at hm
        supp_cases hm; exact hinv
      | eval inp =>
        cases hp : g.st.1.clientPending with
        | some _ =>
          simp only [voprfRealFnHandler, voprfHybridHandle, hi, h0, hp, ↓reduceIte,
            ProbOracleComp.runWith_pure, PMF.pure_map] at hm
          supp_cases hm; exact hinv
        | none =>
          have hfn := voprfRealFnHandler_inl_eval_none F outBits κ hi inp hp g.st.2
          rw [hinv.desc_eq] at hfn; rw [hfn] at hm
          supp_cases hm with ⟨⟨v₁, ro₁⟩, hro₁, r₀, -, -, rfl⟩
          have hinv₁ := vRealU_keep_ro_hashGroup F outBits κ C d d k inp g hinv hro₁
          obtain ⟨t, rfl, ht0⟩ := stepVROFn_hashGroup_mem F outBits κ d g.st.2 hinv.h1_inv inp hro₁
          refine { hinv₁ with
            desc_eq := rfl
            clientCorrupt_pending := fun h => absurd h hi
            pending_inv := fun sess hps => by
              cases hps
              exact ⟨r₀, rfl, t, ht0, by
                dsimp only [extractVGroupElem]
                simp only [blindWord_ofUnit_encode, Units.smul_def, smul_smul, Units.val_mul]⟩
            honest_resp := fun h01 resp hr => by
              obtain ⟨_, _, _, hp', -⟩ := hinv₁.honest_resp h01 resp hr; simp [hp] at hp' }

private theorem vRealU_keep_net_deliverClient (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (resp : VOPRFServerResp) (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    {r : RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)}
    {st' : VOPRFProtoState F × (VOPRFROQuery F → Option VOPRFROValue)}
    (hm : (r, st') ∈
      (voprfRealFnHandler F outBits κ C (.inr (.inr (.inl (.deliverToClient resp))))
        g.st).support) :
    VRealUInv F C d k { g with st := st' } := by
  classical
  cases hpk : g.st.1.pubKey with
  | none =>
    simp only [voprfRealFnHandler, voprfHybridHandle, hpk, ProbOracleComp.runWith_pure,
      PMF.pure_map] at hm
    supp_cases hm; exact hinv
  | some pk =>
    cases hp : g.st.1.clientPending with
    | none =>
      simp only [voprfRealFnHandler, voprfHybridHandle, hpk, hp, ProbOracleComp.runWith_pure,
        PMF.pure_map] at hm
      supp_cases hm; exact hinv
    | some sess =>
      by_cases hallow : allowVDeliverToClient F C d g.st.1.serverResp resp = true
      · obtain ⟨h1, hresp_of, hfb⟩ := allowVDeliverToClient_parts hallow
        rw [voprfRealFnHandler_net_deliverClient F outBits κ C resp hpk hp
            (hinv.desc_eq ▸ hallow) g.st.2, hinv.desc_eq] at hm
        obtain ⟨r₀, hr₀, t, ht0, -⟩ := hinv.pending_inv sess hp
        supp_cases hm with ⟨⟨vc, ro₁⟩, hch, hm'⟩
        have hinv₁ := vRealU_keep_ro_hashChal F outBits κ C d d k _ g hinv hch
        rcases hm' with ⟨_, ⟨vy, ro₂⟩, hro, _, rfl⟩ | ⟨_, _, rfl⟩
        · have ht₁ : vRealH1Of F d ro₁ sess.input = some t := by
            obtain ⟨_, _, t', ht', -⟩ := hinv₁.pending_inv sess hp
            cases hro0 : g.st.2 (.hashChal d _) with
            | some v₀ =>
              rw [stepVROFn, RandomOracle.answer_of_some _ _ _ v₀ hro0] at hch
              supp_cases hch; exact ht0
            | none =>
              rw [stepVROFn, RandomOracle.answer_of_none _ _ _ hro0] at hch
              supp_cases hch [voprfROSample] with ⟨_, ⟨_, rfl⟩, _, hro₁⟩
              rw [← hro₁, vRealH1Of_update_hashChal]; exact ht0
          have hinv₂ := vRealU_keep_ro_hashOut F outBits κ C d k sess.input
            (unblindWord F d sess.blind resp.evalElem) false _ hinv₁ hro fun _ => by
              by_cases h0 : (0 : Fin 2) ∈ C
              · exact Or.inr ⟨h0, h1, isElem_unblindWord F d sess.blind hfb, by simp [ht₁]⟩
              · exact Or.inl ⟨h0, t, ht₁,
                  hr₀ ▸ vDeliverClient_honest_unblind F C d k g hinv hp hr₀ ht0 h0 h1
                    (hresp_of h0)⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at hinv₂
          exact { hinv₂ with
            desc_eq := rfl
            serverCorrupt_resp := fun h0 => by
              simp only [h0, ↓reduceIte]; exact hinv₂.serverCorrupt_resp h0
            clientCorrupt_pending := fun h => absurd h h1
            pending_inv := fun _ h => (nomatch h)
            honest_resp := fun h01 _ h => by simp [h01.1] at h }
        · exact hinv₁
      · simp only [voprfRealFnHandler, voprfHybridHandle, hpk, hp, hinv.desc_eq, hallow,
          Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map] at hm
        supp_cases hm; exact hinv

private theorem vRealU_keep_net (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (netQ : VOPRFNetQ)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    {r : RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)}
    {st' : VOPRFProtoState F × (VOPRFROQuery F → Option VOPRFROValue)}
    (hm : (r, st') ∈ (voprfRealFnHandler F outBits κ C (.inr (.inr (.inl netQ))) g.st).support) :
    VRealUInv F C d k { g with st := st' } := by
  cases netQ with
  | deliverToClient resp => exact vRealU_keep_net_deliverClient F outBits κ C d k resp g hinv hm
  | readParams | readBlinded | readResponse =>
    simp only [voprfRealFnHandler, voprfHybridHandle, ProbOracleComp.runWith_pure,
      PMF.pure_map] at hm
    supp_cases hm; exact hinv
  | registerKey pk =>
    by_cases hcond : (0 : Fin 2) ∈ C ∧ g.st.1.pubKey.isNone ∧ F.isElem (d, pk) = true
    · simp only [voprfRealFnHandler, voprfHybridHandle, hinv.desc_eq, hcond, and_self, ↓reduceIte,
        ProbOracleComp.runWith_pure, PMF.pure_map] at hm
      supp_cases hm
      exact { hinv with
        desc_eq := rfl
        pubKey_honest := fun h => absurd hcond.1 h
        pubKey_corrupt := fun _ pk' h => by cases h; exact hcond.2.2 }
    · simp only [voprfRealFnHandler, voprfHybridHandle, hinv.desc_eq] at hm
      rw [ite_eq_right hcond] at hm
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map] at hm
      supp_cases hm; exact hinv
  | deliverToServer a =>
    cases hpk : g.st.1.pubKey with
    | none =>
      simp only [voprfRealFnHandler, voprfHybridHandle, hpk, ProbOracleComp.runWith_pure,
        PMF.pure_map] at hm
      supp_cases hm; exact hinv
    | some pk =>
      by_cases hallow : allowVDeliverToServer F C d g.st.1.used g.st.1.allowed g.st.1.serverResp
          (g.st.1.clientPending.map (·.blindedMsg)) a = true
      · have hallow' := hallow
        simp only [allowVDeliverToServer, Bool.and_eq_true, decide_eq_true_eq] at hallow'
        have h0 : (0 : Fin 2) ∉ C := hallow'.1.1.1.1
        have hauth := hallow'.1.1.2
        rw [voprfRealFnHandler_net_deliverServer F outBits κ C a hpk
            (hinv.desc_eq ▸ hallow) g.st.2, hinv.desc_eq] at hm
        supp_cases hm with ⟨r₀, ⟨v, ro'⟩, hch, _, rfl⟩
        have hinv₁ := vRealU_keep_ro_hashChal F outBits κ C d d k _ g hinv hch
        refine { hinv₁ with
          desc_eq := rfl
          serverCorrupt_resp := fun h => absurd h h0
          honest_resp := fun h01 resp hr => by
            cases hr
            simp only [h01.2, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hauth
            cases hp : g.st.1.clientPending with
            | none => simp [hp] at hauth
            | some sess =>
              rw [hp, Option.map_some, Option.some.injEq] at hauth
              obtain ⟨r, hr', t, ht0, hmsg⟩ := hinv₁.pending_inv sess hp
              exact ⟨sess, r, t, rfl, hr', ht0, by
                rw [← hauth.2, hmsg, hinv.key_eq h0, F.smul_encode, ZMod.natCast_zmod_val,
                  Units.smul_def, smul_smul, Units.val_mul]⟩ }
      · simp only [voprfRealFnHandler, voprfHybridHandle, hpk, hinv.desc_eq, hallow,
          Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map] at hm
        supp_cases hm; exact hinv

private theorem vRealU_keep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    (y : VOPRFExecSpec F q × VRealGhost F)
    (hy : y ∈ (vRealGhostHandler F outBits κ C d q g).support) :
    VRealUInv F C d k y.2 := by
  supp_cases hy [vRealGhostHandler] with ⟨⟨r, st'⟩, hm, rfl⟩
  have hroKeep : ∀ (roQ : VOPRFROQuery F) {v : VOPRFROValue}
      {ro' : VOPRFROQuery F → Option VOPRFROValue},
      (v, ro') ∈ (stepVROFn F outBits κ roQ g.st.2).support →
      VRealUInv F C d k (vRealGhostUpdate F C d roQ v (g.st.1, ro') g) := fun roQ {v ro'} hro => by
    cases roQ with
    | hashGroup d' x => exact vRealU_keep_ro_hashGroup F outBits κ C d d' k x g hinv hro
    | hashChal d' tr => exact vRealU_keep_ro_hashChal F outBits κ C d d' k tr g hinv hro
    | hashOut x u =>
      simpa only [↓reduceIte] using
        vRealU_keep_ro_hashOut F outBits κ C d k x u true g hinv hro fun h => by cases h
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact vRealU_keep_inl F outBits κ C d k i x g hinv hm
  · supp_cases hm [voprfRealFnHandler]; exact hinv
  · exact vRealU_keep_net F outBits κ C d k netQ g hinv hm
  · by_cases hi : i ∈ C
    · simp only [voprfRealFnHandler, hi, ↓reduceIte] at hm
      supp_cases hm with ⟨⟨v, ro'⟩, hro, hr, hst⟩
      rw [← hr, ← hst]
      simp only [vRealGhostNext, hi, ↓reduceIte]
      exact hroKeep roQ hro
    · simp only [voprfRealFnHandler, hi, ↓reduceIte] at hm; supp_cases hm; exact hinv
  · simp only [voprfRealFnHandler] at hm
    supp_cases hm with ⟨⟨v, ro'⟩, hro, hr, hst⟩
    rw [← hr, ← hst]
    simp only [vRealGhostNext]
    exact hroKeep roQ hro

/-! ### Real-side unified coupling, both-corrupt equality, and universal until-bad bound -/

private theorem vRealU_init_kernel (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) :
    vRealUKernel F C d k { st := (voprfInitProtoState F C d k, fun _ => none) } =
      PMF.pure (voprfInitUnifiedState F C d k) := by
  have hro0 : vRealH1Of F d (fun _ => none) = fun _ => none := rfl
  simp only [vRealUKernel, preH1, RandomOracle.answerList, hro0, PMF.pure_map]
  congr 1
  by_cases h0 : (0 : Fin 2) ∈ C <;>
    · simp only [vRealToUnified, voprfInitProtoState, voprfInitUnifiedState, h0, ↓reduceIte]
      refine VOPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_
      · funext q; cases q <;> simp
      · funext ⟨tag, _⟩; cases tag <;> simp

/-- **Universal flagged real execution:** for every `C`, `d`, and `k`, `voprfRealFnHandler` has
the exact same output law as `withBadFlag (voprfUnifiedStep F outBits κ C d k true)`. -/
theorem eval_voprfRealFn_eq_unified (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) {α : Type}
    (P : ProbOracleComp (VOPRFExecSpec F) α) :
    (ProbOracleComp.runWith (voprfRealFnHandler F outBits κ C) P
        (voprfInitProtoState F C d k, fun _ => none)).map Prod.fst =
      (ProbOracleComp.runWith (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k true))
        P (voprfInitUnifiedState F C d k, false)).map Prod.fst := by
  let p₀ := voprfInitProtoState F C d k
  let g₀ : VRealGhost F := { st := (p₀, fun _ => none) }
  let u₀ := voprfInitUnifiedState F C d k
  have hmain := ProbOracleComp.runWith_map_fst_eq_of_ghost_kernel
    (voprfRealFnHandler F outBits κ C) (vRealGhostHandler F outBits κ C d)
    (voprfUnifiedNoUsed F outBits κ C d k) (fun g : VRealGhost F => g.st)
    (vRealUKernel F C d k) (VRealUInv F C d k) (p₀, fun _ => none) g₀ u₀ rfl
    { desc_eq := by by_cases h0 : (0 : Fin 2) ∈ C <;> simp [g₀, p₀, voprfInitProtoState, h0]
      key_eq := fun h0 => by simp [g₀, p₀, voprfInitProtoState, h0]
      pubKey_honest := fun h0 => by simp [g₀, p₀, voprfInitProtoState, h0]
      pubKey_corrupt := fun h0 _ h => by simp [g₀, p₀, voprfInitProtoState, h0] at h
      serverCorrupt_resp := fun h0 => by simp [g₀, p₀, voprfInitProtoState, h0]
      clientCorrupt_pending := fun _ => by
        by_cases h0 : (0 : Fin 2) ∈ C <;> simp [g₀, p₀, voprfInitProtoState, h0]
      h1_inv := fun _ _ h => (nomatch h)
      hChal_inv := fun _ _ h => (nomatch h)
      directH2_inv := fun _ _ _ h => (nomatch h)
      h2_inv := fun _ _ _ h => (nomatch h)
      pending_inv := fun _ h => by
        by_cases h0 : (0 : Fin 2) ∈ C <;> simp [g₀, p₀, voprfInitProtoState, h0] at h
      honest_resp := fun h01 _ h => by simp [g₀, p₀, voprfInitProtoState, h01.1] at h }
    (fun q g => by
      simp only [vRealGhostHandler, PMF.map_comp]
      have hid : (fun p : VOPRFExecSpec F q × (VOPRFProtoState F ×
          (VOPRFROQuery F → Option VOPRFROValue)) =>
          (p.1, (vRealGhostNext F C d q p.1 p.2 g).st)) = id := by
        funext ⟨r, st'⟩; exact Prod.ext rfl (vRealGhostNext_st F C d q r st' g)
      exact (congrArg (PMF.map · _) hid).trans (PMF.map_id _))
    (fun q g hg r g' hy => vRealU_keep F outBits κ C d k q g hg (r, g') hy)
    (fun q g hg => vRealU_step F outBits κ C d k q g hg)
    (vRealU_init_kernel F C d k)
    P
  have hflag := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_withBadFlag_map_fst
    (voprfUnifiedStep F outBits κ C d k true) (voprfUnifiedUnflagged F outBits κ C d k true)
    (fun _ _ => rfl) P u₀ false)
  rw [PMF.map_comp] at hflag
  rw [hmain, ← voprfUnifiedUnflagged_true_drop_used, ← hflag]; rfl

/-- **Exact simulation when both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`):** real and ideal UC
executions of `voprfReal` and `(fvoprf, voprfSim)` have the exact same output distribution with
zero error and no hardness assumptions. -/
theorem eval_exec_voprf_of_bothCorrupt (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (voprfReal F gen outBits) A C Z κ z).eval =
      (exec (fvoprf gen (voprfKeyGen F) outBits).toProtocol
        (compSim (voprfSim F outBits) A) C Z κ z).eval := by
  rw [eval_exec_voprfReal_eq_realFn, eval_exec_voprfIdeal_eq_idealFn]
  congr 1; funext d; congr 1; funext k
  rw [eval_voprfRealFn_eq_unified, eval_voprfIdealFn_eq_unified]
  have hst : voprfUnifiedStep F outBits κ C d k true =
      voprfUnifiedStep F outBits κ C d k false := by
    funext q s; exact voprfUnifiedStep_eq_of_bothCorrupt F outBits κ h0 h1 d k q s
  rw [hst]

/-- **Universal bad-event advantage bound:** for every static corruption set `C`, the
distinguishing advantage between `voprfReal` and `(fvoprf, voprfSim)` is bounded by the probability
that `FlagBad` fires in `withBadFlag (voprfUnifiedStep F outBits κ C d k false)`. -/
theorem advantage_voprf_le_bad (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (voprfReal F gen outBits) (fvoprf gen (voprfKeyGen F) outBits).toProtocol A
      (compSim (voprfSim F outBits) A) C Z κ z ≤
      Game.succProbability ((gen κ).eval.bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
          (ProbOracleComp.runWith
              (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false))
              (absorbAdversary C A Z κ z) (voprfInitUnifiedState F C d k, false)).map
            fun (_, (_, bad)) => bad) := by
  rw [advantage, eval_exec_voprfReal_eq_realFn, eval_exec_voprfIdeal_eq_idealFn]
  set P := absorbAdversary C A Z κ z
  have hbad : ∀ {α σ : Type} (μ : PMF (α × (σ × Bool))),
      μ.toOuterMeasure {x | OracleComp.FlagBad x.2} =
        (μ.map fun (_, (_, bad)) => bad) true := fun μ => by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact congrArg _ (Set.ext fun _ => by simp [OracleComp.FlagBad])
  refine Game.advantage_bind_le_succProbability_bind _ _ _ _ fun d => ?_
  refine Game.bind_apply_le_add_bind_apply _ _ _ _ true fun k => ?_
  rw [eval_voprfRealFn_eq_unified, eval_voprfIdealFn_eq_unified]
  have hiub := voprfUnified_identicalUntilBad F outBits κ C d k
  have h1 := hiub.bind_apply_le P (voprfInitUnifiedState F C d k, false) (PMF.pure ∘ Prod.fst) true
  have h2 := hiub.symm.bind_apply_le P (voprfInitUnifiedState F C d k, false)
    (PMF.pure ∘ Prod.fst) true
  rw [hiub.bad_eq P (voprfInitUnifiedState F C d k, false)] at h1
  simpa only [PMF.bind_pure_comp, hbad] using And.intro h1 h2

end Cslib.Crypto.Protocols.UC.VOPRF

end
