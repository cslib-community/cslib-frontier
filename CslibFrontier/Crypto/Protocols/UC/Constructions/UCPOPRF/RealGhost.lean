/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPOPRF.Unified
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Real-Side Ghost State and Pre-Resolving Kernel for `3HashTDH` UC POPRF

This module defines the `usedLog`-dropping kernel `unifiedNoUsed` for the `isReal = true` unified
branch, the real ghost state `RealGhost`, the real-side invariant `RealUInv`, the deterministic
projection `realToUnified`, the pre-resolving ghost kernel `realUKernel`, and their algebraic and
table-update lemmas. These support `RealRO.lean` and `RealUnified.lean` in `UCPOPRF`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.POPRF.unifiedNoUsedRO`, `Cslib.Crypto.Protocols.UC.POPRF.unifiedNoUsed`
* `Cslib.Crypto.Protocols.UC.POPRF.RealGhost`, `Cslib.Crypto.Protocols.UC.POPRF.RealUInv`,
  `Cslib.Crypto.Protocols.UC.POPRF.realToUnified`, `Cslib.Crypto.Protocols.UC.POPRF.realUKernel`

## Main results

* `Cslib.Crypto.Protocols.UC.POPRF.unifiedUnflagged_true_drop_used`
* `Cslib.Crypto.Protocols.UC.POPRF.impliedPKTag_roundtrip`,
  `Cslib.Crypto.Protocols.UC.POPRF.impliedPKTag_eq_of_eval`
* `Cslib.Crypto.Protocols.UC.POPRF.stepH1Fn_realToUnified`,
  `Cslib.Crypto.Protocols.UC.POPRF.stepH3Fn_realToUnified`
* `Cslib.Crypto.Protocols.UC.POPRF.realToUnified_update_ro_hashOut`,
  `Cslib.Crypto.Protocols.UC.POPRF.realToUnified_update_ro_table`

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 4.7 (`IdenticalUntilBad`).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: static-corruption UC execution.
-/

public section

namespace Cslib.Crypto.Protocols.UC.POPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

/-! ### Dropping `usedLog` on the `isReal = true` unified branch -/

open Classical in
/-- Flag- and `usedLog`-forgetting random-oracle kernel for the `isReal = true` unified branch. -/
@[expose] noncomputable def unifiedNoUsedRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (roQ : POPRFROQuery F) (s : POPRFUnifiedState F d) :
    PMF (POPRFROValue × POPRFUnifiedState F d) :=
  match roQ with
  | .hashGroup d' x =>
    if F.encDesc d' == F.encDesc d then
      (stepH1Fn F d x s.h1).map fun (t, h1') =>
        (.groupElem (F.encode d (t • F.generator d)), { s with h1 := h1' })
    else
      (stepH1OtherFn F d' x s.h1Other).map fun (w, ho') =>
        (.groupElem w, { s with h1Other := ho' })
  | .hashInfo d' info =>
    if F.encDesc d' == F.encDesc d then
      (stepH3Fn F d info s.h3).map fun (m, h3') => (.scalar m.val, { s with h3 := h3' })
    else
      (stepH3OtherFn F d' info s.h3Other).map fun (m, ho') =>
        (.scalar m, { s with h3Other := ho' })
  | .hashChal d' y b a t1 t2 =>
    if F.encDesc d' == F.encDesc d then
      let ck : HChalKey :=
        { tweakedPK := y, evalElem := b, blindedElem := a, t1 := t1, t2 := t2 }
      (stepHChalFn F d ck s.hChal).map fun (ch, hc') => (.scalar ch.val, { s with hChal := hc' })
    else
      (stepHChalOtherFn F d' y b a t1 t2 s.hChalOther).map fun (ch, ho') =>
        (.scalar ch, { s with hChalOther := ho' })
  | .hashOut x info u =>
    let hk : H2Key := { input := x, info := info, elem := u }
    match s.h2 hk with
    | some y => PMF.pure (.digest y, s)
    | none =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        match decodeDLogWord F d u with
        | some u0 =>
          if u0 == 0 then
            (dyadicSample outBits κ).eval.map fun y =>
              (.digest y, { s with h2 := Function.update s.h2 hk (some y) })
          else
            (stepH1Fn F d x s.h1).bind fun (t, h1') =>
              (stepH3Fn F d info s.h3).bind fun (m, h3') =>
                let pkTag := impliedPKTag F d t m u0
                (stepTableFn outBits κ { keyTag := some pkTag, info := info, input := x }
                  s.table).map fun (y, tab') =>
                    (.digest y, { s with
                      h1 := h1', h3 := h3', table := tab',
                      h2 := Function.update s.h2 hk (some y) })
        | none =>
          (dyadicSample outBits κ).eval.map fun y =>
            (.digest y, { s with h2 := Function.update s.h2 hk (some y) })
      else if (0 : Fin 2) ∉ C then
        (stepH1Fn F d x s.h1).bind fun (h1v, h1') =>
          (stepH3Fn F d info s.h3).bind fun (m, h3') =>
            let s₂ := { s with h1 := h1', h3 := h3' }
            let t : ZMod (F.order d) := k + m
            if t == 0 then
              (dyadicSample outBits κ).eval.map fun y =>
                (.digest y, { s₂ with h2 := Function.update s.h2 hk (some y) })
            else if u == F.encode d ((t⁻¹ * (h1v : ZMod (F.order d))) • F.generator d) then
              (stepTableFn outBits κ { keyTag := none, info := info, input := x } s.table).map
                fun (y, tab') =>
                  (.digest y, { s₂ with
                    table := tab', h2 := Function.update s.h2 hk (some y) })
            else
              (dyadicSample outBits κ).eval.map fun y =>
                (.digest y, { s₂ with h2 := Function.update s.h2 hk (some y) })
      else
        (dyadicSample outBits κ).eval.map fun y =>
          (.digest y, { s with h2 := Function.update s.h2 hk (some y) })

/-- Flag- and `usedLog`-forgetting unified handler for `isReal = true`. -/
@[expose] noncomputable def unifiedNoUsed (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) :
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F)) →
      StateT (POPRFUnifiedState F d) PMF (POPRFExecSpec F q)
  | .inr (.inr (.inr (.inl (i, roQ)))), s =>
    if i ∈ C then
      (unifiedNoUsedRO F outBits κ C d k roQ s).map fun (v, s') => (.inr (.inr (.inl (some v))), s')
    else PMF.pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr (.inr roQ))), s =>
    (unifiedNoUsedRO F outBits κ C d k roQ s).map fun (v, s') => (.inr (.inr (.inr v)), s')
  | q, s => unifiedUnflagged F outBits κ C d k true q s

private theorem unifiedROStep_true_drop_used (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (roQ : POPRFROQuery F) (s : POPRFUnifiedState F d) :
    ((unifiedROStep F outBits κ C d k true roQ s).map (Prod.map id Prod.fst)).map
        (Prod.map id fun s' : POPRFUnifiedState F d => { s' with usedLog := [] }) =
      unifiedNoUsedRO F outBits κ C d k roQ { s with usedLog := [] } := by
  cases roQ with
  | hashGroup d' x =>
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true <;>
      simp [unifiedROStep, unifiedNoUsedRO, hdd, PMF.map_comp, Function.comp_def]
  | hashInfo d' info =>
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true
    · simp only [unifiedROStep, unifiedNoUsedRO, hdd, ↓reduceIte, PMF.map_comp, Function.comp_def]
      rw [← stepH3Flagged_map_fst F C d k info s.h3, PMF.map_comp]; rfl
    · simp [unifiedROStep, unifiedNoUsedRO, hdd, PMF.map_comp, Function.comp_def]
  | hashChal d' y b a t1 t2 =>
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true
    · simp only [unifiedROStep, unifiedNoUsedRO, hdd, ↓reduceIte, PMF.map_comp, Function.comp_def]
      rw [← stepHChalFlagged_map_fst F C d _ s.hChal, PMF.map_comp]; rfl
    · simp [unifiedROStep, unifiedNoUsedRO, hdd, PMF.map_comp, Function.comp_def]
  | hashOut x info u =>
    simp only [unifiedROStep, unifiedNoUsedRO]
    cases s.h2 { input := x, info := info, elem := u } with
    | some _ => simp [PMF.pure_map]
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · simp only [h01.1, h01.2, not_false_eq_true, and_self, ↓reduceIte]
        cases decodeDLogWord F d u with
        | none => simp [PMF.map_comp, Function.comp_def]
        | some u0 =>
          by_cases hu0 : (u0 == 0) = true
          · simp [hu0, PMF.map_comp, Function.comp_def]
          · simp only [hu0, Bool.false_eq_true, ↓reduceIte, PMF.map_bind]
            congr 1; funext ⟨t, h1'⟩
            refine stepH3Flagged_bind_eq F C d k info s.h3 _ _ fun ⟨⟨m, h3'⟩, b3⟩ => ?_
            simp [PMF.map_comp, Function.comp_def]
      · by_cases h0 : (0 : Fin 2) ∉ C
        · simp only [h0, false_and, not_false_eq_true, ↓reduceIte, PMF.map_bind]
          congr 1; funext ⟨h1v, h1'⟩
          refine stepH3Flagged_bind_eq F C d k info s.h3 _ _ fun ⟨⟨m, h3'⟩, b3⟩ => ?_
          by_cases ht : (k + m == 0) = true
          · simp [ht, PMF.map_comp, Function.comp_def]
          · by_cases hu :
                (u == F.encode d (((k + m)⁻¹ * (h1v : ZMod (F.order d))) • F.generator d)) = true
            · by_cases hc : (1 : Fin 2) ∈ C ∧ s.usedLog.count info < s.allowedLog.count info <;>
                simp [ht, hu, hc, PMF.map_comp, Function.comp_def]
            · simp [ht, hu, PMF.map_comp, Function.comp_def]
        · simp [h01, h0, PMF.map_comp, Function.comp_def]

/-- Projecting away `usedLog` on the `isReal = true` unflagged unified handler preserves the
output distribution. -/
theorem unifiedUnflagged_true_drop_used (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    {α : Type} (P : ProbOracleComp (POPRFExecSpec F) α) (u₀ : POPRFUnifiedState F d)
    (hu : u₀.usedLog = []) :
    (ProbOracleComp.runWith (unifiedUnflagged F outBits κ C d k true) P u₀).map Prod.fst =
      (ProbOracleComp.runWith (unifiedNoUsed F outBits κ C d k) P u₀).map Prod.fst := by
  let zeroUsed : POPRFUnifiedState F d → POPRFUnifiedState F d := fun s => { s with usedLog := [] }
  have hu0 : zeroUsed u₀ = u₀ := by
    cases u₀
    dsimp only at hu
    subst hu
    rfl
  conv_rhs => rw [← hu0]
  refine ProbOracleComp.runWith_map_fst_of_represent _ _ zeroUsed (fun q s => ?_) P u₀
  rcases q with ⟨i, x⟩ | (⟨_, _⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · by_cases hi : i ∈ C
    · simp [unifiedUnflagged, unifiedStep, unifiedNoUsed, hi, zeroUsed]
    · by_cases h0 : i = 0
      · subst h0
        cases x with
        | params | publicKey | allow _ | eval _ _ | poll =>
          simp [unifiedUnflagged, unifiedStep, unifiedNoUsed, hi, zeroUsed]
        | serverEval info inp =>
          simp only [unifiedUnflagged, unifiedStep, unifiedNoUsed, hi, ↓reduceIte, PMF.map_bind,
            zeroUsed]
          congr 1
          funext ⟨⟨m, h3'⟩, b3⟩
          by_cases ht : (k + m == 0) = true <;>
            simp [ht, PMF.map_bind, PMF.map_comp, Function.comp_def]
      · cases x with
        | eval info inp =>
          cases hp : s.pending <;>
            simp [unifiedUnflagged, unifiedStep, unifiedNoUsed, hi, h0, hp, zeroUsed, pmf_norm]
        | params | publicKey | poll | serverEval _ _ | allow _ =>
          simp [unifiedUnflagged, unifiedStep, unifiedNoUsed, hi, h0, zeroUsed]
  · simp [unifiedUnflagged, unifiedStep, unifiedNoUsed, zeroUsed]
  · cases netQ with
    | readParams | readPK | readBlinded | readResponse =>
      simp [unifiedUnflagged, unifiedStep, unifiedNoUsed, zeroUsed]
    | registerPK pk =>
      simp only [unifiedUnflagged, unifiedStep, unifiedNoUsed, zeroUsed]
      split_ifs <;> simp
    | deliverToServer info a =>
      simp only [unifiedUnflagged, unifiedStep, unifiedNoUsed, zeroUsed]
      split_ifs
      · simp only [PMF.map_bind]
        congr 1
        funext ⟨⟨m, h3'⟩, b3⟩
        by_cases ht : (k + m == 0) = true
        · simp [ht]
        · simp only [ht, Bool.false_eq_true, ↓reduceIte, PMF.map_bind]
          congr 1
          funext w
          cases s.hChal _ <;> simp [PMF.map_comp, Function.comp_def]
      · simp
    | deliverToClient b π =>
      cases hp : s.pending with
      | none => simp [unifiedUnflagged, unifiedStep, unifiedNoUsed, hp, zeroUsed]
      | some p =>
        simp only [unifiedUnflagged, unifiedStep, unifiedNoUsed, hp, zeroUsed]
        by_cases hallow : allowDeliverToClient F C d s.committedKey s.resp p.1.info b π = true
        · simp only [hallow, ↓reduceIte]
          cases hpk : s.committedKey with
          | none => simp [hp, hpk]
          | some pk =>
            simp only [PMF.map_comp, PMF.map_bind]
            congr 1
            funext ⟨⟨m, h3'⟩, b3⟩
            by_cases htw : (tweakPKWord F d pk m.val == F.encode d 0) = true
            · simp [htw]
            · simp only [htw, Bool.false_eq_true, ↓reduceIte, PMF.map_bind]
              congr 1
              funext ⟨⟨cVal, hc'⟩, bChal⟩
              split_ifs <;> simp [PMF.map_comp, Function.comp_def]
        · simp [hallow, hp]
  · by_cases hi : i ∈ C
    · simp only [unifiedUnflagged, unifiedStep, unifiedNoUsed, hi, ↓reduceIte, PMF.map_comp]
      have := congrArg (PMF.map fun p => ((.inr (.inr (.inl (some p.1))) :
        RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)), p.2))
        (unifiedROStep_true_drop_used F outBits κ C d k roQ s)
      simpa only [PMF.map_comp, Function.comp_def, Prod.map, id_eq] using this
    · simp [unifiedUnflagged, unifiedStep, unifiedNoUsed, hi, zeroUsed]
  · simp only [unifiedUnflagged, unifiedStep, unifiedNoUsed, PMF.map_comp]
    have := congrArg (PMF.map fun p => ((.inr (.inr (.inr p.1)) :
      RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)), p.2))
      (unifiedROStep_true_drop_used F outBits κ C d k roQ s)
    simpa only [PMF.map_comp, Function.comp_def, Prod.map, id_eq] using this

/-! ### Real ghost state, RO projections, `RealUInv`, `realToUnified`, and `realUKernel` -/

/-- Ghost state augmenting `realFnHandler`'s `(protoState, ro)` with pre-resolution logs for
direct `H₂` queries and the direct-query `H₂` cache. -/
structure RealGhost (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- Underlying real protocol and random-oracle function-table state. -/
  st : POPRFProtoState F × (POPRFROQuery F → Option POPRFROValue)
  /-- Inputs `x` for which direct `H₂(x, info, u)` queries require `H₁(d, x)` pre-resolution. -/
  h2Xs : List (List Bool) := []
  /-- Metadata `info` for which direct `H₂(x, info, u)` queries require `H₃(d, info)`. -/
  h2Infos : List (List Bool) := []
  /-- Direct adversary / corrupted-party `H₂(x, info, u)` query cache. -/
  directH2 : H2Key → Option ℕ := fun _ => none

/-- Predicate identifying when a direct `H₂(x, info, u)` query triggers `H₁`/`H₃` pre-resolution in
the unified kernel. -/
@[expose] def needsH1H3 (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (d : F.Desc)
    (u : List Bool) : Prop :=
  (0 : Fin 2) ∉ C ∨
    ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ ∃ u0, decodeDLogWord F d u = some u0 ∧ u0 ≠ 0)

open Classical in
/-- Ghost-state update after a direct random-oracle query `(roQ, v)`. -/
@[expose] noncomputable def realGhostUpdate (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (roQ : POPRFROQuery F) (v : POPRFROValue)
    (st' : POPRFProtoState F × (POPRFROQuery F → Option POPRFROValue)) (g : RealGhost F) :
    RealGhost F :=
  match roQ, v with
  | .hashOut x info u, .digest y =>
    { st := st',
      h2Xs := if needsH1H3 F C d u then x :: g.h2Xs else g.h2Xs,
      h2Infos := if needsH1H3 F C d u then info :: g.h2Infos else g.h2Infos,
      directH2 := Function.update g.directH2 { input := x, info := info, elem := u } (some y) }
  | _, _ => { g with st := st' }

/-- Ghost-state transition for any execution query `q`. -/
@[expose] noncomputable def realGhostNext (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) :
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F)) →
      POPRFExecSpec F q → POPRFProtoState F × (POPRFROQuery F → Option POPRFROValue) →
      RealGhost F → RealGhost F
  | .inr (.inr (.inr (.inl (i, roQ)))), .inr (.inr (.inl (some v))), st', g =>
    if i ∈ C then realGhostUpdate F C d roQ v st' g else { g with st := st' }
  | .inr (.inr (.inr (.inr roQ))), .inr (.inr (.inr v)), st', g =>
    realGhostUpdate F C d roQ v st' g
  | _, _, st', g => { g with st := st' }

/-- `realGhostNext` always records `st'` in the `.st` field. -/
theorem realGhostNext_st (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F))
    (r : POPRFExecSpec F q) (st' : POPRFProtoState F × (POPRFROQuery F → Option POPRFROValue))
    (g : RealGhost F) :
    (realGhostNext F C d q r st' g).st = st' := by
  rcases q with _ | (_ | (_ | (⟨i, roQ⟩ | roQ)))
  · rfl
  · rfl
  · rfl
  · rcases r with _ | (_ | (opt | _)) <;> try rfl
    cases opt with
    | none => rfl
    | some v =>
      dsimp only [realGhostNext]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]; cases roQ <;> cases v <;> rfl
      · simp only [hi, ↓reduceIte]
  · rcases r with _ | (_ | (_ | v)) <;> try rfl
    cases roQ <;> cases v <;> rfl

/-- Ghost-augmented real execution handler on `RealGhost F`. -/
@[expose] noncomputable def realGhostHandler (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) :
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F)) →
      StateT (RealGhost F) PMF (POPRFExecSpec F q) :=
  fun q g => (realFnHandler F outBits κ C q g.st).map fun (r, st') =>
    (r, realGhostNext F C d q r st' g)

/-- Extract the trapdoor unit `H₁(d, x)` table from a real `poprfRO` function table. -/
@[expose] noncomputable def realH1Of (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : POPRFROQuery F → Option POPRFROValue) (x : List Bool) : Option (ZMod (F.order d))ˣ :=
  (ro (.hashGroup d x)).bind fun
    | .groupElem w =>
      (F.decode d w).bind
        (open Classical in
          Function.extend (fun t : (ZMod (F.order d))ˣ => t • F.generator d)
            some (fun _ => none))
    | _ => none

/-- Extract the `H₃(d, info)` scalar table from a real `poprfRO` function table. -/
@[expose] def realH3Of (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : POPRFROQuery F → Option POPRFROValue) (info : List Bool) : Option (ZMod (F.order d)) :=
  (ro (.hashInfo d info)).bind fun
    | .scalar m => some (m : ZMod (F.order d))
    | _ => none

/-- Extract the `H_chal(d, ·)` scalar table from a real `poprfRO` function table. -/
@[expose] def realHChalOf (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : POPRFROQuery F → Option POPRFROValue) (ck : HChalKey) : Option (ZMod (F.order d)) :=
  (ro (.hashChal d ck.tweakedPK ck.evalElem ck.blindedElem ck.t1 ck.t2)).bind fun
    | .scalar c => some (c : ZMod (F.order d))
    | _ => none

/-- Evaluating `realH1Of` on a cached encoded unit element recovers that unit. -/
theorem realH1Of_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : POPRFROQuery F → Option POPRFROValue) (x : List Bool) (t : (ZMod (F.order d))ˣ)
    (h : ro (.hashGroup d x) = some (.groupElem (F.encode d (t • F.generator d)))) :
    realH1Of F d ro x = some t := by
  classical
  have hinj : Function.Injective (fun t : (ZMod (F.order d))ˣ => t • F.generator d) :=
    fun _ _ h => Units.val_injective (F.smul_generator_injective d h)
  simp [realH1Of, h, F.decode_encode, hinj.extend_apply]

/-- Updating `ro` outside `.hashGroup d ·` preserves `realH1Of`. -/
theorem realH1Of_update_other (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : POPRFROQuery F → Option POPRFROValue) (q : POPRFROQuery F)
    (hq : ∀ x, q ≠ .hashGroup d x) (v : Option POPRFROValue) :
    realH1Of F d (open Classical in Function.update ro q v) = realH1Of F d ro := by
  classical
  funext x
  simp [realH1Of, Function.update_of_ne (Ne.symm (hq x))]

/-- Evaluating `realH3Of` on a cached canonical scalar recovers that scalar. -/
theorem realH3Of_scalar (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : POPRFROQuery F → Option POPRFROValue) (info : List Bool) (m : ZMod (F.order d))
    (h : ro (.hashInfo d info) = some (.scalar m.val)) :
    realH3Of F d ro info = some m := by
  simp [realH3Of, h]

/-- Updating `ro` outside `.hashInfo d ·` preserves `realH3Of`. -/
theorem realH3Of_update_other (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : POPRFROQuery F → Option POPRFROValue) (q : POPRFROQuery F)
    (hq : ∀ info, q ≠ .hashInfo d info) (v : Option POPRFROValue) :
    realH3Of F d (open Classical in Function.update ro q v) = realH3Of F d ro := by
  classical
  funext info
  simp [realH3Of, Function.update_of_ne (Ne.symm (hq info))]

/-- Evaluating `realHChalOf` on a cached canonical scalar recovers that scalar. -/
theorem realHChalOf_scalar (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : POPRFROQuery F → Option POPRFROValue) (ck : HChalKey) (c : ZMod (F.order d))
    (h : ro (.hashChal d ck.tweakedPK ck.evalElem ck.blindedElem ck.t1 ck.t2) =
      some (.scalar c.val)) :
    realHChalOf F d ro ck = some c := by
  simp [realHChalOf, h]

/-- Updating `ro` outside `.hashChal d ·` preserves `realHChalOf`. -/
theorem realHChalOf_update_other (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : POPRFROQuery F → Option POPRFROValue) (q : POPRFROQuery F)
    (hq : ∀ y b a t1 t2, q ≠ .hashChal d y b a t1 t2) (v : Option POPRFROValue) :
    realHChalOf F d (open Classical in Function.update ro q v) = realHChalOf F d ro := by
  classical
  funext ck
  simp [realHChalOf, Function.update_of_ne (Ne.symm (hq _ _ _ _ _))]

/-- Ghost-state invariant maintained across all real execution steps of `poprfReal`. -/
structure RealUInv (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (d : F.Desc)
    (k : ZMod (F.order d)) (g : RealGhost F) : Prop where
  /-- Fixed group description `d`. -/
  desc_eq : g.st.1.desc = d
  /-- Fixed secret key scalar `k.val`. -/
  key_eq : g.st.1.key = k.val
  /-- Honest server holds `serverPK = some (k • g)`. -/
  serverPK_honest : (0 : Fin 2) ∉ C → g.st.1.serverPK = some (F.encode d (k • F.generator d))
  /-- Corrupted server never populates `serverResp`. -/
  serverCorrupt_resp : (0 : Fin 2) ∈ C → g.st.1.serverResp = none
  /-- Corrupted client never populates `clientPending`. -/
  clientCorrupt_pending : (1 : Fin 2) ∈ C → g.st.1.clientPending = none
  /-- Every `H₁(d, x)` cache entry is an encoded unit multiple of `g`. -/
  h1_inv : ∀ x v, g.st.2 (.hashGroup d x) = some v →
    ∃ t : (ZMod (F.order d))ˣ, v = .groupElem (F.encode d (t • F.generator d))
  /-- Every `H₁(d', x)` cache entry for `d' ≠ d` is a `.groupElem`. -/
  h1Other_inv : ∀ d' x v, d' ≠ d → g.st.2 (.hashGroup d' x) = some v → ∃ w, v = .groupElem w
  /-- Every `H₃(d, info)` cache entry is a canonical `.scalar m.val`. -/
  h3_inv : ∀ info v, g.st.2 (.hashInfo d info) = some v →
    ∃ m : ZMod (F.order d), v = .scalar m.val
  /-- Every `H₃(d', info)` cache entry for `d' ≠ d` is a `.scalar`. -/
  h3Other_inv : ∀ d' info v, d' ≠ d → g.st.2 (.hashInfo d' info) = some v → ∃ m, v = .scalar m
  /-- Every `H_chal(d, ·)` cache entry is a canonical `.scalar c.val`. -/
  hChal_inv : ∀ y b a t1 t2 v, g.st.2 (.hashChal d y b a t1 t2) = some v →
    ∃ c : ZMod (F.order d), v = .scalar c.val
  /-- Every `H_chal(d', ·)` cache entry for `d' ≠ d` is a `.scalar`. -/
  hChalOther_inv : ∀ d' y b a t1 t2 v, d' ≠ d →
    g.st.2 (.hashChal d' y b a t1 t2) = some v → ∃ c, v = .scalar c
  /-- Direct `H₂` cache agrees with `ro` and logs pre-resolution keys when `needsH1H3`. -/
  directH2_inv : ∀ x info u y, g.directH2 { input := x, info := info, elem := u } = some y →
    g.st.2 (.hashOut x info u) = some (.digest y) ∧
      (needsH1H3 F C d u → x ∈ g.h2Xs ∧ info ∈ g.h2Infos)
  /-- Every `H₂` cache entry is direct, honest-internal, or corrupt-server client-internal. -/
  h2_inv : ∀ x info u v, g.st.2 (.hashOut x info u) = some v →
    ∃ y, v = .digest y ∧
      (g.directH2 { input := x, info := info, elem := u } = some y ∨
        ((0 : Fin 2) ∉ C ∧ ∃ t : (ZMod (F.order d))ˣ, ∃ m : ZMod (F.order d),
          realH1Of F d g.st.2 x = some t ∧ realH3Of F d g.st.2 info = some m ∧
          k + m ≠ 0 ∧ u = F.encode d (((k + m)⁻¹ * (t : ZMod (F.order d))) • F.generator d)) ∨
        ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧
          (∃ u0, decodeDLogWord F d u = some u0 ∧ u0 ≠ 0) ∧
          (realH1Of F d g.st.2 x).isSome = true ∧ (realH3Of F d g.st.2 info).isSome = true))
  /-- Pending honest client session carries a valid blinding unit and cached `H₁`. -/
  pending_inv : ∀ sess, g.st.1.clientPending = some sess →
    ∃ r : (ZMod (F.order d))ˣ, sess.blind = .ofUnit r ∧
      ∃ t : (ZMod (F.order d))ˣ, realH1Of F d g.st.2 sess.input = some t ∧
        sess.blindedMsg = F.encode d ((r * t) • F.generator d)
  /-- In the all-honest setting (`C = ∅`), any pending `serverResp` matches the pending client
  session with nonzero tweak `k + m ≠ 0`. -/
  honest_resp : ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C) → ∀ resp, g.st.1.serverResp = some resp →
    ∃ sess r t m, g.st.1.clientPending = some sess ∧ sess.info = resp.info ∧
      sess.blind = .ofUnit r ∧ realH1Of F d g.st.2 sess.input = some t ∧
      realH3Of F d g.st.2 sess.info = some m ∧ k + m ≠ 0 ∧
      resp.evalElem = F.encode d
        (((k + m)⁻¹ * ((r * t : (ZMod (F.order d))ˣ) : ZMod (F.order d))) • F.generator d)

open Classical in
/-- Deterministic projection from a real ghost state and pre-resolved `(h1', h3')` tables into
`POPRFUnifiedState F d`. -/
@[expose] noncomputable def realToUnified (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ)
    (h3' : List Bool → Option (ZMod (F.order d))) : POPRFUnifiedState F d where
  committedKey := g.st.1.serverPK
  allowedLog := g.st.1.allowedLog
  usedLog := []
  serverUsedLog := g.st.1.usedLog
  pending := g.st.1.clientPending.map fun sess =>
    ({ info := sess.info, input := sess.input },
      decodeUnit F d sess.blind * (h1' sess.input).getD 1)
  resp := g.st.1.serverResp
  ready := g.st.1.clientReady
  h1 := h1'
  h1Other q := match q with
    | .hashGroup d' x =>
      if F.encDesc d' == F.encDesc d then none
      else (g.st.2 (.hashGroup d' x)).bind fun | .groupElem w => some w | _ => none
    | _ => none
  h3 := h3'
  h3Other q := match q with
    | .hashInfo d' info =>
      if F.encDesc d' == F.encDesc d then none
      else (g.st.2 (.hashInfo d' info)).bind fun | .scalar m => some m | _ => none
    | _ => none
  h2 := g.directH2
  hChal := realHChalOf F d g.st.2
  hChalOther q := match q with
    | .hashChal d' y b a t1 t2 =>
      if F.encDesc d' == F.encDesc d then none
      else (g.st.2 (.hashChal d' y b a t1 t2)).bind fun | .scalar c => some c | _ => none
    | _ => none
  table key := match key.keyTag with
    | some pk' =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        (decodeDLogWord F d pk').bind fun pk0 =>
          (h1' key.input).bind fun h1v =>
            (h3' key.info).bind fun m =>
              if pk0 + m == 0 then none
              else (g.st.2 (.hashOut key.input key.info
                (F.encode d (((pk0 + m)⁻¹ * (h1v : ZMod (F.order d))) • F.generator d)))).bind
                fun | .digest y => some y | _ => none
      else none
    | none =>
      if (0 : Fin 2) ∉ C then
        (h1' key.input).bind fun h1v =>
          (h3' key.info).bind fun m =>
            if k + m == 0 then none
            else (g.st.2 (.hashOut key.input key.info
              (F.encode d (((k + m)⁻¹ * (h1v : ZMod (F.order d))) • F.generator d)))).bind
              fun | .digest y => some y | _ => none
      else none

/-- Pre-resolving ghost kernel from `RealGhost F` to `POPRFUnifiedState F d`. -/
@[expose] noncomputable def realUKernel (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F) : PMF (POPRFUnifiedState F d) :=
  (preH1 F d g.h2Xs (realH1Of F d g.st.2)).bind fun h1' =>
    (preH3 F d g.h2Infos (realH3Of F d g.st.2)).map fun h3' =>
      realToUnified F C d k g h1' h3'

/-- Fast pure-step commutation lemma for `realUKernel` when `(h2Xs, h2Infos, realH1Of, realH3Of)`
are unchanged. -/
theorem realUKernel_bind_pure_eq_map {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g g' : RealGhost F)
    (f : POPRFUnifiedState F d → POPRFUnifiedState F d) (v : β)
    (hx : g'.h2Xs = g.h2Xs) (hi : g'.h2Infos = g.h2Infos)
    (h1 : realH1Of F d g'.st.2 = realH1Of F d g.st.2)
    (h3 : realH3Of F d g'.st.2 = realH3Of F d g.st.2)
    (hf : ∀ h1' h3', f (realToUnified F C d k g h1' h3') = realToUnified F C d k g' h1' h3') :
    (realUKernel F C d k g).bind (fun e => PMF.pure (v, f e)) =
      (realUKernel F C d k g').map fun e' => (v, e') := by
  simp only [realUKernel, hx, hi, h1, h3, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
    Function.comp_def, hf]
  congr 1

/-! ### Algebraic helpers and fast `realToUnified` other-domain update lemmas -/

/-- Round-trip inversion for `impliedPKTag`. -/
theorem impliedPKTag_roundtrip (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (t : (ZMod (F.order d))ˣ) (m u0 : ZMod (F.order d)) (hu0 : u0 ≠ 0) :
    let pk0 := (t : ZMod (F.order d)) * u0⁻¹ - m
    decodeDLogWord F d (impliedPKTag F d t m u0) = some pk0 ∧
      pk0 + m ≠ 0 ∧
      (pk0 + m)⁻¹ * (t : ZMod (F.order d)) = u0 := by
  intro pk0
  have ht0 : (t : ZMod (F.order d)) ≠ 0 := Units.ne_zero t
  have hsum : pk0 + m = (t : ZMod (F.order d)) * u0⁻¹ := by simp [pk0]
  have hnz : pk0 + m ≠ 0 := by rw [hsum]; exact mul_ne_zero ht0 (inv_ne_zero hu0)
  refine ⟨decodeDLogWord_encode F d pk0, hnz, ?_⟩
  rw [hsum, mul_inv, inv_inv]
  calc
    (t : ZMod (F.order d))⁻¹ * u0 * (t : ZMod (F.order d))
        = u0 * ((t : ZMod (F.order d))⁻¹ * (t : ZMod (F.order d))) := by ring
    _ = u0 := by rw [inv_mul_cancel₀ ht0, mul_one]

/-- Uniqueness of the public-key tag matching a given nonzero `H₂` element `u0 • g`. -/
theorem impliedPKTag_eq_of_eval (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {pk' : List Bool} {pk0 : ZMod (F.order d)} (hdec : decodeDLogWord F d pk' = some pk0)
    {t : (ZMod (F.order d))ˣ} {m u0 : ZMod (F.order d)} (hpm : pk0 + m ≠ 0) (hu0 : u0 ≠ 0)
    (heq : F.encode d (((pk0 + m)⁻¹ * (t : ZMod (F.order d))) • F.generator d) =
      F.encode d (u0 • F.generator d)) :
    pk' = impliedPKTag F d t m u0 := by
  have hsc : (pk0 + m)⁻¹ * (t : ZMod (F.order d)) = u0 :=
    F.smul_generator_injective d (F.encode_injective d heq)
  have hpk0 : pk0 = (t : ZMod (F.order d)) * u0⁻¹ - m := by
    have h1 : (pk0 + m) * u0 = (t : ZMod (F.order d)) := by
      rw [← hsc, ← mul_assoc, mul_inv_cancel₀ hpm, one_mul]
    have h2 : pk0 + m = (t : ZMod (F.order d)) * u0⁻¹ := by
      rw [← h1, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
    linear_combination h2
  rw [encode_of_decodeDLogWord_eq_some hdec, hpk0]; rfl

/-- Any valid non-identity group encoding decodes to a nonzero discrete logarithm. -/
theorem decodeDLogWord_of_isElem_ne_zero (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {w : List Bool} (hw : F.isElem (d, w) = true) (hne : w ≠ F.encode d 0) :
    ∃ s : ZMod (F.order d), decodeDLogWord F d w = some s ∧ s ≠ 0 := by
  obtain ⟨A, hdec, hA⟩ := F.exists_decode_eq_some_of_isElem hw
  refine ⟨decodeDLog F d A, by simp [decodeDLogWord, hdec], ?_⟩
  intro hz
  have hA0 : A = 0 := by
    have := decodeDLog_spec F d A
    rw [hz, zero_smul] at this; exact this.symm
  exact hne (by rw [← hA, hA0])

/-- Updating `ro` at a query disjoint from `.hashGroup d' ·` (`d' ≠ d`) preserves `h1Other`. -/
theorem realToUnified_h1Other_update_ne (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ) (h3' : List Bool → Option (ZMod (F.order d)))
    (q : POPRFROQuery F) (v : Option POPRFROValue)
    (hq : ∀ d' x', (F.encDesc d' == F.encDesc d) = false →
      (POPRFROQuery.hashGroup d' x' : POPRFROQuery F) ≠ q) :
    (realToUnified F C d k { g with st := (g.st.1, open Classical in Function.update g.st.2 q v) }
      h1' h3').h1Other = (realToUnified F C d k g h1' h3').h1Other := by
  classical
  funext q'
  cases q' with
  | hashGroup d' x' =>
    dsimp only [realToUnified]
    cases hdd : F.encDesc d' == F.encDesc d with
    | true => rfl
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Function.update_of_ne (hq d' x' hdd)]
  | hashInfo _ _ | hashOut _ _ _ | hashChal _ _ _ _ _ _ => rfl

/-- Updating `ro` at a query disjoint from `.hashInfo d' ·` (`d' ≠ d`) preserves `h3Other`. -/
theorem realToUnified_h3Other_update_ne (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ) (h3' : List Bool → Option (ZMod (F.order d)))
    (q : POPRFROQuery F) (v : Option POPRFROValue)
    (hq : ∀ d' info', (F.encDesc d' == F.encDesc d) = false →
      (POPRFROQuery.hashInfo d' info' : POPRFROQuery F) ≠ q) :
    (realToUnified F C d k { g with st := (g.st.1, open Classical in Function.update g.st.2 q v) }
      h1' h3').h3Other = (realToUnified F C d k g h1' h3').h3Other := by
  classical
  funext q'
  cases q' with
  | hashInfo d' info' =>
    dsimp only [realToUnified]
    cases hdd : F.encDesc d' == F.encDesc d with
    | true => rfl
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Function.update_of_ne (hq d' info' hdd)]
  | hashGroup _ _ | hashOut _ _ _ | hashChal _ _ _ _ _ _ => rfl

/-- Updating `ro` at a query disjoint from `.hashChal d' ·` (`d' ≠ d`) preserves `hChalOther`. -/
theorem realToUnified_hChalOther_update_ne (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ) (h3' : List Bool → Option (ZMod (F.order d)))
    (q : POPRFROQuery F) (v : Option POPRFROValue)
    (hq : ∀ d' y' b' a' t1' t2', (F.encDesc d' == F.encDesc d) = false →
      (POPRFROQuery.hashChal d' y' b' a' t1' t2' : POPRFROQuery F) ≠ q) :
    (realToUnified F C d k { g with st := (g.st.1, open Classical in Function.update g.st.2 q v) }
      h1' h3').hChalOther = (realToUnified F C d k g h1' h3').hChalOther := by
  classical
  funext q'
  cases q' with
  | hashChal d' y' b' a' t1' t2' =>
    dsimp only [realToUnified]
    cases hdd : F.encDesc d' == F.encDesc d with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte,
        Function.update_of_ne (hq d' y' b' a' t1' t2' hdd)]
  | hashGroup _ _ | hashInfo _ _ | hashOut _ _ _ => rfl

/-- Updating `ro` at any non-`.hashOut` query preserves the projected `table`. -/
theorem realToUnified_table_update_nonHashOut (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ) (h3' : List Bool → Option (ZMod (F.order d)))
    (q : POPRFROQuery F) (v : Option POPRFROValue)
    (hq : ∀ x info u, (POPRFROQuery.hashOut x info u : POPRFROQuery F) ≠ q) :
    (realToUnified F C d k { g with st := (g.st.1, open Classical in Function.update g.st.2 q v) }
      h1' h3').table = (realToUnified F C d k g h1' h3').table := by
  classical
  funext ⟨tag, info, x⟩
  cases tag with
  | none =>
    by_cases h0 : (0 : Fin 2) ∉ C
    · dsimp only [realToUnified]
      simp only [h0, not_false_eq_true, ↓reduceIte]
      cases h1' x with
      | none => rfl
      | some h1v =>
        cases h3' info with
        | none => rfl
        | some m =>
          simp only [Option.bind_some]
          by_cases hkm : (k + m == 0) = true
          · simp only [hkm, ↓reduceIte]
          · simp only [hkm, Bool.false_eq_true, ↓reduceIte, Function.update_of_ne (hq _ _ _)]
    · simp only [realToUnified, h0, ↓reduceIte]
  | some pk' =>
    by_cases hc : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
    · dsimp only [realToUnified]
      simp only [hc.1, hc.2, not_false_eq_true, and_self, ↓reduceIte]
      cases decodeDLogWord F d pk' with
      | none => rfl
      | some pk0 =>
        cases h1' x with
        | none => rfl
        | some h1v =>
          cases h3' info with
          | none => rfl
          | some m =>
            simp only [Option.bind_some]
            by_cases hpm : (pk0 + m == 0) = true
            · simp only [hpm, ↓reduceIte]
            · simp only [hpm, Bool.false_eq_true, ↓reduceIte, Function.update_of_ne (hq _ _ _)]
    · simp only [realToUnified, hc, ↓reduceIte]

/-! ### `stepROFn` support lemmas and `realToUnified` update lemmas -/

/-- Support characterization for `stepROFn` on `.hashGroup d x`. -/
theorem stepROFn_hashGroup_mem (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (ro : POPRFROQuery F → Option POPRFROValue)
    (hroInv : ∀ x v, ro (.hashGroup d x) = some v →
      ∃ t : (ZMod (F.order d))ˣ, v = .groupElem (F.encode d (t • F.generator d)))
    (x : List Bool) {v : POPRFROValue} {ro' : POPRFROQuery F → Option POPRFROValue}
    (hmem : (v, ro') ∈ (stepROFn F outBits κ (.hashGroup d x) ro).support) :
    ∃ t : (ZMod (F.order d))ˣ,
      v = .groupElem (F.encode d (t • F.generator d)) ∧ realH1Of F d ro' x = some t := by
  classical
  cases hro : ro (.hashGroup d x) with
  | some v₀ =>
    rw [stepROFn, RandomOracle.answer_of_some _ ro (.hashGroup d x) v₀ hro] at hmem
    supp_cases hmem
    obtain ⟨t, ht⟩ := hroInv _ _ hro
    exact ⟨t, ht, realH1Of_encode F d _ x t (by simpa [ht] using hro)⟩
  | none =>
    rw [stepROFn, RandomOracle.answer_of_none _ ro (.hashGroup d x) hro] at hmem
    supp_cases hmem [poprfROSample, sampleUnitElem] with ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl, rfl⟩
    exact ⟨t, rfl, realH1Of_encode F d _ x t (by simp)⟩

/-- Support characterization for `stepROFn` on `.hashInfo d info`. -/
theorem stepROFn_hashInfo_mem (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (ro : POPRFROQuery F → Option POPRFROValue)
    (hroInv : ∀ info v, ro (.hashInfo d info) = some v →
      ∃ m : ZMod (F.order d), v = .scalar m.val)
    (info : List Bool) {v : POPRFROValue} {ro' : POPRFROQuery F → Option POPRFROValue}
    (hmem : (v, ro') ∈ (stepROFn F outBits κ (.hashInfo d info) ro).support) :
    ∃ m : ZMod (F.order d), v = .scalar m.val ∧ realH3Of F d ro' info = some m := by
  classical
  cases hro : ro (.hashInfo d info) with
  | some v₀ =>
    rw [stepROFn, RandomOracle.answer_of_some _ ro (.hashInfo d info) v₀ hro] at hmem
    supp_cases hmem
    obtain ⟨m, hm⟩ := hroInv _ _ hro
    exact ⟨m, hm, realH3Of_scalar F d _ info m (by simpa [hm] using hro)⟩
  | none =>
    rw [stepROFn, RandomOracle.answer_of_none _ ro (.hashInfo d info) hro] at hmem
    supp_cases hmem [poprfROSample] with ⟨_, ⟨m, rfl⟩, rfl, rfl⟩
    exact ⟨m, rfl, realH3Of_scalar F d _ info m (by simp)⟩

/-- Support characterization for `stepROFn` on `.hashChal d ...`. -/
theorem stepROFn_hashChal_mem (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (ro : POPRFROQuery F → Option POPRFROValue)
    (hroInv : ∀ y b a t1 t2 v, ro (.hashChal d y b a t1 t2) = some v →
      ∃ c : ZMod (F.order d), v = .scalar c.val)
    (ck : HChalKey) {v : POPRFROValue} {ro' : POPRFROQuery F → Option POPRFROValue}
    (hmem : (v, ro') ∈
      (stepROFn F outBits κ (.hashChal d ck.tweakedPK ck.evalElem ck.blindedElem ck.t1 ck.t2)
        ro).support) :
    ∃ c : ZMod (F.order d), v = .scalar c.val ∧ realHChalOf F d ro' ck = some c := by
  classical
  cases hro : ro (.hashChal d ck.tweakedPK ck.evalElem ck.blindedElem ck.t1 ck.t2) with
  | some v₀ =>
    rw [stepROFn, RandomOracle.answer_of_some _ ro _ v₀ hro] at hmem
    supp_cases hmem
    obtain ⟨c, hc⟩ := hroInv _ _ _ _ _ _ hro
    exact ⟨c, hc, realHChalOf_scalar F d _ ck c (by simpa [hc] using hro)⟩
  | none =>
    rw [stepROFn, RandomOracle.answer_of_none _ ro _ hro] at hmem
    supp_cases hmem [poprfROSample] with ⟨_, ⟨c, rfl⟩, rfl, rfl⟩
    exact ⟨c, rfl, realHChalOf_scalar F d _ ck c (by simp)⟩

private theorem realToUnified_update_h1 (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F) (hinv : RealUInv F C d k g)
    {h1' : List Bool → Option (ZMod (F.order d))ˣ}
    (hm : h1' ∈ (preH1 F d g.h2Xs (realH1Of F d g.st.2)).support)
    (h3' : List Bool → Option (ZMod (F.order d)))
    {x : List Bool} (hx : h1' x = none) (t : (ZMod (F.order d))ˣ)
    (dec : DecidableEq (List Bool)) :
    { realToUnified F C d k g h1' h3' with h1 := @Function.update _ _ dec h1' x (some t) } =
      realToUnified F C d k g (@Function.update _ _ dec h1' x (some t)) h3' := by
  classical
  have ⟨hkeep, hdom⟩ :=
    @RandomOracle.mem_support_answerList _ _ instDecidableEqList _ g.h2Xs (realH1Of F d g.st.2) _ hm
  have hnoH2 : ∀ info u, needsH1H3 F C d u → g.st.2 (.hashOut x info u) = none := by
    intro info u hneed
    cases hro : g.st.2 (.hashOut x info u) with
    | none => rfl
    | some v =>
      obtain ⟨y, rfl, hdir | ⟨-, t₀, -, ht₀, -⟩ | ⟨-, -, -, hs, -⟩⟩ := hinv.h2_inv x info u v hro
      · have := hdom x ((hinv.directH2_inv x info u y hdir).2 hneed).1; simp [hx] at this
      · have := hkeep x t₀ ht₀; simp [hx] at this
      · cases h0 : realH1Of F d g.st.2 x with
        | none => simp [h0] at hs
        | some t₀ => have := hkeep x t₀ h0; simp [hx] at this
  refine POPRFUnifiedState.ext rfl rfl rfl rfl ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  · cases hp : g.st.1.clientPending with
    | none => simp [realToUnified, hp]
    | some sess =>
      obtain ⟨r, -, t₀, ht₀, -⟩ := hinv.pending_inv sess hp
      have hne : sess.input ≠ x := fun h => by
        subst h; have := hkeep sess.input t₀ ht₀; simp [hx] at this
      simp only [realToUnified, hp, Option.map_some, @Function.update_of_ne _ _ dec _ _ hne]
  · funext ⟨tag, info, x'⟩
    by_cases hxx : x' = x
    · subst hxx
      cases tag with
      | none =>
        by_cases h0 : (0 : Fin 2) ∉ C
        · dsimp only [realToUnified]
          simp only [h0, not_false_eq_true, ↓reduceIte, hx, Option.bind_none,
            @Function.update_self _ _ dec, Option.bind_some]
          cases h3' info with
          | none => rfl
          | some m =>
            simp only [Option.bind_some]
            by_cases hkm : (k + m == 0) = true
            · simp only [hkm, ↓reduceIte]
            · simp only [hkm, Bool.false_eq_true, ↓reduceIte, hnoH2 info _ (Or.inl h0),
                Option.bind_none]
        · simp only [realToUnified, h0, ↓reduceIte]
      | some pk' =>
        by_cases hc : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
        · dsimp only [realToUnified]
          simp only [hc.1, hc.2, not_false_eq_true, and_self, ↓reduceIte, hx,
            @Function.update_self _ _ dec]
          cases decodeDLogWord F d pk' with
          | none => rfl
          | some pk0 =>
            simp only [Option.bind_some, Option.bind_none]
            cases h3' info with
            | none => rfl
            | some m =>
              simp only [Option.bind_some]
              by_cases hpm : (pk0 + m == 0) = true
              · simp only [hpm, ↓reduceIte]
              · have hpm' : pk0 + m ≠ 0 := fun h => hpm (beq_iff_eq.mpr h)
                have hu0 : (pk0 + m)⁻¹ * (t : ZMod (F.order d)) ≠ 0 :=
                  mul_ne_zero (inv_ne_zero hpm') (Units.ne_zero t)
                have hneed : needsH1H3 F C d
                    (F.encode d (((pk0 + m)⁻¹ * (t : ZMod (F.order d))) • F.generator d)) :=
                  Or.inr ⟨hc.1, hc.2, _, decodeDLogWord_encode F d _, hu0⟩
                simp only [hpm, Bool.false_eq_true, ↓reduceIte, hnoH2 info _ hneed,
                  Option.bind_none]
        · simp only [realToUnified, hc, ↓reduceIte]
    · cases tag <;> simp only [realToUnified, @Function.update_of_ne _ _ dec _ _ hxx]

private theorem realToUnified_update_h3 (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F) (hinv : RealUInv F C d k g)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ)
    {h3' : List Bool → Option (ZMod (F.order d))}
    (hm : h3' ∈ (preH3 F d g.h2Infos (realH3Of F d g.st.2)).support)
    {info : List Bool} (hinfo : h3' info = none) (m : ZMod (F.order d))
    (dec : DecidableEq (List Bool)) :
    { realToUnified F C d k g h1' h3' with h3 := @Function.update _ _ dec h3' info (some m) } =
      realToUnified F C d k g h1' (@Function.update _ _ dec h3' info (some m)) := by
  classical
  have ⟨hkeep, hdom⟩ :=
    @RandomOracle.mem_support_answerList _ _ instDecidableEqList _ g.h2Infos
      (realH3Of F d g.st.2) _ hm
  have hnoH2 : ∀ x u, needsH1H3 F C d u → g.st.2 (.hashOut x info u) = none := by
    intro x u hneed
    cases hro : g.st.2 (.hashOut x info u) with
    | none => rfl
    | some v =>
      obtain ⟨y, rfl, hdir | ⟨-, -, m₀, -, hm₀, -⟩ | ⟨-, -, -, -, hs⟩⟩ := hinv.h2_inv x info u v hro
      · have := hdom info ((hinv.directH2_inv x info u y hdir).2 hneed).2; simp [hinfo] at this
      · have := hkeep info m₀ hm₀; simp [hinfo] at this
      · cases h0 : realH3Of F d g.st.2 info with
        | none => simp [h0] at hs
        | some m₀ => have := hkeep info m₀ h0; simp [hinfo] at this
  refine POPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  funext ⟨tag, info', x'⟩
  by_cases hii : info' = info
  · subst hii
    cases tag with
    | none =>
      by_cases h0 : (0 : Fin 2) ∉ C
      · dsimp only [realToUnified]
        simp only [h0, not_false_eq_true, ↓reduceIte]
        cases h1' x' with
        | none => rfl
        | some h1v =>
          simp only [Option.bind_some, hinfo, Option.bind_none, @Function.update_self _ _ dec]
          by_cases hkm : (k + m == 0) = true
          · simp only [hkm, ↓reduceIte]
          · simp only [hkm, Bool.false_eq_true, ↓reduceIte, hnoH2 x' _ (Or.inl h0),
              Option.bind_none]
      · simp only [realToUnified, h0, ↓reduceIte]
    | some pk' =>
      by_cases hc : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · dsimp only [realToUnified]
        simp only [hc.1, hc.2, not_false_eq_true, and_self, ↓reduceIte]
        cases decodeDLogWord F d pk' with
        | none => rfl
        | some pk0 =>
          cases h1' x' with
          | none => rfl
          | some h1v =>
            simp only [Option.bind_some, hinfo, Option.bind_none, @Function.update_self _ _ dec]
            by_cases hpm : (pk0 + m == 0) = true
            · simp only [hpm, ↓reduceIte]
            · have hpm' : pk0 + m ≠ 0 := fun h => hpm (beq_iff_eq.mpr h)
              have hu0 : (pk0 + m)⁻¹ * (h1v : ZMod (F.order d)) ≠ 0 :=
                mul_ne_zero (inv_ne_zero hpm') (Units.ne_zero h1v)
              have hneed : needsH1H3 F C d
                  (F.encode d (((pk0 + m)⁻¹ * (h1v : ZMod (F.order d))) • F.generator d)) :=
                Or.inr ⟨hc.1, hc.2, _, decodeDLogWord_encode F d _, hu0⟩
              simp only [hpm, Bool.false_eq_true, ↓reduceIte, hnoH2 x' _ hneed, Option.bind_none]
      · simp only [realToUnified, hc, ↓reduceIte]
  · cases tag with
    | none =>
      by_cases h0 : (0 : Fin 2) ∉ C
      · dsimp only [realToUnified]
        simp only [h0, not_false_eq_true, ↓reduceIte]
        cases h1' x' with
        | none => rfl
        | some _ => simp only [Option.bind_some, @Function.update_of_ne _ _ dec _ _ hii]
      · simp only [realToUnified, h0, ↓reduceIte]
    | some pk' =>
      by_cases hc : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · dsimp only [realToUnified]
        simp only [hc.1, hc.2, not_false_eq_true, and_self, ↓reduceIte]
        cases decodeDLogWord F d pk' with
        | none => rfl
        | some _ =>
          cases h1' x' with
          | none => rfl
          | some _ => simp only [Option.bind_some, @Function.update_of_ne _ _ dec _ _ hii]
      · simp only [realToUnified, hc, ↓reduceIte]

/-- Any pair `(t, h1')` in the support of `stepH1Fn F d x h1` maps `x` to `some t`. -/
theorem stepH1Fn_support (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (x : List Bool) (h1 : List Bool → Option (ZMod (F.order d))ˣ)
    {t : (ZMod (F.order d))ˣ} {h1' : List Bool → Option (ZMod (F.order d))ˣ}
    (hm : (t, h1') ∈ (stepH1Fn F d x h1).support) :
    h1' x = some t := by
  classical
  cases hx : h1 x with
  | some t₀ =>
    rw [stepH1Fn, RandomOracle.answer_of_some _ h1 x t₀ hx] at hm; supp_cases hm; exact hx
  | none =>
    rw [stepH1Fn, RandomOracle.answer_of_none _ h1 x hx] at hm; supp_cases hm; simp

/-- Any pair `(m, h3')` in the support of `stepH3Fn F d info h3` maps `info` to `some m`. -/
theorem stepH3Fn_support (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (info : List Bool) (h3 : List Bool → Option (ZMod (F.order d)))
    {m : ZMod (F.order d)} {h3' : List Bool → Option (ZMod (F.order d))}
    (hm : (m, h3') ∈ (stepH3Fn F d info h3).support) :
    h3' info = some m := by
  classical
  cases hi : h3 info with
  | some m₀ =>
    rw [stepH3Fn, RandomOracle.answer_of_some _ h3 info m₀ hi] at hm; supp_cases hm; exact hi
  | none =>
    rw [stepH3Fn, RandomOracle.answer_of_none _ h3 info hi] at hm; supp_cases hm; simp

/-- Stepping `stepH1Fn` on `realToUnified` commutes with updating the pre-resolved `h1'` table. -/
theorem stepH1Fn_realToUnified (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F)
    (hinv : RealUInv F C d k g) {h1' : List Bool → Option (ZMod (F.order d))ˣ}
    (hm : h1' ∈ (preH1 F d g.h2Xs (realH1Of F d g.st.2)).support)
    (h3' : List Bool → Option (ZMod (F.order d))) (x : List Bool) {β : Type}
    (cont : (ZMod (F.order d))ˣ → POPRFUnifiedState F d → PMF β) :
    (stepH1Fn F d x (realToUnified F C d k g h1' h3').h1).bind (fun (t, h1'') =>
        cont t { realToUnified F C d k g h1' h3' with h1 := h1'' }) =
      (stepH1Fn F d x h1').bind fun (t, h1'') =>
        cont t (realToUnified F C d k g h1'' h3') := by
  classical
  have hh1 : (realToUnified F C d k g h1' h3').h1 = h1' := rfl
  rw [hh1]
  cases hx : h1' x with
  | some t => simp only [stepH1Fn, RandomOracle.answer_of_some _ h1' x t hx, PMF.pure_bind]; rfl
  | none =>
    simp only [stepH1Fn, RandomOracle.answer_of_none _ h1' x hx, PMF.bind_map, Function.comp_def]
    congr 1; funext t
    rw [realToUnified_update_h1 F C d k g hinv hm h3' hx t _]

/-- Stepping `stepH3Fn` on `realToUnified` commutes with updating the pre-resolved `h3'` table. -/
theorem stepH3Fn_realToUnified (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F)
    (hinv : RealUInv F C d k g) (h1' : List Bool → Option (ZMod (F.order d))ˣ)
    {h3' : List Bool → Option (ZMod (F.order d))}
    (hm : h3' ∈ (preH3 F d g.h2Infos (realH3Of F d g.st.2)).support)
    (info : List Bool) {β : Type}
    (cont : ZMod (F.order d) → POPRFUnifiedState F d → PMF β) :
    (stepH3Fn F d info (realToUnified F C d k g h1' h3').h3).bind (fun (m, h3'') =>
        cont m { realToUnified F C d k g h1' h3' with h3 := h3'' }) =
      (stepH3Fn F d info h3').bind fun (m, h3'') =>
        cont m (realToUnified F C d k g h1' h3'') := by
  classical
  have hh3 : (realToUnified F C d k g h1' h3').h3 = h3' := rfl
  rw [hh3]
  cases hi : h3' info with
  | some m => simp only [stepH3Fn, RandomOracle.answer_of_some _ h3' info m hi, PMF.pure_bind]; rfl
  | none =>
    simp only [stepH3Fn, RandomOracle.answer_of_none _ h3' info hi, PMF.bind_map, Function.comp_def]
    congr 1; funext m
    rw [realToUnified_update_h3 F C d k g hinv h1' hm hi m _]

open Classical in
private theorem realToUnified_table_update_hashOut_ne (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ)
    (h3' : List Bool → Option (ZMod (F.order d))) (x info u : List Bool) (y : ℕ)
    (key' : POPRFTableKey)
    (hnone : (0 : Fin 2) ∉ C → key'.keyTag = none → ∀ t' m',
      h1' key'.input = some t' → h3' key'.info = some m' → k + m' ≠ 0 →
      (POPRFROQuery.hashOut key'.input key'.info
        (F.encode d (((k + m')⁻¹ * (t' : ZMod (F.order d))) • F.generator d)) : POPRFROQuery F) ≠
        .hashOut x info u)
    (hsome : ∀ pk' pk0, (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C → key'.keyTag = some pk' →
      decodeDLogWord F d pk' = some pk0 → ∀ t' m',
      h1' key'.input = some t' → h3' key'.info = some m' → pk0 + m' ≠ 0 →
      (POPRFROQuery.hashOut key'.input key'.info
        (F.encode d (((pk0 + m')⁻¹ * (t' : ZMod (F.order d))) • F.generator d)) : POPRFROQuery F) ≠
        .hashOut x info u) :
    (realToUnified F C d k { g with st := (g.st.1,
        Function.update g.st.2 (.hashOut x info u) (some (.digest y))) } h1' h3').table key' =
      (realToUnified F C d k g h1' h3').table key' := by
  rcases key' with ⟨tag', info', x'⟩
  cases tag' with
  | none =>
    by_cases h0 : (0 : Fin 2) ∉ C
    · dsimp only [realToUnified]
      simp only [h0, not_false_eq_true, ↓reduceIte]
      cases hx' : h1' x' with
      | none => rfl
      | some t' =>
        cases hi' : h3' info' with
        | none => rfl
        | some m' =>
          simp only [Option.bind_some]
          by_cases hkm : (k + m' == 0) = true
          · simp only [hkm, ↓reduceIte]
          · have hkm' : k + m' ≠ 0 := fun h => hkm (beq_iff_eq.mpr h)
            simp only [hkm, Bool.false_eq_true, ↓reduceIte,
              Function.update_of_ne (hnone h0 rfl t' m' hx' hi' hkm')]
    · simp only [realToUnified, h0, ↓reduceIte]
  | some pk' =>
    by_cases hc : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
    · dsimp only [realToUnified]
      simp only [hc.1, hc.2, not_false_eq_true, and_self, ↓reduceIte]
      cases hdec : decodeDLogWord F d pk' with
      | none => rfl
      | some pk0 =>
        cases hx' : h1' x' with
        | none => rfl
        | some t' =>
          cases hi' : h3' info' with
          | none => rfl
          | some m' =>
            simp only [Option.bind_some]
            by_cases hpm : (pk0 + m' == 0) = true
            · simp only [hpm, ↓reduceIte]
            · have hpm' : pk0 + m' ≠ 0 := fun h => hpm (beq_iff_eq.mpr h)
              simp only [hpm, Bool.false_eq_true, ↓reduceIte,
                Function.update_of_ne (hsome pk' pk0 hc rfl hdec t' m' hx' hi' hpm')]
    · simp only [realToUnified, hc, ↓reduceIte]

/-- Updating `ro` at a non-table-matching `.hashOut` query leaves `realToUnified` unchanged. -/
theorem realToUnified_update_ro_hashOut (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ)
    (h3' : List Bool → Option (ZMod (F.order d))) (x info u : List Bool) (y : ℕ)
    (hmiss : ∀ t m, h1' x = some t → h3' info = some m →
      ((0 : Fin 2) ∉ C → k + m ≠ 0 →
        u ≠ F.encode d (((k + m)⁻¹ * (t : ZMod (F.order d))) • F.generator d)) ∧
      ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C → ∀ u0, decodeDLogWord F d u = some u0 → u0 = 0)) :
    realToUnified F C d k { g with st := (g.st.1, open Classical in
        Function.update g.st.2 (.hashOut x info u) (some (.digest y))) } h1' h3' =
      realToUnified F C d k g h1' h3' := by
  classical
  refine POPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl ?_ rfl ?_ ?_ ?_
  · exact realToUnified_h1Other_update_ne F C d k g h1' h3' _ _ fun _ _ _ h => by cases h
  · exact realToUnified_h3Other_update_ne F C d k g h1' h3' _ _ fun _ _ _ h => by cases h
  · exact realHChalOf_update_other F d g.st.2 (.hashOut x info u) (fun _ _ _ _ _ h => by cases h) _
  · exact realToUnified_hChalOther_update_ne F C d k g h1' h3' _ _ fun _ _ _ _ _ _ _ h => by cases h
  · funext key'
    refine realToUnified_table_update_hashOut_ne F C d k g h1' h3' x info u y key'
      (fun h0 _ t' m' hx' hi' hkm' h => by cases h; exact (hmiss t' m' hx' hi').1 h0 hkm' rfl)
      (fun pk' pk0 hc _ _ t' m' hx' hi' hpm' h => by
        cases h
        have hu0 : (pk0 + m')⁻¹ * (t' : ZMod (F.order d)) ≠ 0 :=
          mul_ne_zero (inv_ne_zero hpm') (Units.ne_zero t')
        exact hu0 ((hmiss t' m' hx' hi').2 hc _ (decodeDLogWord_encode F d _)))

/-- Updating `ro` at a table-matching `.hashOut` query updates exactly the corresponding
`POPRFTableKey` entry in `realToUnified`. -/
theorem realToUnified_update_ro_table (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ)
    (h3' : List Bool → Option (ZMod (F.order d))) (x info u : List Bool)
    (t : (ZMod (F.order d))ˣ) (m : ZMod (F.order d))
    (ht : h1' x = some t) (hm : h3' info = some m) (y : ℕ) (tag : Option (List Bool))
    (htag : ((0 : Fin 2) ∉ C ∧ tag = none ∧ k + m ≠ 0 ∧
        u = F.encode d (((k + m)⁻¹ * (t : ZMod (F.order d))) • F.generator d)) ∨
      ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ ∃ u0, decodeDLogWord F d u = some u0 ∧ u0 ≠ 0 ∧
        tag = some (impliedPKTag F d t m u0)))
    (dec : DecidableEq POPRFTableKey) :
    { realToUnified F C d k g h1' h3' with
        table := @Function.update _ _ dec (realToUnified F C d k g h1' h3').table
          { keyTag := tag, info := info, input := x } (some y) } =
      realToUnified F C d k { g with st := (g.st.1, open Classical in
        Function.update g.st.2 (.hashOut x info u) (some (.digest y))) } h1' h3' := by
  classical
  refine POPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl ?_ rfl ?_ ?_ ?_
  · exact (realToUnified_h1Other_update_ne F C d k g h1' h3' _ _ fun _ _ _ h => by cases h).symm
  · exact (realToUnified_h3Other_update_ne F C d k g h1' h3' _ _ fun _ _ _ h => by cases h).symm
  · exact (realHChalOf_update_other F d g.st.2 (.hashOut x info u)
      (fun _ _ _ _ _ h => by cases h) _).symm
  · exact (realToUnified_hChalOther_update_ne F C d k g h1' h3' _ _
      fun _ _ _ _ _ _ _ h => by cases h).symm
  · funext key'
    dsimp only
    by_cases hk : key' = { keyTag := tag, info := info, input := x }
    · subst hk
      rw [@Function.update_self _ _ dec]
      rcases htag with ⟨h0, rfl, hkm, rfl⟩ | ⟨h0, h1, u0, hdec, hu0, rfl⟩
      · have hkm' : (k + m == 0) = false := beq_false_of_ne hkm
        simp only [realToUnified, h0, not_false_eq_true, ↓reduceIte, ht, hm, Option.bind_some,
          hkm', Bool.false_eq_true, Function.update_self]
      · obtain ⟨hpkDec, hpm, heval⟩ := impliedPKTag_roundtrip F d t m u0 hu0
        have hpm' : ((t : ZMod (F.order d)) * u0⁻¹ - m + m == 0) = false := beq_false_of_ne hpm
        have huEq : F.encode d (u0 • F.generator d) = u :=
          (encode_of_decodeDLogWord_eq_some hdec).symm
        simp only [realToUnified, h0, h1, not_false_eq_true, and_self, ↓reduceIte, hpkDec, ht, hm,
          Option.bind_some, hpm', Bool.false_eq_true, heval, huEq, Function.update_self]
    · rw [@Function.update_of_ne _ _ dec _ _ hk]
      refine (realToUnified_table_update_hashOut_ne F C d k g h1' h3' x info u y key'
        (fun h0 htag' _ _ _ _ _ h => by
          cases h
          rcases htag with ⟨_, rfl, -⟩ | ⟨h0', -⟩
          · exact hk (by cases key'; simp_all)
          · exact h0 h0')
        (fun pk' pk0 hc htag' hdec' t' m' hx' hi' hpm' h => by
          cases h
          rcases htag with ⟨h0', -⟩ | ⟨_, _, u0, hdec, hu0, rfl⟩
          · exact h0' hc.1
          · have ht' : t' = t := Option.some.inj (hx'.symm.trans ht)
            have hm' : m' = m := Option.some.inj (hi'.symm.trans hm)
            subst ht'; subst hm'
            have huEq := encode_of_decodeDLogWord_eq_some hdec
            have hpkEq := impliedPKTag_eq_of_eval F d hdec' hpm' hu0 huEq
            exact hk (by cases key'; simp_all))).symm

end Cslib.Crypto.Protocols.UC.POPRF

end
