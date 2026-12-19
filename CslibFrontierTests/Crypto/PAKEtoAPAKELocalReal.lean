/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalBridges
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealEager
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalRealMid

set_option linter.privateModule false

/-!
# Concrete regression and external-`module` witnesses for local-RO `PAKE-to-aPAKE` (`G₀` / `G₁`)

Exercises the public API of the `APAKEState.freshPartnerOutcome` bugfix and the local-RO
simulator, `runWith` lowering, static-corruption bridges, and `G₀`/`G₁` real-side hybrid from an
external `module` without `import all`:
1. Regression witness for the `APAKEState.freshPartnerOutcome` aborted-partner fix (fresh server
   partner with an already-aborted matching client yields `none` to sample a fresh key rather than
   propagating `.abort`, while completed-key reuse and password-mismatch abort remain intact).
2. Concrete contrast between `fapakeStaticOnInput` and `fapakeOnInput` on `.compromiseFile`.
3. Exposed evaluation of `findHashPreimage`, `corruptBothRep`, `realLocalToFn`, and `midToRealFn`
   on concrete states from an external `module`.
4. Concrete `0`-error evaluation of `closeTo_g0_g1` on a concrete trivial environment at `κ = 128`.
-/

section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKELocalRealTests

open Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
open scoped NNReal

/-! ### 1. `APAKEState.freshPartnerOutcome` aborted-partner regression witnesses -/

/-- Regression witness for the `APAKEState.freshPartnerOutcome` fix: when honest client `(1, sid)`
is `fresh` with matching `(uid, pw)` and was already aborted (`outcome = some .abort`), honest
server `(0, sid)` receives `none` (sample a fresh independent key) rather than `some .abort`. -/
example :
    let uid : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[false]⟩
    let pw : List Bool := [true, false]
    let srvRec : APAKESessionRecord (List Bool) := { uid := uid, password := none }
    let clRec : APAKESessionRecord (List Bool) :=
      { uid := uid, password := some pw, status := .fresh, outcome := some .abort }
    let st : APAKEState (List Bool) :=
      { secParam := 128
        serverCorrupt := false
        clientCorrupt := false
        files := [(uid, { password := pw, compromised := false })]
        sessions := [({ party := 0, sid := sid }, srvRec), ({ party := 1, sid := sid }, clRec)] }
    st.freshPartnerOutcome 0 sid srvRec = none := by
  have hne : ({ party := 1, sid := ⟨[false]⟩ } : PAKESessionKey) ≠
      { party := 0, sid := ⟨[false]⟩ } := fun h => by
    have := congrArg PAKESessionKey.party h
    contradiction
  simp [APAKEState.freshPartnerOutcome, APAKEState.isCorrupt, APAKEState.getRecord,
    APAKEState.sessionPassword, APAKEState.getFile, partner, List.lookup_cons,
    beq_eq_false_iff_ne.mpr hne]

/-- Matching honest `fresh` partner with a delivered key still reuses that key verbatim. -/
example :
    let uid : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[false]⟩
    let pw : List Bool := [true, false]
    let k : List Bool := [true, true, false]
    let srvRec : APAKESessionRecord (List Bool) := { uid := uid, password := none }
    let clRec : APAKESessionRecord (List Bool) :=
      { uid := uid, password := some pw, status := .fresh, outcome := some (.key k) }
    let st : APAKEState (List Bool) :=
      { secParam := 128
        serverCorrupt := false
        clientCorrupt := false
        files := [(uid, { password := pw, compromised := false })]
        sessions := [({ party := 0, sid := sid }, srvRec), ({ party := 1, sid := sid }, clRec)] }
    st.freshPartnerOutcome 0 sid srvRec = some (.key k) := by
  have hne : ({ party := 1, sid := ⟨[false]⟩ } : PAKESessionKey) ≠
      { party := 0, sid := ⟨[false]⟩ } := fun h => by
    have := congrArg PAKESessionKey.party h
    contradiction
  simp [APAKEState.freshPartnerOutcome, APAKEState.isCorrupt, APAKEState.getRecord,
    APAKEState.sessionPassword, APAKEState.getFile, partner, List.lookup_cons,
    beq_eq_false_iff_ne.mpr hne]

/-- Mismatched-password partner still yields `some .abort`. -/
example :
    let uid : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[false]⟩
    let srvRec : APAKESessionRecord (List Bool) := { uid := uid, password := none }
    let clRec : APAKESessionRecord (List Bool) :=
      { uid := uid, password := some [false], status := .fresh, outcome := none }
    let st : APAKEState (List Bool) :=
      { secParam := 128
        serverCorrupt := false
        clientCorrupt := false
        files := [(uid, { password := [true], compromised := false })]
        sessions := [({ party := 0, sid := sid }, srvRec), ({ party := 1, sid := sid }, clRec)] }
    st.freshPartnerOutcome 0 sid srvRec = some .abort := by
  have hne : ({ party := 1, sid := ⟨[false]⟩ } : PAKESessionKey) ≠
      { party := 0, sid := ⟨[false]⟩ } := fun h => by
    have := congrArg PAKESessionKey.party h
    contradiction
  simp [APAKEState.freshPartnerOutcome, APAKEState.isCorrupt, APAKEState.getRecord,
    APAKEState.sessionPassword, APAKEState.getFile, partner, List.lookup_cons,
    beq_eq_false_iff_ne.mpr hne]

/-! ### 2. `fapakeStaticOnInput` vs. `fapakeOnInput` concrete contrast -/

/-- `fapakeStaticOnInput` ignores `compromiseFile` on honest server `0`, whereas `fapakeOnInput`
flips the file's `compromised` bit to `true`. -/
example :
    let uid : APAKEUserId := ⟨[true]⟩
    let st : APAKEState (List Bool) :=
      { secParam := 128
        serverCorrupt := false
        clientCorrupt := false
        files := [(uid, { password := [false, true], compromised := false })] }
    fapakeStaticOnInput 0 (.compromiseFile uid) st = (none, st) ∧
      (fapakeOnInput 0 (.compromiseFile uid) st).2.getFile uid =
        some { password := [false, true], compromised := true } := by
  refine ⟨rfl, ?_⟩
  simp [fapakeOnInput, APAKEState.isCorrupt, APAKEState.getFile, APAKEState.setFile,
    Cslib.ForMathlib.List.lookup_upsertAssoc]

/-! ### 3. External-`module` `@[expose]` evaluation checks -/

/-- `findHashPreimage` extracts the matching password from a concrete RO cache without
`import all`. -/
example :
    let q : PAKEtoAPAKEHashQuery := { uid := ⟨[true]⟩, salt := [false], pw := [true, true] }
    findHashPreimage ⟨[true]⟩ [false] [false, false] [(q, [false, false])] =
      some [true, true] := by
  simp [findHashPreimage]

/-- `corruptBothRep`, `realLocalToFn`, and `midToRealFn` reduce cleanly on concrete states from an
external `module`. -/
example :
    let q : PAKEtoAPAKEHashQuery := { uid := ⟨[true]⟩, salt := [false], pw := [] }
    let st : RealLocalState := { realLocalInit 128 {0, 1} with ro := [(q, [true])] }
    (corruptBothRep 128 st).1.roCache = [(q, [true])] ∧
      (realLocalToFn st).ro q = some [true] ∧
      (midToRealFn ∅ midInit).ro q = none := by
  refine ⟨rfl, ?_, rfl⟩
  simp [realLocalToFn, RandomOracle.ofList]

/-! ### 4. Concrete `G₀` / `G₁` non-vacuity check -/

/-- On a concrete constant-output environment (`pure true`) at `κ = 128`, `G₀` and `G₁` are
`CloseTo` with error `0` (`closeTo_g0_g1` instantiated concretely from an external `module`). -/
example :
    let Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) :=
      fun _ _ => pure true
    CloseTo
      ((ProbOracleComp.runWith (midStep true (fun _ => 128) (fun _ => 128) (fun _ => 128)
          (fun _ => 128) 128 ∅) (Z 128 []) midInit).map Prod.fst)
      ((ProbOracleComp.runWith (midStep false (fun _ => 128) (fun _ => 128) (fun _ => 128)
          (fun _ => 128) 128 ∅) (Z 128 []) midInit).map Prod.fst)
      0 := by
  intro Z
  have h := closeTo_g0_g1 (fun _ => 128) (fun _ => 128) (fun _ => 128) (fun _ => 128) ∅ Z 128 []
  simpa only [Z, ProbOracleComp.runWith_pure, PMF.toOuterMeasure_pure_apply,
    Set.mem_ofPred_eq, midInit, Bool.false_eq_true, ↓reduceIte]
    using h

/-! ### 5. External-`module` `LocalIdealEager` (`EagerIdealState` / Hop 1) witnesses -/

/-- `eagerIdealInit`, `applyAbort`, `applyTestPwd`, and `applyImpersonate` reduce cleanly on
concrete states from an external `module` without `import all`. -/
example :
    let uid : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[false]⟩
    let pw : List Bool := [true, false]
    let e0 : EagerIdealState := eagerIdealInit
    let e1 : EagerIdealState :=
      { e0 with
        files := Function.update e0.files uid (some (pw, { salt := [false], rw := [true] }))
        fSessions := Function.update e0.fSessions { party := 1, sid := sid }
          (some { uid := uid, password := some pw }) }
    e0.pakeViewOf { party := 0, sid := sid } = { status := .fresh, completed := false } ∧
      (e1.applyTestPwd sid 1 pw).1 = true ∧
      (e1.applyImpersonate {0} sid uid).1 = true ∧
      (e1.applyAbort sid 1).fSessions { party := 1, sid := sid } =
        some { uid := uid, password := some pw, outcome := some .abort } := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [EagerIdealState.applyTestPwd, EagerIdealState.sessionPassword]
  · simp [EagerIdealState.applyImpersonate]
  · simp [EagerIdealState.applyAbort]

/-- Concrete 1-query `.storePwdFile` non-vacuity check: `idealLocalStep false` and
`idealEagerStep` agree via `eval_idealLocal_eq_idealEager` and both output `PMF.pure true` at
`κ = 128` from an external `module`. -/
example :
    let Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) :=
      fun _ _ => do
        let r : Option (APAKEOutput (List Bool)) ←
          ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
            (.inl (0, .storePwdFile ⟨[true]⟩ [false]))
        pure r.isNone
    (ProbOracleComp.runWith (idealLocalStep false (fun _ => 128) (fun _ => 128) (fun _ => 128)
        (fun _ => 128) 128 ∅) (Z 128 []) (idealLocalInit 128 ∅)).map Prod.fst = PMF.pure true ∧
      (ProbOracleComp.runWith (idealEagerStep (fun _ => 128) (fun _ => 128) (fun _ => 128)
        (fun _ => 128) 128 ∅) (Z 128 []) eagerIdealInit).map Prod.fst = PMF.pure true := by
  intro Z
  have hEq := eval_idealLocal_eq_idealEager (fun _ => 128) (fun _ => 128) (fun _ => 128)
    (fun _ => 128) ∅ Z 128 []
  have hLoc : (ProbOracleComp.runWith (idealLocalStep false (fun _ => 128) (fun _ => 128)
      (fun _ => 128) (fun _ => 128) 128 ∅) (Z 128 []) (idealLocalInit 128 ∅)).map Prod.fst =
      PMF.pure true := by
    simp [Z, ProbOracleComp.runWith_query, idealLocalStep, fapakeStaticOnInput, fapakeOnInput,
      APAKEState.isCorrupt, APAKEState.getFile, idealLocalInit]
  exact ⟨hLoc, hEq.symm.trans hLoc⟩

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKELocalRealTests

end
