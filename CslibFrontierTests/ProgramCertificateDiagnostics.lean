/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.Signature
import CslibFrontier.Crypto.Computational.IndexedSignature.Seeded
import CslibFrontier.Crypto.Computational.MAC
import CslibFrontierTests.PolyTimePlainDriver

/-! Actual imported verification projections must be indexed by their programs. Unsupported
predicates must not silently register an inert certificate under their last argument. -/

open Turing.MultiTapeTM Cslib Cslib.Crypto Cslib.Probability

private def parameterizedIdentity (_ : ℕ) (word : List Bool) : ProbComp (List Bool) := pure word

private theorem parameterizedIdentity_ppt : IsPPT encBits parameterizedIdentity := by
  change IsPPTOn (encProd encUnary encBits) encBits (fun input => pure input.2)
  exact (ComputableInPolyTime.snd encUnary encBits).isPPTOn

-- The raw parameterized predicate has a different argument layout, but shares the canonical
-- `IsPPTOn` certificate table and retains the actual program head.
run_meta do
  let type := (← Lean.getConstInfo ``parameterizedIdentity_ppt).type
  let parsed := Cslib.Tactic.parseEfficiencyStatement? type
  let some stmt := parsed | throwError "expected IsPPT statement to parse"
  unless stmt.predicate == `Cslib.Probability.IsPPT &&
      stmt.keyPredicate? == some `Cslib.Probability.IsPPTOn &&
      stmt.domain?.isNone && stmt.inputEncoding?.isNone do
    throwError "unexpected parsed IsPPT statement layout"
  let key ← Lean.Meta.forallTelescope type fun _ conclusion =>
    Cslib.Tactic.efficiencyKey conclusion
  unless key.predicate == `Cslib.Probability.IsPPTOn &&
      key.program == ``parameterizedIdentity && !key.encoded do
    throwError "incorrect parameterized PPT key"

-- `IsOraclePPTOn` parses for local-call matching and dispatch, while remaining outside the
-- `program_certificate` table (`keyPredicate? = none`).
private theorem oracleIdentity_ppt :
    IsOraclePPTOn (Operation := Unit) encBits encBits (fun word => pure word) :=
  ComputableInPolyTime.id'.isOraclePPTOn

run_meta do
  let type := (← Lean.getConstInfo ``oracleIdentity_ppt).type
  let some stmt := Cslib.Tactic.parseEfficiencyStatement? type
    | throwError "expected IsOraclePPTOn statement to parse"
  unless stmt.predicate == `Cslib.Probability.IsOraclePPTOn &&
      stmt.keyPredicate?.isNone &&
      stmt.domain?.isSome && stmt.inputEncoding?.isSome do
    throwError "unexpected parsed IsOraclePPTOn statement layout"
  let rejected ← try
    discard <| Cslib.Tactic.efficiencyKey type
    pure false
  catch _ => pure true
  unless rejected do
    throwError "IsOraclePPTOn must not register in program_certificate"

-- `hasKnownCall` detects matching local calls and rejects unrelated ones under named metadata.
run_meta do
  let spec : Cslib.Tactic.KnownCallSpec := {
    predicate := ``ComputableInPolyTime
    compositionRule := ``ComputableInPolyTime.comp
    argumentBinder := `g
    certificateBinder := `hf
  }
  let listBool := Lean.mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``Bool)
  let fnType := Lean.mkForall `x .default listBool listBool
  let bits := Lean.mkConst ``encBits
  let mkPoly (fn : Lean.Expr) :=
    Lean.mkApp5 (Lean.mkConst ``ComputableInPolyTime [0, 0]) listBool listBool fn bits bits
  let revCall (fn : Lean.Expr) : Lean.MetaM Lean.Expr :=
    Lean.Meta.withLocalDeclD `word listBool fun word => do
      let rev := Lean.mkApp2 (Lean.mkConst ``List.reverse [0]) (Lean.mkConst ``Bool) word
      Lean.Meta.mkLambdaFVars #[word] (Lean.mkApp fn rev)
  Lean.Meta.withLocalDeclD `f fnType fun f =>
    Lean.Meta.withLocalDeclD `g fnType fun g =>
      Lean.Meta.withLocalDeclD `hf (mkPoly f) fun _ => do
        let posGoal ← Lean.Meta.mkFreshExprMVar (mkPoly (← revCall f))
        unless ← Cslib.Tactic.hasKnownCall spec posGoal.mvarId! do
          throwError "expected hasKnownCall to match supplied local routine"
        let negGoal ← Lean.Meta.mkFreshExprMVar (mkPoly (← revCall g))
        if ← Cslib.Tactic.hasKnownCall spec negGoal.mvarId! then
          throwError "expected hasKnownCall to reject unrelated local routine"

run_meta do
  for (certificate, program) in
      [(`Cslib.Crypto.SignatureScheme.verify_polyTime, `Cslib.Crypto.SignatureScheme.verify),
       (`Cslib.Crypto.IndexedSignatureScheme.Seeded.signWith_polyTime,
        `Cslib.Crypto.IndexedSignatureScheme.Seeded.signWith),
       (`Cslib.Crypto.IndexedSignatureScheme.Seeded.signBudget_polyTime,
        `Cslib.Crypto.IndexedSignatureScheme.Seeded.signBudget),
       (`Cslib.Crypto.MACScheme.verify_polyTime, `Cslib.Crypto.MACScheme.verify)] do
    let type := (← Lean.getConstInfo certificate).type
    let key ← Lean.Meta.forallTelescope type fun _ conclusion =>
      Cslib.Tactic.efficiencyKey conclusion
    unless key.predicate == `Turing.MultiTapeTM.ComputableInPolyTime &&
        key.program == program && !key.encoded do
      throwError "incorrect imported verification key for {certificate}"
    let entries := (Cslib.Tactic.certificateExt.getState (← Lean.getEnv)).getD key #[]
    unless entries.any (fun entry => entry.1 == certificate) do
      throwError "actual verification certificate absent from its program key: {certificate}"

example (S : SignatureScheme) : ComputableInPolyTime
    (fun p : List Bool × List Bool × List Bool => S.verify p.1 p.2.1 p.2.2)
    (encProd encBits (encProd encBits encBits)) encBool := by polytime

example (M : MACScheme) : ComputableInPolyTime
    (fun p : List Bool × List Bool × List Bool => M.verify p.1 p.2.1 p.2.2)
    (encProd encBits (encProd encBits encBits)) encBool := by polytime

-- This existing irreducible routine and certificate come from another ordinary module import.
-- The eager contract prevents fun_prop alone from hiding an inert named-certificate path.
example (B : Cslib.WordRAM.Basis) (c : ℕ) : ComputableInPolyTime
    (PlainDriverTests.checkedNamedConstant B c c) encUnary (encSilentOption encNat) := by
  fail_if_success fun_prop
  polytime

namespace ProgramCertificateDiagnostics

/-- A non-efficiency proposition used to check attribute rejection. -/
def NotEfficiency (_ : List Bool → List Bool) : Prop := True

theorem wrongPredicate : NotEfficiency List.reverse := True.intro

/--
error: unsupported efficiency predicate `ProgramCertificateDiagnostics.NotEfficiency` for
`program_certificate`; expected TM polynomial time or logarithmic space, or PPT
-/
#guard_msgs (whitespace := lax) in
attribute [program_certificate] wrongPredicate

theorem noProgram : True := True.intro

/--
error: unsupported efficiency predicate `True` for `program_certificate`; expected
TM polynomial time or logarithmic space, or PPT
-/
#guard_msgs (whitespace := lax) in
attribute [program_certificate] noProgram

/-- Helper function used to test eager premise validation on valid efficiency certificates. -/
private def wrapBit (f : List Bool → List Bool) (x : List Bool) : List Bool := f x

private theorem wrapBit_polyTime {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) :
    ComputableInPolyTime (wrapBit f) encBits encBits := hf

/--
error: unknown eager premise `hlist` for `program_certificate` on
`ProgramCertificateDiagnostics.wrapBit_polyTime`; available hypotheses: `hf`
-/
#guard_msgs (whitespace := lax) in
attribute [local program_certificate hlist] wrapBit_polyTime

/--
error: eager premise `f` for `program_certificate` on
`ProgramCertificateDiagnostics.wrapBit_polyTime` is not a hypothesis; available hypotheses: `hf`
-/
#guard_msgs (whitespace := lax) in
attribute [local program_certificate f] wrapBit_polyTime

/--
error: duplicate eager premise `hf` for `program_certificate` on
`ProgramCertificateDiagnostics.wrapBit_polyTime`
-/
#guard_msgs (whitespace := lax) in
attribute [local program_certificate hf hf] wrapBit_polyTime

/-- A nullary efficiency certificate used to check the no-hypothesis error message. -/
private def idBit (x : List Bool) : List Bool := x

private theorem idBit_polyTime : ComputableInPolyTime idBit encBits encBits :=
  ComputableInPolyTime.id'

/--
error: unknown eager premise `hf` for `program_certificate` on
`ProgramCertificateDiagnostics.idBit_polyTime`; available hypotheses: none
-/
#guard_msgs (whitespace := lax) in
attribute [local program_certificate hf] idBit_polyTime

-- Valid eager premise names register cleanly.
attribute [local program_certificate hf] wrapBit_polyTime

end ProgramCertificateDiagnostics
