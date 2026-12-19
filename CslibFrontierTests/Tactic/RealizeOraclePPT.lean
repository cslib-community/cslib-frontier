/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands

/-!
# Tests for `CslibFrontier.Tactic.RealizeOraclePPT`

Behavioral and regression tests for `@[oracle_ppt]` and `realize_oracle_ppt`:
1. Scoped `@[oracle_ppt]` registration, unused-hint rejection, and `#guard_msgs` diagnostic
   checks.
2. Unopened `dec_structure` constructors/projections, irrefutable match flattening, and
   `let`-sharing AST verification.
3. Multi-channel `finite_cases` dispatch with open `OracleComp.interpret`,
   `ProbOracleComp.simulate`, and closed `ProbOracleComp.run`, plus polymorphic `tagEnc`
   instantiation.
4. Bounded oracle loops (`OracleComp.replicate`, `List.mapM`, and `List.foldlM` with automatic
   growth side-obligation discharge).
5. Metavariable and assignment guards (`badOpEncRule` and `tryOracleSumElim`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Tactic.RealizeOraclePPT

open Cslib Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Scoped `@[oracle_ppt]`, unused-hint rejection, and error guards -/

namespace CustomOracleRules

private noncomputable def taggedQuery (n : ℕ) (w : List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  List.take n <$> ProbOracleComp.query ((), true :: w)

@[scoped oracle_ppt]
private theorem isOraclePPT_taggedQuery : IsOraclePPT encBits taggedQuery := by
  realize_oracle_ppt [taggedQuery]

private def padTag (w : List Bool) : List Bool :=
  false :: w

@[scoped oracle_ppt]
private theorem computableInPolyTime_padTag :
    ComputableInPolyTime padTag encBits encBits := by
  realize_oracle_ppt [padTag]

end CustomOracleRules

example :
    IsOraclePPTOn (encProd encUnary encBits) encBits (fun p =>
      CustomOracleRules.taggedQuery p.1 (CustomOracleRules.padTag p.2)) := by
  fail_if_success realize_oracle_ppt
  realize_oracle_ppt [CustomOracleRules.taggedQuery, CustomOracleRules.padTag]

section OpenScopedCustom

open scoped CustomOracleRules

example :
    IsOraclePPTOn (encProd encUnary encBits) encBits (fun p => do
      let a ← CustomOracleRules.taggedQuery p.1 (CustomOracleRules.padTag p.2)
      CustomOracleRules.taggedQuery p.1 a) := by
  realize_oracle_ppt

end OpenScopedCustom

example : IsOraclePPTOn (Operation := Unit) encBits encBits (fun w => pure w) := by
  fail_if_success realize_oracle_ppt [CustomOracleRules.padTag]
  realize_oracle_ppt

/-- error: `@[oracle_ppt]`: `invalidOraclePptTarget` must conclude `IsOraclePPTOn`, `IsOraclePPT`, `IsPPTOn`, `IsPPT`, or `ComputableInPolyTime`, got
  True -/
#guard_msgs in
@[local oracle_ppt]
private theorem invalidOraclePptTarget : True := trivial

/-! ### 2. Unopened `dec_structure` records and `let`-sharing AST check -/

namespace UnopenedRecord

private structure WirePacket where
  active : Bool
  nonce : List Bool
  count : ℕ

private dec_structure encWirePacket decWirePacket : WirePacket where
  active : Decoder.bool,
  nonce : Decoder.bits,
  count : Decoder.unary

end UnopenedRecord

private theorem unopenedRecordSharedCert :
    IsOraclePPTOn (encProd encUnary encBits) (encSilentOption UnopenedRecord.encWirePacket)
      (fun p =>
        let pkt := UnopenedRecord.decWirePacket.decode p.2
        let ⟨flag, nonce, cnt⟩ := pkt
        if flag && pkt.active then do
          let ans ← List.take (p.1 + cnt + pkt.count) <$>
            ProbOracleComp.query ((), nonce ++ pkt.nonce)
          return some { active := true, nonce := ans, count := cnt + 1 }
        else
          return none) := by
  realize_oracle_ppt

private meta def countConstOccurrences (target : Lean.Name) : Lean.Expr → Nat
  | .const n _ => if n == target then 1 else 0
  | .app f a => countConstOccurrences target f + countConstOccurrences target a
  | .lam _ d b _ | .forallE _ d b _ =>
    countConstOccurrences target d + countConstOccurrences target b
  | .letE _ t v b _ =>
    countConstOccurrences target t + countConstOccurrences target v +
      countConstOccurrences target b
  | .mdata _ b | .proj _ _ b => countConstOccurrences target b
  | _ => 0

run_meta do
  let info ← Lean.getConstInfo ``unopenedRecordSharedCert
  let some val := info.value? (allowOpaque := true)
    | throwError "missing unopenedRecordSharedCert proof term"
  if countConstOccurrences ``IsOraclePPTOn.preprocess val == 0 then
    throwError "expected unopenedRecordSharedCert to share via IsOraclePPTOn.preprocess"
  let decCount := countConstOccurrences ``Decoder.computableInPolyTime val
  if decCount != 1 then
    throwError "expected exactly 1 Decoder.computableInPolyTime occurrence, found {decCount}"

/-! ### 3. Multi-channel `finite_cases` and stateless substitution -/

private inductive TwoChannelOp : Type
  | challenge
  | verify
  deriving DecidableEq

private instance : Finite TwoChannelOp :=
  Finite.of_equiv Bool
    { toFun := fun b => if b then .challenge else .verify
      invFun := fun | .challenge => true | .verify => false
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun o => by cases o <;> rfl }

private noncomputable def twoChannelHandler (n : ℕ) (req : TwoChannelOp × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  match req with
  | (.challenge, w) => List.take n <$> ProbOracleComp.query ((), true :: w)
  | (.verify, w) => (w ++ ·) <$> ProbOracleComp.sample (BitString.sampleList n)

private noncomputable def closedTwoChannelHandler (n : ℕ) (req : TwoChannelOp × List Bool) :
    ProbComp (List Bool) :=
  match req with
  | (.challenge, _) => BitString.sampleList n
  | (.verify, w) => pure (false :: w)

example (A : ℕ → FunctionOracleComp TwoChannelOp Bool)
    (hA : IsOraclePPTOn encUnary encBool A) :
    IsOraclePPTOn encUnary encBool (fun n =>
      OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (twoChannelHandler n))
        (A n)) := by
  realize_oracle_ppt [twoChannelHandler]

example (A : ℕ → FunctionOracleComp TwoChannelOp Bool)
    (hA : IsOraclePPTOn encUnary encBool A) :
    IsPPTOn encUnary encBool (fun n => (A n).run (closedTwoChannelHandler n)) := by
  realize_oracle_ppt [closedTwoChannelHandler]

/-! ### 4. Bounded oracle loops (`replicate`, `mapM`, `foldlM`) -/

example :
    IsOraclePPTOn encUnary (encProd (encList encBits) encBits) (fun n => do
      let words ← OracleComp.replicate n (List.take n <$> ProbOracleComp.query ((), []))
      let bits ← OracleComp.replicate n
        ((fun w => !w.isEmpty) <$> List.take n <$> ProbOracleComp.query ((), []))
      return (words, bits)) := by
  realize_oracle_ppt

example :
    IsOraclePPTOn (encProd encUnary (encList encBits)) (encProd (encList encBits) encBool)
      (fun p => do
        let mapped ← p.2.mapM fun q => List.take p.1 <$> ProbOracleComp.query ((), q)
        let folded ← p.2.foldlM
          (fun acc q => do
            let ans ← List.take p.1 <$> ProbOracleComp.query ((), acc :: q)
            return acc ^^ !ans.isEmpty)
          false
        return (mapped, folded)) := by
  realize_oracle_ppt

/-! ### 5. Metavariable and assignment guard regressions -/

example :
    IsOraclePPTOn (Operation := Unit) encBool encBool (fun b =>
      match (if b then TwoChannelOp.challenge else TwoChannelOp.verify) with
      | .challenge => pure true
      | .verify => pure false) := by
  realize_oracle_ppt

private noncomputable def badOpEncProg (b : Bool) : FunctionOracleComp Unit Bool :=
  pure b

section BadOpEncRule

@[local oracle_ppt]
private theorem badOpEncRule (opEncoding : Bool ↪ ℕ) :
    IsOraclePPTOn (Operation := Unit) encBool encBool badOpEncProg := by
  cases opEncoding true <;> exact ComputableInPolyTime.id'.isOraclePPTOn

example : IsOraclePPTOn (Operation := Unit) encBool encBool badOpEncProg := by
  fail_if_success realize_oracle_ppt
  realize_oracle_ppt [badOpEncProg]

end BadOpEncRule

example :
    IsOraclePPTOn (Operation := Unit) encBool encBool (fun b =>
      Sum.elim (fun x => pure x) (fun (_ : ℕ) => pure false) (Sum.inl (β := ℕ) b)) := by
  fail_if_success realize_oracle_ppt
  exact ComputableInPolyTime.id'.isOraclePPTOn

end CslibFrontierTests.Tactic.RealizeOraclePPT
