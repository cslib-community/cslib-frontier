/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Crypto.Protocols.UC.PortCodec

/-!
# Tests for `CslibFrontier.Tactic.RealizePPT`

Exercises syntax-directed `realize_ppt` certificate lowering: product-match flattening, `Option`
match elimination, `bitsToList` zip, bottom-up finite-domain subterm factoring, `encoding_comp`,
`Decoder.decode`, binary `<`, `ComputableInPolyTime.decide_and`, `IsPPTOn` with
`BitString.sampleList`, `IsOraclePPT` with capped `List.take` queries and conditional pure
branches, and `[hints]` unfolding with unused-hint rejection.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Tactic.RealizePPT

open Cslib Cslib.Probability Turing.MultiTapeTM

/-- Product match flattening, `Option` match elimination, `bitsToList` zip, and bottom-up finite
subterm factoring in one `realize_ppt` call. -/
example :
    ComputableInPolyTime
      (fun x : List Bool × Option (Bool × List Bool) =>
        match x.2 with
        | none => none
        | some (b, ws) =>
          if (x.1.zip ws).all (fun (c, d) => (c ^^ d) == b) then some b else none)
      (encProd encBits (encSilentOption (encProd encBool encBits))) (encSilentOption encBool) := by
  realize_ppt

/-- `encoding_comp` coercion into `encBits`, `Decoder.decode`, binary `<`, and
`ComputableInPolyTime.decide_and`. -/
example (D : Decoder (encProd encNat encBits)) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool =>
        let (k, w) := D.decode x.2
        if decide (k < x.1 ∧ 0 < x.1) then encProd encNat encBits (k + x.1, w) else [])
      (encProd encNat encBits) encBits := by
  realize_ppt

/-- Closed `IsPPTOn` with `BitString.sampleList`, product destructuring, and pure return. -/
example {α : Type} (encA : α ↪ List Bool) (f : ℕ → α → ProbComp (Bool × α))
    (hf : IsPPTOn (encProd encUnary encA) (encProd encBool encA) (fun p => f p.1 p.2)) :
    IsPPTOn (encProd encUnary encA) (encProd encBool (encProd encBits encA))
      (fun p => do
        let (b, a') ← f p.1 p.2
        let r ← BitString.sampleList p.1
        return (!b, r, a')) := by
  realize_ppt

/-- Strict `IsOraclePPT` with `List.take` capped query, `Decoder`, and conditional pure branch. -/
example (lim : ℕ → ℕ → ℕ)
    (hlim : ComputableInPolyTime (fun p : ℕ × ℕ => lim p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPT encBits (fun n w =>
      let (u, v) := (Decoder.pair Decoder.bits Decoder.bits).decode w
      if u.length == v.length then
        do
          let r ← List.take (lim n u.length) <$>
            ProbOracleComp.query ((), encProd encBits encBits (u, v))
          return encProd encBits encBits (u, r)
      else
        pure []) := by
  realize_ppt

/-- Helper definition for checking `[hints]` unfolding and unused-hint rejection. -/
private def pairLengthSum (p : List Bool × List Bool) : ℕ :=
  p.1.length + p.2.length

/-- Unfolding `[hints]` works and a hint absent from the goal fails loudly. -/
example : ComputableInPolyTime pairLengthSum (encProd encBits encBits) encUnary := by
  realize_ppt [pairLengthSum]

example : ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary := by
  fail_if_success realize_ppt [pairLengthSum]
  realize_ppt

/-- `Sum` match lowering (nested sums, `Unit`, tuple payloads), `Option.isNone`/`Option.all`/
`Option.filter`, `Bool.or`, `decide (¬ _)`, `decide (_ ∈ _)`, and computed `let` sharing. -/
example :
    ComputableInPolyTime
      (fun x : (List Bool ⊕ (Unit ⊕ Bool)) × (Option Bool × List Bool) =>
        let tag := x.2.1.isNone || x.2.1.all (fun b => b)
        let filt := x.2.1.filter (fun b => b == tag)
        match x.1 with
        | .inl w =>
          if decide (¬ (tag ∈ w)) then Sum.inl (filt.isSome, w) else Sum.inr ()
        | .inr (.inl ()) => Sum.inr ()
        | .inr (.inr b) => Sum.inl (b, x.2.2))
      (encProd (encSum encBits (encSum encUnit encBool))
        (encProd (encSilentOption encBool) encBits))
      (encSum (encProd encBool encBits) encUnit) := by
  realize_ppt

/-- Binary `HMod`/`HDiv` and `unary_to_binary` coercion inside `realize_ppt`. -/
example :
    ComputableInPolyTime (fun x : ℕ × ℕ => (x.2 % (x.1 + 1), x.2 / (x.1 + 1)))
      (encProd encUnary encNat) (encProd encNat encNat) := by
  realize_ppt

/-- Sample structure with `enc_structure` for testing `@[fun_prop]` record construction and updates
inside `IsPPTOn` with `ite`, `Option`, and `Sum` branching. -/
private structure MiniState where
  flag : Bool
  buf : List Bool

private enc_structure encMiniState : MiniState where
  flag : encBool,
  buf : encBits

example :
    IsPPTOn
      (encProd encUnary (encProd encMiniState (encSum (encSilentOption encBits) encBool)))
      encMiniState
      (fun x =>
        match x.2.2 with
        | .inl opt =>
          match opt with
          | none => pure { x.2.1 with flag := !x.2.1.flag }
          | some w => do
              let r ← BitString.sampleList x.1
              pure { flag := true, buf := r ++ w }
        | .inr b =>
          if b then do
            let r ← BitString.sampleList x.1
            pure { x.2.1 with buf := r }
          else
            pure x.2.1) := by
  realize_ppt

/-- Reducible alias for `IsOraclePPTOn`, `ProbOracleComp.sample`, `Option`/`Sum` oracle branching,
and lowered `queryNet` calls via `WordPort.isOraclePPTOn_netCall`. -/
private abbrev OracleAlias {α β : Type} (eIn : α ↪ List Bool) (eOut : β ↪ List Bool)
    (f : α → WordOracleComp Unit β) : Prop :=
  IsOraclePPTOn eIn eOut f

example :
    OracleAlias (encProd encUnary (encSum (encSilentOption encBits) encBool)) encBits
      (fun x =>
        let port := Cslib.Crypto.Protocols.UC.WordPort.ofDecoder Decoder.bits Decoder.bits
        match x.2 with
        | .inl opt =>
          match opt with
          | none => ProbOracleComp.sample (BitString.sampleList x.1)
          | some q =>
            ProbOracleComp.lowerWith (Cslib.Crypto.Protocols.UC.WordInterface.net port) x.1
              (Cslib.Crypto.Protocols.UC.queryNet q)
        | .inr b =>
          if b then ProbOracleComp.sample (BitString.sampleList x.1) else pure []) := by
  realize_ppt

/-- Reused nontrivial computed `let` binding for verifying proof-term sharing. -/
private theorem sharedLetCert :
    ComputableInPolyTime
      (fun x : Option Bool × List Bool =>
        let tag := x.1.isNone || x.2.contains true
        (tag, !tag, x.2.contains tag))
      (encProd (encSilentOption encBool) encBits)
      (encProd encBool (encProd encBool encBool)) := by
  realize_ppt

/-- Recursively count raw AST occurrences of constant `target` without DAG deduplication. -/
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

-- Verify `sharedLetCert` certifies the reused `tag` binding once via `ComputableInPolyTime.comp'`
-- rather than expanding `tag` into all three uses and certifying `optionElimWithInput` three times.
run_meta do
  let info ← Lean.getConstInfo ``sharedLetCert
  let some val := info.value? (allowOpaque := true)
    | throwError "missing sharedLetCert proof term"
  let compCount := countConstOccurrences ``ComputableInPolyTime.comp' val
  let elimCount := countConstOccurrences ``ComputableInPolyTime.optionElimWithInput val
  if compCount == 0 then
    throwError "expected sharedLetCert to share the bound expression via ComputableInPolyTime.comp'"
  if elimCount != 1 then
    throwError
      "expected exactly 1 ComputableInPolyTime.optionElimWithInput occurrence, found {elimCount}"

/-- Single-use nontrivial `let` binding should zeta-substitute without creating an extra
`tryLetStep` sharing wrapper (`comp'`/`prod` counts match the un-bound expression). -/
private theorem singleUseLetCert :
    ComputableInPolyTime
      (fun x : Option Bool × List Bool =>
        let tag := x.1.isNone || x.2.contains true
        !tag)
      (encProd (encSilentOption encBool) encBits) encBool := by
  realize_ppt

private theorem singleUseDirectCert :
    ComputableInPolyTime
      (fun x : Option Bool × List Bool => !(x.1.isNone || x.2.contains true))
      (encProd (encSilentOption encBool) encBits) encBool := by
  realize_ppt

run_meta do
  let some letVal := (← Lean.getConstInfo ``singleUseLetCert).value? (allowOpaque := true)
    | throwError "missing singleUseLetCert proof term"
  let some dirVal := (← Lean.getConstInfo ``singleUseDirectCert).value? (allowOpaque := true)
    | throwError "missing singleUseDirectCert proof term"
  let compLet := countConstOccurrences ``ComputableInPolyTime.comp' letVal
  let compDir := countConstOccurrences ``ComputableInPolyTime.comp' dirVal
  let prodLet := countConstOccurrences ``ComputableInPolyTime.prod letVal
  let prodDir := countConstOccurrences ``ComputableInPolyTime.prod dirVal
  if compLet != compDir || prodLet != prodDir then
    throwError "singleUseLetCert mismatch: comp'=({compLet},{compDir}), prod=({prodLet},{prodDir})"

/-- Constructor-applied inductive matcher exposed by unfolding a `[hint]` reduces before solving
while preserving `let` sharing (regression test for `ACTMQPolyTime.lean:1129`). -/
private inductive ReqTag : Type
  | issue (b : Bool)
  | spend (w : List Bool)

private def acceptReqTag (S : Bool) (r : ReqTag) : Bool :=
  match r with
  | .issue b => S && b
  | .spend w =>
    let nonEmpty := !w.isEmpty
    nonEmpty && (S || nonEmpty)

example :
    ComputableInPolyTime (fun p : Bool × List Bool => acceptReqTag p.1 (.spend p.2))
      (encProd encBool encBits) encBool := by
  realize_ppt [acceptReqTag]

/-- `Option.getD`, `Sum.getLeft?`/`Sum.getRight?` (via `@[fun_prop]` head dispatch), and
`Sum.isLeft`/`Sum.isRight` (via `sum_match_to_elim`) inside `realize_ppt`. -/
example :
    ComputableInPolyTime
      (fun s : List Bool ⊕ Bool =>
        ((s.getLeft?.getD [], s.getRight?.getD false), s.isLeft || s.isRight))
      (encSum encBits encBool) (encProd (encProd encBits encBool) encBool) := by
  realize_ppt

end CslibFrontierTests.Tactic.RealizePPT
