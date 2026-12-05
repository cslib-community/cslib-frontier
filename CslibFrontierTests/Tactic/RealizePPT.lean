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

/-- `Sum.inl`/`Sum.inr` (`Internal.sumInlComp`/`Internal.sumInrComp`), `ite`, and `unary_to_binary`
on a pair projection inside `realize_ppt`. -/
example :
    ComputableInPolyTime
      (fun x : (List Bool × ℕ) × Bool =>
        if x.2 then Sum.inl (x.1.2, x.1.1) else Sum.inr ())
      (encProd (encProd encBits encUnary) encBool)
      (encSum (encProd encNat encBits) encUnit) := by
  realize_ppt

/-- Sample structure with `enc_structure` for testing `@[fun_prop]` record construction inside
`realize_ppt`. -/
private structure MiniState where
  flag : Bool
  buf : List Bool

private enc_structure encMiniState : MiniState where
  flag : encBool,
  buf : encBits

example :
    IsPPTOn (encProd encUnary encMiniState) encMiniState
      (fun x => do
        let r ← BitString.sampleList x.1
        pure { flag := !x.2.flag, buf := r ++ x.2.buf }) := by
  realize_ppt

/-- Reducible alias for `IsOraclePPTOn`, `ProbOracleComp.sample`, and lowered `queryNet` calls
via `WordPort.isOraclePPTOn_netCall`. -/
private abbrev OracleAlias {α β : Type} (eIn : α ↪ List Bool) (eOut : β ↪ List Bool)
    (f : α → WordOracleComp Unit β) : Prop :=
  IsOraclePPTOn eIn eOut f

example :
    OracleAlias (encProd encUnary encBool) encBits
      (fun x =>
        if x.2 then ProbOracleComp.sample (BitString.sampleList x.1)
        else
          ProbOracleComp.lowerWith
            (Cslib.Crypto.Protocols.UC.WordInterface.net
              (Cslib.Crypto.Protocols.UC.WordPort.ofDecoder Decoder.bits Decoder.bits))
            x.1 (Cslib.Crypto.Protocols.UC.queryNet [])) := by
  realize_ppt

/-- Nested `Sum` and `Option` oracle branching inside `realize_ppt`. -/
example :
    IsOraclePPTOn (encProd encUnary (encSum (encSilentOption encBits) encBool)) encBits
      (fun x =>
        match x.2 with
        | .inl opt =>
          match opt with
          | none => ProbOracleComp.sample (BitString.sampleList x.1)
          | some q =>
            ProbOracleComp.lowerWith
              (Cslib.Crypto.Protocols.UC.WordInterface.net
                (Cslib.Crypto.Protocols.UC.WordPort.ofDecoder Decoder.bits Decoder.bits))
              x.1 (Cslib.Crypto.Protocols.UC.queryNet q)
        | .inr b =>
          if b then ProbOracleComp.sample (BitString.sampleList x.1) else pure []) := by
  realize_ppt

/-- Constructor-applied inductive matcher exposed by unfolding a `[hint]` reduces before solving
(regression test for `ACTMQPolyTime.lean:1129`). -/
private inductive ReqTag : Type
  | issue (b : Bool)
  | spend (w : List Bool)

private def acceptReqTag (S : Bool) (r : ReqTag) : Bool :=
  match r with
  | .issue b => S && b
  | .spend w => !w.isEmpty && S

example :
    ComputableInPolyTime (fun p : Bool × List Bool => acceptReqTag p.1 (.spend p.2))
      (encProd encBool encBits) encBool := by
  realize_ppt [acceptReqTag]

end CslibFrontierTests.Tactic.RealizePPT
