/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Mayank Rathee
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.Yao
import CslibFrontier.Crypto.Protocols.MPC.Yao.Family
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Encoding
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.LabelLength
import CslibFrontier.Crypto.Primitives.Garbling.PointPermute
import Cslib.Computability.Circuit.Boolean.Basic

/-! # Yao's protocol: checked instances and boundary tests

Concrete execution and boundary checks for Yao's garbled-circuit protocol, protocol families,
garbling token-length boundaries, and plain-model schedule word encodings. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Yao

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Garbling Cslib.Crypto.Protocols.MPC
  Turing.MultiTapeTM

/-! ### Yao's protocol for one AND gate -/

private def andC : Circuit Boolean.signature (1 + 1) 1 :=
  ⟨Program.empty.gate ⟨Boolean.Op.and, ![Wire.input 0, Wire.input 1]⟩, fun _ => Wire.gate 0⟩

private def toyF (k : Bool) (_ : Slot andC.topology) : Bool × Bool := (k, k)

private def toyKey : Wire (1 + 1) andC.size × Bool → Bool :=
  fun p => p.2 || decide (p.1 = Wire.input 1)

private def toyPerm : Wire (1 + 1) andC.size → Bool := fun w => decide (w = Wire.input 0)

-- The evaluator decodes the garbler's message and its OT labels to `x₀ ∧ x₁`, by computation.
example : ∀ a b : Fin 1 → Bool,
    let G := garbleWith andC Boolean.interpretation toyF id toyKey toyPerm
    yaoDecode (n₀ := 1) (n₁ := 1) toyF id (.ofGarbled G a)
      (fun j => G.encoding (Fin.natAdd 1 j) (b j)) = ![a 0 && b 0] := by
  decide

/-! ### Protocol families and token-length width boundary -/

private def andGate : ValidCircuit :=
  ⟨⟨2, 1, 1, fun _ => 1, fun _ => 2, fun _ => (· && ·)⟩, by decide⟩

private def xorFamily (key t : List Bool) : List Bool :=
  List.zipWith xor (key ++ key) (t ++ t ++ t)

private def andParams : Yao.Params (PointPermute.scheme xorFamily) := ⟨andGate, 1, by decide⟩

private def inputs (a b : Bool) : (i : Fin 2) → Yao.Input andParams i :=
  fun i => Fin.cases (motive := fun i => Yao.Input andParams i) (fun _ => a) (fun _ _ => b) i

-- Correctness on the concrete AND gate for `Yao.protocol` and `Yao.oneSidedProtocol`.
example {n : ℕ} (hn : 0 < n) (a b : Bool)
    {r : ((i : Fin 2) → PartyView (Yao.Input andParams) Yao.Coins (Yao.schedule andParams) i) ×
      (Fin 2 → List Bool)}
    (hr : r ∈ ((Yao.protocol _ n andParams).evalWith (batchOTWorld 1 (List Bool))
      (inputs a b)).support) :
    r.2 = fun _ => [a && b] := by
  rw [Yao.output_of_mem_support rfl (PointPermute.scheme_isValid xorFamily).correct hn andParams
    _ hr]
  cases a <;> cases b <;> decide

example {n : ℕ} (hn : 0 < n) (a b : Bool)
    {r : ((i : Fin 2) →
        PartyView (Yao.Input andParams) Yao.Coins (Yao.oneSidedSchedule andParams) i) ×
      (Fin 2 → List Bool)}
    (hr : r ∈ ((Yao.oneSidedProtocol _ n andParams).evalWith (batchOTWorld 1 (List Bool))
      (inputs a b)).support) :
    r.2 0 = [] ∧ r.2 1 = [a && b] := by
  rw [Yao.oneSided_output_of_mem_support rfl (PointPermute.scheme_isValid xorFamily).correct hn
    andParams _ hr]
  cases a <;> cases b <;> decide

-- Negative width boundary: point-and-permute garbling does not have tokens of `k + 3` bits.
example (family : List Bool → List Bool → List Bool) (k : ℕ) :
    ¬ (PointPermute.scheme family).HasTokenLength k andGate (k + 3) := by
  intro h
  have h₁ : (PointPermute.encInfoWord k andGate.val
      (List.replicate ((PointPermute.scheme family).coins k andGate) false)).length =
        2 * 2 * (k + 3) :=
    h _ ((PointPermute.scheme family).mem_support_eval_garble_iff.mpr
      ⟨_, List.length_replicate, rfl⟩)
  have h₂ : (PointPermute.encInfoWord k andGate.val
      (List.replicate ((PointPermute.scheme family).coins k andGate) false)).length =
        2 * 2 * (k + 2) :=
    PointPermute.length_encInfoWord k andGate.val _
  omega

/-! ### Schedule received words and coin words on small schedules -/

private abbrev pingPong : Schedule 2 noOracleSpec :=
  [.message 0 1 (List Bool), .message 1 0 (List Bool)]

example : Schedule.receivedWords (i := 1) pingPong (encBits, encBits, ())
    (fun _ => [true], fun h => absurd h (by decide), ()) = [[true]] := by
  decide

example : Schedule.receivedWords (i := 0) pingPong (encBits, encBits, ())
    (fun h => absurd h (by decide), fun _ => [false, true], ()) = [[false, true]] := by
  decide

example : Schedule.subCoinsWords (spec₁ := otSpec Unit) (Coins₂ := fun _ _ => List Bool)
    (fun _ _ => encBits) (i := 0) (seqBatchOTSchedule 2 Unit)
    (fun _ _ => [true], fun _ _ => [false], ()) = [[true], [false]] := by
  decide

example : Schedule.encComposedCoins (spec₁ := otSpec Unit) (Coins₂ := fun _ _ => List Bool)
    (Coins₁ := fun _ => List Bool) (sc₁ := seqBatchOTSchedule 2 Unit) (i := 0) encBits
    (fun _ _ => encBits) ([true, true], fun _ _ => [true], fun _ _ => [false], ()) =
      encProd encBits (encList encBits) ([true, true], [[true], [false]]) := by
  decide

example :
    Schedule.receivedWords (i := 1) (pingPong ++ pingPong)
        (Schedule.MessageEncodings.append pingPong (encBits, encBits, ()) (encBits, encBits, ()))
        (Schedule.Received.append (sc₁ := pingPong) (sc₂ := pingPong)
          (fun _ => [true], fun h => absurd h (by decide), ())
          (fun _ => [false], fun h => absurd h (by decide), ())) = [[true], [false]] :=
  (Schedule.receivedWords_append _ _ _ _ _).trans (by decide)

end CslibFrontierTests.Crypto.Yao
