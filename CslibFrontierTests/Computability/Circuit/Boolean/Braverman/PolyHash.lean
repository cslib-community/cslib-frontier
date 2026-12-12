/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Braverman.PolyHash
import CslibFrontier.Computability.Circuit.FanIn

/-!
# Tests for Braverman polynomial-hash generator

Concrete evaluations, polynomial-time composition checks, and a concrete circuit instantiation of
`polyHashBits_fools` for `CslibFrontier.Computability.Circuit.Boolean.Braverman.PolyHash`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.Braverman.PolyHash

open _root_.Turing.MultiTapeTM Finset
open Cslib Cslib.BitString Cslib.BinaryField Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Braverman

/-- Concrete parameter values and seed slicing on small inputs. -/
example :
    ac0ParamQ 1 2 = 4 ∧
    ac0FieldWidth 2 = 2 ∧
    seedCoeffs 2 2 [true, false, false, true] = [[true, false], [false, true]] := by
  refine ⟨?_, ?_, rfl⟩ <;> decide

/-- Evaluating `1 + X · t` over `GF(4)` via `hornerPolyBits` and `polyHashBits` on `t = 0, 1, 2, 3`
recovers the constant-term bits `[true, true, false, false]`. -/
example :
    hornerPolyBits (fieldTable 2) 2 [[true, false], [false, true]] [false, true] = [false, true] ∧
    polyHashBits (fieldTable 2) 4 2 [[true, false], [false, true]] =
      [true, true, false, false] := by
  decide

/-- Composing the public `ComputableInPolyTime` certificates yields polynomial-time evaluation of
`polyHashBits` with Braverman parameters from `(tab, m, seed)`. -/
example :
    ComputableInPolyTime
      (fun q : (List (List (List Bool)) × ℕ) × List Bool =>
        polyHashBits q.1.1 q.1.2 (ac0FieldWidth q.1.2)
          (seedCoeffs (ac0Independence 1 1 q.1.2) (ac0FieldWidth q.1.2) q.2))
      (encProd (encProd encTable encUnary) encBits) encBits := by
  open ComputableInPolyTime in
  let encIn := encProd (encProd encTable encUnary) encBits
  have htab : ComputableInPolyTime
      (fun q : (List (List (List Bool)) × ℕ) × List Bool => q.1.1) encIn encTable :=
    (fst encTable encUnary).comp (fst (encProd encTable encUnary) encBits)
  have hm : ComputableInPolyTime
      (fun q : (List (List (List Bool)) × ℕ) × List Bool => q.1.2) encIn encUnary :=
    (snd encTable encUnary).comp (fst (encProd encTable encUnary) encBits)
  have hseed : ComputableInPolyTime
      (fun q : (List (List (List Bool)) × ℕ) × List Bool => q.2) encIn encBits :=
    snd (encProd encTable encUnary) encBits
  have hk := (computableInPolyTime_ac0Independence 1 1).comp hm
  have hw := computableInPolyTime_ac0FieldWidth.comp hm
  exact computableInPolyTime_polyHashBits' htab hm hw
    (computableInPolyTime_seedCoeffs' hk hw hseed)

/-- Non-vacuous client check of `polyHashBits_fools` on a 2-input AND circuit of size 1, depth 1,
and fan-in 2. -/
example :
    let k := ac0Independence 1 1 2
    let w := ac0FieldWidth 2
    let c : Circuit Unbounded.signature 2 1 := Circuit.oneGate (Unbounded.Op.and 2) id
    |(#{z : BitString (k * w) |
        c.eval Unbounded.interpretation
          (BitString.ofList 2
            (polyHashBits (fieldTable w) 2 w (seedCoeffs k w (List.ofFn z)))) 0 = true} : ℝ) /
        (2 : ℝ) ^ (k * w) -
      (c.satCount Unbounded.interpretation : ℝ) / (2 : ℝ) ^ 2| ≤ 1 / 12 := by
  intro k w c
  have hsize : c.size ≤ (2 + 1) ^ 1 := by decide
  have hdepth : c.depth ≤ 1 := by decide
  have hfan : c.FanInAtMost ((2 + 1) ^ 1) :=
    (Circuit.fanInAtMost_oneGate (σ := Unbounded.signature) (Unbounded.Op.and 2) id _).2 (by decide)
  exact polyHashBits_fools (d := 1) (Δ := 1) (m := 2) c ⟨hsize, hdepth, hfan⟩

-- Closed end-to-end PRG polynomial-time certificate and concrete output length check.
example :
    (polyHashBits (fieldTable (ac0FieldWidth 2)) 2 (ac0FieldWidth 2)
      (seedCoeffs (ac0Independence 1 1 2) (ac0FieldWidth 2) [])).length = 2 ∧
    ComputableInPolyTime (fun m : ℕ => fieldTable (ac0FieldWidth m)) encUnary encTable ∧
    ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        polyHashBits (fieldTable (ac0FieldWidth p.1)) p.1 (ac0FieldWidth p.1)
          (seedCoeffs (ac0Independence 1 1 p.1) (ac0FieldWidth p.1) p.2))
      (encProd encUnary encBits) encBits :=
  ⟨by simp [length_polyHashBits],
   computableInPolyTime_ac0FieldTable,
   computableInPolyTime_polyHashPRG 1 1⟩

end CslibFrontierTests.Computability.Circuit.Boolean.Braverman.PolyHash
