/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Subtraction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Division
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Fold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition

/-!
# Direct certificates for the existing binary subtraction and division algorithms

The word programs and their arithmetic laws are unchanged. Subtraction reuses the shared charged
schoolbook certificate. Division uses direct bit, pair, append and full-prefix fold primitives,
retaining binary magnitudes throughout, and provides degree-`(2, 1)` certificates from which the
`ComputableInPolyTime` rules follow directly.
-/

public section
namespace Turing.MultiTapeTM

namespace ComputableInDegree

private theorem divModStep_nz :
    ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × Bool =>
        if decide (p.1.1 ≤ p.1.2.2 + p.1.2.2 + if p.2 then (1 : ℕ) else 0) then
          (p.1.2.1 + p.1.2.1 + 1, (p.1.2.2 + p.1.2.2 + if p.2 then 1 else 0) - p.1.1)
        else (p.1.2.1 + p.1.2.1, p.1.2.2 + p.1.2.2 + if p.2 then 1 else 0))
      (encProd (encProd encNat (encProd encNat encNat)) encBool) (encProd encNat encNat) 1 1 := by
  let encS := encProd encNat (encProd encNat encNat)
  let encIn := encProd encS encBool
  have hs : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1) encIn encS 1 1 :=
    .fst encS encBool
  have hb : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1.1) encIn encNat 1 1 :=
    ((fst encNat (encProd encNat encNat)).comp hs).mono
  have hqr : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1.2)
      encIn (encProd encNat encNat) 1 1 :=
    ((snd encNat (encProd encNat encNat)).comp hs).mono
  have hq : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1.2.1) encIn encNat 1 1 :=
    ((fst encNat encNat).comp hqr).mono
  have hr : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1.2.2) encIn encNat 1 1 :=
    ((snd encNat encNat).comp hqr).mono
  have hd : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × Bool => if p.2 then (1 : ℕ) else 0) encIn encNat 1 1 :=
    ((of_finite (encIn := encBool) (encMid := encNat)
      (fun b : Bool => if b then 1 else 0)).comp (snd encS encBool)).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hr' : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1.2.2 + p.1.2.2 + (if p.2 then 1 else 0))
      encIn encNat 1 1 :=
    (natAdd.comp ((natAdd.comp (hr.prod hr)).prod hd)).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hq' : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1.2.1 + p.1.2.1) encIn encNat
      1 1 :=
    (natAdd.comp (hq.prod hq)).mono (d' := 1) (e' := 1) (by omega) (by omega)
  have hle : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × Bool => decide (p.1.1 ≤ p.1.2.2 + p.1.2.2 + if p.2 then 1 else 0))
      encIn encBool 1 1 :=
    (natLe.comp (hb.prod hr')).mono (d' := 1) (e' := 1) (by omega) (by omega)
  have hfit : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × Bool =>
        (p.1.2.1 + p.1.2.1 + 1, (p.1.2.2 + p.1.2.2 + if p.2 then 1 else 0) - p.1.1))
      encIn (encProd encNat encNat) 1 1 :=
    ((natSucc.comp hq').prod
      ((natSub.comp (hr'.prod hb)).mono (d' := 1) (e' := 1) (by omega) (by omega))).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  exact hle.ite_le hfit ((hq'.prod hr').mono (d' := 1) (e' := 1) (by omega) (by omega))
    (by decide) (by decide)

private theorem divModStep :
    ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => BinaryDiv.divModStep p.1.1 p.1.2 p.2)
      (encProd (encProd encNat (encProd encNat encNat)) encBool) (encProd encNat encNat) 1 1 := by
  let encS := encProd encNat (encProd encNat encNat)
  let encIn := encProd encS encBool
  have hs : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1) encIn encS 1 1 :=
    .fst encS encBool
  have hb : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1.1) encIn encNat 1 1 :=
    ((fst encNat (encProd encNat encNat)).comp hs).mono
  have hr : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1.2.2) encIn encNat 1 1 :=
    ((snd encNat encNat).comp ((snd encNat (encProd encNat encNat)).comp hs)).mono
  have hd : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × Bool => if p.2 then (1 : ℕ) else 0) encIn encNat 1 1 :=
    ((of_finite (encIn := encBool) (encMid := encNat)
      (fun b : Bool => if b then 1 else 0)).comp (snd encS encBool)).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hr' : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1.2.2 + p.1.2.2 + (if p.2 then 1 else 0))
      encIn encNat 1 1 :=
    (natAdd.comp ((natAdd.comp (hr.prod hr)).prod hd)).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hz : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => decide (p.1.1 = 0))
      encIn encBool 1 1 :=
    (natIsZero.comp hb).mono (d' := 1) (e' := 1) (by omega) (by omega)
  have hzero : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × Bool => ((0 : ℕ), p.1.2.2 + p.1.2.2 + if p.2 then 1 else 0))
      encIn (encProd encNat encNat) 1 1 :=
    ((const (encIn := encIn) (0 : ℕ)).prod hr').mono (d' := 1) (e' := 1) (by omega) (by omega)
  refine (hz.ite_le hzero divModStep_nz (by decide) (by decide)).of_enc_eq fun p => ?_
  by_cases h0 : p.1.1 = 0 <;> simp [BinaryDiv.divModStep, h0, two_mul]

/-- Quotient and remainder by shift-and-subtract binary long division have degree `(2, 1)`. -/
theorem binary_divMod :
    ComputableInDegree (fun p : ℕ × ℕ => (p.1 / p.2, p.1 % p.2))
      (encProd encNat encNat) (encProd encNat encNat) 2 1 := by
  have hbits : ComputableInDegree Nat.bits encNat encBits 1 1 := .of_eq fun _ => rfl
  have hlist := (bitsReverse.comp (hbits.comp (fst encNat encNat))).mono (d' := 1) (e' := 1)
  have hfold := foldlWith (encP := encNat) (encA := encBool) (encL := encBits)
    (encB := encProd encNat encNat) (par := Prod.snd) (list := fun p : ℕ × ℕ => p.1.bits.reverse)
    (init := fun _ => (0, 0)) (step := BinaryDiv.divModStep)
    (snd encNat encNat) hlist (const (0, 0)) divModStep
    (B := fun p => 3 * (encProd encNat encNat p).length + 1)
    ((DegreeBounded.self.smul 3).add_const 1)
    (fun p i _ => by
      have hlen := BinaryDiv.length_encProd_foldl_divModStep_le p.2 (p.1.bits.reverse.take i)
      have htake : (p.1.bits.reverse.take i).length ≤ (encProd encNat encNat p).length := by
        calc (p.1.bits.reverse.take i).length
            ≤ p.1.bits.reverse.length := List.length_take_le' _ _
          _ = (encNat p.1).length := by simp
          _ ≤ (encProd encNat encNat p).length := length_le_encProd_left encNat encNat p
      omega)
  exact hfold.of_enc_eq fun p => by simp only [BinaryDiv.divMod_eq]

/-- Binary quotient `(a, b) ↦ a / b` has degree `(2, 1)`. -/
theorem binary_div : ComputableInDegree (fun p : ℕ × ℕ => p.1 / p.2)
    (encProd encNat encNat) encNat 2 1 :=
  ((fst encNat encNat).comp binary_divMod).mono (d' := 2) (e' := 1) (by decide) (by decide)

/-- Binary remainder `(a, b) ↦ a % b` has degree `(2, 1)`. -/
theorem binary_mod : ComputableInDegree (fun p : ℕ × ℕ => p.1 % p.2)
    (encProd encNat encNat) encNat 2 1 :=
  ((snd encNat encNat).comp binary_divMod).mono (d' := 2) (e' := 1) (by decide) (by decide)

end ComputableInDegree

namespace ComputableInPolyTime

/-- Truncated binary subtraction. -/
theorem binary_sub : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 - p.2)
    (encProd encNat encNat) encNat :=
  ComputableInDegree.natSub.computableInPolyTime

/-- Quotient and remainder by the original shift-and-subtract binary long division.
The zero-divisor branch is retained; both outputs stay binary. -/
theorem binary_divMod : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 / p.2, p.1 % p.2))
    (encProd encNat encNat) (encProd encNat encNat) :=
  ComputableInDegree.binary_divMod.computableInPolyTime

/-- Binary quotient, with `a / 0 = 0`. This named rule adds no encoding-search alternative. -/
theorem binary_div : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 / p.2)
    (encProd encNat encNat) encNat :=
  ComputableInDegree.binary_div.computableInPolyTime

/-- Binary remainder, with `a % 0 = a`. This named rule adds no encoding-search alternative. -/
theorem binary_mod : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 % p.2)
    (encProd encNat encNat) encNat :=
  ComputableInDegree.binary_mod.computableInPolyTime

end ComputableInPolyTime

end Turing.MultiTapeTM
