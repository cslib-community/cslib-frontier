/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.Compile
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.WordRAM.Turing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Multi-tape Turing-machine polynomial time from `CostedIR`

Bridges compiled `CostedIR.Expr` Word-RAM programs
(`CslibFrontier.Computability.CostedIR.WordRAM.Compile`) directly to
`Turing.MultiTapeTM.ComputableInPolyTime` through the library's polynomial-time
Word-RAM-to-Turing simulation (`CslibFrontier.Computability.WordRAM.Turing`).

Every expression `e : Expr O [.nat] .nat`, `e : Expr O [.list .nat] .nat`, or
`e : Expr O [.list .nat] .bool` whose dynamic cost `e.costAt OI` is polynomially bounded in the
encoded input length — including expressions with unclamped list traversals and runtime-bounded
`whileB` loops — compiles to a flat deterministic width-blind `WordRAM.Program .standard` and
therefore yields a verified polynomial-time multi-tape Turing machine computing `e.eval OI`.

## Main results

- `compileNatProgram_turingComputableInPolyTime`: `Expr O [.nat] .nat` with polynomially bounded
  `e.costAt OI` gives `Turing.MultiTapeTM.ComputableInPolyTime` on binary naturals
  (`encNat → encNat`).
- `compileListProgram_turingComputableInPolyTime_of_encode`: arbitrary input type `α` with a
  polynomial-time word encoder `encode : α → List ℕ` and polynomially bounded `e.costAt OI` on
  encoded inputs gives `ComputableInPolyTime` on `encIn`.
- `compileListProgram_turingComputableInPolyTime`: `Expr O [.list .nat] .nat` with polynomially
  bounded `e.costAt OI` gives `ComputableInPolyTime` on framed binary word lists
  (`encList encNat → encNat`).
- `compileListProgram_turingDecider_polyTime`: `Expr O [.list .nat] .bool` with polynomially
  bounded `e.costAt OI` gives `ComputableInPolyTime` into `encBool`.
- `compileBitListProgram_turingComputableInPolyTime`: `Expr O [.list .nat] .nat` with polynomially
  bounded `e.costAt OI` on raw bitstrings gives `ComputableInPolyTime` (`encBits → encNat`).
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib
open Turing.MultiTapeTM

section Helpers

private theorem bitLength_le_length_encNat_add_one (n : ℕ) :
    RAM.bitLength n ≤ (encNat n).length + 1 := by
  rw [RAM.bitLength_eq_max_size, encNat_apply, Nat.size_eq_bits_len]
  omega

private theorem listInputBitWidth_le_length_encList_add_one (xs : List ℕ) :
    listInputBitWidth xs ≤ (encList encNat xs).length + 1 := by
  have hfold :
      xs.foldr (fun x m => max (RAM.bitLength x) m) 1 ≤ (encList encNat xs).length + 1 := by
    induction xs with
    | nil => simp
    | cons a tl ih =>
      have ha : RAM.bitLength a ≤ (encList encNat (a :: tl)).length + 1 := by
        have hmem : (encNat a).length ≤ ((a :: tl).map fun x => (encNat x).length).sum := by simp
        have hsum := sum_length_le_length_encList encNat (a :: tl)
        have hb := bitLength_le_length_encNat_add_one a
        omega
      have htl : (encList encNat tl).length ≤ (encList encNat (a :: tl)).length := by
        simp [Turing.MultiTapeTM.length_encList]
      exact max_le ha (ih.trans (by omega))
  have hlen : RAM.bitLength xs.length ≤ (encList encNat xs).length + 1 := by
    have h1 := RAM.bitLength_eq_max_size xs.length
    have h2 := Nat.size_le_self xs.length
    have h3 := length_le_length_encList encNat xs
    omega
  exact max_le hlen hfold

private theorem bitsToWords_polyTime :
    ComputableInPolyTime bitsToWords encBits (encList encNat) := by
  have hbit : ComputableInPolyTime (fun b : Bool => if b then 1 else 0) encBool encNat :=
    (ComputableInPolyTime.of_eq (fun _ => rfl)).ite
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
  exact (ComputableInPolyTime.map hbit).comp (bits_encList_polyTime encBool).1

private theorem exists_encoded_list_width_schedule {α : Type} {encIn : α ↪ List Bool}
    {encode : α → List ℕ} {cost : α → ℕ} (S : ℕ)
    (hencode : ComputableInPolyTime encode encIn (encList encNat))
    (hcost : PolyBounded (fun a => (encIn a).length) cost) :
    ∃ width : α → ℕ, ComputableInPolyTime width encIn encUnary ∧
      ∀ a : α,
        (encList encNat (encode a)).length + listInputBitWidth (encode a) + cost a +
          (4 * (encode a).length + 1 + S * cost a) ≤ width a := by
  have hencLen : PolyBounded (fun a => (encIn a).length)
      (fun a => (encList encNat (encode a)).length) := by growth_poly
  have hxsLen : PolyBounded (fun a => (encIn a).length) (fun a => (encode a).length) :=
    hencLen.mono fun a => length_le_length_encList encNat (encode a)
  have hbit : PolyBounded (fun a => (encIn a).length) (fun a => listInputBitWidth (encode a)) :=
    (hencLen.add (.const 1)).mono fun a => listInputBitWidth_le_length_encList_add_one (encode a)
  exact WordRAM.exists_unary_majorant
    (((hencLen.add hbit).add hcost).add
      ((((PolyBounded.const 4).mul hxsLen).add (.const 1)).add ((PolyBounded.const S).mul hcost)))

private theorem encoded_list_time_polyBounded {α : Type} {encIn : α ↪ List Bool}
    {encode : α → List ℕ} {cost : α → ℕ} (T : ℕ)
    (hencode : ComputableInPolyTime encode encIn (encList encNat))
    (hcost : PolyBounded (fun a => (encIn a).length) cost) :
    PolyBounded (fun a => (encIn a).length)
      (fun a => 19 * (encode a).length + 7 + T * cost a + 1) := by
  have hencLen : PolyBounded (fun a => (encIn a).length)
      (fun a => (encList encNat (encode a)).length) := by growth_poly
  have hxsLen : PolyBounded (fun a => (encIn a).length) (fun a => (encode a).length) :=
    hencLen.mono fun a => length_le_length_encList encNat (encode a)
  exact ((((PolyBounded.const 19).mul hxsLen).add (.const 7)).add
    ((PolyBounded.const T).mul hcost)).add (.const 1)

end Helpers

section TuringBridge

variable {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O}
  {BRep : ∀ w, BaseRepr S w} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {rOp rMap : ℕ}

/-- **Scalar `CostedIR` expressions give Turing-machine polynomial time.**
Any `e : Expr O [.nat] .nat` with polynomially bounded dynamic cost `e.costAt OI` equipped with
certified uniform atomic-op and map realizations compiles to a multi-tape Turing machine computing
`fun n => e.eval OI (.cons n .nil)` in polynomial time (`encNat → encNat`). -/
theorem compileNatProgram_turingComputableInPolyTime (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) (hO : OI.SizeHonest)
    (hord : LawfulMapEqFamily OI keyOrd) (hresp : OpsMapCompatible OI keyOrd)
    (hOpValid : OpsMapValid OI keyOrd BRep)
    (e : Expr O [.nat] .nat) (hu : UsesKeyOrd keyOrd e)
    (hcost : PolyBounded (fun n : ℕ => (encNat n).length)
      (fun n => e.costAt OI (.cons n .nil))) :
    ComputableInPolyTime (fun n => e.eval OI (.cons n .nil)) encNat encNat := by
  let u : ℕ → ℕ := fun n =>
    (encList encNat [n]).length + RAM.bitLength n + e.costAt OI (.cons n .nil) +
      (2 + compileSpaceFactor R M * e.costAt OI (.cons n .nil))
  have hlistLen : PolyBounded (fun n : ℕ => (encNat n).length)
      (fun n => (encList encNat [n]).length) :=
    (((PolyBounded.const 2).mul PolyBounded.self).add (.const 1)).mono fun n => by simp
  have hbit : PolyBounded (fun n : ℕ => (encNat n).length) RAM.bitLength :=
    (PolyBounded.self.add (.const 1)).mono bitLength_le_length_encNat_add_one
  have huPoly : PolyBounded (fun n : ℕ => (encNat n).length) u :=
    ((hlistLen.add hbit).add hcost).add
      ((PolyBounded.const 2).add ((PolyBounded.const (compileSpaceFactor R M)).mul hcost))
  obtain ⟨width, hwidth, hge⟩ := WordRAM.exists_unary_majorant huPoly
  have henc : ComputableInPolyTime (fun n : ℕ => [n]) encNat (encList encNat) :=
    ComputableInPolyTime.cons' (ComputableInPolyTime.of_eq fun _ => rfl)
      (ComputableInPolyTime.const [])
  have htime : PolyBounded (fun n => (encNat n).length)
      (fun n => compileTimeFactor R M * e.costAt OI (.cons n .nil) + 5) :=
    ((PolyBounded.const (compileTimeFactor R M)).mul hcost).add (.const 5)
  have hcomp := compileNatProgram_computesInTime R M hO hord hresp hOpValid e hu
  refine hcomp.turingComputableInPolyTime_of_width WordRAM.checkedOp_polyTime hwidth
    (fun n => ?_) (fun n => ?_) henc htime
  · have hn := hge n
    have hw := e.widthAt_le_add_costAt hO (RAM.bitLength n) (.cons n .nil) ⟨le_rfl, trivial⟩
    exact ⟨by simp only [u] at hn; omega,
      (WordRAM.fits_self _).mono (by simp only [u] at hn; omega)⟩
  · exact WordRAM.inputFits_of_length_encList_le
      (by have hn := hge n; simp only [u] at hn; omega)

/-- **Domain-encoded `CostedIR` expressions give Turing-machine polynomial time.**
Any `e : Expr O [.list .nat] .nat` with polynomially bounded dynamic cost `e.costAt OI` on encoded
inputs `encode a` yields a polynomial-time multi-tape Turing machine on `encIn → encNat`. -/
theorem compileListProgram_turingComputableInPolyTime_of_encode {α : Type} {encIn : α ↪ List Bool}
    {encode : α → List ℕ}
    (R : UniformOpsRealization OI BRep rOp) (M : MapOpsRealization OI BRep keyOrd rMap)
    (hO : OI.SizeHonest) (hord : LawfulMapEqFamily OI keyOrd) (hresp : OpsMapCompatible OI keyOrd)
    (hOpValid : OpsMapValid OI keyOrd BRep)
    (e : Expr O [.list .nat] .nat) (hu : UsesKeyOrd keyOrd e)
    (hencode : ComputableInPolyTime encode encIn (encList encNat))
    (hcost : PolyBounded (fun a => (encIn a).length)
      (fun a => e.costAt OI (.cons (encode a) .nil))) :
    ComputableInPolyTime (fun a => e.eval OI (.cons (encode a) .nil)) encIn encNat := by
  obtain ⟨width, hwidth, hge⟩ :=
    exists_encoded_list_width_schedule (compileSpaceFactor R M) hencode hcost
  have htime := encoded_list_time_polyBounded (compileTimeFactor R M) hencode hcost
  have hcomp := (compileListProgram_computesInTime R M hO hord hresp hOpValid e hu).recode
    encode (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => le_rfl) (fun _ _ h => h)
  refine hcomp.turingComputableInPolyTime_of_width WordRAM.checkedOp_polyTime hwidth
    (fun a => ?_) (fun a => ?_) hencode htime
  · have ha := hge a
    have hw := e.widthAt_le_add_costAt hO (listInputBitWidth (encode a)) (.cons (encode a) .nil)
      ⟨listInputBitWidth_fits (encode a), trivial⟩
    exact ⟨by omega, (WordRAM.fits_self _).mono (by omega)⟩
  · exact WordRAM.inputFits_of_length_encList_le (by have ha := hge a; omega)

/-- **Word-list `CostedIR` expressions give Turing-machine polynomial time.**
Any `e : Expr O [.list .nat] .nat` with polynomially bounded dynamic cost `e.costAt OI` compiles
to a multi-tape Turing machine computing `fun xs => e.eval OI (.cons xs .nil)` in polynomial time
(`encList encNat → encNat`). -/
theorem compileListProgram_turingComputableInPolyTime (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) (hO : OI.SizeHonest)
    (hord : LawfulMapEqFamily OI keyOrd) (hresp : OpsMapCompatible OI keyOrd)
    (hOpValid : OpsMapValid OI keyOrd BRep)
    (e : Expr O [.list .nat] .nat) (hu : UsesKeyOrd keyOrd e)
    (hcost : PolyBounded (fun xs : List ℕ => (encList encNat xs).length)
      (fun xs => e.costAt OI (.cons xs .nil))) :
    ComputableInPolyTime (fun xs => e.eval OI (.cons xs .nil)) (encList encNat) encNat :=
  compileListProgram_turingComputableInPolyTime_of_encode (encode := id)
    R M hO hord hresp hOpValid e hu (ComputableInPolyTime.of_eq fun _ => rfl) hcost

/-- **Boolean `CostedIR` deciders give Turing-machine polynomial time.**
Any `e : Expr O [.list .nat] .bool` with polynomially bounded dynamic cost `e.costAt OI` compiles
via `Program.DecidesInTime.computesInTime` to a polynomial-time multi-tape Turing machine
computing `fun xs => e.eval OI (.cons xs .nil)` in `encBool`. -/
theorem compileListProgram_turingDecider_polyTime (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) (hO : OI.SizeHonest)
    (hord : LawfulMapEqFamily OI keyOrd) (hresp : OpsMapCompatible OI keyOrd)
    (hOpValid : OpsMapValid OI keyOrd BRep)
    (e : Expr O [.list .nat] .bool) (hu : UsesKeyOrd keyOrd e)
    (hcost : PolyBounded (fun xs : List ℕ => (encList encNat xs).length)
      (fun xs => e.costAt OI (.cons xs .nil))) :
    ComputableInPolyTime (fun xs => e.eval OI (.cons xs .nil)) (encList encNat) encBool := by
  have hid : ComputableInPolyTime (id : List ℕ → List ℕ) (encList encNat) (encList encNat) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  obtain ⟨width, hwidth, hge⟩ :=
    exists_encoded_list_width_schedule (compileSpaceFactor R M) hid hcost
  have htime := encoded_list_time_polyBounded (compileTimeFactor R M) hid hcost
  have hdec := (compileListProgram_decidesInTime R M hO hord hresp hOpValid e hu).computesInTime
  have hInd : ComputableInPolyTime
      (fun xs => if xs ∈ {xs | e.eval OI (.cons xs .nil) = true} then 1 else 0)
      (encList encNat) encNat :=
    hdec.turingComputableInPolyTime_of_width WordRAM.checkedOp_polyTime hwidth
      (fun xs => by
        have hx := hge xs
        dsimp only [id] at hx
        have hw := e.widthAt_le_add_costAt hO (listInputBitWidth xs) (.cons xs .nil)
          ⟨listInputBitWidth_fits xs, trivial⟩
        exact ⟨by omega, (WordRAM.fits_self _).mono (by omega)⟩)
      (fun xs => WordRAM.inputFits_of_length_encList_le
        (by have hx := hge xs; dsimp only [id] at hx; omega))
      hid htime
  have hBool := hInd.decide_eq' (ComputableInPolyTime.const 1)
  exact hBool.of_enc_eq fun xs => by
    congr 1
    by_cases h : e.eval OI (.cons xs .nil) = true <;> simp [h]

/-- **Bitstring `CostedIR` expressions give Turing-machine polynomial time.**
Any `e : Expr O [.list .nat] .nat` with dynamic cost polynomially bounded in `bs.length` compiles
to a polynomial-time multi-tape Turing machine (`encBits → encNat`). -/
theorem compileBitListProgram_turingComputableInPolyTime (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) (hO : OI.SizeHonest)
    (hord : LawfulMapEqFamily OI keyOrd) (hresp : OpsMapCompatible OI keyOrd)
    (hOpValid : OpsMapValid OI keyOrd BRep)
    (e : Expr O [.list .nat] .nat) (hu : UsesKeyOrd keyOrd e)
    (hcost : PolyBounded List.length
      (fun bs : List Bool => e.costAt OI (.cons (bitsToWords bs) .nil))) :
    ComputableInPolyTime
      (fun bs : List Bool => e.eval OI (.cons (bitsToWords bs) .nil)) encBits encNat :=
  compileListProgram_turingComputableInPolyTime_of_encode R M hO hord hresp hOpValid e hu
    bitsToWords_polyTime (by simpa [encBits] using hcost)

end TuringBridge

end Cslib.Computability.CostedIR
