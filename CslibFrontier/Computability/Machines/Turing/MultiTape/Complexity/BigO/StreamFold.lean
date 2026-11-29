/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.ZipTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelZipTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Streaming, Zip-Transducer, and Arithmetic Combinators

Reusable linear-time and polynomial-time multi-tape Turing machine combinators (`ComputableInO`
and `ComputableInTimeAndSpace`) built on `ZipTransducer`, `BinaryAddition`, and `StreamFold`.

## Main results

* `Cslib.Computability.MultiTapeTM.computableInTimeAndSpace_eqWords_linear`,
  `computableInO_eq_linear`: linear-time equality testing on bitstrings and arbitrary encoded types
  via a 2-state `ZipTransducer`.
* `Cslib.Computability.MultiTapeTM.computableInTimeAndSpace_dropUnary_bits`,
  `computableInTimeAndSpace_takeUnary_bits`: linear-time `List.drop` and `List.take` on bitstrings
  indexed by unary natural numbers.
* `Cslib.Computability.MultiTapeTM.computableInO_natAdd_linear`,
  `computableInO_natSucc_linear`, `computableInO_natLt_linear`, `computableInO_natLe_linear`,
  `computableInO_natEq_linear`: linear-time binary arithmetic and comparison combinators.
* `Cslib.Computability.MultiTapeTM.streamFold_encList_pair`: single-pass streaming fold
  over `encPair encS (encList encA)` with cumulative per-round cost accounting.
* `Cslib.Computability.MultiTapeTM.computableInTimeAndSpace_flatten_encList`: linear-time
  `List.flatten` on framed nested lists.
* `Cslib.Computability.MultiTapeTM.computableInO_bitsReverse`, `computableInO_twoPow`,
  `computableInO_natPow_const`, `computableInO_natDivMod`, `computableInO_natDiv`,
  `computableInO_natMod`: bit reversal, constant powers, and binary Euclidean division/remainder.
-/

public section

namespace Cslib.Computability.MultiTapeTM

open Turing.MultiTapeTM

/-! ### Linear-time bitstring equality and unary `drop` / `take` via `ZipTransducer` -/

/-- A 2-state zip transducer testing exact equality of two bitstrings: the state records whether
all bit pairs seen so far matched (including matching lengths). -/
private def eqZip : ZipTransducer Bool where
  q₀ := true
  step eq x :=
    match x.1, x.2 with
    | some a, some b => (eq && (a == b), [])
    | _, _ => (false, [])
  final eq := [eq]
  length_step_le _ x := by
    rcases x with ⟨o1, o2⟩
    cases o1 <;> cases o2 <;> simp
  length_final_le _ := by simp

private lemma run_eqZip (eq : Bool) (u v : List Bool) :
    eqZip.run eq u v = [eq && decide (u = v)] := by
  induction u generalizing eq v with
  | nil =>
    cases v with
    | nil => simp [eqZip]
    | cons b v =>
      rw [ZipTransducer.run_nil_cons]
      have hfalse : ∀ w : List Bool, eqZip.run false [] w = [false] := by
        intro w
        induction w with
        | nil => simp [eqZip]
        | cons _ w ih => rw [ZipTransducer.run_nil_cons]; simpa [eqZip] using ih
      simpa [eqZip] using hfalse v
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      have hfalse : ∀ w : List Bool, eqZip.run false w [] = [false] := by
        intro w
        induction w with
        | nil => simp [eqZip]
        | cons _ w ih => rw [ZipTransducer.run_cons_nil]; simpa [eqZip] using ih
      simpa [eqZip] using hfalse u
    | cons b v =>
      rw [ZipTransducer.run_cons_cons, ih]
      simp only [eqZip, List.nil_append]
      cases eq <;> cases a <;> cases b <;> simp

/-- **Linear-time bitstring equality.** Two bitstrings are compared in strictly linear time
`3 * |encPair encBits encBits p| + 1` via a 2-state `ZipTransducer`. -/
theorem computableInTimeAndSpace_eqWords_linear :
    ComputableInTimeAndSpace (fun p : List Bool × List Bool => decide (p.1 = p.2))
      (encPair encBits encBits) encBool
      (fun p => 3 * (encPair encBits encBits p).length + 1)
      (fun p => (encBits p.1).length + 2) :=
  eqZip.computableInTimeAndSpace fun p => by
    rw [run_eqZip]
    simp only [encBool_apply, encBits_apply, eqZip, Bool.true_and, List.cons.injEq, and_true]
    by_cases h : p.1 = p.2 <;> simp [h]

/-- **Linear-time equality on any encoded type** with decidable equality. -/
theorem computableInO_eq_linear {α : Type} [DecidableEq α] (enc : α ↪ List Bool) :
    ComputableInO (fun p : α × α => decide (p.1 = p.2)) (encPair enc enc) encBool
      (fun p => (encPair enc enc p).length) (fun p => (encPair enc enc p).length) := by
  have h1 : ComputableInTimeAndSpace (fun p : α × α => decide (p.1 = p.2))
      (encPair enc enc) encBool
      (fun p => 3 * (encPair enc enc p).length + 1)
      (fun p => (enc p.1).length + 2) :=
    eqZip.computableInTimeAndSpace fun p => by
      rw [run_eqZip]
      simp [encBool_apply, eqZip, enc.injective.eq_iff]
  exact ComputableInO.of_bounds h1 4 (fun _ => by omega)
    (fun p => by have := length_le_encPair_left enc enc p; omega)
    (fun _ => by simp only [encBool_apply, List.length_singleton]; omega)

/-- A 1-state zip transducer dropping the first `k` bits (given in unary) from a bitstring. -/
private def dropUnaryZip : ZipTransducer Unit where
  q₀ := ()
  step _ x :=
    match x.1, x.2 with
    | some _, _ => ((), [])
    | none, some b => ((), [b])
    | none, none => ((), [])
  final _ := []
  length_step_le _ x := by
    rcases x with ⟨o1, o2⟩
    cases o1 <;> cases o2 <;> simp
  length_final_le _ := by simp

private lemma run_dropUnaryZip (u bs : List Bool) :
    dropUnaryZip.run () u bs = bs.drop u.length := by
  induction u generalizing bs with
  | nil =>
    induction bs with
    | nil => simp [dropUnaryZip]
    | cons b bs ih =>
      rw [ZipTransducer.run_nil_cons]
      simpa [dropUnaryZip] using ih
  | cons a u ih =>
    cases bs with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      simpa [dropUnaryZip] using ih []
    | cons b bs =>
      rw [ZipTransducer.run_cons_cons]
      simpa [dropUnaryZip] using ih bs

/-- **Strictly linear-time `List.drop` on bitstrings** with a unary count. -/
theorem computableInTimeAndSpace_dropUnary_bits :
    ComputableInTimeAndSpace (fun p : ℕ × List Bool => p.2.drop p.1)
      (encPair encUnary encBits) encBits
      (fun p => 3 * (encPair encUnary encBits p).length + 1)
      (fun p => (encUnary p.1).length + 2) :=
  dropUnaryZip.computableInTimeAndSpace fun p => by
    rw [run_dropUnaryZip]
    simp [encUnary_apply, encBits_apply]

/-- Linear-time `ComputableInO` form of `List.drop` with a unary count. -/
theorem computableInO_dropUnary_bits :
    ComputableInO (fun p : ℕ × List Bool => p.2.drop p.1)
      (encPair encUnary encBits) encBits
      (fun p => (encPair encUnary encBits p).length)
      (fun p => (encPair encUnary encBits p).length) :=
  ComputableInO.of_bounds computableInTimeAndSpace_dropUnary_bits 4
    (fun _ => by omega)
    (fun p => by have := length_le_encPair_left encUnary encBits p; omega)
    (fun p => by
      have h1 := length_le_encPair_right encUnary encBits p
      simp only [encBits_apply, List.length_drop] at h1 ⊢
      omega)

/-- A 1-state zip transducer keeping the first `n` bits (given in unary) of a bitstring. -/
private def takeUnaryZip : ZipTransducer Unit where
  q₀ := ()
  step _ x :=
    match x.1, x.2 with
    | some _, some b => ((), [b])
    | _, _ => ((), [])
  final _ := []
  length_step_le _ x := by
    rcases x with ⟨o1, o2⟩
    cases o1 <;> cases o2 <;> simp
  length_final_le _ := by simp

private lemma run_takeUnaryZip (u bs : List Bool) :
    takeUnaryZip.run () u bs = bs.take u.length := by
  induction u generalizing bs with
  | nil =>
    induction bs with
    | nil => simp [takeUnaryZip]
    | cons b bs ih =>
      rw [ZipTransducer.run_nil_cons]
      simpa [takeUnaryZip] using ih
  | cons a u ih =>
    cases bs with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      simpa [takeUnaryZip] using ih []
    | cons b bs =>
      rw [ZipTransducer.run_cons_cons]
      simpa [takeUnaryZip] using ih bs

/-- **Strictly linear-time `List.take` on bitstrings** with a unary count. -/
theorem computableInTimeAndSpace_takeUnary_bits :
    ComputableInTimeAndSpace (fun p : ℕ × List Bool => p.2.take p.1)
      (encPair encUnary encBits) encBits
      (fun p => 3 * (encPair encUnary encBits p).length + 1)
      (fun p => (encUnary p.1).length + 2) :=
  takeUnaryZip.computableInTimeAndSpace fun p => by
    rw [run_takeUnaryZip]
    simp [encUnary_apply, encBits_apply]

/-- Linear-time `ComputableInO` form of `List.take` with a unary count. -/
theorem computableInO_takeUnary_bits :
    ComputableInO (fun p : ℕ × List Bool => p.2.take p.1)
      (encPair encUnary encBits) encBits
      (fun p => (encPair encUnary encBits p).length)
      (fun p => (encPair encUnary encBits p).length) :=
  ComputableInO.of_bounds computableInTimeAndSpace_takeUnary_bits 4
    (fun _ => by omega)
    (fun p => by have := length_le_encPair_left encUnary encBits p; omega)
    (fun p => by
      have h1 := length_le_encPair_right encUnary encBits p
      simp only [encBits_apply, List.length_take] at h1 ⊢
      omega)

/-- **Strictly linear-time binary addition** in `ComputableInO` form (sharpening `CslibFrontier`'s
quadratic `ComputableInO.natAdd` directly from `ComputableInDegree.natAdd`). -/
theorem computableInO_natAdd_linear :
    ComputableInO (fun p : ℕ × ℕ => p.1 + p.2) (encPair encNat encNat) encNat
      (fun p => (encPair encNat encNat p).length)
      (fun p => (encPair encNat encNat p).length) :=
  ComputableInO.of_linear ComputableInDegree.natAdd

/-! ### Single-pass streaming folds over `encList` -/

private lemma frame_ne_nil (w : List Bool) : frame w ≠ [] := by
  cases w <;> simp [frame]

/-- **Single-pass streaming fold over `encPair encS (encList encA)`** with plain
`ComputableInTimeAndSpace` callbacks and cumulative round costs. Neither the input list nor the
accumulated output is copied to work tapes. -/
theorem streamFold_encList_pair {α σ ε φ ω : Type}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encE : ε ↪ List Bool}
    {encF : φ ↪ List Bool} {encOut : ω ↪ List Bool}
    {next : σ × α → σ} {emit : σ × α → ε} {finish : σ → φ} {g : σ × List α → ω}
    {tN sN tE sE : σ × α → ℕ} {tF sF : σ → ℕ}
    (hnext : ComputableInTimeAndSpace next (encPair encS encA) encS tN sN)
    (hemit : ComputableInTimeAndSpace emit (encPair encS encA) encE tE sE)
    (hfinish : ComputableInTimeAndSpace finish encS encF tF sF)
    (hg : ∀ x : σ × List α, encOut (g x) =
      streamEmit next (fun p => encE (emit p)) x.1 x.2 ++
        encF (finish (streamState x.1 next x.2 x.2.length)))
    {roundCost : σ × List α → ℕ → ℕ} {sMax lMax : σ × List α → ℕ}
    (hcost : ∀ x j (hj : j < x.2.length),
      tN (streamState x.1 next x.2 j, x.2[j]) +
        tE (streamState x.1 next x.2 j, x.2[j]) +
        (encS (streamState x.1 next x.2 j)).length +
        (encS (streamState x.1 next x.2 (j + 1))).length +
        (encA x.2[j]).length + 1 ≤ roundCost x j)
    (hsMax : ∀ x j (hj : j < x.2.length),
      sN (streamState x.1 next x.2 j, x.2[j]) +
        sE (streamState x.1 next x.2 j, x.2[j]) ≤ sMax x)
    (hS : ∀ x, ∀ j ≤ x.2.length, (encS (streamState x.1 next x.2 j)).length ≤ lMax x)
    (hA : ∀ x j (hj : j < x.2.length), (encA x.2[j]).length ≤ lMax x) :
    ∃ c, ComputableInTimeAndSpace g (encPair encS (encList encA)) encOut
      (fun x => c * (tF (streamState x.1 next x.2 x.2.length) +
        (encPair encS (encList encA) x).length +
        (∑ j ∈ Finset.range x.2.length, roundCost x j) + lMax x + 1))
      (fun x => c * (sF (streamState x.1 next x.2 x.2.length) + sMax x + lMax x + 1)) := by
  obtain ⟨cN, _, kN, qN, hqN, tmN, htN⟩ := Internal.NormalForm.exactBounds hnext
  have hN' : ComputableTidilyInTimeAndSpace next (encPair encS encA) encS
      (fun p => cN * (tN p + 1)) (fun p => cN * (sN p + 1)) := ⟨kN, qN, hqN, tmN, htN⟩
  obtain ⟨cE, _, kE, qE, hqE, tmE, htE⟩ := Internal.NormalForm.exactBounds hemit
  have hE' : ComputableTidilyInTimeAndSpace emit (encPair encS encA) encE
      (fun p => cE * (tE p + 1)) (fun p => cE * (sE p + 1)) := ⟨kE, qE, hqE, tmE, htE⟩
  obtain ⟨cF, _, kF, qF, hqF, tmF, htF⟩ := Internal.NormalForm.exactBounds hfinish
  have hF' : ComputableTidilyInTimeAndSpace finish encS encF
      (fun s => cF * (tF s + 1)) (fun s => cF * (sF s + 1)) := ⟨kF, qF, hqF, tmF, htF⟩
  let K := cN + cE + cF + 2
  obtain ⟨c, hsf⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (g := g) (encIn := encPair encS (encList encA)) (encOut := encOut)
    Internal.NativeCompiler.frameValueReader (fun a => frame (encA a))
    (fun a => frame_ne_nil (encA a))
    (fun a rest => Internal.NativeCompiler.read_frameValueReader (encA a) rest)
    Prod.fst Prod.snd
    (fun x => by simp [encPair_apply, encList, Function.comp_def])
    hN' hE' hF' hg
    (roundCost := fun x j => K * roundCost x j)
    (sMax := fun x => K * (sMax x + 1))
    (lMax := lMax)
    (fun x j hj => by
      have hc := hcost x j hj
      have hK := Nat.mul_le_mul_left K hc
      dsimp only [K] at hK ⊢
      nlinarith only [hc, hK])
    (fun x j hj => by
      have hs := hsMax x j hj
      dsimp only [K]
      nlinarith only [hs])
    hS hA
  have hplain := ComputableTidilyInTimeAndSpace.computableInTimeAndSpace hsf
  refine ⟨c * (K + cF + 2), hplain.mono (fun x => ?_) (fun x => ?_)⟩
  · simp only [← Finset.mul_sum, Nat.mul_assoc]
    refine Nat.mul_le_mul_left c ?_
    set Rsum := ∑ i ∈ Finset.range x.2.length, roundCost x i
    have h1 : cF * (tF (streamState x.1 next x.2 x.2.length) + 1) ≤
        cF * tF (streamState x.1 next x.2 x.2.length) + cF := by ring_nf; rfl
    have h2 : K * Rsum ≤ (K + cF + 2) * Rsum := Nat.mul_le_mul_right Rsum (by omega)
    have h3 : cF * tF (streamState x.1 next x.2 x.2.length) ≤
        (K + cF + 2) * tF (streamState x.1 next x.2 x.2.length) :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : (encPair encS (encList encA) x).length + lMax x + 1 + cF ≤
        (K + cF + 2) * ((encPair encS (encList encA) x).length + lMax x + 1) := by
      have hK1 : 1 ≤ K := by dsimp only [K]; omega
      nlinarith only [hK1]
    linarith only [h1, h2, h3, h4]
  · rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left c ?_
    have h1 : cF * (sF (streamState x.1 next x.2 x.2.length) + 1) =
        cF * sF (streamState x.1 next x.2 x.2.length) + cF := by ring
    have h2 : cF * sF (streamState x.1 next x.2 x.2.length) ≤
        (K + cF + 2) * sF (streamState x.1 next x.2 x.2.length) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : K * (sMax x + 1) = K * sMax x + K := by ring
    have h4 : K * sMax x ≤ (K + cF + 2) * sMax x := Nat.mul_le_mul_right _ (by omega)
    have h5 : lMax x + 1 + cF + K ≤ (K + cF + 2) * (lMax x + 1) := by
      have hK1 : 1 ≤ K := by dsimp only [K]; omega
      nlinarith only [hK1]
    linarith only [h1, h2, h3, h4, h5]

/-- **Strictly linear-time `List.flatten`** on nested framed lists `encList (encList encA)`. -/
theorem computableInTimeAndSpace_flatten_encList {α : Type} (encA : α ↪ List Bool) :
    ∃ c, ComputableInTimeAndSpace (List.flatten (α := α))
      (encList (encList encA)) (encList encA)
      (fun ll => c * ((encList (encList encA) ll).length + 1))
      (fun ll => c * ((encList (encList encA) ll).length + 1)) := by
  have hpair_O : ComputableInO (fun ll : List (List α) => ((), ll))
      (encList (encList encA)) (encPair encUnit (encList (encList encA)))
      (fun ll => (encList (encList encA) ll).length)
      (fun ll => (encList (encList encA) ll).length) :=
    ((ComputableInO.const (encMid := encUnit) ()).prod
      (ComputableInO.of_eq fun _ => rfl)).mono 2 (fun _ => by omega) (fun _ => by omega)
  obtain ⟨cU, hU⟩ := computableInTimeAndSpace_of_const
    (encIn := encPair encUnit (encList encA)) (encOut := encUnit) ()
  obtain ⟨cF, hF⟩ := computableInTimeAndSpace_of_const
    (encIn := encUnit) (encOut := encBits) []
  have hEmit_O : ComputableInO (fun p : Unit × List α => p.2)
      (encPair encUnit (encList encA)) (encList encA)
      (fun p => (encPair encUnit (encList encA) p).length)
      (fun p => (encPair encUnit (encList encA) p).length) :=
    ComputableInO.snd encUnit (encList encA)
  obtain ⟨cE, hE, _⟩ := hEmit_O
  have hsf := streamFold_encList_pair
    (encA := encList encA) (encS := encUnit) (encE := encList encA)
    (encF := encBits) (encOut := encList encA)
    (g := fun p : Unit × List (List α) => p.2.flatten)
    hU hE hF
    (fun p => by
      rcases p with ⟨⟨⟩, ll⟩
      simp only [encBits_apply]
      induction ll with
      | nil => rfl
      | cons l ll ih => simp [streamEmit, encList_append, ih])
    (roundCost := fun p j => (2 * cU + 4 * cE + 10) * ((encList encA (p.2[j]?.getD [])).length + 1))
    (sMax := fun p => (2 * cU + 4 * cE + 10) * ((encList (encList encA) p.2).length + 1))
    (lMax := fun p => (encList (encList encA) p.2).length + 1)
    (fun p j hj => by
      simp only [List.getElem?_eq_getElem hj, Option.getD_some, length_encPair, encUnit_apply,
        List.length_nil]
      nlinarith)
    (fun p j hj => by
      have hmem : (encList encA p.2[j]).length ≤ (encList (encList encA) p.2).length :=
        length_le_encList_of_mem (encList encA) (List.getElem_mem hj)
      simp only [length_encPair, encUnit_apply, List.length_nil]
      nlinarith)
    (fun _ _ _ => by simp [encUnit_apply])
    (fun p j hj => by
      have hmem := length_le_encList_of_mem (encList encA) (List.getElem_mem hj)
      omega)
  obtain ⟨cS, hS⟩ := hsf
  have hS_O : ComputableInO (fun p : Unit × List (List α) => p.2.flatten)
      (encPair encUnit (encList (encList encA))) (encList encA)
      (fun p => (encPair encUnit (encList (encList encA)) p).length)
      (fun p => (encPair encUnit (encList (encList encA)) p).length) := by
    refine ComputableInO.of_bounds hS
      (cS * (2 * cF + 4 * cU + 8 * cE + 30) + 2) (fun p => ?_) (fun p => ?_) (fun p => ?_)
    · have hsum : ∑ j ∈ Finset.range p.2.length,
          ((encList encA (p.2[j]?.getD [])).length + 1) ≤
          2 * (encList (encList encA) p.2).length := by
        have h1 : ∑ j ∈ Finset.range p.2.length, (encList encA (p.2[j]?.getD [])).length ≤
            (encList (encList encA) p.2).length := by
          have h := sum_length_le_length_encList (encList encA) p.2
          have hsum_eq : ∑ j ∈ Finset.range p.2.length, (encList encA (p.2[j]?.getD [])).length =
              (p.2.map fun l => (encList encA l).length).sum := by
            clear h
            induction p.2 with
            | nil => simp
            | cons l ll ih =>
              rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons,
                Nat.add_comm]
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
              rw [ih]
          omega
        have h2 : p.2.length ≤ (encList (encList encA) p.2).length :=
          length_le_length_encList (encList encA) p.2
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        omega
      have hlen_p : (encList (encList encA) p.2).length ≤
          (encPair encUnit (encList (encList encA)) p).length :=
        length_le_encPair_right encUnit (encList (encList encA)) p
      rw [← Finset.mul_sum]
      have hmul : (2 * cU + 4 * cE + 10) *
          (∑ j ∈ Finset.range p.2.length, ((encList encA (p.2[j]?.getD [])).length + 1)) ≤
          (2 * cU + 4 * cE + 10) * (2 * (encList (encList encA) p.2).length) :=
        Nat.mul_le_mul_left _ hsum
      have htot : cF + (encPair encUnit (encList (encList encA)) p).length +
          (2 * cU + 4 * cE + 10) *
            (∑ j ∈ Finset.range p.2.length, ((encList encA (p.2[j]?.getD [])).length + 1)) +
          ((encList (encList encA) p.2).length + 1) + 1 ≤
          (2 * cF + 4 * cU + 8 * cE + 30) *
            ((encPair encUnit (encList (encList encA)) p).length + 1) := by
        nlinarith only [hmul, hlen_p]
      calc cS * _ ≤ cS * ((2 * cF + 4 * cU + 8 * cE + 30) *
              ((encPair encUnit (encList (encList encA)) p).length + 1)) :=
            Nat.mul_le_mul_left cS htot
        _ ≤ (cS * (2 * cF + 4 * cU + 8 * cE + 30) + 2) *
              ((encPair encUnit (encList (encList encA)) p).length + 1) := by
            rw [← Nat.mul_assoc]
            exact Nat.mul_le_mul_right _ (by omega)
    · have hlen_p : (encList (encList encA) p.2).length ≤
          (encPair encUnit (encList (encList encA)) p).length :=
        length_le_encPair_right encUnit (encList (encList encA)) p
      have htot : 0 + (2 * cU + 4 * cE + 10) * ((encList (encList encA) p.2).length + 1) +
          ((encList (encList encA) p.2).length + 1) + 1 ≤
          (2 * cF + 4 * cU + 8 * cE + 30) *
            ((encPair encUnit (encList (encList encA)) p).length + 1) := by
        nlinarith only [hlen_p]
      calc cS * _ ≤ cS * ((2 * cF + 4 * cU + 8 * cE + 30) *
              ((encPair encUnit (encList (encList encA)) p).length + 1)) :=
            Nat.mul_le_mul_left cS htot
        _ ≤ (cS * (2 * cF + 4 * cU + 8 * cE + 30) + 2) *
              ((encPair encUnit (encList (encList encA)) p).length + 1) := by
            rw [← Nat.mul_assoc]
            exact Nat.mul_le_mul_right _ (by omega)
    · have hflat : (encList encA p.2.flatten).length ≤ (encList (encList encA) p.2).length := by
        induction p.2 with
        | nil => simp
        | cons l ll ih =>
          simp only [List.flatten_cons, encList_append, encList_cons, List.length_append,
            length_frame]
          omega
      have hlen_p := length_le_encPair_right encUnit (encList (encList encA)) p
      have hc1 : 1 ≤ cS * (2 * cF + 4 * cU + 8 * cE + 30) + 2 := by omega
      calc (encList encA p.2.flatten).length
          ≤ (encPair encUnit (encList (encList encA)) p).length + 1 := by omega
        _ = 1 * ((encPair encUnit (encList (encList encA)) p).length + 1) := (one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ hc1
  obtain ⟨c, hc, _⟩ := hS_O.comp_linear hpair_O
  exact ⟨c, hc⟩

/-! ### Linear-time primitives, bit reversal, powers, and binary division -/

/-- Strictly linear-time `List.headD false` on raw bitstrings. -/
theorem computableInO_headD_bits :
    ComputableInO (fun w : List Bool => w.headD false) encBits encBool
      (fun w => w.length) (fun w => w.length) :=
  ComputableInO.of_linear Internal.DecoderWords.bool_degree

/-- Strictly linear-time binary successor `n + 1`. -/
theorem computableInO_natSucc_linear :
    ComputableInO (fun n : ℕ => n + 1) encNat encNat
      (fun n => (encNat n).length) (fun n => (encNat n).length) :=
  ComputableInO.of_linear ComputableInDegree.natSucc

/-- Strictly linear-time binary `<` comparison. -/
theorem computableInO_natLt_linear :
    ComputableInO (fun p : ℕ × ℕ => decide (p.1 < p.2)) (encPair encNat encNat) encBool
      (fun p => (encPair encNat encNat p).length) (fun p => (encPair encNat encNat p).length) :=
  ComputableInO.of_linear ComputableInDegree.natLt

/-- Strictly linear-time binary `≤` comparison. -/
theorem computableInO_natLe_linear :
    ComputableInO (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) (encPair encNat encNat) encBool
      (fun p => (encPair encNat encNat p).length) (fun p => (encPair encNat encNat p).length) :=
  ComputableInO.of_linear ComputableInDegree.natLe

/-- Strictly linear-time binary `=` comparison. -/
theorem computableInO_natEq_linear :
    ComputableInO (fun p : ℕ × ℕ => decide (p.1 = p.2)) (encPair encNat encNat) encBool
      (fun p => (encPair encNat encNat p).length) (fun p => (encPair encNat encNat p).length) :=
  ComputableInO.of_linear ComputableInDegree.natEq

/-- Bitstring reversal in quadratic time and linear space via `ComputableInO.foldl`. -/
theorem computableInO_bitsReverse :
    ComputableInO (List.reverse (α := Bool)) encBits encBits
      (fun w => (w.length + 1) ^ 2) (fun w => w.length + 1) := by
  have hstep : ComputableInO (fun p : List Bool × Bool => p.2 :: p.1)
      (encPair encBits encBool) encBits
      (fun p => (encPair encBits encBool p).length)
      (fun p => (encPair encBits encBool p).length) :=
    ((ComputableInO.snd encBits encBool).append (ComputableInO.fst encBits encBool)
      (encOut := encBits) (fun p => rfl)).mono 2 (fun _ => by omega) (fun _ => by omega)
  have hfold_len (l acc : List Bool) :
      (l.foldl (fun s b => b :: s) acc).length = l.length + acc.length := by
    induction l generalizing acc with
    | nil => simp
    | cons a l ih => rw [List.foldl_cons, ih, List.length_cons, List.length_cons]; omega
  have hfold_eq (l acc : List Bool) :
      l.foldl (fun s b => b :: s) acc = l.reverse ++ acc := by
    induction l generalizing acc with
    | nil => simp
    | cons a l ih => simp [ih]
  have h := ComputableInO.foldl (encA := encBool) (encL := encBits) (encB := encBits)
    (list := id) (init := fun _ => ([] : List Bool)) (step := fun s b => b :: s)
    (ComputableInO.of_eq fun _ => rfl) (ComputableInO.const []) hstep
    (R := fun w => 2 * w.length + 4) (Q := fun w => 2 * w.length + 4) (B := fun w => w.length)
    (fun w i _ => by
      simp only [id_eq, length_encPair, encBits_apply, encBool_apply, List.length_singleton,
        hfold_len, List.length_nil, Nat.add_zero]
      have := List.length_take_le' i w
      omega)
    (fun w i _ => by
      simp only [id_eq, length_encPair, encBits_apply, encBool_apply, List.length_singleton,
        hfold_len, List.length_nil, Nat.add_zero]
      have := List.length_take_le' i w
      omega)
    (fun w i _ => by
      simp only [id_eq, encBits_apply, hfold_len, List.length_nil, Nat.add_zero]
      exact List.length_take_le' i w)
  refine (h.mono 20 (fun w => ?_) (fun w => ?_)).of_enc_eq fun w => ?_
  · simp only [encBits_apply, id_eq]; nlinarith
  · simp only [encBits_apply, id_eq]; omega
  · simp [hfold_eq]

private def twoPowT : Transducer Bool Unit where
  q₀ := ()
  step _ _ := ((), [false])
  final _ := [true]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private lemma run_twoPowT (n : ℕ) :
    twoPowT.run () (List.replicate n true) = List.replicate n false ++ [true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Transducer.run_cons]
    change [false] ++ twoPowT.run () (List.replicate n true) = _
    rw [ih, List.replicate_succ]
    rfl

private lemma bits_two_pow (n : ℕ) : (2 ^ n).bits = List.replicate n false ++ [true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hne : 2 ^ n ≠ 0 := by positivity
    have hbit : 2 ^ (n + 1) = Nat.bit false (2 ^ n) := by
      rw [Nat.bit_false, pow_succ, mul_comm]
    rw [hbit, Nat.bits_append_bit (2 ^ n) false (fun h => (hne h).elim), ih, List.replicate_succ]
    rfl

/-- **Binary `2 ^ n` in time `O(n + 1)`**: converts `n` to unary and emits `n` zeros followed by
`1` in little-endian binary. -/
theorem computableInO_twoPow :
    ComputableInO (fun n : ℕ => 2 ^ n) encNat encNat (fun n => n) (fun n => n) := by
  have hT : ComputableInTimeAndSpace (fun n : ℕ => 2 ^ n) encUnary encNat
      (fun n => 4 * (encUnary n).length + 8) (fun _ => 0) :=
    ComputableTidilyInTimeAndSpace.computableInTimeAndSpace <|
      twoPowT.computableTidilyInTimeAndSpace fun n => by
        rw [encUnary_apply, encNat_apply, run_twoPowT, bits_two_pow]
  have hTO : ComputableInO (fun n : ℕ => 2 ^ n) encUnary encNat
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) :=
    ComputableInO.of_bounds hT 12 (fun _ => by omega) (fun _ => by omega) (fun n => by
      rw [encNat_apply, encUnary_apply, bits_two_pow, List.length_append, List.length_replicate,
        List.length_singleton, List.length_replicate]
      omega)
  exact hTO.comp_linear ComputableInO.natToUnary

/-- **Fixed natural power `n ^ e` in cubic bit-length time** `O((|encNat n| + 1)^3)`. -/
theorem computableInO_natPow_const (e : ℕ) :
    ComputableInO (fun n : ℕ => n ^ e) encNat encNat
      (fun n => ((encNat n).length + 1) ^ 3) (fun n => (encNat n).length + 1) := by
  induction e with
  | zero =>
    exact (ComputableInO.const (encIn := encNat) (encMid := encNat) 1).mono 2
      (fun n => by
        have := Nat.le_self_pow (by norm_num : 3 ≠ 0) ((encNat n).length + 1)
        omega) (fun _ => by omega)
  | succ e ih =>
    have hpow_le : ∀ n : ℕ, (encNat (n ^ e)).length ≤ e * (encNat n).length + 1 := by
      intro n
      rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len, Nat.size_le]
      have hlt : n < 2 ^ n.size := Nat.lt_size_self n
      calc n ^ e ≤ (2 ^ n.size) ^ e := Nat.pow_le_pow_left hlt.le e
        _ = 2 ^ (n.size * e) := (pow_mul 2 n.size e).symm
        _ < 2 ^ (e * n.size + 1) := Nat.pow_lt_pow_right (by norm_num) (by rw [Nat.mul_comm]; omega)
    have hmul := ComputableInO.natMul.comp (ih.prod (ComputableInO.of_eq (f := id) fun _ => rfl))
    refine (hmul.mono ((2 * e + 6) ^ 3 + 4) (fun n => ?_) (fun n => ?_)).of_enc_eq fun n => ?_
    · simp only [id_eq, length_encPair]
      have hl := hpow_le n
      set L := (encNat n).length
      have hpair : 2 * (encNat (n ^ e)).length + 1 + L + 1 ≤ (2 * e + 4) * (L + 1) := by
        nlinarith
      have hcube : (2 * (encNat (n ^ e)).length + 1 + L + 1) ^ 3 ≤
          ((2 * e + 4) * (L + 1)) ^ 3 := Nat.pow_le_pow_left hpair 3
      rw [mul_pow] at hcube
      have h1 : (2 * e + 4) ^ 3 + 2 ≤ (2 * e + 6) ^ 3 + 4 := by
        have := Nat.pow_le_pow_left (show 2 * e + 4 ≤ 2 * e + 6 by omega) 3
        omega
      have hL3 : L ≤ (L + 1) ^ 3 := le_trans (Nat.le_succ L) (Nat.le_self_pow (by norm_num) _)
      have hsum : (L + 1) ^ 3 + L + (2 * (encNat (n ^ e)).length + 1 + L + 1) ^ 3 ≤
          ((2 * e + 4) ^ 3 + 2) * (L + 1) ^ 3 := by nlinarith
      have hstep := Nat.mul_le_mul_right ((L + 1) ^ 3) h1
      nlinarith
    · simp only [id_eq, length_encPair]
      have hl := hpow_le n
      set L := (encNat n).length
      have h1 : 2 * e + 5 ≤ (2 * e + 6) ^ 3 + 4 := by
        have := Nat.le_self_pow (by norm_num : 3 ≠ 0) (2 * e + 6)
        omega
      nlinarith
    · simp only [Function.comp_apply, id_eq, pow_succ]

private def divModStep (b : ℕ) (qr : ℕ × ℕ) (bit : Bool) : ℕ × ℕ :=
  let r' := qr.2 + qr.2 + if bit then 1 else 0
  if b ≤ r' then (qr.1 + qr.1 + 1, r' - b) else (qr.1 + qr.1, r')

private def msbVal (l : List Bool) : ℕ :=
  l.foldl (fun acc bit => acc + acc + if bit then 1 else 0) 0

private lemma msbVal_append_singleton (l : List Bool) (bit : Bool) :
    msbVal (l ++ [bit]) = msbVal l + msbVal l + if bit then 1 else 0 := by
  simp [msbVal]

private lemma msbVal_reverse_bits (a : ℕ) : msbVal a.bits.reverse = a := by
  have hgen : ∀ l : List Bool, msbVal l.reverse = l.foldr Nat.bit 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons bit l ih =>
      rw [List.reverse_cons, msbVal_append_singleton, ih, List.foldr_cons]
      cases bit <;> simp [Nat.bit_val] <;> ring
  rw [hgen, Nat.foldr_bit_bits]

private lemma msbVal_take_le (l : List Bool) (i : ℕ) : msbVal (l.take i) ≤ msbVal l := by
  have hgen : ∀ (p s : List Bool), msbVal p ≤ msbVal (p ++ s) := by
    intro p s
    induction s generalizing p with
    | nil => simp
    | cons bit s ih =>
      have h1 : msbVal p ≤ msbVal (p ++ [bit]) := by
        rw [msbVal_append_singleton]; omega
      have h2 := ih (p ++ [bit])
      simpa [List.append_assoc] using h1.trans h2
  have h := hgen (l.take i) (l.drop i)
  rwa [List.take_append_drop] at h

private lemma foldl_divModStep_inv {b : ℕ} (hb : 0 < b) (l : List Bool) :
    let res := l.foldl (divModStep b) (0, 0)
    res.1 * b + res.2 = msbVal l ∧ res.2 < b := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨by simp [msbVal], hb⟩
  | append_singleton l bit ih =>
    rcases ih with ⟨heq, hlt⟩
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, msbVal_append_singleton]
    dsimp only [divModStep]
    set q := (l.foldl (divModStep b) (0, 0)).1
    set r := (l.foldl (divModStep b) (0, 0)).2
    set r' := r + r + if bit then 1 else 0
    have hr'_lt : r' < 2 * b := by
      dsimp only [r']
      split_ifs <;> omega
    by_cases hle : b ≤ r'
    · simp only [hle, ↓reduceIte]
      constructor
      · have hsub : r' = b + (r' - b) := by omega
        have hrew : (q + q + 1) * b + (r' - b) = 2 * (q * b) + r' := by
          nlinarith only [hsub]
        have hrew2 : 2 * (q * b) + r' = 2 * (q * b + r) + (if bit then 1 else 0) := by
          dsimp only [r']; ring
        rw [hrew, hrew2, heq]
        ring
      · omega
    · simp only [hle, ↓reduceIte]
      constructor
      · have hrew : (q + q) * b + r' = 2 * (q * b + r) + (if bit then 1 else 0) := by
          dsimp only [r']; ring
        rw [hrew, heq]
        ring
      · omega

private lemma foldl_divModStep_eq {a b : ℕ} (hb : 0 < b) :
    a.bits.reverse.foldl (divModStep b) (0, 0) = (a / b, a % b) := by
  obtain ⟨heq, hlt⟩ := foldl_divModStep_inv hb a.bits.reverse
  rw [msbVal_reverse_bits] at heq
  set res := a.bits.reverse.foldl (divModStep b) (0, 0)
  have hmod : a % b = res.2 := by
    rw [← heq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hdiv : a / b = res.1 := by
    rw [← heq, Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hlt, Nat.add_zero]
  exact Prod.ext hdiv.symm hmod.symm

/-- **Binary Euclidean division and remainder `(a / b, a % b)`** in cubic bit-length time
`O((|encPair encNat encNat (a, b)| + 1)^3)` and linear space. -/
theorem computableInO_natDivMod :
    ComputableInO (fun p : ℕ × ℕ => (p.1 / p.2, p.1 % p.2))
      (encPair encNat encNat) (encPair encNat encNat)
      (fun p => ((encPair encNat encNat p).length + 1) ^ 3)
      (fun p => (encPair encNat encNat p).length + 1) := by
  let encS := encPair encNat encNat
  have hstep : ComputableInO (fun q : (ℕ × (ℕ × ℕ)) × Bool => divModStep q.1.1 q.1.2 q.2)
      (encPair (encPair encNat encS) encBool) encS
      (fun q => ((encPair (encPair encNat encS) encBool q).length + 1) ^ 2)
      (fun q => (encPair (encPair encNat encS) encBool q).length + 1) := by
    have hq := ComputableInO.fst (encPair encNat encS) encBool
    have hbit := ComputableInO.snd (encPair encNat encS) encBool
    have hb := hq.fst'
    have hqr := hq.snd'
    have hq1 := hqr.fst'
    have hr := hqr.snd'
    have hadd_b := hbit.ite (ComputableInO.const (encMid := encNat) 1)
      (ComputableInO.const (encMid := encNat) 0)
    have h2r := computableInO_natAdd_linear.comp_linear (hr.prod hr)
    have hr' := computableInO_natAdd_linear.comp_linear (h2r.prod hadd_b)
    have h2q := computableInO_natAdd_linear.comp_linear (hq1.prod hq1)
    have h2q1 := computableInO_natSucc_linear.comp_linear h2q
    have hcond := computableInO_natLe_linear.comp_linear (hb.prod hr')
    have hsub := ComputableInO.natSub.comp (hb.prod hr')
    have hthen := h2q1.prod hsub
    have helse := h2q.prod hr'
    have hall := hcond.ite hthen helse
    refine (hall.mono 64 (fun q => ?_) (fun q => ?_)).of_enc_eq fun q => ?_
    · set L := (encPair (encPair encNat encS) encBool q).length
      have hhb : (encNat q.1.1).length ≤ L :=
        (length_le_encPair_left _ _ q.1).trans (length_le_encPair_left _ _ q)
      have hhr : (encNat q.1.2.2).length ≤ L :=
        ((length_le_encPair_right _ _ q.1.2).trans (length_le_encPair_right _ _ q.1)).trans
          (length_le_encPair_left _ _ q)
      have hr'_len : (encNat (q.1.2.2 + q.1.2.2 + if q.2 then 1 else 0)).length ≤ L + 2 := by
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
        have hlt : q.1.2.2 < 2 ^ q.1.2.2.size := Nat.lt_size_self _
        have hs : q.1.2.2.size ≤ L := by rwa [encNat_apply, Nat.size_eq_bits_len] at hhr
        have hpow : 2 ^ q.1.2.2.size ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hs
        have hpow2 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
        split_ifs <;> omega
      dsimp only [Function.comp_apply]
      simp only [length_encPair, ite_self]
      have hsq : (2 * (encNat q.1.1).length + 1 +
          (encNat (q.1.2.2 + q.1.2.2 + if q.2 then 1 else 0)).length + 1) ^ 2 ≤
          16 * (L + 1) ^ 2 := by
        have h1 : 2 * (encNat q.1.1).length + 1 +
            (encNat (q.1.2.2 + q.1.2.2 + if q.2 then 1 else 0)).length + 1 ≤ 4 * (L + 1) := by
          omega
        calc _ ≤ (4 * (L + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = 16 * (L + 1) ^ 2 := by ring
      have hL2 : L ≤ (L + 1) ^ 2 := by nlinarith
      by_cases hc : decide (q.1.1 ≤ q.1.2.2 + q.1.2.2 + if q.2 then 1 else 0) = true
      · simp only [hc, ↓reduceIte]; nlinarith only [hsq, hL2]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; nlinarith only [hL2]
    · set L := (encPair (encPair encNat encS) encBool q).length
      have hhb : (encNat q.1.1).length ≤ L :=
        (length_le_encPair_left _ _ q.1).trans (length_le_encPair_left _ _ q)
      have hhr : (encNat q.1.2.2).length ≤ L :=
        ((length_le_encPair_right _ _ q.1.2).trans (length_le_encPair_right _ _ q.1)).trans
          (length_le_encPair_left _ _ q)
      have hr'_len : (encNat (q.1.2.2 + q.1.2.2 + if q.2 then 1 else 0)).length ≤ L + 2 := by
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
        have hlt : q.1.2.2 < 2 ^ q.1.2.2.size := Nat.lt_size_self _
        have hs : q.1.2.2.size ≤ L := by rwa [encNat_apply, Nat.size_eq_bits_len] at hhr
        have hpow : 2 ^ q.1.2.2.size ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hs
        have hpow2 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
        split_ifs <;> omega
      dsimp only [Function.comp_apply]
      simp only [length_encPair, ite_self]
      by_cases hc : decide (q.1.1 ≤ q.1.2.2 + q.1.2.2 + if q.2 then 1 else 0) = true
      · simp only [hc, ↓reduceIte]; omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [divModStep, Function.comp_apply, decide_eq_true_eq]
      rfl
  -- Guard `b = 0` by passing `max p.2 1` into the fold and checking `p.2 = 0` outside
  have hbpos : ComputableInO (fun p : ℕ × ℕ => if p.2 = 0 then 1 else p.2)
      (encPair encNat encNat) encNat
      (fun p => (encPair encNat encNat p).length)
      (fun p => (encPair encNat encNat p).length) :=
    ((ComputableInO.natIsZero' (ComputableInO.snd encNat encNat)).ite
      (ComputableInO.const 1) (ComputableInO.snd encNat encNat)).mono 2
      (fun p => by split_ifs <;> omega) (fun p => by split_ifs <;> omega)
      |>.of_enc_eq fun p => by simp
  have hbits : ComputableInO (fun p : ℕ × ℕ => p.1.bits.reverse)
      (encPair encNat encNat) encBits
      (fun p => ((encPair encNat encNat p).length + 1) ^ 2)
      (fun p => (encPair encNat encNat p).length + 1) := by
    have hbits0 : ComputableInO Nat.bits encNat encBits
        (fun n => (encNat n).length) (fun n => (encNat n).length) :=
      ComputableInO.of_eq fun _ => rfl
    have h1 := computableInO_bitsReverse.comp (hbits0.comp_linear (ComputableInO.fst encNat encNat))
    exact h1.mono 2 (fun p => by
      have := length_le_encPair_left encNat encNat p
      simp only [Function.comp_apply, encNat_apply] at this ⊢
      nlinarith) (fun p => by
      have := length_le_encPair_left encNat encNat p
      simp only [Function.comp_apply, encNat_apply] at this ⊢
      omega)
  have hst (p : ℕ × ℕ) (i : ℕ) :
      (encS (((p.1.bits.reverse).take i).foldl (divModStep (if p.2 = 0 then 1 else p.2))
        (0, 0))).length ≤ 4 * (encPair encNat encNat p).length + 6 := by
    have hpos : 0 < (if p.2 = 0 then 1 else p.2) := by split_ifs <;> omega
    obtain ⟨heq, hlt⟩ := foldl_divModStep_inv hpos ((p.1.bits.reverse).take i)
    have hval : msbVal ((p.1.bits.reverse).take i) ≤ p.1 := by
      simpa only [msbVal_reverse_bits] using msbVal_take_le p.1.bits.reverse i
    set res := ((p.1.bits.reverse).take i).foldl (divModStep (if p.2 = 0 then 1 else p.2)) (0, 0)
    have hq_le : res.1 ≤ p.1 := by
      have : res.1 * 1 ≤ res.1 * (if p.2 = 0 then 1 else p.2) := Nat.mul_le_mul_left _ hpos
      omega
    have hr_le : res.2 ≤ p.2 := by
      split_ifs at hlt with hz <;> omega
    have hl1 : (encNat res.1).length ≤ (encNat p.1).length := by
      rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
      exact Nat.size_le_size hq_le
    have hl2 : (encNat res.2).length ≤ (encNat p.2).length := by
      rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
      exact Nat.size_le_size hr_le
    have hp1 := length_le_encPair_left encNat encNat p
    have hp2 := length_le_encPair_right encNat encNat p
    simp only [encS, length_encPair]
    omega
  have h1len : (encNat 1).length = 1 := by decide
  have hb_len_fn (p : ℕ × ℕ) : (encNat (if p.2 = 0 then 1 else p.2)).length ≤
      (encPair encNat encNat p).length + 1 := by
    have := length_le_encPair_right encNat encNat p
    split_ifs <;> omega
  have hfold := ComputableInO.foldlWith (encA := encBool) (encL := encBits) (encB := encS)
    hbpos hbits (ComputableInO.const (0, 0)) hstep
    (R := fun p => (16 * (encPair encNat encNat p).length + 24) ^ 2)
    (Q := fun p => 16 * (encPair encNat encNat p).length + 24)
    (B := fun p => 4 * (encPair encNat encNat p).length + 6)
    (fun p i hi => by
      have hs := hst p i
      have hb_len := hb_len_fn p
      refine Nat.pow_le_pow_left ?_ 2
      simp only [length_encPair, encBool_apply, List.length_singleton] at hs hb_len ⊢
      omega)
    (fun p i hi => by
      have hs := hst p i
      have hb_len := hb_len_fn p
      simp only [length_encPair, encBool_apply, List.length_singleton] at hs hb_len ⊢
      omega)
    (fun p i _ => hst p i)
  have hfull := (ComputableInO.natIsZero' (ComputableInO.snd encNat encNat)).ite
    ((ComputableInO.const 0).prod (ComputableInO.fst encNat encNat)) hfold
  refine (hfull.mono 1200 (fun p => ?_) (fun p => ?_)).of_enc_eq fun p => ?_
  · set L := (encPair encNat encNat p).length
    have hlen : p.1.bits.reverse.length ≤ L := by
      rw [List.length_reverse]
      exact length_le_encPair_left encNat encNat p
    have hbl := hb_len_fn p
    have hL3 : L ≤ (L + 1) ^ 3 := le_trans (Nat.le_succ L) (Nat.le_self_pow (by norm_num) _)
    have hL2 : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    simp only [encBits_apply]
    by_cases hz : decide (p.2 = 0) = true
    · simp only [hz, ↓reduceIte]; omega
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      have hsq : (16 * L + 24) ^ 2 + (4 * L + 6) + (encNat (if p.2 = 0 then 1 else p.2)).length +
          p.1.bits.reverse.length ≤ 600 * (L + 1) ^ 2 := by nlinarith
      have hmul : (p.1.bits.reverse.length + 1) *
          ((16 * L + 24) ^ 2 + (4 * L + 6) + (encNat (if p.2 = 0 then 1 else p.2)).length +
            p.1.bits.reverse.length) ≤ (L + 1) * (600 * (L + 1) ^ 2) :=
        Nat.mul_le_mul (by omega) hsq
      have hcube : (L + 1) * (600 * (L + 1) ^ 2) = 600 * (L + 1) ^ 3 := by ring
      nlinarith only [hmul, hcube, hL3, hL2]
  · set L := (encPair encNat encNat p).length
    have hlen : p.1.bits.reverse.length ≤ L := by
      rw [List.length_reverse]
      exact length_le_encPair_left encNat encNat p
    have hbl := hb_len_fn p
    simp only [encBits_apply]
    by_cases hz : decide (p.2 = 0) = true
    · simp only [hz, ↓reduceIte]; omega
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]; omega
  · by_cases hz : p.2 = 0
    · simp [hz]
    · have hpos : 0 < p.2 := Nat.pos_of_ne_zero hz
      simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [foldl_divModStep_eq hpos]

/-- Binary quotient `p.1 / p.2` in cubic bit-length time and linear space. -/
theorem computableInO_natDiv :
    ComputableInO (fun p : ℕ × ℕ => p.1 / p.2) (encPair encNat encNat) encNat
      (fun p => ((encPair encNat encNat p).length + 1) ^ 3)
      (fun p => (encPair encNat encNat p).length + 1) :=
  computableInO_natDivMod.fst'

/-- Binary remainder `p.1 % p.2` in cubic bit-length time and linear space. -/
theorem computableInO_natMod :
    ComputableInO (fun p : ℕ × ℕ => p.1 % p.2) (encPair encNat encNat) encNat
      (fun p => ((encPair encNat encNat p).length + 1) ^ 3)
      (fun p => (encPair encNat encNat p).length + 1) :=
  computableInO_natDivMod.snd'

end Cslib.Computability.MultiTapeTM
