/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.OVToLCS
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Complexity.FineGrained.Diameter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyZeroSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.ZipTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal vectors hardness of Longest Common Subsequence over `Fin 6`

Formalizes the fixed 6-symbol LCS decision problem `Cslib.Complexity.LCSFin6`, its binary encoding
`encLCSFin6` (declared via `enc_structure`), a linear-time `MultiTapeTM` `ComputableInO` bound for
`ovToLCS` atop `CslibFrontier/Computability/Complexity/FineGrained/OVToLCS.lean` (inspired by
[AbboudBackursWilliams2015] and [BringmannKunnemann2015], over the constant 6-symbol alphabet
`Fin 6`), and the resulting unconditional reduction and conditional `OVH` lower bounds (paralleling
`CslibFrontier/Computability/Complexity/FineGrained/Diameter.lean` with native `MultiTapeTM` /
`ComputableInO` bounds).

## Main definitions

* `Cslib.Complexity.LCSFin6`: LCS threshold decision problem over the fixed 6-symbol alphabet
  `Fin 6`, `{inst : LCSInstance (Fin 6) | inst.target ≤ lcsLength inst.fst inst.snd}`.
* `Cslib.Complexity.encLCSFin6`: `enc_structure` binary encoding of `LCSInstance (Fin 6)` using
  `encFinEnum (Fin 6)` for alphabet symbols and binary `encNat` for `target`.

## Main results

* `Cslib.Complexity.length_encLCSFin6_ovToLCS_le`:
  `(encLCSFin6 (ovToLCS p)).length ≤ 3370 * (|p.1| + |p.2|) * (OV.dim p + 1) + 3`.
* `Cslib.Complexity.OV.computableInO_ovToLCS`: a `MultiTapeTM` `ComputableInO` bound for `ovToLCS`
  with linear time `O((|p.1| + |p.2|) * (OV.dim p + 1))` and linear charged workspace
  `O((|p.1| + |p.2|) * (OV.dim p + 1))`.
  (Remark: on ragged instances `A = [[]]^m, B = [[true]^m]`, `|encOV p| = 4m + 2` while
  `|(ovToLCS p).fst| = 69m² + 29m - 9 = Θ(|encOV p|²)`, so `O(|encOV p| polylog |encOV p|)` is
  false over arbitrary ragged inputs; on uniform-dimension inputs, `N * (d + 1) ≤ |encOV p|`.)
* `Cslib.Complexity.DecidableInTimeO.decidableInTimeO_OV_of_lcsFin6`: an `L ^ (2 - ε)`-time
  `LCSFin6` decider unconditionally decides `OV` in `N ^ (2 - min ε 1) * (d + 1) ^ 2` time
  (preserving the full savings `ε` whenever `0 < ε ≤ 1`).
* `Cslib.Complexity.not_decidableInTimeO_lcsFin6_of_OVH`,
  `Cslib.Complexity.not_decidableInTimeO_lcsFin6_size_of_OVH`: conditional `OVH` lower bounds for
  `LCSFin6`.

## Scope and hypothesis status

All hardness statements here are scoped to the fixed 6-symbol alphabet `Fin 6`; they lift to
alphabets of size `≥ 6`, while binary-alphabet hardness ([BringmannKunnemann2015]) requires a
separate alphabet-reduction gadget.

`OVH` (`Cslib.Complexity.OVH`, [Williams2005]) is the repository's moderate-dimension form
(`N ^ (2 - ε) * (d + 1) ^ e`); `SETH` is refuted on the repository's native machines
(`Cslib.Complexity.CountingNativeEndpoint.not_SETH`), making `OVH_of_SETH` vacuous, whereas
`OVH` itself is unresolved and `decidableInTimeO_OV_of_lcsFin6` is unconditional.

## References

* [A. Abboud, A. Backurs, and V. Vassilevska Williams][AbboudBackursWilliams2015]
* [K. Bringmann and M. Künnemann][BringmannKunnemann2015]
* [R. Williams][Williams2005]
-/

public section

namespace Cslib.Complexity

open Cslib.Algorithms.Lean.EditDistance Turing.MultiTapeTM

/-! ### 1. Decision problem `LCSFin6` and binary encoding `encLCSFin6` -/

/-- The LCS threshold decision problem over the fixed 6-symbol alphabet `Fin 6`. Hardness over
`Fin 6` transfers to alphabets of size `≥ 6`, but not directly to binary or smaller alphabets
([BringmannKunnemann2015]). -/
def LCSFin6 : Set (LCSInstance (Fin 6)) :=
  {inst | inst.target ≤ lcsLength inst.fst inst.snd}

theorem mem_LCSFin6_iff (inst : LCSInstance (Fin 6)) :
    inst ∈ LCSFin6 ↔ inst.target ≤ lcsLength inst.fst inst.snd :=
  Iff.rfl

theorem ovToLCS_mem_LCSFin6_iff (p : List (List Bool) × List (List Bool)) :
    ovToLCS p ∈ LCSFin6 ↔ p ∈ OV :=
  ovToLCS_lcsLength_iff p

/-- Binary encoding of `LCSInstance (Fin 6)`: right-nested framed tuple `(fst, (snd, target))`
using `encFinEnum (Fin 6)` for alphabet symbols and binary `encNat` for `target`. -/
enc_structure encLCSFin6 : LCSInstance (Fin 6) where
  fst : (encList (encFinEnum (Fin 6))),
  snd : (encList (encFinEnum (Fin 6))),
  target : encNat

theorem length_encLCSFin6_eq (inst : LCSInstance (Fin 6)) :
    (encLCSFin6 inst).length =
      2 * (encList (encFinEnum (Fin 6)) inst.fst).length +
        2 * (encList (encFinEnum (Fin 6)) inst.snd).length +
        2 + inst.target.size := by
  rw [encLCSFin6_apply, encLCSFin6Fields, length_encProd, length_encProd, length_encNat_eq_size]
  ring

theorem length_encList_fin6_le (s : List (Fin 6)) :
    (encList (encFinEnum (Fin 6)) s).length ≤ 11 * s.length := by
  induction s with
  | nil => simp
  | cons c s ih =>
    rw [encList_cons, List.length_append, length_delimit, encFinEnum_fin_apply, encUnary_apply,
      List.length_replicate, List.length_cons]
    have hc : c.val ≤ 5 := by omega
    omega

theorem length_fst_add_snd_le_encLCSFin6 (inst : LCSInstance (Fin 6)) :
    inst.fst.length + inst.snd.length ≤ (encLCSFin6 inst).length := by
  rw [length_encLCSFin6_eq]
  have h1 := length_le_length_encList (encFinEnum (Fin 6)) inst.fst
  have h2 := length_le_length_encList (encFinEnum (Fin 6)) inst.snd
  omega

private theorem two_le_length_encLCSFin6 (inst : LCSInstance (Fin 6)) :
    2 ≤ (encLCSFin6 inst).length := by
  rw [length_encLCSFin6_eq]; omega

/-- Linear encoded-length bound on `ovToLCS`:
`(encLCSFin6 (ovToLCS p)).length ≤ 3370 * (|p.1| + |p.2|) * (OV.dim p + 1) + 3`. -/
theorem length_encLCSFin6_ovToLCS_le (p : List (List Bool) × List (List Bool)) :
    (encLCSFin6 (ovToLCS p)).length ≤ 3370 * (p.1.length + p.2.length) * (OV.dim p + 1) + 3 := by
  by_cases hemp : p.1 = [] ∨ p.2 = []
  · rw [ovToLCS_of_empty hemp, length_encLCSFin6_eq]
    have h1 : (1 : ℕ).size = 1 := by decide
    simp only [encList_nil, List.length_nil, h1]; omega
  · rw [not_or] at hemp
    rw [length_encLCSFin6_eq]
    set M := (p.1.length + p.2.length) * (OV.dim p + 1)
    have hX : (encList (encFinEnum (Fin 6)) (ovToLCS p).fst).length ≤ 759 * M := by
      have h0 : (ovToLCS p).fst.length ≤ 69 * M := by
        simpa only [M, Nat.mul_assoc] using ovToLCS_fst_length_le p
      exact (length_encList_fin6_le _).trans (by omega)
    have hY : (encList (encFinEnum (Fin 6)) (ovToLCS p).snd).length ≤ 902 * M := by
      have h0 : (ovToLCS p).snd.length ≤ 82 * M := by
        simpa only [M, Nat.mul_assoc] using ovToLCS_snd_length_le p
      exact (length_encList_fin6_le _).trans (by omega)
    have hT : (ovToLCS p).target ≤ 48 * M + 1 := by
      rw [ovToLCS_target_of_nonempty hemp.1 hemp.2]
      set nA := p.1.length; set nB := p.2.length; set d := OV.dim p
      have h1 : (2 * nA + nB - 1) * (14 * d + 9) ≤ (2 * (nA + nB)) * (14 * d + 9) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : nA * (14 * d + 9) ≤ (nA + nB) * (14 * d + 9) :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : nA * (6 * d + 3) ≤ (nA + nB) * (6 * d + 3) :=
        Nat.mul_le_mul_right _ (by omega)
      have hM : M = (nA + nB) * (d + 1) := rfl
      nlinarith
    have hTs : (ovToLCS p).target.size ≤ 48 * M + 1 := (Nat.size_le_self _).trans hT
    have hM_eq : 3370 * (p.1.length + p.2.length) * (OV.dim p + 1) + 3 = 3370 * M + 3 := by
      simp only [M, Nat.mul_assoc]
    omega

/-! ### 2. Linear-time `MultiTapeTM` streaming gadgets -/

namespace OV

private abbrev encF6 : Fin 6 ↪ List Bool := encFinEnum (Fin 6)

/-- Shared wrapper lifting a 1-state `ZipTransducer` over `(encUnary, encUnary)` to linear
`ComputableInO` (`O(a + b)` time and workspace), avoiding proof duplication across `sub` and `max`.
-/
private theorem computableInO_unaryZip {f : ℕ × ℕ → ℕ} (z : ZipTransducer Unit)
    (hz : ∀ p : ℕ × ℕ, encUnary (f p) = z.run z.q₀ (encUnary p.1) (encUnary p.2))
    (hout : ∀ p : ℕ × ℕ, f p ≤ p.1 + p.2) :
    ComputableInO f (encProd encUnary encUnary) encUnary
      (fun p => p.1 + p.2) (fun p => p.1 + p.2) := by
  have hts := z.computableInTimeAndSpace hz
  refine ComputableInO.of_bounds hts 6 (fun p => ?_) (fun p => ?_) (fun p => ?_)
  · rw [length_encProd, encUnary_apply, encUnary_apply, List.length_replicate,
      List.length_replicate]; omega
  · rw [encUnary_apply, List.length_replicate]; omega
  · rw [encUnary_apply, List.length_replicate]; exact (hout p).trans (by omega)

/-- True linear-time unary subtraction via 1-state `ZipTransducer`. -/
private def unarySubZip : ZipTransducer Unit where
  q₀ := ()
  step _
    | (some _, none) => ((), [true])
    | _ => ((), [])
  final _ := []
  length_step_le _ x := by rcases x with ⟨_ | _, _ | _⟩ <;> simp
  length_final_le _ := by simp

private theorem run_unarySubZip (a b : ℕ) :
    unarySubZip.run () (encUnary a) (encUnary b) = encUnary (a - b) := by
  have hfin : unarySubZip.final () = [] := rfl
  have hnc : unarySubZip.step () (none, some true) = ((), []) := rfl
  have hcn : unarySubZip.step () (some true, none) = ((), [true]) := rfl
  have hcc : unarySubZip.step () (some true, some true) = ((), []) := rfl
  induction a generalizing b with
  | zero =>
    induction b with
    | zero =>
      simp only [encUnary_apply, List.replicate_zero, ZipTransducer.run_nil_nil, hfin,
        Nat.zero_sub]
    | succ b ih =>
      simp only [encUnary_apply, List.replicate_zero, List.replicate_succ,
        ZipTransducer.run_nil_cons, hnc, List.nil_append, Nat.zero_sub] at ih ⊢
      exact ih
  | succ a ih =>
    cases b with
    | zero =>
      simp only [encUnary_apply, List.replicate_succ, List.replicate_zero,
        ZipTransducer.run_cons_nil, hcn, Nat.sub_zero, List.singleton_append]
      exact congrArg (true :: ·)
        (by simpa only [encUnary_apply, List.replicate_zero, Nat.sub_zero] using ih 0)
    | succ b =>
      simp only [encUnary_apply, List.replicate_succ, ZipTransducer.run_cons_cons, hcc,
        List.nil_append, Nat.succ_sub_succ]
      exact ih b

private theorem computableInO_unarySub :
    ComputableInO (fun p : ℕ × ℕ => p.1 - p.2) (encProd encUnary encUnary) encUnary
      (fun p => p.1 + p.2) (fun p => p.1 + p.2) :=
  computableInO_unaryZip unarySubZip (fun p => (run_unarySubZip p.1 p.2).symm)
    fun p => Nat.sub_le_of_le_add (by omega)

/-- True linear-time unary maximum via 1-state `ZipTransducer`. -/
private def unaryMaxZip : ZipTransducer Unit where
  q₀ := ()
  step _
    | (none, none) => ((), [])
    | _ => ((), [true])
  final _ := []
  length_step_le _ x := by rcases x with ⟨_ | _, _ | _⟩ <;> simp
  length_final_le _ := by simp

private theorem run_unaryMaxZip (a b : ℕ) :
    unaryMaxZip.run () (encUnary a) (encUnary b) = encUnary (max a b) := by
  have hfin : unaryMaxZip.final () = [] := rfl
  have hnc : unaryMaxZip.step () (none, some true) = ((), [true]) := rfl
  have hcn : unaryMaxZip.step () (some true, none) = ((), [true]) := rfl
  have hcc : unaryMaxZip.step () (some true, some true) = ((), [true]) := rfl
  induction a generalizing b with
  | zero =>
    induction b with
    | zero =>
      simp only [encUnary_apply, List.replicate_zero, ZipTransducer.run_nil_nil, hfin, max_self]
    | succ b ih =>
      simp only [encUnary_apply, List.replicate_zero, List.replicate_succ,
        ZipTransducer.run_nil_cons, hnc, List.singleton_append, Nat.zero_max]
      exact congrArg (true :: ·)
        (by simpa only [encUnary_apply, List.replicate_zero, Nat.zero_max] using ih)
  | succ a ih =>
    cases b with
    | zero =>
      simp only [encUnary_apply, List.replicate_succ, List.replicate_zero,
        ZipTransducer.run_cons_nil, hcn, Nat.max_zero, List.singleton_append]
      exact congrArg (true :: ·)
        (by simpa only [encUnary_apply, List.replicate_zero, Nat.max_zero] using ih 0)
    | succ b =>
      simp only [encUnary_apply, List.replicate_succ, ZipTransducer.run_cons_cons, hcc,
        List.singleton_append, Nat.succ_max_succ]
      exact congrArg (true :: ·) (ih b)

private theorem computableInO_unaryMax :
    ComputableInO (fun p : ℕ × ℕ => max p.1 p.2) (encProd encUnary encUnary) encUnary
      (fun p => p.1 + p.2) (fun p => p.1 + p.2) :=
  computableInO_unaryZip unaryMaxZip (fun p => (run_unaryMaxZip p.1 p.2).symm)
    fun p => max_le (by omega) (by omega)

/-- Repeat a fixed constant bit-word `w` (any length, including `> 2`) `m` times in `O(m + 1)`
time using `iterate_unary_stream_sum`. -/
private theorem computableInO_repeatConst (w : List Bool) :
    ComputableInO (fun m : ℕ => (List.replicate m w).flatten) encUnary encBits
      (fun m => m) (fun m => m) := by
  let encU : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩
  have hlenU (u : Unit) : (encU u).length = 0 := rfl
  obtain ⟨cN, hN⟩ := computableInTimeAndSpace_of_const (α := Unit) (encIn := encU)
    (encOut := encU) ()
  obtain ⟨cE, hE⟩ := computableInTimeAndSpace_of_const (α := Unit) (encIn := encU)
    (encOut := encBits) w
  obtain ⟨cF, hF⟩ := computableInTimeAndSpace_of_const (α := Unit) (encIn := encU)
    (encOut := encBits) []
  obtain ⟨c, h⟩ := ComputableInTimeAndSpace.iterate_unary_stream_sum hN hE hF
    (R := fun _ _ => cN + cE + 1) (Q := fun _ => 0) (B := fun _ => 0)
    (fun _ _ _ => by simp only [hlenU]; omega)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ => by simp only [hlenU]; rfl)
  have heq (x : Unit × ℕ) :
      ((List.range x.2).map fun i =>
          Function.const Unit w ((Function.const Unit ())^[i] x.1)).flatten ++
        Function.const Unit [] ((Function.const Unit ())^[x.2] x.1) =
        (List.replicate x.2 w).flatten := by
    simp only [Function.const_apply, List.append_nil, List.map_const', List.length_range]
  have hbase : ComputableInO (fun x : Unit × ℕ => (List.replicate x.2 w).flatten)
      (encProd encU encUnary) encBits (fun x => x.2) (fun x => x.2) :=
    (ComputableInO.of_bounds h (c * (cF + cN + cE + 2) + w.length)
      (fun x => by
        have h1 : cF + ∑ i ∈ Finset.range x.2, (cN + cE + 1) + 0 + 1 ≤
            (cF + cN + cE + 2) * (x.2 + 1) := by
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
          nlinarith
        exact ((Nat.mul_le_mul_left c h1).trans_eq (Nat.mul_assoc _ _ _).symm).trans
          (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
      (fun x => by
        have h1 : 0 + 0 + 0 + 1 ≤ (cF + cN + cE + 2) * (x.2 + 1) := by nlinarith
        exact ((Nat.mul_le_mul_left c h1).trans_eq (Nat.mul_assoc _ _ _).symm).trans
          (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
      (fun x => by
        rw [encBits_apply, heq x, List.length_flatten, List.map_replicate, List.sum_replicate,
          smul_eq_mul]
        have h1 : x.2 * w.length ≤ w.length * (x.2 + 1) := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
        exact h1.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))).of_enc_eq
      fun x => by simp only [heq x]
  have hpair : ComputableInO (fun m : ℕ => ((), m)) encUnary (encProd encU encUnary)
      (fun m => m) (fun m => m) :=
    (ComputableInO.const (encIn := encUnary) (encMid := encU) ()).prod
      (ComputableInO.of_eq fun _ => rfl)
    |>.mono 2 (fun m => by rw [encUnary_apply, List.length_replicate]; omega)
      (fun m => by rw [encUnary_apply, List.length_replicate]; omega)
  exact (hbase.comp hpair).mono 2 (fun _ => by omega) (fun _ => by omega)

/-- Repeat a runtime bit-word `w` `k` times in `O(k * (w.length + 1) + w.length)` time using
`iterate_unary_stream_sum`. -/
private theorem computableInO_repeatWord :
    ComputableInO (fun p : List Bool × ℕ => (List.replicate p.2 p.1).flatten)
      (encProd encBits encUnary) encBits
      (fun p => p.2 * (p.1.length + 1) + p.1.length)
      (fun p => p.2 * (p.1.length + 1) + p.1.length) := by
  have hid : ComputableInTimeAndSpace (id : List Bool → List Bool) encBits encBits
      (fun w => 2 * w.length + 4) (fun _ => 0) :=
    (computableTidilyInTimeAndSpace_id (enc := encBits)).computableInTimeAndSpace.mono
      (fun w => by simp only [encBits_apply]; rfl) (fun _ => le_rfl)
  obtain ⟨cF, hF⟩ := computableInTimeAndSpace_of_const (α := List Bool)
    (encIn := encBits) (encOut := encBits) []
  obtain ⟨c, h⟩ := ComputableInTimeAndSpace.iterate_unary_stream_sum hid hid hF
    (R := fun p _ => 6 * p.1.length + 9) (Q := fun _ => 0) (B := fun p => p.1.length)
    (fun p i _ => by simp only [Function.iterate_id, encBits_apply, id_eq]; omega)
    (fun _ _ _ => le_rfl)
    (fun p _ _ => by simp only [Function.iterate_id, encBits_apply, id_eq]; rfl)
  have heq (p : List Bool × ℕ) :
      ((List.range p.2).map fun i => id (id^[i] p.1)).flatten ++
        Function.const (List Bool) [] (id^[p.2] p.1) =
        (List.replicate p.2 p.1).flatten := by
    simp only [id_eq, Function.iterate_id, Function.const_apply, List.append_nil,
      List.map_const', List.length_range]
  exact (ComputableInO.of_bounds h (c * (cF + 11) + 1)
    (fun p => by
      set U := p.2 * (p.1.length + 1) + p.1.length + 1
      have hcF : cF ≤ cF * U := Nat.le_mul_of_pos_right cF (by omega)
      have h0 : p.2 * (6 * p.1.length + 9) + p.1.length + 1 ≤ 11 * U := by
        dsimp only [U]; nlinarith
      have h1 : cF + ∑ i ∈ Finset.range p.2, (6 * p.1.length + 9) + p.1.length + 1 ≤
          (cF + 11) * U := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
        exact (by omega : cF + p.2 * (6 * p.1.length + 9) + p.1.length + 1 ≤
          cF * U + 11 * U).trans_eq (by ring)
      exact ((Nat.mul_le_mul_left c h1).trans_eq (Nat.mul_assoc _ _ _).symm).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    (fun p => by
      set U := p.2 * (p.1.length + 1) + p.1.length + 1
      have h0 : 0 + 0 + p.1.length + 1 ≤ 11 * U := by
        dsimp only [U]; omega
      have h1 : 0 + 0 + p.1.length + 1 ≤ (cF + 11) * U :=
        h0.trans (Nat.mul_le_mul_right U (by omega))
      exact ((Nat.mul_le_mul_left c h1).trans_eq (Nat.mul_assoc _ _ _).symm).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    (fun p => by
      rw [encBits_apply, heq p, List.length_flatten, List.map_replicate, List.sum_replicate,
        smul_eq_mul]
      have h1 : p.2 * p.1.length ≤ 1 * (p.2 * (p.1.length + 1) + p.1.length + 1) := by nlinarith
      exact h1.trans (Nat.mul_le_mul_right _ (Nat.le_add_left 1 _)))).of_enc_eq
    fun p => by simp only [heq p]

/-- Stream a bit list `u`, replacing each bit with constant multi-bit word `wF` or `wT`
(`O(u.length + 1)` time, `O(1)` raw workspace). -/
private theorem computableInO_mapBitsConst (wF wT : List Bool) :
    ComputableInO (fun u : List Bool => u.flatMap fun b => if b then wT else wF) encBits encBits
      (fun u => u.length) (fun u => u.length) := by
  let encU : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩
  have hlenU (u : Unit) : (encU u).length = 0 := rfl
  obtain ⟨cI, hI⟩ := computableInTimeAndSpace_of_const (α := List Bool) (encIn := encBits)
    (encOut := encU) ()
  obtain ⟨cN, hN⟩ := computableInTimeAndSpace_of_const (α := Unit × Bool)
    (encIn := encProd encU encBool) (encOut := encU) ()
  obtain ⟨cE, hE⟩ := computableInTimeAndSpace_of_finite (encIn := encProd encU encBool)
    (encOut := encBits) (fun p : Unit × Bool => if p.2 then wT else wF)
  obtain ⟨cF, hF⟩ := computableInTimeAndSpace_of_const (α := Unit) (encIn := encU)
    (encOut := encBits) []
  let reader : InputReader Bool Unit := ⟨(), fun _ b => (none, some b)⟩
  obtain ⟨c, h⟩ := ComputableInTimeAndSpace.streamFold reader (fun b => [b])
    (fun _ => List.cons_ne_nil _ _) (fun _ _ => by simp [reader, InputReader.read])
    (encA := encBool) id (fun _ => by simp)
    hI.computableTidilyInTimeAndSpace.computableInTimeAndSpace
    hN.computableTidilyInTimeAndSpace.computableInTimeAndSpace
    hE.computableTidilyInTimeAndSpace.computableInTimeAndSpace
    hF.computableTidilyInTimeAndSpace.computableInTimeAndSpace
    (g := fun u : List Bool => u.flatMap fun b => if b then wT else wF)
    (fun u => by
      dsimp only [Function.const_apply, id_eq]
      rw [encBits_apply, encBits_apply, List.append_nil]
      induction u with
      | nil => rfl
      | cons b u ih =>
        simp only [streamEmit, Function.const_apply, List.flatMap_cons, encBits_apply, ih])
    (tMax := fun _ => (2 * cN + 2) + (2 * cE + 2)) (sMax := fun _ => 0) (lMax := fun _ => 1)
    (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun _ _ _ => by simp only [hlenU]; omega)
    (fun _ _ _ => le_rfl)
  exact ComputableInO.of_bounds h (c * (2 * cI + 2 * cF + 2 * cN + 2 * cE + 12) +
      max wF.length wT.length)
    (fun u => by
      have h1 : 2 * cI + 2 + (2 * cF + 2) + (encBits u).length +
          (id u).length * (2 * cN + 2 + (2 * cE + 2) + 1 + 1) + 1 + 1 ≤
          (2 * cI + 2 * cF + 2 * cN + 2 * cE + 12) * (u.length + 1) := by
        rw [encBits_apply, id_eq]
        nlinarith
      exact ((Nat.mul_le_mul_left c h1).trans_eq (Nat.mul_assoc _ _ _).symm).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    (fun u => by
      have h1 : 0 + 0 + 0 + 1 + 1 ≤
          (2 * cI + 2 * cF + 2 * cN + 2 * cE + 12) * (u.length + 1) := by nlinarith
      exact ((Nat.mul_le_mul_left c h1).trans_eq (Nat.mul_assoc _ _ _).symm).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    (fun u => by
      have hl : (u.flatMap fun b => if b then wT else wF).length ≤
          u.length * max wF.length wT.length := by
        induction u with
        | nil => simp
        | cons b u ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> omega
      rw [encBits_apply]
      have h1 : u.length * max wF.length wT.length ≤ max wF.length wT.length * (u.length + 1) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
      exact hl.trans (h1.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))))

/-- Lift `ComputableInO` to `ComputableTidilyInTimeAndSpace` via `NormalForm.exactBounds`. -/
private theorem toTidy {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} {T S : α → ℕ} (h : ComputableInO f encIn encOut T S) :
    ∃ c, ComputableTidilyInTimeAndSpace f encIn encOut
      (fun a => c * (T a + 1)) (fun a => c * (S a + 1)) := by
  obtain ⟨c₁, h₁, _⟩ := h
  obtain ⟨c₂, _, k, Q, hfin, tm, htm⟩ := Internal.NormalForm.exactBounds h₁
  refine ⟨c₂ * (c₁ + 1), ⟨k, Q, hfin, tm, fun a => (htm a).mono ?_ ?_⟩⟩ <;> nlinarith

private theorem foldl_max_length (l : List (List Bool)) (acc : ℕ) :
    l.foldl (fun a v => max a v.length) acc = max acc (listMax List.length l) := by
  induction l generalizing acc with
  | nil => simp [listMax]
  | cons v l ih => simp [listMax, ih, max_assoc]

private theorem listMax_length_le_encList (l : List (List Bool)) :
    listMax List.length l ≤ (encList encBits l).length := by
  induction l with
  | nil => simp [listMax]
  | cons v l ih =>
    rw [listMax, List.map_cons, List.foldr_cons, encList_cons, List.length_append,
      length_delimit, encBits_apply]
    change max v.length (listMax List.length l) ≤ 2 * v.length + 1 + (encList encBits l).length
    omega

/-- Undelimit the second component of `(s, u)` under `encProd encS (encDelimited encBits)`. -/
private theorem computableInO_undelimitSnd {S : Type} (encS : S ↪ List Bool) :
    ComputableInO (fun q : S × List Bool => q.2) (encProd encS (encDelimited encBits)) encBits
      (fun q => (encProd encS (encDelimited encBits) q).length)
      (fun q => (encProd encS (encDelimited encBits) q).length) :=
  (ComputableInO.undelimit' ((ComputableInO.snd encS (encDelimited encBits)).of_enc_eq
    (encC := encBits) (g := fun q => delimit q.2) fun _ => by simp)).of_enc_eq
    fun _ => by simp [undelimit_delimit]

/-- Compute `listMax List.length l` in unary in true linear time
`O(l.length * (d + 1) + |encList encBits l|)` via `rawFrameReader` + `unaryMaxZip`. -/
private theorem computableInO_listMaxLengthUnary :
    ComputableInO (listMax List.length : List (List Bool) → ℕ) (encList encBits) encUnary
      (fun l => l.length * (listMax List.length l + 1) + (encList encBits l).length)
      (fun l => listMax List.length l + (encList encBits l).length) := by
  let encA : List Bool ↪ List Bool := encDelimited encBits
  have hstepO : ComputableInO (fun q : ℕ × List Bool => max q.1 q.2.length)
      (encProd encUnary encA) encUnary
      (fun q => q.1 + q.2.length) (fun q => q.1 + q.2.length) := by
    have hlen (q : ℕ × List Bool) :
        (encProd encUnary encA q).length = 2 * q.1 + 1 + (2 * q.2.length + 1) := by
      rw [length_encProd, encUnary_apply, List.length_replicate, encDelimited_apply,
        length_delimit, encBits_apply]
    exact (computableInO_unaryMax.comp ((ComputableInO.fst encUnary encA).prod
      (ComputableInO.bitsLengthUnary' (computableInO_undelimitSnd encUnary)))).mono 12
      (fun q => by rw [hlen]; omega) (fun q => by rw [hlen]; omega)
  obtain ⟨cN, hN⟩ := toTidy hstepO
  obtain ⟨cE, hE⟩ := computableInTimeAndSpace_of_const (α := ℕ × List Bool)
    (encIn := encProd encUnary encA) (encOut := encBits) []
  have hst_le (x : ℕ × List (List Bool)) (j : ℕ) :
      streamState x.1 (fun q : ℕ × List Bool => max q.1 q.2.length) x.2 j ≤
        max x.1 (listMax List.length x.2) := by
    rw [streamState, foldl_max_length]
    exact max_le (le_max_left _ _)
      ((listMax_le fun v hv => le_listMax (List.mem_of_mem_take hv)).trans (le_max_right _ _))
  obtain ⟨c, h⟩ := ComputableInTimeAndSpace.streamFold_pair_sum
    (encA := encA) (encS := encUnary) (encE := encBits) (encF := encUnary)
    (encIn := encProd encUnary (encList encBits)) (encOut := encUnary)
    rawFrameReader delimit (fun _ => by simp [delimit]) read_rawFrameReader
    Prod.fst Prod.snd (fun _ => rfl)
    hN.computableInTimeAndSpace hE.computableTidilyInTimeAndSpace.computableInTimeAndSpace
    (computableTidilyInTimeAndSpace_id (enc := encUnary)).computableInTimeAndSpace
    (g := fun x : ℕ × List (List Bool) => max x.1 (listMax List.length x.2))
    (fun x => by
      have hcb : (fun p : ℕ × List Bool => encBits (Function.const (ℕ × List Bool) [] p)) =
          fun _ => [] := rfl
      rw [hcb, streamEmit_const_nil, List.nil_append, id_eq, streamState, List.take_length,
        foldl_max_length])
    (roundCost := fun x _ => (2 * cN + 2 * cE + 10) * (max x.1 (listMax List.length x.2) + 1))
    (sMax := fun x => 2 * cN * (max x.1 (listMax List.length x.2) + 1))
    (lMax := fun x => 2 * max x.1 (listMax List.length x.2) + 1)
    (fun x j hj => by
      have hv := (le_listMax (f := List.length) (List.getElem_mem hj)).trans
        (le_max_right x.1 (listMax List.length x.2))
      simp only [encUnary_apply, List.length_replicate, encA, encDelimited_apply, length_delimit,
        encBits_apply]
      nlinarith [hst_le x j, hst_le x (j + 1)])
    (fun x j hj => by
      have hv := (le_listMax (f := List.length) (List.getElem_mem hj)).trans
        (le_max_right x.1 (listMax List.length x.2))
      nlinarith [hst_le x j])
    (fun x j _ => by
      rw [encUnary_apply, List.length_replicate]
      have := hst_le x j
      omega)
    (fun x j hj => by
      have hv := le_listMax (f := List.length) (List.getElem_mem hj)
      simp only [encA, encDelimited_apply, length_delimit, encBits_apply]
      omega)
  have hpair : ComputableInO (fun l : List (List Bool) => (0, l)) (encList encBits)
      (encProd encUnary (encList encBits))
      (fun l => (encList encBits l).length) (fun l => (encList encBits l).length) :=
    ((ComputableInO.const (encMid := encUnary) 0).prod (ComputableInO.of_eq fun _ => rfl)).mono 2
      (fun _ => by omega) (fun _ => by omega)
  have hwrap : ComputableInO (fun x : ℕ × List (List Bool) => max x.1 (listMax List.length x.2))
      (encProd encUnary (encList encBits)) encUnary
      (fun x => x.2.length * (max x.1 (listMax List.length x.2) + 1) +
        (encProd encUnary (encList encBits) x).length)
      (fun x => max x.1 (listMax List.length x.2)) :=
    ComputableInO.of_bounds h (c * (2 * cN + 2 * cE + 20) + 1)
      (fun x => by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, streamState, List.take_length,
          foldl_max_length, length_encProd, encUnary_apply, List.length_replicate]
        set m := max x.1 (listMax List.length x.2)
        have hm_le : m ≤ x.1 + (encList encBits x.2).length :=
          max_le (Nat.le_add_right _ _)
            ((listMax_length_le_encList x.2).trans (Nat.le_add_left _ _))
        have h1 : 2 * m + 4 + (2 * x.1 + 1 + (encList encBits x.2).length) +
            x.2.length * ((2 * cN + 2 * cE + 10) * (m + 1)) + (2 * m + 1) + 1 ≤
            (2 * cN + 2 * cE + 20) * (x.2.length * (m + 1) + (2 * x.1 + 1 +
              (encList encBits x.2).length) + 1) := by nlinarith
        nlinarith)
      (fun x => by
        set m := max x.1 (listMax List.length x.2)
        have h1 : 0 + 2 * cN * (m + 1) + (2 * m + 1) + 1 ≤
            (2 * cN + 2 * cE + 20) * (m + 1) := by nlinarith
        exact (Nat.mul_le_mul_left c h1).trans (by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.le_succ _)))
      (fun x => by
        rw [encUnary_apply, List.length_replicate]
        exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  exact ((hwrap.comp hpair).mono 4
    (fun l => by
      simp only [Nat.zero_max, length_encProd, encUnary_apply, List.length_replicate]
      omega)
    (fun l => by
      simp only [Nat.zero_max]
      omega)).of_enc_eq fun l => by simp

/-- Constant encoded gadget fragments over `encList (encFinEnum (Fin 6))`. -/
private def wSym (c : Fin 6) : List Bool := delimit (encF6 c)
private def w2_4 : List Bool := encList encF6 (List.replicate 4 2)
private def wA_false : List Bool := encList encF6 (List.replicate 4 2 ++ [0, 1, 0])
private def wA_true : List Bool := encList encF6 (List.replicate 4 2 ++ [1, 1, 1])
private def wB_false : List Bool := encList encF6 (List.replicate 4 2 ++ [1, 0, 1])
private def wB_true : List Bool := encList encF6 (List.replicate 4 2 ++ [0, 0, 0])

private theorem encList_replicate_eq (c : Fin 6) (k : ℕ) :
    encList encF6 (List.replicate k c) = (List.replicate k (wSym c)).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, encList_cons, ih, List.replicate_succ, List.flatten_cons]; rfl

private theorem flatten_replicate_flatten (d a : ℕ) (w : List Bool) :
    (List.replicate d (List.replicate a w).flatten).flatten =
      (List.replicate (a * d) w).flatten := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.mul_succ, Nat.add_comm (a * d) a,
      List.replicate_add, List.flatten_append]

private theorem encList_replicate_linear (c : Fin 6) (a b d : ℕ) :
    encList encF6 (List.replicate (a * d + b) c) =
      (List.replicate d (List.replicate a (wSym c)).flatten).flatten ++
        (List.replicate b (wSym c)).flatten := by
  rw [encList_replicate_eq, List.replicate_add, List.flatten_append, flatten_replicate_flatten]

/-- Emit `encList encF6 (List.replicate (a * d + b) c)` in `O(d + 1)` time from unary `d`. -/
private theorem computableInO_repSymLinear (c : Fin 6) (a b : ℕ) :
    ComputableInO (fun d : ℕ => encList encF6 (List.replicate (a * d + b) c)) encUnary encBits
      (fun d => d) (fun d => d) :=
  ((computableInO_repeatConst (List.replicate a (wSym c)).flatten).append
    (ComputableInO.const (List.replicate b (wSym c)).flatten)
    (fun d => by rw [encBits_apply, encBits_apply, encBits_apply, encList_replicate_linear])).mono 2
    (fun d => by rw [encUnary_apply, List.length_replicate]; omega)
    (fun d => by rw [encUnary_apply, List.length_replicate]; omega)

private def bodyAWord (d : ℕ) (u : List Bool) : List Bool :=
  encList encF6 (List.replicate (14 * d + 9) 5) ++
    encList encF6 (List.replicate (6 * d + 3) 3) ++
    (u.flatMap fun a => if a then wA_true else wA_false) ++
    (List.replicate (d - u.length) wA_false).flatten ++
    w2_4

private def bodyBWord (d : ℕ) (v : List Bool) : List Bool :=
  encList encF6 (List.replicate (14 * d + 9) 4) ++
    encList encF6 (List.replicate (14 * d + 9) 5) ++
    (v.flatMap fun b => if b then wB_true else wB_false) ++
    (List.replicate (d - v.length) wB_false).flatten ++
    w2_4 ++
    encList encF6 (List.replicate (6 * d + 3) 3)

private def streamXMidWord (d : ℕ) : Bool → List (List Bool) → List Bool
  | _, [] => []
  | true, u :: us => bodyAWord d u ++ streamXMidWord d false us
  | false, u :: us => encList encF6 (List.replicate (14 * d + 9) 4) ++ bodyAWord d u ++
      streamXMidWord d false us

private theorem streamXMidWord_false_eq (d : ℕ) (us : List (List Bool)) :
    streamXMidWord d false us =
      us.flatMap fun u' => encList encF6 (List.replicate (14 * d + 9) 4) ++ bodyAWord d u' := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [streamXMidWord, ih, List.append_assoc]

/-- Shared streaming transducer bound over `(s, l : S × List (List Bool))` when `dim s` is
invariant across `next`, `(encS s).length ≤ dim s + 4`, and both `next` and `emit` run in
`O(dim s + u.length)` time and space. -/
private theorem computableInO_streamBitsList {S : Type} (encS : S ↪ List Bool) (dim : S → ℕ)
    (hSlen : ∀ s, (encS s).length ≤ dim s + 4)
    (next : S × List Bool → S) (emit : S × List Bool → List Bool)
    (g : S × List (List Bool) → List Bool)
    (hdim : ∀ s l j, dim (streamState s next l j) = dim s)
    (hnextO : ComputableInO next (encProd encS (encDelimited encBits)) encS
      (fun q => dim q.1 + q.2.length) (fun q => dim q.1 + q.2.length))
    (hemitO : ComputableInO emit (encProd encS (encDelimited encBits)) encBits
      (fun q => dim q.1 + q.2.length) (fun q => dim q.1 + q.2.length))
    (hg : ∀ y, g y = streamEmit next emit y.1 y.2) :
    ComputableInO g (encProd encS (encList encBits)) encBits
      (fun y => y.2.length * (dim y.1 + listMax List.length y.2 + 1) +
        (encList encBits y.2).length + dim y.1)
      (fun y => y.2.length * (dim y.1 + listMax List.length y.2 + 1) +
        (encList encBits y.2).length + dim y.1) := by
  let encA : List Bool ↪ List Bool := encDelimited encBits
  obtain ⟨cN, hN⟩ := toTidy hnextO
  obtain ⟨cE, hE⟩ := toTidy hemitO
  obtain ⟨cF, hF⟩ := computableInTimeAndSpace_of_const (α := S) (encIn := encS)
    (encOut := encBits) []
  obtain ⟨c, h⟩ := ComputableInTimeAndSpace.streamFold_pair_sum
    (encA := encA) (encS := encS) (encE := encBits) (encF := encBits)
    (encIn := encProd encS (encList encBits)) (encOut := encBits)
    rawFrameReader delimit (fun _ => by simp [delimit]) read_rawFrameReader
    Prod.fst Prod.snd (fun _ => rfl)
    hN.computableInTimeAndSpace hE.computableInTimeAndSpace
    hF.computableTidilyInTimeAndSpace.computableInTimeAndSpace
    (g := g)
    (fun y => by simp only [encBits_apply, Function.const_apply, List.append_nil, hg])
    (roundCost := fun y _ => (cN + cE + 14) * (dim y.1 + listMax List.length y.2 + 1))
    (sMax := fun y => (cN + cE) * (dim y.1 + listMax List.length y.2 + 1))
    (lMax := fun y => 2 * (dim y.1 + listMax List.length y.2) + 4)
    (fun y j hj => by
      have hv := le_listMax (f := List.length) (List.getElem_mem hj)
      have h0 := (hSlen (streamState y.1 next y.2 j)).trans_eq (congrArg (· + 4) (hdim y.1 y.2 j))
      have h1 := (hSlen (streamState y.1 next y.2 (j + 1))).trans_eq
        (congrArg (· + 4) (hdim y.1 y.2 (j + 1)))
      have hd0 := hdim y.1 y.2 j
      simp only [encA, encDelimited_apply, length_delimit, encBits_apply]
      nlinarith)
    (fun y j hj => by
      have hv := le_listMax (f := List.length) (List.getElem_mem hj)
      rw [hdim y.1 y.2 j]
      nlinarith)
    (fun y j _ => by
      have h0 := (hSlen (streamState y.1 next y.2 j)).trans_eq (congrArg (· + 4) (hdim y.1 y.2 j))
      omega)
    (fun y j hj => by
      have hv := le_listMax (f := List.length) (List.getElem_mem hj)
      simp only [encA, encDelimited_apply, length_delimit, encBits_apply]
      omega)
  have hbd (y : S × List (List Bool)) :
      2 * cF + 2 + (encProd encS (encList encBits) y).length +
        (∑ i ∈ Finset.range y.2.length, (cN + cE + 14) * (dim y.1 + listMax List.length y.2 + 1)) +
        (2 * (dim y.1 + listMax List.length y.2) + 4) + 1 ≤
        (cN + cE + 2 * cF + 28) *
          (y.2.length * (dim y.1 + listMax List.length y.2 + 1) +
            (encList encBits y.2).length + dim y.1 + 1) := by
    have hml := listMax_length_le_encList y.2
    have hsl := hSlen y.1
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, length_encProd]
    set K := dim y.1 + listMax List.length y.2 + 1
    have hsum : y.2.length * ((cN + cE + 14) * K) ≤ (cN + cE + 2 * cF + 28) * (y.2.length * K) := by
      rw [← Nat.mul_assoc, Nat.mul_comm y.2.length, Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have hrest : 2 * cF + 2 + (2 * (encS y.1).length + 1 + (encList encBits y.2).length) +
        (2 * (dim y.1 + listMax List.length y.2) + 4) + 1 ≤
        (cN + cE + 2 * cF + 28) * ((encList encBits y.2).length + dim y.1 + 1) := by nlinarith
    have hrhs : (cN + cE + 2 * cF + 28) *
          (y.2.length * K + (encList encBits y.2).length + dim y.1 + 1) =
        (cN + cE + 2 * cF + 28) * (y.2.length * K) +
          (cN + cE + 2 * cF + 28) * ((encList encBits y.2).length + dim y.1 + 1) := by ring
    rw [hrhs]
    omega
  refine ComputableInO.of_bounds h (c * (cN + cE + 2 * cF + 28))
    (fun y => (Nat.mul_le_mul_left c (hbd y)).trans_eq (Nat.mul_assoc _ _ _).symm)
    (fun y => ?_)
    (fun y => (let ⟨_, _, _, _, htm⟩ := h; (htm y).length_output_le).trans
      ((Nat.mul_le_mul_left c (hbd y)).trans_eq (Nat.mul_assoc _ _ _).symm))
  have hml := listMax_length_le_encList y.2
  have h1 : 0 + (cN + cE) * (dim y.1 + listMax List.length y.2 + 1) +
      (2 * (dim y.1 + listMax List.length y.2) + 4) + 1 ≤
      (cN + cE + 2 * cF + 28) *
        (y.2.length * (dim y.1 + listMax List.length y.2 + 1) +
          (encList encBits y.2).length + dim y.1 + 1) := by
    have hle : dim y.1 + listMax List.length y.2 + 1 ≤
        y.2.length * (dim y.1 + listMax List.length y.2 + 1) +
          (encList encBits y.2).length + dim y.1 + 1 := by omega
    nlinarith
  exact (Nat.mul_le_mul_left c h1).trans_eq (Nat.mul_assoc _ _ _).symm

/-- Stream `xMid` over `(d, p.1)` in true linear time `O(p.1.length * (d + 1) + |enc p.1| + d)`.
-/
private theorem computableInO_streamXMid :
    ComputableInO (fun x : ℕ × List (List Bool) => streamXMidWord x.1 true x.2)
      (encProd encUnary (encList encBits)) encBits
      (fun x => x.2.length * (x.1 + listMax List.length x.2 + 1) +
        (encList encBits x.2).length + x.1)
      (fun x => x.2.length * (x.1 + listMax List.length x.2 + 1) +
        (encList encBits x.2).length + x.1) := by
  let encS : Bool × ℕ ↪ List Bool := encProd encBool encUnary
  let encA : List Bool ↪ List Bool := encDelimited encBits
  let encInR := encProd encS encA
  have hst := ComputableInO.fst encS encA
  have hfirst := (ComputableInO.fst encBool encUnary).comp_linear hst
  have hd := (ComputableInO.snd encBool encUnary).comp_linear hst
  have hu := computableInO_undelimitSnd encS
  have hrem := computableInO_unarySub.comp (hd.prod (ComputableInO.bitsLengthUnary' hu))
  let emitFn : (Bool × ℕ) × List Bool → List Bool := fun q =>
    (if q.1.1 then [] else encList encF6 (List.replicate (14 * q.1.2 + 9) 4)) ++ bodyAWord q.1.2 q.2
  have hlenR (q : (Bool × ℕ) × List Bool) :
      (encProd encS (encDelimited encBits) q).length =
        2 * (3 + q.1.2) + 1 + (2 * q.2.length + 1) := by
    simp only [encS, length_encProd, encBool_apply, List.length_singleton,
      encUnary_apply, List.length_replicate, encDelimited_apply, length_delimit, encBits_apply]
  have hemitO : ComputableInO emitFn encInR encBits
      (fun q => q.1.2 + q.2.length) (fun q => q.1.2 + q.2.length) :=
    (((((hfirst.ite (ComputableInO.const ([] : List Bool))
        ((computableInO_repSymLinear 4 14 9).comp hd)).bitsAppend'
        ((computableInO_repSymLinear 5 14 9).comp hd)).bitsAppend'
        ((computableInO_repSymLinear 3 6 3).comp hd)).bitsAppend'
        ((computableInO_mapBitsConst wA_false wA_true).comp hu)).bitsAppend'
        ((computableInO_repeatConst wA_false).comp hrem)).bitsAppend'
        (ComputableInO.const (encIn := encInR) (encMid := encBits) w2_4)
      |>.of_enc_eq (fun q => by simp [emitFn, bodyAWord, List.append_assoc])
      |>.mono 64
        (fun q => by
          simp only [encInR, encA, Function.comp_apply, hlenR]
          split_ifs <;> omega)
        (fun q => by
          simp only [encInR, encA, Function.comp_apply, hlenR]
          split_ifs <;> omega)
  have hnextO : ComputableInO (fun q : (Bool × ℕ) × List Bool => (false, q.1.2)) encInR encS
      (fun q => q.1.2 + q.2.length) (fun q => q.1.2 + q.2.length) :=
    ((ComputableInO.const false).prod hd).mono 16
      (fun q => by simp only [encA, hlenR]; omega)
      (fun q => by simp only [encA, hlenR]; omega)
  have hst_snd (s : Bool × ℕ) (l : List (List Bool)) (j : ℕ) :
      (streamState s (fun q : (Bool × ℕ) × List Bool => (false, q.1.2)) l j).2 = s.2 := by
    have : ∀ (xs : List (List Bool)) (t : Bool × ℕ),
        (xs.foldl (fun t _ => (false, t.2)) t).2 = t.2 := fun xs => by
      induction xs with
      | nil => intro _; rfl
      | cons _ xs ih => intro t; exact ih (false, t.2)
    exact this (l.take j) s
  have hwrap := computableInO_streamBitsList encS Prod.snd
    (fun s => by
      simp only [encS, length_encProd, encBool_apply, List.length_singleton, encUnary_apply,
        List.length_replicate]
      omega)
    (fun q => (false, q.1.2)) emitFn (fun y => streamXMidWord y.1.2 y.1.1 y.2)
    hst_snd hnextO hemitO fun ⟨⟨b, d⟩, l⟩ => by
      induction l generalizing b with
      | nil => rfl
      | cons u l ih => cases b <;> simp [streamEmit, streamXMidWord, emitFn, ih]
  have hinj : ComputableInO (fun x : ℕ × List (List Bool) => ((true, x.1), x.2))
      (encProd encUnary (encList encBits)) (encProd encS (encList encBits))
      (fun x => (encList encBits x.2).length + x.1)
      (fun x => (encList encBits x.2).length + x.1) :=
    (((ComputableInO.const true).prod (ComputableInO.fst encUnary (encList encBits))).prod
      (ComputableInO.snd encUnary (encList encBits))).mono 8
      (fun x => by rw [length_encProd, encUnary_apply, List.length_replicate]; omega)
      (fun x => by rw [length_encProd, encUnary_apply, List.length_replicate]; omega)
  exact (hwrap.comp hinj).mono 2 (fun _ => by dsimp only; omega) (fun _ => by dsimp only; omega)

/-- Stream `p.2.flatMap (bodyBWord d)` in true linear time
`O(p.2.length * (d + 1) + |enc p.2| + d)`. -/
private theorem computableInO_streamYBody :
    ComputableInO (fun x : ℕ × List (List Bool) => x.2.flatMap (bodyBWord x.1))
      (encProd encUnary (encList encBits)) encBits
      (fun x => x.2.length * (x.1 + listMax List.length x.2 + 1) +
        (encList encBits x.2).length + x.1)
      (fun x => x.2.length * (x.1 + listMax List.length x.2 + 1) +
        (encList encBits x.2).length + x.1) := by
  let encA : List Bool ↪ List Bool := encDelimited encBits
  let encInR := encProd encUnary encA
  have hd := ComputableInO.fst encUnary encA
  have hu := computableInO_undelimitSnd encUnary
  have hrem := computableInO_unarySub.comp (hd.prod (ComputableInO.bitsLengthUnary' hu))
  have hlenR (q : ℕ × List Bool) :
      (encProd encUnary (encDelimited encBits) q).length = 2 * q.1 + 1 + (2 * q.2.length + 1) := by
    simp only [length_encProd, encUnary_apply, List.length_replicate,
      encDelimited_apply, length_delimit, encBits_apply]
  have hemitO : ComputableInO (fun q : ℕ × List Bool => bodyBWord q.1 q.2) encInR encBits
      (fun q => q.1 + q.2.length) (fun q => q.1 + q.2.length) :=
    ((((((computableInO_repSymLinear 4 14 9).comp hd).bitsAppend'
        ((computableInO_repSymLinear 5 14 9).comp hd)).bitsAppend'
        ((computableInO_mapBitsConst wB_false wB_true).comp hu)).bitsAppend'
        ((computableInO_repeatConst wB_false).comp hrem)).bitsAppend'
        (ComputableInO.const (encIn := encInR) (encMid := encBits) w2_4)).bitsAppend'
        ((computableInO_repSymLinear 3 6 3).comp hd)
      |>.of_enc_eq (fun q => by simp [bodyBWord, List.append_assoc])
      |>.mono 64
        (fun q => by simp only [encInR, encA, hlenR, Function.comp_apply]; omega)
        (fun q => by simp only [encInR, encA, hlenR, Function.comp_apply]; omega)
  have hnextO : ComputableInO (fun q : ℕ × List Bool => q.1) encInR encUnary
      (fun q => q.1 + q.2.length) (fun q => q.1 + q.2.length) :=
    hd.mono 4
      (fun q => by simp only [encA, hlenR]; omega)
      (fun q => by simp only [encA, hlenR]; omega)
  exact computableInO_streamBitsList encUnary id
    (fun d => by simp only [encUnary_apply, List.length_replicate, id_eq]; omega)
    Prod.fst (fun q => bodyBWord q.1 q.2) (fun x => x.2.flatMap (bodyBWord x.1))
    (fun d l j => by simp [streamState]) hnextO hemitO fun ⟨d, l⟩ => by
      induction l with
      | nil => rfl
      | cons v l ih => simp [streamEmit, ih]

/-- Closed-form binary target formula `(3 * nA + nB - 1) * (14 * d + 9) + nA * (6 * d + 3) + 1`
(agrees with `ovToLCS_target_of_nonempty` for all `nA ≥ 1, nB ≥ 1`). -/
private def targetFormula (q : (ℕ × ℕ) × ℕ) : ℕ :=
  let nA := q.1.1; let nB := q.1.2; let d := q.2
  (nA + nA + nA + nB - 1) * (14 * d + 9) + nA * (6 * d + 3) + 1

private theorem targetFormula_eq_ovToLCS {p : List (List Bool) × List (List Bool)}
    (hp₁ : p.1 ≠ []) (hp₂ : p.2 ≠ []) :
    targetFormula ((p.1.length, p.2.length), OV.dim p) = (ovToLCS p).target := by
  rw [ovToLCS_target_of_nonempty hp₁ hp₂, targetFormula]
  have hnA : 1 ≤ p.1.length := List.length_pos_of_ne_nil hp₁
  zify [show 1 ≤ 2 * p.1.length + p.2.length by omega,
    show 1 ≤ p.1.length + p.1.length + p.1.length + p.2.length by omega]
  ring

private theorem computableInO_targetFormula :
    ComputableInO targetFormula (encProd (encProd encNat encNat) encNat) encNat
      (fun q => ((q.1.1 + q.1.2 + q.2).size + 1) ^ 3)
      (fun q => (q.1.1 + q.1.2 + q.2).size + 1) := by
  let encT := encProd (encProd encNat encNat) encNat
  have h1 := ComputableInO.fst (encProd encNat encNat) encNat
  have hnA := (ComputableInO.fst encNat encNat).comp_linear h1
  have hnB := (ComputableInO.snd encNat encNat).comp_linear h1
  have hd := ComputableInO.snd (encProd encNat encNat) encNat
  have addB {f g : (ℕ × ℕ) × ℕ → ℕ} {Tf Sf Tg Sg : (ℕ × ℕ) × ℕ → ℕ}
      (hf : ComputableInO f encT encNat Tf Sf) (hg : ComputableInO g encT encNat Tg Sg) :=
    ComputableInO.natAdd.comp (hf.prod hg)
  have mulB {f g : (ℕ × ℕ) × ℕ → ℕ} {Tf Sf Tg Sg : (ℕ × ℕ) × ℕ → ℕ}
      (hf : ComputableInO f encT encNat Tf Sf) (hg : ComputableInO g encT encNat Tg Sg) :=
    ComputableInO.natMul.comp (hf.prod hg)
  have h3A := addB (addB hnA hnA) hnA
  have hleft := ComputableInDegree.natPred.inO_one.comp_linear (addB h3A hnB)
  have h14d9 := addB (mulB (ComputableInO.const 14) hd) (ComputableInO.const 9)
  have h6d3 := addB (mulB (ComputableInO.const 6) hd) (ComputableInO.const 3)
  have hfull := addB (addB (mulB hleft h14d9) (mulB hnA h6d3)) (ComputableInO.const 1)
  have hsz_add (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
    rw [Nat.size_le]
    have ha : a < 2 ^ max a.size b.size :=
      (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hb : b < 2 ^ max a.size b.size :=
      (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    rw [pow_succ]; omega
  have hsz_mul (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    rw [Nat.size_le]
    calc a * b < 2 ^ a.size * 2 ^ b.size :=
          Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
      _ = 2 ^ (a.size + b.size) := (pow_add _ _ _).symm
  have hsq_le {a b k : ℕ} (h : a ≤ k * (b + 1)) : a ^ 2 ≤ k ^ 2 * (b + 1) ^ 3 :=
    (Nat.pow_le_pow_left h 2).trans (by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos b) (by decide)))
  have hcb_le {a b k : ℕ} (h : a ≤ k * (b + 1)) : a ^ 3 ≤ k ^ 3 * (b + 1) ^ 3 :=
    (Nat.pow_le_pow_left h 3).trans_eq (Nat.mul_pow k (b + 1) 3)
  refine hfull.mono 100000 (fun q => ?_) (fun q => ?_)
  all_goals
    set m := q.1.1 + q.1.2 + q.2
    have hA : q.1.1.size ≤ m.size := Nat.size_le_size (by omega)
    have hB : q.1.2.size ≤ m.size := Nat.size_le_size (by omega)
    have hD : q.2.size ≤ m.size := Nat.size_le_size (by omega)
    have hlenT : (encT q).length ≤ 7 * m.size + 3 := by
      simp only [encT, length_encProd, length_encNat_eq_size]; omega
    have h14 : (14 : ℕ).size = 4 := by decide
    have h9 : (9 : ℕ).size = 4 := by decide
    have h6 : (6 : ℕ).size = 3 := by decide
    have h3 : (3 : ℕ).size = 2 := by decide
    have h1 : (1 : ℕ).size = 1 := by decide
    have h2As : (q.1.1 + q.1.1).size ≤ m.size + 1 := (hsz_add _ _).trans (by omega)
    have h3As : (q.1.1 + q.1.1 + q.1.1).size ≤ m.size + 2 := (hsz_add _ _).trans (by omega)
    have hABs : (q.1.1 + q.1.1 + q.1.1 + q.1.2).size ≤ m.size + 3 :=
      (hsz_add _ _).trans (by omega)
    have hLs : (q.1.1 + q.1.1 + q.1.1 + q.1.2 - 1).size ≤ m.size + 3 :=
      (Nat.size_le_size (Nat.sub_le _ 1)).trans hABs
    have h14ms : (14 * q.2).size ≤ m.size + 4 := (hsz_mul _ _).trans (by omega)
    have h6ms : (6 * q.2).size ≤ m.size + 3 := (hsz_mul _ _).trans (by omega)
    have h14s : (14 * q.2 + 9).size ≤ m.size + 5 := (hsz_add _ _).trans (by omega)
    have h6s : (6 * q.2 + 3).size ≤ m.size + 4 := (hsz_add _ _).trans (by omega)
    have hP1s : ((q.1.1 + q.1.1 + q.1.1 + q.1.2 - 1) * (14 * q.2 + 9)).size ≤ 2 * m.size + 8 :=
      (hsz_mul _ _).trans (by omega)
    have hP2s : (q.1.1 * (6 * q.2 + 3)).size ≤ 2 * m.size + 4 := (hsz_mul _ _).trans (by omega)
    have hSs : ((q.1.1 + q.1.1 + q.1.1 + q.1.2 - 1) * (14 * q.2 + 9) +
        q.1.1 * (6 * q.2 + 3)).size ≤ 2 * m.size + 9 := (hsz_add _ _).trans (by omega)
    have hpow1 : m.size + 1 ≤ (m.size + 1) ^ 3 := Nat.le_self_pow (by decide) _
    have hc14 := hcb_le (b := m.size) (k := 10)
      (a := 2 * (14 : ℕ).size + 1 + q.2.size + 1) (by omega)
    have hc6 := hcb_le (b := m.size) (k := 8) (a := 2 * (6 : ℕ).size + 1 + q.2.size + 1) (by omega)
    have hcP1 := hcb_le (b := m.size) (k := 13)
      (a := 2 * (q.1.1 + q.1.1 + q.1.1 + q.1.2 - 1).size + 1 + (14 * q.2 + 9).size + 1) (by omega)
    have hcP2 := hcb_le (b := m.size) (k := 7)
      (a := 2 * q.1.1.size + 1 + (6 * q.2 + 3).size + 1) (by omega)
    have hsA2 := hsq_le (b := m.size) (k := 3) (a := 2 * q.1.1.size + 1 + q.1.1.size + 1) (by omega)
    have hs3A := hsq_le (b := m.size) (k := 4)
      (a := 2 * (q.1.1 + q.1.1).size + 1 + q.1.1.size + 1) (by omega)
    have hsAB := hsq_le (b := m.size) (k := 6)
      (a := 2 * (q.1.1 + q.1.1 + q.1.1).size + 1 + q.1.2.size + 1) (by omega)
    have hs14 := hsq_le (b := m.size) (k := 14)
      (a := 2 * (14 * q.2).size + 1 + (9 : ℕ).size + 1) (by omega)
    have hs6 := hsq_le (b := m.size) (k := 11)
      (a := 2 * (6 * q.2).size + 1 + (3 : ℕ).size + 1) (by omega)
    have hsS := hsq_le (b := m.size) (k := 22)
      (a := 2 * ((q.1.1 + q.1.1 + q.1.1 + q.1.2 - 1) * (14 * q.2 + 9)).size + 1 +
        (q.1.1 * (6 * q.2 + 3)).size + 1) (by omega)
    have hsF := hsq_le (b := m.size) (k := 21)
      (a := 2 * ((q.1.1 + q.1.1 + q.1.1 + q.1.2 - 1) * (14 * q.2 + 9) +
        q.1.1 * (6 * q.2 + 3)).size + 1 + (1 : ℕ).size + 1) (by omega)
    simp only [Function.comp_apply, length_encProd, length_encNat_eq_size]
    omega

/-! ### 3. Main `ComputableInO` reduction bound for `ovToLCS` -/

private theorem encList_flatten_replicate (m : ℕ) (w : List (Fin 6)) :
    encList encF6 (List.replicate m w).flatten =
      (List.replicate m (encList encF6 w)).flatten := by
  induction m with
  | zero => simp [encList_nil]
  | succ m ih => simp [List.replicate_succ, encList_append, ih]

private theorem encList_flatMap {α : Type*} (l : List α) (f : α → List (Fin 6)) :
    encList encF6 (l.flatMap f) = l.flatMap (fun x => encList encF6 (f x)) := by
  induction l with
  | nil => simp [encList_nil]
  | cons x l ih => simp [List.flatMap_cons, encList_append, ih]

private theorem length_encList_bits_le (l : List (List Bool)) (d : ℕ)
    (hd : ∀ v ∈ l, v.length ≤ d) :
    (encList encBits l).length ≤ l.length * (2 * d + 1) :=
  length_encList_le encBits l fun v hv => by
    simpa only [encBits_apply] using hd v hv

private def w4M (d : ℕ) : List Bool := encList encF6 (List.replicate (14 * d + 9) 4)
private def w5M (d : ℕ) : List Bool := encList encF6 (List.replicate (14 * d + 9) 5)
private def w3C (d : ℕ) : List Bool := encList encF6 (List.replicate (6 * d + 3) 3)

private def padW (p : List (List Bool) × List (List Bool)) : List Bool :=
  (List.replicate (p.1.length + p.2.length - 1) (w4M (OV.dim p))).flatten

private def dumW (p : List (List Bool) × List (List Bool)) : List Bool :=
  (List.replicate (p.1.length - 1)
    (w4M (OV.dim p) ++ w5M (OV.dim p) ++ w3C (OV.dim p))).flatten

private def xW (p : List (List Bool) × List (List Bool)) : List Bool :=
  padW p ++ streamXMidWord (OV.dim p) true p.1 ++ padW p

private def yW (p : List (List Bool) × List (List Bool)) : List Bool :=
  dumW p ++ p.2.flatMap (bodyBWord (OV.dim p)) ++ dumW p ++ w4M (OV.dim p)

private theorem length_encProdOV_add_one_le (p : List (List Bool) × List (List Bool)) :
    (encProd (encList encBits) (encList encBits) p).length + 1 ≤
      4 * ((p.1.length + p.2.length) * (OV.dim p + 1)) + 2 :=
  (length_encOV_le p).trans_eq (by ring)

private theorem length_encList_ov_le (p : List (List Bool) × List (List Bool)) :
    (encList encBits p.1).length ≤ 2 * ((p.1.length + p.2.length) * (OV.dim p + 1)) ∧
    (encList encBits p.2).length ≤ 2 * ((p.1.length + p.2.length) * (OV.dim p + 1)) := by
  have hd1 : ∀ v ∈ p.1, v.length ≤ OV.dim p := fun v hv =>
    le_listMax (List.mem_append_left p.2 hv)
  have hd2 : ∀ v ∈ p.2, v.length ≤ OV.dim p := fun v hv =>
    le_listMax (List.mem_append_right p.1 hv)
  exact ⟨(length_encList_bits_le p.1 _ hd1).trans (by nlinarith),
    (length_encList_bits_le p.2 _ hd2).trans (by nlinarith)⟩

private theorem dim_add_one_le_M_add_one (p : List (List Bool) × List (List Bool)) :
    OV.dim p + 1 ≤ (p.1.length + p.2.length) * (OV.dim p + 1) + 1 := by
  rcases Nat.eq_zero_or_pos (p.1.length + p.2.length) with h0 | hpos
  · have hp1 : p.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hp2 : p.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [OV.dim, hp1, hp2, listMax]
  · exact (Nat.le_mul_of_pos_left _ hpos).trans (Nat.le_succ _)

private theorem fst_snd_dim_le_M (p : List (List Bool) × List (List Bool)) :
    p.1.length ≤ (p.1.length + p.2.length) * (OV.dim p + 1) ∧
    p.2.length ≤ (p.1.length + p.2.length) * (OV.dim p + 1) ∧
    OV.dim p ≤ (p.1.length + p.2.length) * (OV.dim p + 1) := by
  have hd := dim_add_one_le_M_add_one p
  refine ⟨by nlinarith, by nlinarith, by omega⟩

private theorem computableInO_ovFst :
    ComputableInO (fun p : List (List Bool) × List (List Bool) => p.1)
      encOV (encList encBits)
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1))
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1)) :=
  (ComputableInO.fst (encList encBits) (encList encBits)).mono 4
    (fun p => by have := length_encProdOV_add_one_le p; omega)
    (fun p => by have := length_encProdOV_add_one_le p; omega)

private theorem computableInO_ovSnd :
    ComputableInO (fun p : List (List Bool) × List (List Bool) => p.2)
      encOV (encList encBits)
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1))
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1)) :=
  (ComputableInO.snd (encList encBits) (encList encBits)).mono 4
    (fun p => by have := length_encProdOV_add_one_le p; omega)
    (fun p => by have := length_encProdOV_add_one_le p; omega)

private theorem computableInO_ovLenA :
    ComputableInO (fun p : List (List Bool) × List (List Bool) => p.1.length) encOV encUnary
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1))
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1)) :=
  ((ComputableInO.listLengthUnary encBits).comp
    (ComputableInO.fst (encList encBits) (encList encBits))).mono 7
    (fun p => by have := length_encProdOV_add_one_le p; have := (length_encList_ov_le p).1; omega)
    (fun p => by have := length_encProdOV_add_one_le p; have := (length_encList_ov_le p).1; omega)

private theorem computableInO_ovLenB :
    ComputableInO (fun p : List (List Bool) × List (List Bool) => p.2.length) encOV encUnary
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1))
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1)) :=
  ((ComputableInO.listLengthUnary encBits).comp
    (ComputableInO.snd (encList encBits) (encList encBits))).mono 7
    (fun p => by have := length_encProdOV_add_one_le p; have := (length_encList_ov_le p).2; omega)
    (fun p => by have := length_encProdOV_add_one_le p; have := (length_encList_ov_le p).2; omega)

private theorem computableInO_ovDim :
    ComputableInO OV.dim encOV encUnary
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1))
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1)) := by
  have hp1 := ComputableInO.fst (encList encBits) (encList encBits)
  have hp2 := ComputableInO.snd (encList encBits) (encList encBits)
  have happ : ComputableInO (fun p : List (List Bool) × List (List Bool) => p.1 ++ p.2)
      encOV (encList encBits) (fun p => (encOV p).length) (fun p => (encOV p).length) :=
    (hp1.append hp2 fun p => encList_append encBits p.1 p.2).mono 2
      (fun p => by rw [encOV]; omega) (fun p => by rw [encOV]; omega)
  refine (computableInO_listMaxLengthUnary.comp happ).mono 10 (fun p => ?_) (fun p => ?_)
  all_goals
    have hL : (encOV p).length + 1 ≤
        4 * ((p.1.length + p.2.length) * (OV.dim p + 1)) + 2 :=
      length_encProdOV_add_one_le p
    have hAB := length_encList_ov_le p
    have hdim_le := (fst_snd_dim_le_M p).2.2
    have hdim : listMax List.length (p.1 ++ p.2) = OV.dim p := rfl
    have henc : (encList encBits (p.1 ++ p.2)).length =
        (encList encBits p.1).length + (encList encBits p.2).length := by
      rw [encList_append, List.length_append]
    simp only [hdim, henc, List.length_append]
    omega

private theorem computableInO_repSymOV (c : Fin 6) (a b : ℕ) :
    ComputableInO (fun p => encList encF6 (List.replicate (a * OV.dim p + b) c))
      encOV encBits
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1))
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1)) :=
  ((computableInO_repSymLinear c a b).comp computableInO_ovDim).mono 2
    (fun p => by have := (fst_snd_dim_le_M p).2.2; omega)
    (fun p => by have := (fst_snd_dim_le_M p).2.2; omega)

private theorem computableInO_padW :
    ComputableInO padW encOV encBits
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1))
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1)) := by
  have hnAB1 : ComputableInO (fun p : List (List Bool) × List (List Bool) =>
      p.1.length + p.2.length - 1) encOV encUnary
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1))
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1)) :=
    (ComputableInO.unaryPred'.comp_linear
      (computableInO_ovLenA.append
        (g := fun p : List (List Bool) × List (List Bool) => p.1.length + p.2.length)
        computableInO_ovLenB
        fun _ => by simp only [encUnary_apply, List.replicate_add])).mono 3
      (fun _ => by omega)
      (fun _ => by omega)
  have hcomp := computableInO_repeatWord.comp ((computableInO_repSymOV 4 14 9).prod hnAB1)
  refine hcomp.mono 320 (fun p => ?_) (fun p => ?_)
  all_goals
    set M := (p.1.length + p.2.length) * (OV.dim p + 1)
    have hlen4 : (w4M (OV.dim p)).length ≤ 154 * (OV.dim p + 1) :=
      (length_encList_fin6_le _).trans (by rw [List.length_replicate]; omega)
    have hd1 := dim_add_one_le_M_add_one p
    have hterm : (p.1.length + p.2.length - 1) * ((w4M (OV.dim p)).length + 1) +
        (w4M (OV.dim p)).length ≤ 309 * (M + 1) := by
      rcases Nat.eq_zero_or_pos (p.1.length + p.2.length) with h0 | hpos
      · simp [h0] at *; omega
      · have h1 : (p.1.length + p.2.length - 1) * ((w4M (OV.dim p)).length + 1) ≤
            (p.1.length + p.2.length) * (154 * (OV.dim p + 1) + 1) :=
          Nat.mul_le_mul (Nat.sub_le _ 1) (by omega)
        have h2 : (p.1.length + p.2.length) * (154 * (OV.dim p + 1) + 1) ≤ 155 * M := by
          dsimp only [M]; nlinarith
        have h3 : (w4M (OV.dim p)).length ≤ 154 * M := by
          exact hlen4.trans (by dsimp only [M]; nlinarith)
        omega
    change _ ≤ 320 * (M + 1)
    dsimp only
    dsimp only [w4M] at hterm
    omega

private theorem computableInO_dumW :
    ComputableInO dumW encOV encBits
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1))
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1)) := by
  have hnA1 : ComputableInO (fun p : List (List Bool) × List (List Bool) => p.1.length - 1)
      encOV encUnary
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1))
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1)) :=
    (ComputableInO.unaryPred'.comp_linear computableInO_ovLenA).mono 1
      (fun _ => by omega) (fun _ => by omega)
  have hblk : ComputableInO (fun p : List (List Bool) × List (List Bool) =>
      w4M (OV.dim p) ++ w5M (OV.dim p) ++ w3C (OV.dim p)) encOV encBits
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1))
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1)) :=
    (((computableInO_repSymOV 4 14 9).bitsAppend' (computableInO_repSymOV 5 14 9)).bitsAppend'
      (computableInO_repSymOV 3 6 3)).mono 3
      (fun _ => by omega) (fun _ => by omega)
  refine (computableInO_repeatWord.comp (hblk.prod hnA1)).mono 760 (fun p => ?_) (fun p => ?_)
  all_goals
    set M := (p.1.length + p.2.length) * (OV.dim p + 1)
    have h4 : (w4M (OV.dim p)).length ≤ 154 * (OV.dim p + 1) :=
      (length_encList_fin6_le _).trans (by rw [List.length_replicate]; omega)
    have h5 : (w5M (OV.dim p)).length ≤ 154 * (OV.dim p + 1) :=
      (length_encList_fin6_le _).trans (by rw [List.length_replicate]; omega)
    have h3 : (w3C (OV.dim p)).length ≤ 66 * (OV.dim p + 1) :=
      (length_encList_fin6_le _).trans (by rw [List.length_replicate]; omega)
    have hd1 := dim_add_one_le_M_add_one p
    set blk := w4M (OV.dim p) ++ w5M (OV.dim p) ++ w3C (OV.dim p)
    have hblk_len : blk.length ≤ 374 * (OV.dim p + 1) := by
      simp only [blk, List.length_append]; omega
    have hterm : (p.1.length - 1) * (blk.length + 1) + blk.length ≤ 749 * (M + 1) := by
      rcases Nat.eq_zero_or_pos p.1.length with h0 | hpos
      · simp [h0]; omega
      · have h1 : (p.1.length - 1) * (blk.length + 1) ≤
            (p.1.length + p.2.length) * (374 * (OV.dim p + 1) + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (p.1.length + p.2.length) * (374 * (OV.dim p + 1) + 1) ≤ 375 * M := by
          dsimp only [M]; nlinarith
        have h3b : blk.length ≤ 374 * M :=
          hblk_len.trans (by dsimp only [M]; nlinarith)
        omega
    change _ ≤ 760 * (M + 1)
    dsimp only
    omega

private theorem computableInO_ovXW :
    ComputableInO xW encOV encBits
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1))
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1)) := by
  have hxmid : ComputableInO (fun p => streamXMidWord (OV.dim p) true p.1) encOV encBits
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1))
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1)) :=
    (computableInO_streamXMid.comp (computableInO_ovDim.prod computableInO_ovFst)).mono 10
      (fun p => by
        have hle := fst_snd_dim_le_M p
        have henc := (length_encList_ov_le p).1
        have hd1 : listMax List.length p.1 ≤ OV.dim p :=
          listMax_le fun v hv => le_listMax (List.mem_append_left p.2 hv)
        have hm : p.1.length * (OV.dim p + listMax List.length p.1 + 1) ≤
            2 * ((p.1.length + p.2.length) * (OV.dim p + 1)) := by nlinarith
        dsimp only
        omega)
      (fun p => by
        have hle := fst_snd_dim_le_M p
        have henc := (length_encList_ov_le p).1
        have hd1 : listMax List.length p.1 ≤ OV.dim p :=
          listMax_le fun v hv => le_listMax (List.mem_append_left p.2 hv)
        have hm : p.1.length * (OV.dim p + listMax List.length p.1 + 1) ≤
            2 * ((p.1.length + p.2.length) * (OV.dim p + 1)) := by nlinarith
        dsimp only
        omega)
  exact ((computableInO_padW.bitsAppend' hxmid).bitsAppend' computableInO_padW).mono 3
    (fun _ => by omega) (fun _ => by omega)

private theorem computableInO_ovYW :
    ComputableInO yW encOV encBits
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1))
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1)) := by
  have hybody : ComputableInO (fun p => p.2.flatMap (bodyBWord (OV.dim p))) encOV encBits
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1))
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1)) :=
    (computableInO_streamYBody.comp (computableInO_ovDim.prod computableInO_ovSnd)).mono 10
      (fun p => by
        have hle := fst_snd_dim_le_M p
        have henc := (length_encList_ov_le p).2
        have hd2 : listMax List.length p.2 ≤ OV.dim p :=
          listMax_le fun v hv => le_listMax (List.mem_append_right p.1 hv)
        have hm : p.2.length * (OV.dim p + listMax List.length p.2 + 1) ≤
            2 * ((p.1.length + p.2.length) * (OV.dim p + 1)) := by nlinarith
        dsimp only
        omega)
      (fun p => by
        have hle := fst_snd_dim_le_M p
        have henc := (length_encList_ov_le p).2
        have hd2 : listMax List.length p.2 ≤ OV.dim p :=
          listMax_le fun v hv => le_listMax (List.mem_append_right p.1 hv)
        have hm : p.2.length * (OV.dim p + listMax List.length p.2 + 1) ≤
            2 * ((p.1.length + p.2.length) * (OV.dim p + 1)) := by nlinarith
        dsimp only
        omega)
  exact (((computableInO_dumW.bitsAppend' hybody).bitsAppend'
    computableInO_dumW).bitsAppend' (computableInO_repSymOV 4 14 9)).mono 4
    (fun _ => by omega) (fun _ => by omega)

private theorem computableInO_toBinBounded {f : List (List Bool) × List (List Bool) → ℕ}
    (hf : ComputableInO f encOV encUnary
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1))
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1)))
    (hle : ∀ p, f p ≤ (p.1.length + p.2.length) * (OV.dim p + 1)) :
    ComputableInO f encOV encNat
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1))
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1)) :=
  (ComputableInO.unaryToNat.comp hf).mono 2
    (fun p => by have := hle p; omega)
    (fun p => by have := hle p; omega)

private theorem computableInO_ovTarget :
    ComputableInO (fun p => targetFormula ((p.1.length, p.2.length), OV.dim p)) encOV encNat
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1))
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1)) := by
  have hnA_bin := computableInO_toBinBounded computableInO_ovLenA
    fun p => (fst_snd_dim_le_M p).1
  have hnB_bin := computableInO_toBinBounded computableInO_ovLenB
    fun p => (fst_snd_dim_le_M p).2.1
  have hd_bin := computableInO_toBinBounded computableInO_ovDim
    fun p => (fst_snd_dim_le_M p).2.2
  obtain ⟨K₃, hK₃⟩ := exists_pow_length_encNat_le 3
  have hcube_lin (m : ℕ) : (m.size + 1) ^ 3 ≤ K₃ * (m + 1) := by
    simpa only [length_encNat_eq_size] using hK₃ m
  refine (computableInO_targetFormula.comp ((hnA_bin.prod hnB_bin).prod hd_bin)).mono
    (6 + 2 * K₃) (fun p => ?_) (fun p => ?_)
  · set M := (p.1.length + p.2.length) * (OV.dim p + 1)
    have hle := fst_snd_dim_le_M p
    have hNle : p.1.length + p.2.length ≤ M := by dsimp only [M]; nlinarith
    have hcube := (hcube_lin (p.1.length + p.2.length + OV.dim p)).trans
      (Nat.mul_le_mul_left K₃ (by omega : p.1.length + p.2.length + OV.dim p + 1 ≤ 2 * (M + 1)))
    have hKM : K₃ * (2 * (M + 1)) = 2 * K₃ * (M + 1) := by ring
    have hdist : (6 + 2 * K₃) * (M + 1) = 6 * (M + 1) + 2 * K₃ * (M + 1) := by ring
    dsimp only
    omega
  · set M := (p.1.length + p.2.length) * (OV.dim p + 1)
    have hle := fst_snd_dim_le_M p
    have hNle : p.1.length + p.2.length ≤ M := by dsimp only [M]; nlinarith
    have hsz : (p.1.length + p.2.length + OV.dim p).size ≤ 2 * M :=
      (Nat.size_le_self _).trans (by omega)
    have hdist : (6 + 2 * K₃) * (M + 1) = 6 * (M + 1) + 2 * K₃ * (M + 1) := by ring
    dsimp only
    omega

/-- A `MultiTapeTM` `ComputableInO` bound for `ovToLCS` with linear time and charged workspace
`O((|p.1| + |p.2|) * (OV.dim p + 1))`. -/
theorem computableInO_ovToLCS :
    ComputableInO ovToLCS encOV encLCSFin6
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1))
      (fun p => (p.1.length + p.2.length) * (OV.dim p + 1)) := by
  have hp1 := ComputableInO.fst (encList encBits) (encList encBits)
  have hp2 := ComputableInO.snd (encList encBits) (encList encBits)
  have hemp : ComputableInO (fun p : List (List Bool) × List (List Bool) =>
      p.1.isEmpty || p.2.isEmpty) encOV encBool
      (fun p => (encOV p).length) (fun p => (encOV p).length) :=
    (ComputableInO.or' (ComputableInO.isEmpty' hp1) (ComputableInO.isEmpty' hp2)).mono 4
      (fun p => by rw [encOV, length_encProd]; omega)
      (fun p => by rw [encOV, length_encProd]; omega)
  have hbody := computableInO_ovXW.prod (computableInO_ovYW.prod computableInO_ovTarget)
  have hcomb := hemp.ite
    (ComputableInO.const (encMid := encProd encBits (encProd encBits encNat)) ([], ([], 1)))
    hbody
  have henc_eq (p : List (List Bool) × List (List Bool)) :
      encLCSFin6 (ovToLCS p) =
        encProd encBits (encProd encBits encNat)
          (if p.1.isEmpty || p.2.isEmpty then ([], ([], 1))
           else (xW p, (yW p, targetFormula ((p.1.length, p.2.length), OV.dim p)))) := by
    by_cases h : p.1.isEmpty || p.2.isEmpty
    · have hemp' : p.1 = [] ∨ p.2 = [] := by
        simpa [Bool.or_eq_true, List.isEmpty_iff] using h
      simp [h, ovToLCS_of_empty hemp', encLCSFin6_apply, encLCSFin6Fields, encList_nil]
    · have hne : p.1 ≠ [] ∧ p.2 ≠ [] := by
        simpa [Bool.or_eq_true, List.isEmpty_iff, not_or] using h
      have hpad_eq :
          encList encF6 (List.replicate ((p.1.length + p.2.length - 1) * (14 * OV.dim p + 9)) 4) =
            padW p := by
        simp only [padW, w4M]
        rw [encList_replicate_eq, Nat.mul_comm, ← flatten_replicate_flatten,
          ← encList_replicate_eq]
      have hbodyA_eq (u : List Bool) :
          encList encF6 (List.replicate (14 * OV.dim p + 9) 5 ++
            List.replicate (6 * OV.dim p + 3) 3 ++
            u.flatMap (fun a => List.replicate 4 2 ++ if a then [1, 1, 1] else [0, 1, 0]) ++
            (List.replicate (OV.dim p - u.length)
              (List.replicate 4 2 ++ [0, 1, 0])).flatten ++
            List.replicate 4 2) =
            bodyAWord (OV.dim p) u := by
        have hwa (a : Bool) :
            encList encF6 (List.replicate 4 2 ++ if a then [1, 1, 1] else [0, 1, 0]) =
              if a then wA_true else wA_false := by
          cases a <;> simp only [wA_true, wA_false, Bool.false_eq_true, ↓reduceIte]
        have hwf : encList encF6 (List.replicate 4 2 ++ [0, 1, 0]) = wA_false := rfl
        have hw2 : encList encF6 (List.replicate 4 2) = w2_4 := rfl
        simp only [bodyAWord, encList_append, encList_flatMap, encList_flatten_replicate, hwa, hwf,
          hw2, List.append_assoc]
      have hbodyB_eq (v : List Bool) :
          encList encF6 (List.replicate (14 * OV.dim p + 9) 4 ++
            List.replicate (14 * OV.dim p + 9) 5 ++
            v.flatMap (fun b => List.replicate 4 2 ++ if b then [0, 0, 0] else [1, 0, 1]) ++
            (List.replicate (OV.dim p - v.length)
              (List.replicate 4 2 ++ [1, 0, 1])).flatten ++
            List.replicate 4 2 ++ List.replicate (6 * OV.dim p + 3) 3) =
            bodyBWord (OV.dim p) v := by
        have hwb (b : Bool) :
            encList encF6 (List.replicate 4 2 ++ if b then [0, 0, 0] else [1, 0, 1]) =
              if b then wB_true else wB_false := by
          cases b <;> simp only [wB_true, wB_false, Bool.false_eq_true, ↓reduceIte]
        have hwf : encList encF6 (List.replicate 4 2 ++ [1, 0, 1]) = wB_false := rfl
        have hw2 : encList encF6 (List.replicate 4 2) = w2_4 := rfl
        simp only [bodyBWord, encList_append, encList_flatMap, encList_flatten_replicate, hwb, hwf,
          hw2, List.append_assoc]
      have hdum_eq :
          encList encF6 (List.replicate (p.1.length - 1)
            (List.replicate (14 * OV.dim p + 9) 4 ++ List.replicate (14 * OV.dim p + 9) 5 ++
              List.replicate (6 * OV.dim p + 3) 3)).flatten =
            dumW p := by
        simp only [dumW, encList_flatten_replicate, encList_append, w4M, w5M, w3C]
      simp only [h, Bool.false_eq_true, ↓reduceIte, encLCSFin6_apply, encLCSFin6Fields,
        encProd_apply, encBits_apply]
      have hX_eq : encList encF6 (ovToLCS p).fst = xW p := by
        rw [ovToLCS_fst_of_nonempty hne.1 hne.2]
        simp only [encList_append, hpad_eq, xW]
        congr 1; congr 1
        cases h1 : p.1 with
        | nil => exact absurd h1 hne.1
        | cons u us =>
          simp only [streamXMidWord, streamXMidWord_false_eq, encList_append, encList_flatMap,
            hbodyA_eq]
      have hY_eq : encList encF6 (ovToLCS p).snd = yW p := by
        rw [ovToLCS_snd_of_nonempty hne.1 hne.2]
        simp only [encList_append, hdum_eq, encList_flatMap, hbodyB_eq, w4M, yW]
      have hT_eq : (ovToLCS p).target = targetFormula ((p.1.length, p.2.length), OV.dim p) :=
        (targetFormula_eq_ovToLCS hne.1 hne.2).symm
      rw [hX_eq, hY_eq, hT_eq]
  refine (hcomb.of_enc_eq henc_eq).mono 10 (fun p => ?_) (fun p => ?_)
  all_goals
    set M := (p.1.length + p.2.length) * (OV.dim p + 1)
    have hL : (encOV p).length + 1 ≤ 4 * M + 2 := length_encProdOV_add_one_le p
    split_ifs <;> omega

end OV

/-! ### 4. Unconditional algorithmic reduction & conditional `OVH` lower bounds -/

/-- **Subquadratic `LCSFin6` decides `OV` in truly subquadratic time** (unconditional; preserves
the full exponent savings `ε` whenever `0 < ε ≤ 1` because `ovToLCS` runs in linear `O(N(d+1))`
time and outputs an encoding of length `O(N(d+1))`). -/
theorem DecidableInTimeO.decidableInTimeO_OV_of_lcsFin6 {ε : ℝ} (hε : 0 < ε)
    (hLCS : DecidableInTimeO LCSFin6 encLCSFin6 fun inst =>
      ((encLCSFin6 inst).length : ℝ) ^ (2 - ε)) :
    DecidableInTimeO OV encOV fun p =>
      ((p.1.length + p.2.length : ℕ) : ℝ) ^ (2 - min ε 1) * (OV.dim p + 1) ^ 2 := by
  obtain ⟨g, t, c, hg, hgLCS, ht⟩ := hLCS.exists_computableInO
  have hred := OV.computableInO_ovToLCS
  set ε₀ : ℝ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε one_pos
  have hε_one : ε₀ ≤ 1 := min_le_right ε 1
  have hε_le : ε₀ ≤ ε := min_le_left ε 1
  set r : ℝ := 2 - ε₀
  have hr_ge : (1 : ℝ) ≤ r := by linarith
  have hr_le : r ≤ 2 := by linarith
  have hr_nn : (0 : ℝ) ≤ r := by linarith
  have hdec := hg.comp hred
  set C₀ : ℝ := 1 + 11383876 * (c : ℝ) + 17 * (c : ℝ)
  have hbound (p : List (List Bool) × List (List Bool)) :
      (((p.1.length + p.2.length) * (OV.dim p + 1) + t (ovToLCS p) : ℕ) : ℝ) ≤
        C₀ * (((p.1.length + p.2.length : ℕ) : ℝ) ^ r * ((OV.dim p : ℝ) + 1) ^ 2) + C₀ := by
    set N : ℕ := p.1.length + p.2.length
    set d : ℕ := OV.dim p
    set M : ℕ := N * (d + 1)
    set Y : ℝ := (N : ℝ) ^ r * ((d : ℝ) + 1) ^ 2
    have hY0 : 0 ≤ Y := by positivity
    have hpow_le : ((encLCSFin6 (ovToLCS p)).length : ℝ) ^ (2 - ε) ≤
        (((encLCSFin6 (ovToLCS p)).length : ℝ) + 1) ^ r := by
      have h2 : (1 : ℝ) ≤ (encLCSFin6 (ovToLCS p)).length := by
        exact_mod_cast (show 1 ≤ (encLCSFin6 (ovToLCS p)).length by
          have := two_le_length_encLCSFin6 (ovToLCS p); omega)
      exact (Real.rpow_le_rpow_of_exponent_le h2 (by linarith)).trans
        (Real.rpow_le_rpow (by linarith) (by linarith) hr_nn)
    have hlen_r : (((encLCSFin6 (ovToLCS p)).length : ℝ) + 1) ≤ 3370 * (M : ℝ) + 4 := by
      have h : (encLCSFin6 (ovToLCS p)).length ≤ 3370 * M + 3 :=
        (length_encLCSFin6_ovToLCS_le p).trans_eq (by simp only [M, N, d, Nat.mul_assoc])
      cast_linarith
    have hMr : (M : ℝ) ≤ Y ∧
        (((encLCSFin6 (ovToLCS p)).length : ℝ) + 1) ^ r ≤ 11383876 * Y + 16 := by
      rcases Nat.eq_zero_or_pos N with hN0 | hNpos
      · have hM0 : M = 0 := by simp [M, hN0]
        constructor
        · simp only [hM0, Nat.cast_zero]; exact hY0
        · rw [hM0, Nat.cast_zero, mul_zero, zero_add] at hlen_r
          have h4 : (4 : ℝ) ^ r ≤ 16 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_le).trans_eq (by norm_num)
          exact ((Real.rpow_le_rpow (by positivity) hlen_r hr_nn).trans h4).trans
            (le_add_of_nonneg_left (by positivity))
      · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
        have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg d)
        have hM_eq : (M : ℝ) = (N : ℝ) * ((d : ℝ) + 1) := by simp [M]
        have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by
          rw [hM_eq]; exact one_le_mul_of_one_le_of_one_le hN1 hd1
        have hMpow_le_Y : (M : ℝ) ^ r ≤ Y := by
          rw [hM_eq, Real.mul_rpow (by positivity) (by positivity)]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hd1 hr_le)
            (by positivity)
        constructor
        · have hNr : (N : ℝ) ≤ (N : ℝ) ^ r :=
            (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hN1 hr_ge)
          have hd2 : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
          rw [hM_eq]
          exact mul_le_mul hNr hd2 (by positivity) (by positivity)
        · have h1 : (((encLCSFin6 (ovToLCS p)).length : ℝ) + 1) ^ r ≤ (3374 * (M : ℝ)) ^ r :=
            Real.rpow_le_rpow (by positivity) (by linarith) hr_nn
          have h2 : (3374 : ℝ) ^ r ≤ 11383876 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_le).trans_eq (by norm_num)
          rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
          linarith [h1.trans (mul_le_mul h2 hMpow_le_Y (by positivity) (by norm_num))]
    have ht_bd : (t (ovToLCS p) : ℝ) ≤ (c : ℝ) * (11383876 * Y + 16) + (c : ℝ) :=
      (ht _).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hpow_le.trans hMr.2) (Nat.cast_nonneg c)) le_rfl)
    rw [Nat.cast_add]
    dsimp only [C₀]
    nlinarith [Nat.cast_nonneg (α := ℝ) c, hMr.1]
  refine (DecidableInTimeO.of_computableInO hdec
    (fun p => (ovToLCS_mem_LCSFin6_iff p).symm.trans (hgLCS (ovToLCS p))) hbound).mono
    ⌈C₀⌉₊ (fun p => add_le_add (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
      (Nat.le_ceil _)) (fun _ => by positivity)

/-- **Orthogonal vectors hardness of `LCSFin6`** (encoding-length parameterization over the fixed
6-symbol alphabet `Fin 6`, paralleling `not_decidableInTimeO_diameter_of_OVH`): under `OVH`, for
every `ε > 0`, `LCSFin6` is not decidable in time `O(|encLCSFin6 inst| ^ (2 - ε))`. -/
theorem not_decidableInTimeO_lcsFin6_of_OVH (hOVH : OVH) {ε : ℝ} (hε : 0 < ε) :
    ¬DecidableInTimeO LCSFin6 encLCSFin6 fun inst =>
      ((encLCSFin6 inst).length : ℝ) ^ (2 - ε) := fun hLCS =>
  hOVH (min ε 1) (lt_min hε one_pos) 2 (hLCS.decidableInTimeO_OV_of_lcsFin6 hε)

/-- Converts a string-length-parameterized `DecidableInTimeO` bound on `LCSInstance (Fin 6)`
(charging `+ |encLCSFin6 inst|` to read an arbitrarily huge binary `target`) into an
encoding-length-parameterized bound with clamped savings `min ε 1`. -/
theorem DecidableInTimeO.of_lcsFin6_size {P : Set (LCSInstance (Fin 6))} {ε : ℝ}
    (hS : DecidableInTimeO P encLCSFin6 fun inst =>
      ((inst.fst.length + inst.snd.length : ℕ) : ℝ) ^ (2 - ε) + (encLCSFin6 inst).length) :
    DecidableInTimeO P encLCSFin6 fun inst =>
      ((encLCSFin6 inst).length : ℝ) ^ (2 - min ε 1) := by
  refine hS.mono 2 (fun inst => ?_) (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h1 : (1 : ℝ) ≤ (encLCSFin6 inst).length := by
    exact_mod_cast (show 1 ≤ (encLCSFin6 inst).length by
      have := two_le_length_encLCSFin6 inst; omega)
  have hle : ((inst.fst.length + inst.snd.length : ℕ) : ℝ) ≤ (encLCSFin6 inst).length := by
    exact_mod_cast length_fst_add_snd_le_encLCSFin6 inst
  have hbase : max ((inst.fst.length + inst.snd.length : ℕ) : ℝ) 1 ≤ (encLCSFin6 inst).length :=
    max_le hle h1
  have hr1 : (1 : ℝ) ≤ 2 - min ε 1 := by linarith [min_le_right ε 1]
  have hA : ((inst.fst.length + inst.snd.length : ℕ) : ℝ) ^ (2 - ε) ≤
      ((encLCSFin6 inst).length : ℝ) ^ (2 - min ε 1) := by
    rcases Nat.eq_zero_or_pos (inst.fst.length + inst.snd.length) with h0 | h0
    · rw [h0, Nat.cast_zero]
      have h0p : (0 : ℝ) ^ (2 - ε) ≤ 1 := by by_cases h2 : 2 - ε = 0 <;> simp [h2, Real.zero_rpow]
      exact h0p.trans (Real.one_le_rpow h1 (by linarith))
    · have hp : (1 : ℝ) ≤ ((inst.fst.length + inst.snd.length : ℕ) : ℝ) := by exact_mod_cast h0
      exact (Real.rpow_le_rpow_of_exponent_le hp (by linarith [min_le_left ε 1])).trans
        (Real.rpow_le_rpow (by linarith) (le_of_max_le_left hbase) (by linarith))
  have hB : ((encLCSFin6 inst).length : ℝ) ≤ ((encLCSFin6 inst).length : ℝ) ^ (2 - min ε 1) :=
    (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le h1 hr1)
  simp only [Nat.cast_ofNat]; linarith

/-- **String-length-parameterized `OVH` hardness of `LCSFin6`** (over the fixed 6-symbol alphabet
`Fin 6`, charging `+ |encLCSFin6|` to cover reading an arbitrarily huge binary `target`,
paralleling `not_decidableInTimeO_diameter_size_of_OVH`). -/
theorem not_decidableInTimeO_lcsFin6_size_of_OVH (hOVH : OVH) {ε : ℝ} (hε : 0 < ε) :
    ¬DecidableInTimeO LCSFin6 encLCSFin6 fun inst =>
      ((inst.fst.length + inst.snd.length : ℕ) : ℝ) ^ (2 - ε) + (encLCSFin6 inst).length :=
  fun hS => not_decidableInTimeO_lcsFin6_of_OVH hOVH (lt_min hε one_pos) hS.of_lcsFin6_size

end Cslib.Complexity
