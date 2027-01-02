/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Probability.Condenser.ParvareshVardy
public import CslibFrontier.Probability.Extractor.GUV
import CslibFrontier.Computability.Complexity.AffineDisperser.Li.ShoupPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.StackRun
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.TrinomialWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.Counter
import Mathlib.Tactic.Ring

/-!
# Polynomial-time Turing-machine certificates for Parvaresh-Vardy and GUV09

This module certifies genuine deterministic multi-tape Turing-machine polynomial-time evaluation
(`Turing.MultiTapeTM.ComputableInPolyTime`) for both the executable Parvaresh-Vardy lossless
strong condenser `Cslib.Probability.pvCondenserBits` and the executable GUV09 optimal-seed
strong seeded extractor `Cslib.Probability.guvExtBits` on unary parameters and raw input/seed
bit strings.

* `pvCondenserBits` is certified via masked word-level polynomial arithmetic over
  `Cslib.TrinomialField` (`Cslib.trinomialMul`, `Cslib.trinomialHornerWord`), Shoup's certified
  irreducible polynomial constructor (`shoupIrreducibleBits`), and fixed-width state invariants
  (`length_encList_le`).
* `guvExtBits` is certified via an explicit two-command depth-first traversal stack machine
  (`Turing.MultiTapeTM.ComputableInPolyTime.boundedStackRun_polyTime`,
  `Turing.MultiTapeTM.ComputableInPolyTime.sumStackStep_polyTime`) whose 4-way recursion tree
  halts in at most `3 * 4 ^ fuel - 1 ≤ 3 * (n + 1) ^ 2` steps with zero entry growth.

## Main definitions

* `Cslib.Probability.PVCondenserQuery`, `Cslib.Probability.encPVCondenserQuery`: named query
  record and framing encoding for `pvCondenserBits`.
* `Cslib.Probability.GUVExtQuery`, `Cslib.Probability.encGUVExtQuery`: named query record and
  framing encoding for `guvExtBits`.

## Main results

* `Cslib.Probability.computableInPolyTime_pvCondenserBits`: uniform `ComputableInPolyTime`
  certificate for `pvCondenserBits`.
* `Cslib.Probability.computableInPolyTime_guvExtBits`: uniform `ComputableInPolyTime`
  certificate for `guvExtBits`.

## References

* [GuruswamiUmansVadhan2009], Thm. 1.5; [Vadhan2012], §6.3.4, Thm. 6.36 (pp. 195-198);
  [ChattopadhyayZuckerman2019], Thm. 2.11 (p. 669).
* Direct-import infrastructure: `Computability.Complexity.AffineDisperser.Li.ShoupPolyTime`
  (Christian Reitwiessner, Samuel Schlesinger), `PolyTime.TrinomialWord` and `PolyTime.Nat.Binary`
  (Samuel Schlesinger, Karn Seth), `PolyTime.StackRun` (Vincent Liew), `PolyTime.Fold`,
  `PolyTime.Nat`, and `Encodings.Structure` (Christian Reitwiessner, Samuel Schlesinger),
  `PolyTime.List` (Erik Demaine, Christian Reitwiessner, Samuel Schlesinger),
  `PolyTime.Nat.Max` (Anton Kovsharov, Samuel Schlesinger), `Encodings.List.Size` (Erik Demaine,
  Christian Reitwiessner, Samuel Schlesinger, Anton Kovsharov),
  `ResourceBounds.Polynomial.Automation` (Samuel Schlesinger, Erik Demaine).
-/

public section

namespace Cslib.Probability

open Cslib Cslib.BitString Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Query records and encodings -/

/-- Query record for polynomial-time evaluation of `pvCondenserBits` with unary parameters
`(inLen, seedWidth, polyDeg, powerBits, outCoords)` and raw bit lists `(xBits, yBits)`. -/
structure PVCondenserQuery where
  /-- Input bit-length `n`. -/
  inLen : ℕ
  /-- Target seed width `w` (selecting field level `s = trinomialStepAux w`, width `2 * 3 ^ s`). -/
  seedWidth : ℕ
  /-- Polynomial degree / extension degree `r`. -/
  polyDeg : ℕ
  /-- Power-lifting bit-width `b` (exponents `2 ^ b`). -/
  powerBits : ℕ
  /-- Number of output coordinates `m`. -/
  outCoords : ℕ
  /-- Input bit list `xBits`. -/
  xBits : List Bool
  /-- Seed bit list `yBits`. -/
  yBits : List Bool
  deriving DecidableEq

/-- Framed product encoding of `PVCondenserQuery`. -/
enc_structure encPVCondenserQuery : PVCondenserQuery where
  inLen : encUnary, seedWidth : encUnary, polyDeg : encUnary, powerBits : encUnary,
  outCoords : encUnary, xBits : encBits, yBits : encBits
private theorem trinomialStepAux_two_mul_three_pow (s : ℕ) :
    trinomialStepAux (2 * 3 ^ s) = s := by
  induction s with
  | zero => rw [pow_zero, mul_one, trinomialStepAux, ite_eq_left (by decide)]
  | succ s ih =>
    have hgt : ¬ 2 * 3 ^ (s + 1) ≤ 2 := by
      have := Nat.one_le_pow s 3 (by decide)
      rw [pow_succ]
      omega
    have hdiv : (2 * 3 ^ (s + 1) + 2) / 3 = 2 * 3 ^ s := by
      rw [pow_succ, show 2 * (3 ^ s * 3) + 2 = 2 + 3 * (2 * 3 ^ s) by ring,
        Nat.add_mul_div_left _ _ (by decide)]
      simp
    rw [trinomialStepAux, ite_eq_right hgt, hdiv, ih]
/-- Convert a `PVCondenserQuery` into its `PVTrinomialParams`. -/
@[expose] def PVCondenserQuery.toParams (q : PVCondenserQuery) : PVTrinomialParams :=
  ⟨q.inLen, trinomialStepAux q.seedWidth, q.polyDeg, q.powerBits, q.outCoords⟩
/-- Build a `PVCondenserQuery` from `PVTrinomialParams` and raw bit lists. -/
@[expose] def PVCondenserQuery.ofParams (p : PVTrinomialParams) (xBits yBits : List Bool) :
    PVCondenserQuery := ⟨p.inLen, p.seedLen, p.polyDeg, p.powerBits, p.outCoords, xBits, yBits⟩
/-- Round-trip identity `(PVCondenserQuery.ofParams p x y).toParams = p`. -/
@[simp, scoped grind =] theorem PVCondenserQuery.toParams_ofParams (p : PVTrinomialParams)
    (xBits yBits : List Bool) : (PVCondenserQuery.ofParams p xBits yBits).toParams = p := by
  cases p
  simp [PVCondenserQuery.toParams, PVCondenserQuery.ofParams, PVTrinomialParams.seedLen,
    trinomialStepAux_two_mul_three_pow]
/-- Query record for polynomial-time evaluation of `guvExtBits` with unary `(inLen, minEnt,
errBits)` and raw bit lists `(xBits, yBits)`. -/
structure GUVExtQuery where
  /-- Input bit-length `n`. -/
  inLen : ℕ
  /-- Target min-entropy threshold `k`. -/
  minEnt : ℕ
  /-- Error precision bits `ℓ` (statistical error `2 ^ (-ℓ)`). -/
  errBits : ℕ
  /-- Input bit list `xBits`. -/
  xBits : List Bool
  /-- Seed bit list `yBits`. -/
  yBits : List Bool
  deriving DecidableEq
/-- Framed product encoding of `GUVExtQuery`. -/
enc_structure encGUVExtQuery : GUVExtQuery where
  inLen : encUnary, minEnt : encUnary, errBits : encUnary, xBits : encBits, yBits : encBits
/-- Convert a `GUVExtQuery` into its `GUVParams`. -/
@[expose] def GUVExtQuery.toParams (q : GUVExtQuery) : GUVParams := ⟨q.inLen, q.minEnt, q.errBits⟩
/-- Build a `GUVExtQuery` from `GUVParams` and raw bit lists. -/
@[expose] def GUVExtQuery.ofParams (p : GUVParams) (xBits yBits : List Bool) : GUVExtQuery :=
  ⟨p.inLen, p.minEnt, p.errBits, xBits, yBits⟩
/-- Round-trip identity `(GUVExtQuery.ofParams p x y).toParams = p`. -/
@[simp, scoped grind =] theorem GUVExtQuery.toParams_ofParams (p : GUVParams)
    (xBits yBits : List Bool) : (GUVExtQuery.ofParams p xBits yBits).toParams = p := rfl

/-! ### Part 1: Masked word-level Parvaresh-Vardy condenser certificate -/

private structure PVMulPar where
  halfDeg : ℕ
  polyDeg : ℕ
  eBits : List Bool
  lhs : List ℕ
private enc_structure encPVMulPar : PVMulPar where
  halfDeg : encUnary, polyDeg : encUnary, eBits : encBits, lhs : (encList encNat)
private structure PVLoopPar where
  halfDeg : ℕ
  polyDeg : ℕ
  powerBits : ℕ
  aCode : ℕ
  eBits : List Bool
private enc_structure encPVLoopPar : PVLoopPar where
  halfDeg : encUnary, polyDeg : encUnary, powerBits : encUnary, aCode : encNat, eBits : encBits
private def trinomialPolyScaleWord (r c : ℕ) (a : List ℕ) : List ℕ :=
  a.map fun x => trinomialMul r c x
private def trinomialPolyMulModWord (r deg : ℕ) (eBits : List Bool) (a b : List ℕ) : List ℕ :=
  b.reverse.foldl (fun acc bi =>
    trinomialPolyAdd (trinomialPolyScaleWord r bi a) (trinomialPolyMulXMod deg eBits acc))
    (List.replicate deg 0)
private def trinomialPolyIterSqModWord (r deg : ℕ) (eBits : List Bool) (b : ℕ) (a : List ℕ) :
    List ℕ := (fun cur => trinomialPolyMulModWord r deg eBits cur cur)^[b] a
private def pvCondenserLoopStep (par : PVLoopPar) (st : List ℕ × List Bool) :
    List ℕ × List Bool :=
  (trinomialPolyIterSqModWord par.halfDeg par.polyDeg par.eBits par.powerBits st.1,
    st.2 ++ lowBits (2 * par.halfDeg) (trinomialHornerWord par.halfDeg st.1 par.aCode))
private theorem list_zipWith_eq_map_zip {α β γ : Type*} (f : α → β → γ) :
    ∀ (l₁ : List α) (l₂ : List β), List.zipWith f l₁ l₂ = (l₁.zip l₂).map fun p => f p.1 p.2
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: l₁, b :: l₂ => congrArg (f a b :: ·) (list_zipWith_eq_map_zip f l₁ l₂)

private theorem trinomialPolyAdd_lt {r : ℕ} {a b : List ℕ}
    (ha : ∀ x ∈ a, x < 2 ^ (2 * r)) (hb : ∀ x ∈ b, x < 2 ^ (2 * r)) :
    ∀ x ∈ trinomialPolyAdd a b, x < 2 ^ (2 * r) := by
  intro x hx
  unfold trinomialPolyAdd at hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_zipWith]
  exact Nat.xor_lt_two_pow (ha _ (List.getElem_mem _)) (hb _ (List.getElem_mem _))
private theorem trinomialPolyMulXMod_lt {r deg : ℕ} {eBits : List Bool} {a : List ℕ}
    (ha : ∀ x ∈ a, x < 2 ^ (2 * r)) :
    ∀ x ∈ trinomialPolyMulXMod deg eBits a, x < 2 ^ (2 * r) := by
  have hgetD (i : ℕ) : a.getD i 0 < 2 ^ (2 * r) := by
    rw [List.getD_eq_getElem?_getD]
    by_cases hi : i < a.length
    · rw [List.getElem?_eq_getElem hi, Option.getD_some]
      exact ha _ (List.getElem_mem hi)
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
      exact Nat.two_pow_pos _
  have hpad : ∀ x ∈ (0 :: a).take deg ++ List.replicate (deg - ((0 :: a).take deg).length) 0,
      x < 2 ^ (2 * r) := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · rcases List.mem_cons.mp (List.mem_of_mem_take h1) with rfl | hmem
      · exact Nat.two_pow_pos _
      · exact ha x hmem
    · rw [List.eq_of_mem_replicate h2]
      exact Nat.two_pow_pos _
  intro x hx
  unfold trinomialPolyMulXMod at hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_zipWith]
  split_ifs
  · exact Nat.xor_lt_two_pow (hpad _ (List.getElem_mem _)) (hgetD (deg - 1))
  · exact hpad _ (List.getElem_mem _)
private theorem trinomialPolyMulModWord_step_bounds (r deg : ℕ) (eBits : List Bool) (a : List ℕ)
    {acc : List ℕ} (hacc : ∀ x ∈ acc, x < 2 ^ (2 * r)) (bi : ℕ) :
    let nxt := trinomialPolyAdd (trinomialPolyScaleWord r bi a) (trinomialPolyMulXMod deg eBits acc)
    nxt.length ≤ deg ∧ ∀ x ∈ nxt, x < 2 ^ (2 * r) := by
  refine ⟨?_, trinomialPolyAdd_lt (fun x hx => ?_) (trinomialPolyMulXMod_lt hacc)⟩
  · simp [trinomialPolyAdd, length_trinomialPolyMulXMod]
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact trinomialMul_lt r bi y
private theorem trinomialPolyMulModWord_foldl_bounds (r deg : ℕ) (eBits : List Bool)
    (a l : List ℕ) :
    let res := l.foldl (fun acc bi =>
      trinomialPolyAdd (trinomialPolyScaleWord r bi a) (trinomialPolyMulXMod deg eBits acc))
      (List.replicate deg 0)
    res.length ≤ deg ∧ ∀ x ∈ res, x < 2 ^ (2 * r) := by
  have hgen : ∀ (l acc : List ℕ), acc.length ≤ deg → (∀ x ∈ acc, x < 2 ^ (2 * r)) →
      let res := l.foldl (fun acc bi =>
        trinomialPolyAdd (trinomialPolyScaleWord r bi a) (trinomialPolyMulXMod deg eBits acc)) acc
      res.length ≤ deg ∧ ∀ x ∈ res, x < 2 ^ (2 * r) := by
    intro l
    induction l with
    | nil => exact fun _ hl hlt => ⟨hl, hlt⟩
    | cons bi rest ih =>
      intro acc _ hlt
      obtain ⟨hl', hlt'⟩ := trinomialPolyMulModWord_step_bounds r deg eBits a hlt bi
      exact ih _ hl' hlt'
  exact hgen l (List.replicate deg 0) (by simp) (fun x hx => by
    rw [List.eq_of_mem_replicate hx]
    exact Nat.two_pow_pos _)
private theorem trinomialPolyMulModWord_eq (s deg : ℕ) (eBits : List Bool) {a b : List ℕ}
    (ha : ∀ x ∈ a, x < 2 ^ (2 * 3 ^ s)) (hb : ∀ x ∈ b, x < 2 ^ (2 * 3 ^ s)) :
    trinomialPolyMulModWord (3 ^ s) deg eBits a b = trinomialPolyMulMod s deg eBits a b := by
  induction b with
  | nil => rfl
  | cons bi rest ih =>
    have hbi : bi < 2 ^ (2 * 3 ^ s) := hb bi List.mem_cons_self
    have hscale : trinomialPolyScaleWord (3 ^ s) bi a = trinomialPolyScale s bi a :=
      List.map_congr_left fun x hx => trinomialMul_three_pow hbi (ha x hx)
    simp only [trinomialPolyMulModWord, trinomialPolyMulMod, List.reverse_cons, List.foldl_append,
      List.foldl_cons, List.foldl_nil, List.foldr_cons]
    rw [← trinomialPolyMulModWord, ih (fun x hx => hb x (List.mem_cons_of_mem bi hx)), hscale]
    rfl
private theorem trinomialPolyIterSqModWord_bounds (r deg : ℕ) (eBits : List Bool) (b : ℕ)
    (a : List ℕ) (ha : ∀ x ∈ a, x < 2 ^ (2 * r)) :
    ∀ x ∈ trinomialPolyIterSqModWord r deg eBits b a, x < 2 ^ (2 * r) := by
  induction b with
  | zero => exact ha
  | succ b ih =>
    rw [trinomialPolyIterSqModWord, Function.iterate_succ_apply']
    exact (trinomialPolyMulModWord_foldl_bounds r deg eBits _ _).2
private theorem trinomialPolyIterSqModWord_eq (s deg : ℕ) (eBits : List Bool) (b : ℕ)
    {a : List ℕ} (ha : ∀ x ∈ a, x < 2 ^ (2 * 3 ^ s)) :
    trinomialPolyIterSqModWord (3 ^ s) deg eBits b a = trinomialPolyIterSqMod s deg eBits b a := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [trinomialPolyIterSqModWord, trinomialPolyIterSqMod, Function.iterate_succ_apply',
      Function.iterate_succ_apply', ← trinomialPolyIterSqModWord, ← trinomialPolyIterSqMod, ih]
    have hlt : ∀ x ∈ trinomialPolyIterSqMod s deg eBits b a, x < 2 ^ (2 * 3 ^ s) :=
      ih ▸ trinomialPolyIterSqModWord_bounds (3 ^ s) deg eBits b a ha
    exact trinomialPolyMulModWord_eq s deg eBits hlt hlt
private theorem pvCondenserLoopStep_iterate_eq (s deg b aCode : ℕ) (eBits : List Bool)
    (ha : aCode < 2 ^ (2 * 3 ^ s)) :
    ∀ (m : ℕ) (cur : List ℕ) (acc : List Bool), (∀ x ∈ cur, x < 2 ^ (2 * 3 ^ s)) →
      ((pvCondenserLoopStep ⟨3 ^ s, deg, b, aCode, eBits⟩)^[m] (cur, acc)).2 =
        acc ++ pvCondenserBitsAux s aCode (trinomialPolyIterSqMod s deg eBits b) m cur := by
  intro m
  induction m with
  | zero => simp [pvCondenserBitsAux]
  | succ m ih =>
    intro cur acc hcur
    rw [Function.iterate_succ_apply, pvCondenserLoopStep, pvCondenserBitsAux,
      trinomialPolyIterSqModWord_eq s deg eBits b hcur, trinomialHornerWord_eq s cur aCode hcur ha,
      ih _ _ (trinomialPolyIterSqModWord_eq s deg eBits b hcur ▸
        trinomialPolyIterSqModWord_bounds (3 ^ s) deg eBits b cur hcur), List.append_assoc]
private theorem length_encList_encNat_of_lt {r deg : ℕ} {l : List ℕ}
    (hlen : l.length ≤ deg) (hlt : ∀ x ∈ l, x < 2 ^ (2 * r)) :
    (encList encNat l).length ≤ deg * (4 * r + 1) :=
  (length_encList_le encNat l fun x hx => by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (hlt x hx)).trans (by
      rw [show 2 * (2 * r) + 1 = 4 * r + 1 by ring]
      exact Nat.mul_le_mul_right _ hlen)
private theorem polyTime_trinomialPolyAdd :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => trinomialPolyAdd p.1 p.2)
      (encProd (encList encNat) (encList encNat)) (encList encNat) :=
  ((map binary_xor).comp (zip encNat encNat)).of_enc_eq fun p => congrArg (encList encNat) (by
    simp only [Function.comp_apply, trinomialPolyAdd, list_zipWith_eq_map_zip])
private theorem polyTime_trinomialPolyMulXMod :
    ComputableInPolyTime (fun p : ℕ × List Bool × List ℕ => trinomialPolyMulXMod p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits (encList encNat))) (encList encNat) := by
  have hdeg := fst encUnary (encProd encBits (encList encNat))
  have he := (snd encUnary (encProd encBits (encList encNat))).fst'
  have ha := (snd encUnary (encProd encBits (encList encNat))).snd'
  have htop := listGetDWithInput ha (unary_sub' hdeg (const 1)) 0
  have hsh := listTakeWithInput ((cons encNat).comp ((const 0).prod ha)) hdeg
  have hpad := (listAppend encNat).comp
    (hsh.prod (replicate (unary_sub' hdeg (length_list' hsh)) (const 0)))
  have hepad := bitsToList.comp (bitsAppend (bitsTakeWithInput he hdeg)
    ((bitsReplicate false).comp (unary_sub' hdeg (length_bits_comp he))))
  exact (mapWithInput (f := fun p (q : ℕ × Bool) =>
    if q.2 then q.1 ^^^ p.2.2.getD (p.1 - 1) 0 else q.1)
    ((zip encNat encBool).comp (hpad.prod hepad))
    (ite' (snd' (snd' id'))
      (binary_xor' (fst' (snd' id')) (htop.comp (fst' id'))) (fst' (snd' id')))).of_enc_eq fun p =>
      congrArg (encList encNat) (by
        simp only [trinomialPolyMulXMod, list_zipWith_eq_map_zip, Function.comp_apply])
private theorem polyTime_trinomialPolyMulModWord :
    ComputableInPolyTime (fun p : PVMulPar × List ℕ =>
        trinomialPolyMulModWord p.1.halfDeg p.1.polyDeg p.1.eBits p.1.lhs p.2)
      (encProd encPVMulPar (encList encNat)) (encList encNat) := by
  have hpar := fst encPVMulPar (encList encNat)
  have hstep : ComputableInPolyTime (fun q : (PVMulPar × List ℕ) × ℕ =>
      trinomialPolyAdd (trinomialPolyScaleWord q.1.1.halfDeg q.2 q.1.1.lhs)
        (trinomialPolyMulXMod q.1.1.polyDeg q.1.1.eBits q.1.2))
      (encProd (encProd encPVMulPar (encList encNat)) encNat) (encList encNat) := by
    have hp := (fst (encProd encPVMulPar (encList encNat)) encNat).fst'
    exact polyTime_trinomialPolyAdd.comp
      ((mapWithInput (f := fun q x => trinomialMul q.1.1.halfDeg q.2 x)
        (encPVMulPar_lhs_polyTime hp)
        ((computableInPolyTime_trinomialMul.comp
          ((encPVMulPar_halfDeg_polyTime (hp.comp (fst' id'))).prod
            (((snd (encProd encPVMulPar (encList encNat)) encNat).comp (fst' id')).prod
              (snd' id')))).of_enc_eq fun _ => rfl)).prod
      (polyTime_trinomialPolyMulXMod.comp ((encPVMulPar_polyDeg_polyTime hp).prod
        ((encPVMulPar_eBits_polyTime hp).prod
          (fst (encProd encPVMulPar (encList encNat)) encNat).snd'))))
  have _ := (encPVMulPar_polyDeg_polyTime hpar).polyBounded
  have _ := (encPVMulPar_halfDeg_polyTime hpar).polyBounded
  refine (foldlWith (encA := encNat) (encL := encList encNat) (encB := encList encNat)
    (encP := encPVMulPar)
    (step := fun par acc bi =>
      trinomialPolyAdd (trinomialPolyScaleWord par.halfDeg bi par.lhs)
        (trinomialPolyMulXMod par.polyDeg par.eBits acc))
    hpar ((listReverse encNat).comp (snd encPVMulPar (encList encNat)))
    (replicate (encPVMulPar_polyDeg_polyTime hpar) (const 0)) hstep
    (B := fun p => p.1.polyDeg * (4 * p.1.halfDeg + 1)) (by growth_poly) fun p i _ => by
      obtain ⟨hl, hlt⟩ := trinomialPolyMulModWord_foldl_bounds p.1.halfDeg p.1.polyDeg p.1.eBits
        p.1.lhs (p.2.reverse.take i)
      exact length_encList_encNat_of_lt hl hlt).of_enc_eq fun _ => rfl
private def pvSqStep (par : PVLoopPar) (cur : List ℕ) : List ℕ :=
  trinomialPolyMulModWord par.halfDeg par.polyDeg par.eBits cur cur
private theorem polyTime_trinomialPolyIterSqModWord :
    ComputableInPolyTime (fun p : PVLoopPar × List ℕ =>
        trinomialPolyIterSqModWord p.1.halfDeg p.1.polyDeg p.1.eBits p.1.powerBits p.2)
      (encProd encPVLoopPar (encList encNat)) (encList encNat) := by
  have hpar := fst encPVLoopPar (encList encNat)
  have ha := snd encPVLoopPar (encList encNat)
  have hstep := (polyTime_trinomialPolyMulModWord.comp
    ((encPVMulPar_mk_polyTime (encPVLoopPar_halfDeg_polyTime hpar)
      (encPVLoopPar_polyDeg_polyTime hpar) (encPVLoopPar_eBits_polyTime hpar) ha).prod ha))
    |>.of_enc_eq fun _ => rfl
  have _ := (encPVLoopPar_polyDeg_polyTime hpar).polyBounded
  have _ := (encPVLoopPar_halfDeg_polyTime hpar).polyBounded
  have _ := ha.polyBounded_length
  refine (iterateWith (step := pvSqStep) hpar (encPVLoopPar_powerBits_polyTime hpar) ha hstep
    (bound := fun p => (encList encNat p.2).length + p.1.polyDeg * (4 * p.1.halfDeg + 1))
    (by growth_poly) fun p i _ => ?_).of_enc_eq fun _ => rfl
  cases i with
  | zero => exact Nat.le_add_right _ _
  | succ i =>
    obtain ⟨hl, hlt⟩ := trinomialPolyMulModWord_foldl_bounds p.1.halfDeg p.1.polyDeg p.1.eBits _ _
    exact (length_encList_encNat_of_lt hl hlt).trans (Nat.le_add_left _ _)
private theorem pvCondenserLoopStep_iterate_inv (par : PVLoopPar) (f0 : List ℕ) (j : ℕ) :
    let st := (pvCondenserLoopStep par)^[j] (f0, [])
    (encList encNat st.1).length ≤
        (encList encNat f0).length + par.polyDeg * (4 * par.halfDeg + 1) ∧
      st.2.length = j * (2 * par.halfDeg) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pvCondenserLoopStep]
    refine ⟨?_, ?_⟩
    · dsimp only
      rcases Nat.eq_zero_or_pos par.powerBits with hb0 | hbpos
      · simpa [hb0, trinomialPolyIterSqModWord] using ih.1
      · rw [← Nat.sub_add_cancel hbpos, trinomialPolyIterSqModWord, Function.iterate_succ_apply']
        obtain ⟨hl, hlt⟩ := trinomialPolyMulModWord_foldl_bounds _ _ _ _ _
        exact (length_encList_encNat_of_lt hl hlt).trans (Nat.le_add_left _ _)
    · simp only [List.length_append, length_lowBits, ih.2, Nat.succ_mul]

/-- **Polynomial-time certificate for the Parvaresh-Vardy lossless strong condenser**
`pvCondenserBits` on unary parameters and raw input/seed bit lists (`PVCondenserQuery`). -/
theorem computableInPolyTime_pvCondenserBits :
    ComputableInPolyTime (fun q : PVCondenserQuery => pvCondenserBits q.toParams q.xBits q.yBits)
      encPVCondenserQuery encBits := by
  have hr : ComputableInPolyTime (fun q : PVCondenserQuery => 3 ^ trinomialStepAux q.seedWidth)
      encPVCondenserQuery encUnary :=
    computableInPolyTime_threePow_trinomialStepAux.comp (encPVCondenserQuery_seedWidth_polyTime id')
  have hw := unary_mul' (const 2) hr
  have hdeg := encPVCondenserQuery_polyDeg_polyTime id'
  have hm := encPVCondenserQuery_outCoords_polyTime id'
  have hf0 : ComputableInPolyTime (fun q : PVCondenserQuery =>
      bitListToCodes (2 * 3 ^ trinomialStepAux q.seedWidth) q.polyDeg q.xBits)
      encPVCondenserQuery (encList encNat) :=
    computableInPolyTime_bitListToCodes.comp
      (hw.prod (hdeg.prod (encPVCondenserQuery_xBits_polyTime id')))
  have hpar := encPVLoopPar_mk_polyTime hr hdeg (encPVCondenserQuery_powerBits_polyTime id')
    (bitsLsbValue (bitsTakeWithInput (encPVCondenserQuery_yBits_polyTime id') hw))
    (Cslib.AffineDisperser.Li.computableInPolyTime_shoupIrreducibleBits.comp hdeg)
  have hstep : ComputableInPolyTime (fun q : PVLoopPar × List ℕ × List Bool =>
      pvCondenserLoopStep q.1 q.2)
      (encProd encPVLoopPar (encProd (encList encNat) encBits))
      (encProd (encList encNat) encBits) := by
    have hp := fst encPVLoopPar (encProd (encList encNat) encBits)
    have hcur := (snd encPVLoopPar (encProd (encList encNat) encBits)).fst'
    exact (polyTime_trinomialPolyIterSqModWord.comp (hp.prod hcur)).prod (bitsAppend
      (snd encPVLoopPar (encProd (encList encNat) encBits)).snd'
      (bitsLow (unary_mul' (const 2) (encPVLoopPar_halfDeg_polyTime hp))
        (computableInPolyTime_trinomialHornerWord.comp
          ((encPVLoopPar_halfDeg_polyTime hp).prod (hcur.prod (encPVLoopPar_aCode_polyTime hp))))))
  have _ := hdeg.polyBounded
  have _ := hr.polyBounded
  have _ := hm.polyBounded
  have _ := hf0.polyBounded_length
  have hiter := (iterateWith (step := pvCondenserLoopStep) hpar hm (hf0.prod (const [])) hstep
    (bound := fun q => 2 * ((encList encNat (bitListToCodes (2 * 3 ^ trinomialStepAux q.seedWidth)
      q.polyDeg q.xBits)).length + q.polyDeg * (4 * (3 ^ trinomialStepAux q.seedWidth) + 1)) +
      1 + q.outCoords * (2 * 3 ^ trinomialStepAux q.seedWidth))
    (by growth_poly) fun q i hi => by
      obtain ⟨h1, h2⟩ := pvCondenserLoopStep_iterate_inv
        ⟨3 ^ trinomialStepAux q.seedWidth, q.polyDeg, q.powerBits,
          lsbValue (q.yBits.take (2 * 3 ^ trinomialStepAux q.seedWidth)),
          Cslib.AffineDisperser.Li.shoupIrreducibleBits q.polyDeg⟩
        (bitListToCodes (2 * 3 ^ trinomialStepAux q.seedWidth) q.polyDeg q.xBits) i
      rw [length_encProd, encBits_apply]
      dsimp only [Function.comp_apply] at h1 h2 ⊢
      rw [h2]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h1) 1)
        (Nat.mul_le_mul_right _ hi)).snd'
  refine hiter.of_enc_eq fun q => congrArg encBits ?_
  have htake (l : List Bool) : lsbValue (l.take (2 * 3 ^ trinomialStepAux q.seedWidth)) <
      2 ^ (2 * 3 ^ trinomialStepAux q.seedWidth) :=
    (lsbValue_lt _).trans_le (Nat.pow_le_pow_right two_pos (List.length_take_le _ _))
  simpa only [Function.comp_apply, pvCondenserBits, PVCondenserQuery.toParams,
    PVTrinomialParams.seedLen, List.nil_append] using
    (pvCondenserLoopStep_iterate_eq (trinomialStepAux q.seedWidth) q.polyDeg q.powerBits
      (lsbValue (q.yBits.take (2 * 3 ^ trinomialStepAux q.seedWidth)))
      (Cslib.AffineDisperser.Li.shoupIrreducibleBits q.polyDeg) (htake _) q.outCoords
      (bitListToCodes (2 * 3 ^ trinomialStepAux q.seedWidth) q.polyDeg q.xBits) []
      (fun x hx => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
        exact htake _)).symm

/-! ### Part 2: Unary parameter and building-block polytime helpers -/

section Helpers
variable {α : Type} {enc : α ↪ List Bool}
private theorem polyTime_pvLogTerm {n ℓ : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encUnary) :
    ComputableInPolyTime (fun x => pvLogTerm (n x) (ℓ x)) enc encUnary :=
  unary_add' ((unary_clog_const 2).comp (unary_mul'
    (unary_add' (unary_mul' (const 2) hn) (const 8)) (unary_add' hn (const 1)))) hℓ
private theorem polyTime_pvParamsNat_seedLen {invAlpha n k ℓ : α → ℕ}
    (hα : ComputableInPolyTime invAlpha enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encUnary) :
    ComputableInPolyTime (fun x => (pvParamsNat (invAlpha x) (n x) (k x) (ℓ x)).seedLen)
      enc encUnary :=
  unary_mul' (const 2) (computableInPolyTime_threePow_trinomialStepAux.comp
    (unary_mul' (unary_add' hα (const 1)) (unary_add' (polyTime_pvLogTerm hn hℓ) (const 2))))
private theorem polyTime_pvParamsNat_polyDeg {invAlpha n k ℓ : α → ℕ}
    (hα : ComputableInPolyTime invAlpha enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encUnary) :
    ComputableInPolyTime (fun x => (pvParamsNat (invAlpha x) (n x) (k x) (ℓ x)).polyDeg)
      enc encUnary :=
  (unary_bertrandPrime (unary_max' (const 4)
    (unary_div' hn (polyTime_pvParamsNat_seedLen (k := k) hα hn hℓ)))).of_enc_eq fun _ => rfl
private theorem polyTime_pvParamsNat_powerBits {invAlpha n k ℓ : α → ℕ}
    (hα : ComputableInPolyTime invAlpha enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encUnary) :
    ComputableInPolyTime (fun x => (pvParamsNat (invAlpha x) (n x) (k x) (ℓ x)).powerBits)
      enc encUnary :=
  unary_div' (unary_add' (unary_mul' (polyTime_pvParamsNat_seedLen (k := k) hα hn hℓ) hα) hα)
    (unary_add' hα (const 1))
private theorem polyTime_pvParamsNat_outCoords {invAlpha n k ℓ : α → ℕ}
    (hα : ComputableInPolyTime invAlpha enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encUnary) :
    ComputableInPolyTime (fun x => (pvParamsNat (invAlpha x) (n x) (k x) (ℓ x)).outCoords)
      enc encUnary := by
  have hb := polyTime_pvParamsNat_powerBits (k := k) hα hn hℓ
  exact unary_max' (const 1) (unary_div' (unary_sub' (unary_add' hk hb) (const 1)) hb)
private theorem polyTime_pvParamsNat_outBitLen {invAlpha n k ℓ : α → ℕ}
    (hα : ComputableInPolyTime invAlpha enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encUnary) :
    ComputableInPolyTime (fun x => (pvParamsNat (invAlpha x) (n x) (k x) (ℓ x)).outBitLen)
      enc encUnary :=
  unary_mul' (polyTime_pvParamsNat_outCoords hα hn hk hℓ)
    (polyTime_pvParamsNat_seedLen (k := k) hα hn hℓ)
private theorem polyTime_pvCondenserBits_pvParamsNat {invAlpha n k ℓ : α → ℕ}
    {xBits yBits : α → List Bool} (hα : ComputableInPolyTime invAlpha enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hℓ : ComputableInPolyTime ℓ enc encUnary) (hx : ComputableInPolyTime xBits enc encBits)
    (hy : ComputableInPolyTime yBits enc encBits) :
    ComputableInPolyTime (fun a =>
        pvCondenserBits (pvParamsNat (invAlpha a) (n a) (k a) (ℓ a)) (xBits a) (yBits a))
      enc encBits := by
  have hq := encPVCondenserQuery_mk_polyTime hn
    (polyTime_pvParamsNat_seedLen (k := k) hα hn hℓ)
    (polyTime_pvParamsNat_polyDeg (k := k) hα hn hℓ)
    (polyTime_pvParamsNat_powerBits (k := k) hα hn hℓ)
    (polyTime_pvParamsNat_outCoords hα hn hk hℓ) hx hy
  refine (computableInPolyTime_pvCondenserBits.comp hq).of_enc_eq fun a => congrArg encBits ?_
  simpa only [Function.comp_apply, PVCondenserQuery.ofParams, pvParamsNat_inLen] using
    (congrArg (fun p => pvCondenserBits p (xBits a) (yBits a))
      (PVCondenserQuery.toParams_ofParams (pvParamsNat (invAlpha a) (n a) (k a) (ℓ a))
        (xBits a) (yBits a))).symm
private structure ToeplitzFoldPar where
  rowIdx : ℕ
  inLen : ℕ
  aBits : List Bool
  wBits : List Bool
private enc_structure encToeplitzFoldPar : ToeplitzFoldPar where
  rowIdx : encUnary, inLen : encUnary, aBits : encBits, wBits : encBits
private theorem polyTime_toeplitzMulBits {L M : α → ℕ} {aBits wBits : α → List Bool}
    (hL : ComputableInPolyTime L enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (ha : ComputableInPolyTime aBits enc encBits) (hw : ComputableInPolyTime wBits enc encBits) :
    ComputableInPolyTime (fun x => toeplitzMulBits (L x) (M x) (aBits x) (wBits x))
      enc encBits := by
  refine mapToBitsWithInput (range.comp hL) ?_
  have hx := fst enc encUnary
  have hpar := encToeplitzFoldPar_mk_polyTime (snd enc encUnary) (hM.comp hx)
    (ha.comp hx) (hw.comp hx)
  have hstep : ComputableInPolyTime (fun q : (ToeplitzFoldPar × Bool) × ℕ =>
      q.1.2 ^^ (q.1.1.aBits.getD (q.1.1.rowIdx + (q.1.1.inLen - 1 - q.2)) false &&
        q.1.1.wBits.getD q.2 false))
      (encProd (encProd encToeplitzFoldPar encBool) encUnary) encBool := by
    have hp := (fst (encProd encToeplitzFoldPar encBool) encUnary).fst'
    have hacc := (fst (encProd encToeplitzFoldPar encBool) encUnary).snd'
    have hj := snd (encProd encToeplitzFoldPar encBool) encUnary
    have hidx := unary_add' (encToeplitzFoldPar_rowIdx_polyTime hp)
      (unary_sub' (unary_sub' (encToeplitzFoldPar_inLen_polyTime hp) (const 1)) hj)
    exact (of_finite (fun p : Bool × Bool × Bool => p.1 ^^ (p.2.1 && p.2.2))).comp
      (hacc.prod ((bitsGetDWithInput (encToeplitzFoldPar_aBits_polyTime hp) hidx false).prod
        (bitsGetDWithInput (encToeplitzFoldPar_wBits_polyTime hp) hj false)))
  exact foldlWith (encA := encUnary) (encL := encList encUnary) (encB := encBool)
    (encP := encToeplitzFoldPar)
    (step := fun par acc j => acc ^^ (par.aBits.getD (par.rowIdx + (par.inLen - 1 - j)) false &&
      par.wBits.getD j false))
    hpar (range.comp (hM.comp hx)) (const false) hstep
    (B := fun _ => 1) (.const 1) fun _ _ _ => by simp
private theorem polyTime_guvBlockLen {n k t ℓ : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encUnary) :
    ComputableInPolyTime (fun x => guvBlockLen (n x) (k x) (t x) (ℓ x)) enc encUnary := by
  have h2t := unary_mul' (const 2) ht
  have hnc := polyTime_pvParamsNat_outBitLen (unary_mul' (const 8) h2t) hn hk
    (unary_add' hℓ (const 2))
  exact unary_div' (unary_sub' (unary_add' hnc h2t) (const 1)) h2t
private theorem polyTime_guvBlockOutPer {m t : α → ℕ}
    (hm : ComputableInPolyTime m enc encUnary) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => guvBlockOutPer (m x) (t x)) enc encUnary := by
  have h2t := unary_mul' (const 2) ht
  exact unary_div' (unary_sub' (unary_add' hm h2t) (const 1)) h2t
private theorem polyTime_guvBlockUseMulti {n k m t ℓ : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hℓ : ComputableInPolyTime ℓ enc encUnary) :
    ComputableInPolyTime (fun x => guvBlockUseMulti (n x) (k x) (m x) (t x) (ℓ x)) enc encBool := by
  have h2t := unary_mul' (const 2) ht
  have hL := polyTime_guvBlockLen hn hk ht hℓ
  have hlhs := unary_add' (unary_add' (polyTime_guvBlockOutPer hm ht)
    (unary_sub' (unary_mul' h2t hL) hk))
    (unary_mul' (const 3) (unary_add' (unary_add' hℓ (const 2)) ((unary_clog_const 2).comp h2t)))
  exact (unary_le' hlhs hL).of_enc_eq fun _ => rfl
private theorem polyTime_guvBlockSeedLen {n k m t ℓ : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hℓ : ComputableInPolyTime ℓ enc encUnary) :
    ComputableInPolyTime (fun x => guvBlockSeedLen (n x) (k x) (m x) (t x) (ℓ x)) enc encUnary := by
  have hα := unary_mul' (const 8) (unary_mul' (const 2) ht)
  have hℓ2 := unary_add' hℓ (const 2)
  exact (unary_add' (polyTime_pvParamsNat_seedLen (k := k) hα hn hℓ2)
    (ite' (polyTime_guvBlockUseMulti hn hk hm ht hℓ)
      (unary_sub' (unary_add' (polyTime_guvBlockOutPer hm ht)
        (polyTime_guvBlockLen hn hk ht hℓ)) (const 1))
      (unary_sub' (unary_add' hm (polyTime_pvParamsNat_outBitLen hα hn hk hℓ2)) (const 1))))
    |>.of_enc_eq fun _ => rfl
private theorem polyTime_guvBlockExtBits {n k m t ℓ : α → ℕ} {xBits yBits : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hℓ : ComputableInPolyTime ℓ enc encUnary) (hx : ComputableInPolyTime xBits enc encBits)
    (hy : ComputableInPolyTime yBits enc encBits) :
    ComputableInPolyTime
      (fun a => guvBlockExtBits (n a) (k a) (m a) (t a) (ℓ a) (xBits a) (yBits a))
      enc encBits := by
  have h2t := unary_mul' (const 2) ht
  have hα := unary_mul' (const 8) h2t
  have hℓ2 := unary_add' hℓ (const 2)
  have hdpv := polyTime_pvParamsNat_seedLen (k := k) hα hn hℓ2
  have hnc := polyTime_pvParamsNat_outBitLen hα hn hk hℓ2
  have hL := polyTime_guvBlockLen hn hk ht hℓ
  have hmBlk := polyTime_guvBlockOutPer hm ht
  have hz := polyTime_pvCondenserBits_pvParamsNat hα hn hk hℓ2 hx
    (bitsRowWithInput hdpv (const 0) hy)
  have hy2Multi := bitsRowWithInput (unary_sub' (unary_add' hmBlk hL) (const 1)) (const 0)
    (bitsDropWithInput hy hdpv)
  have hblkBody : ComputableInPolyTime (fun q : α × List Bool =>
      toeplitzMulBits (guvBlockOutPer (m q.1) (t q.1)) (guvBlockLen (n q.1) (k q.1) (t q.1) (ℓ q.1))
        (listRow (guvBlockOutPer (m q.1) (t q.1) + guvBlockLen (n q.1) (k q.1) (t q.1) (ℓ q.1) - 1)
          0 ((yBits q.1).drop (guvBlockPV (n q.1) (k q.1) (t q.1) (ℓ q.1)).seedLen)) q.2)
      (encProd enc encBits) encBits :=
    polyTime_toeplitzMulBits (hmBlk.comp (fst' id')) (hL.comp (fst' id'))
      (hy2Multi.comp (fst' id')) (snd' id')
  have hmulti := bitsRowWithInput hm (const 0) (bitsFlatten (mapWithInput (f := fun a blk =>
      toeplitzMulBits (guvBlockOutPer (m a) (t a)) (guvBlockLen (n a) (k a) (t a) (ℓ a))
        (listRow (guvBlockOutPer (m a) (t a) + guvBlockLen (n a) (k a) (t a) (ℓ a) - 1) 0
          ((yBits a).drop (guvBlockPV (n a) (k a) (t a) (ℓ a)).seedLen)) blk)
      (bitsRowsWithInput h2t hL hz) hblkBody))
  have hsingle := polyTime_toeplitzMulBits hm hnc
    (bitsRowWithInput (unary_sub' (unary_add' hm hnc) (const 1)) (const 0)
      (bitsDropWithInput hy hdpv)) hz
  exact (ite' (polyTime_guvBlockUseMulti hn hk hm ht hℓ) hmulti hsingle).of_enc_eq fun _ => rfl
private theorem polyTime_guvBaseErrBits {n ℓ : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encUnary) :
    ComputableInPolyTime (fun x => guvBaseErrBits (n x) (ℓ x)) enc encUnary :=
  unary_add' (unary_add' hℓ (unary_mul' (const 2) ((unary_clog_const 2).comp hn))) (const 3)
private theorem polyTime_guvSeedLen {n ℓ : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encUnary) :
    ComputableInPolyTime (fun x => guvSeedLen (n x) (ℓ x)) enc encUnary :=
  (unary_add' (unary_mul' (const (9 * 1100 * 18 ^ 2)) (unary_add'
    (polyTime_pvLogTerm hn (unary_add' (polyTime_guvBaseErrBits hn hℓ) (const 2))) (const 2)))
    (const 64)).of_enc_eq fun _ => congrArg encUnary (by
      simp only [guvSeedLen, guvBaseSeedLen, guvBlockSeedSlack]
      ring)
private theorem polyTime_guvLevel {d k : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => guvLevel (d x) (k x)) enc encUnary := by
  have h16d := unary_mul' (const 16) hd
  exact (ite' (unary_le' hk h16d) (const 0)
    ((unary_clog_const 2).comp
      (unary_div' (unary_sub' (unary_add' hk h16d) (const 1)) h16d))).of_enc_eq fun x => by
    simp only [guvLevel, decide_eq_true_eq, Function.comp_apply]
private theorem polyTime_guvStepSeedLen {n d ℓ₀ : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hℓ : ComputableInPolyTime ℓ₀ enc encUnary) :
    ComputableInPolyTime (fun x => guvStepSeedLen (n x) (d x) (ℓ₀ x)) enc encUnary :=
  unary_add' (polyTime_pvParamsNat_seedLen (k := fun _ => 0) (const 8) hn hℓ)
    (polyTime_guvBlockSeedLen hn (unary_mul' (const 2) hd) hd (const 16) hℓ)
private theorem polyTime_guvBaseExtBits {n d ℓ k : α → ℕ} {xBits yBits : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hℓ : ComputableInPolyTime ℓ enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hx : ComputableInPolyTime xBits enc encBits) (hy : ComputableInPolyTime yBits enc encBits) :
    ComputableInPolyTime (fun a => guvBaseExtBits (n a) (d a) (ℓ a) (k a) (xBits a) (yBits a))
      enc encBits := by
  have hm := unary_div' (unary_add' hk (const 1)) (const 2)
  exact polyTime_guvBlockExtBits hn hk hm (const 18) hℓ hx
    (bitsRowWithInput (polyTime_guvBlockSeedLen hn hk hm (const 18) hℓ) (const 0)
      (bitsRowWithInput hd (const 0) hy))
private theorem polyTime_guvHalfLen {n k ℓ₀ : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hℓ : ComputableInPolyTime ℓ₀ enc encUnary) :
    ComputableInPolyTime (fun x => guvHalfLen (n x) (k x) (ℓ₀ x)) enc encUnary :=
  unary_div' (unary_add' (polyTime_pvParamsNat_outBitLen (const 8) hn hk hℓ) (const 1)) (const 2)
private theorem polyTime_guvSubK {n k ℓ₀ : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hℓ : ComputableInPolyTime ℓ₀ enc encUnary) :
    ComputableInPolyTime (fun x => guvSubK (n x) (k x) (ℓ₀ x)) enc encUnary :=
  unary_sub' (unary_sub' hk (polyTime_guvHalfLen hn hk hℓ)) hℓ
private theorem polyTime_guvStageK {n ℓ₀ k : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hℓ : ComputableInPolyTime ℓ₀ enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ∀ j : ℕ, ComputableInPolyTime (fun x => guvStageK (n x) (ℓ₀ x) (k x) j) enc encUnary
  | 0 => hk
  | j + 1 => by
    have hprev := polyTime_guvStageK hn hℓ hk j
    have hout := unary_div' (unary_add' (polyTime_guvSubK hn hprev hℓ) (const 1)) (const 2)
    exact (unary_sub' (unary_sub' hprev hout) hℓ).of_enc_eq fun x => congrArg encUnary (by
      rw [guvStageK, Function.iterate_succ_apply', ← guvStageK])
end Helpers

/-! ### Part 3: Explicit DFS stack machine and `computableInPolyTime_guvExtBits` -/

private structure GUVStackPar where
  inLen : ℕ
  seedLen : ℕ
  baseErrBits : ℕ
private enc_structure encGUVStackPar : GUVStackPar where
  inLen : encUnary, seedLen : encUnary, baseErrBits : encUnary
private structure GUVEvalCmd where
  fuel : ℕ
  k : ℕ
  xBits : List Bool
  yBits : List Bool
private enc_structure encGUVEvalCmd : GUVEvalCmd where
  fuel : encUnary, k : encUnary, xBits : encBits, yBits : encBits
private abbrev guvCmdOk (B : ℕ) : GUVEvalCmd ⊕ ℕ → Prop
  | .inl e => e.fuel ≤ B ∧ e.k ≤ B ∧ e.xBits.length ≤ B ∧ e.yBits.length ≤ B
  | .inr k => k ≤ B

private def guvStageChild (par : GUVStackPar) (fuel' k j : ℕ) (xBits yBits : List Bool) :
    GUVEvalCmd :=
  let ds := guvStepSeedLen par.inLen par.seedLen par.baseErrBits
  let yj := listRow ds 0 (yBits.drop (j * ds))
  let kj := guvStageK par.inLen par.baseErrBits k j
  let p := pvParamsNat 8 par.inLen kj par.baseErrBits
  let L := guvHalfLen par.inLen kj par.baseErrBits
  let zBits := pvCondenserBits p xBits (listRow p.seedLen 0 yj)
  let sBits := guvBlockExtBits par.inLen (2 * par.seedLen) par.seedLen 16 par.baseErrBits
    (listRow par.inLen 0 (listRow L 0 (zBits.drop L)))
    (listRow (guvBlockSeedLen par.inLen (2 * par.seedLen) par.seedLen 16 par.baseErrBits) 0
      (yj.drop p.seedLen))
  ⟨fuel', guvSubK par.inLen kj par.baseErrBits, listRow par.inLen 0 (listRow L 0 zBits), sBits⟩
private def guvStackStep (par : GUVStackPar) :
    List (GUVEvalCmd ⊕ ℕ) × List (List Bool) → List (GUVEvalCmd ⊕ ℕ) × List (List Bool)
  | ([], vs) => ([], vs)
  | (.inl c :: rest, vs) =>
      if c.fuel = 0 ∨ c.k ≤ 16 * par.seedLen then
        (rest, guvBaseExtBits par.inLen par.seedLen par.baseErrBits c.k c.xBits c.yBits :: vs)
      else
        let mk j := Sum.inl (guvStageChild par (c.fuel - 1) c.k j c.xBits c.yBits)
        (mk 0 :: mk 1 :: mk 2 :: mk 3 :: .inr c.k :: rest, vs)
  | (.inr k :: rest, w3 :: w2 :: w1 :: w0 :: vs) =>
      (rest, listRow ((k + 1) / 2) 0 (((w0 ++ w1) ++ w2) ++ w3) :: vs)
  | (.inr _ :: rest, vs) => (rest, vs)
private theorem guvStageK_le (n ℓ₀ k j : ℕ) : guvStageK n ℓ₀ k j ≤ k := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [guvStageK, Function.iterate_succ_apply', ← guvStageK]
    omega
private theorem guvStackStep_run (par : GUVStackPar) :
    ∀ (fuel k : ℕ) (xBits yBits : List Bool) (rest : List (GUVEvalCmd ⊕ ℕ)) (vs : List (List Bool)),
      ∃ s ≤ 3 * 4 ^ fuel - 1,
        (guvStackStep par)^[s] (.inl ⟨fuel, k, xBits, yBits⟩ :: rest, vs) =
          (rest,
            guvRecExtBitsAux par.inLen par.seedLen par.baseErrBits fuel k xBits yBits :: vs) := by
  intro fuel
  induction fuel with
  | zero => exact fun _ _ _ _ _ => ⟨1, by decide, by simp [guvStackStep, guvRecExtBitsAux]⟩
  | succ fuel ih =>
    intro k xBits yBits rest vs
    by_cases hk : k ≤ 16 * par.seedLen
    · refine ⟨1, ?_, by simp [guvStackStep, guvRecExtBitsAux, hk]⟩
      have := Nat.one_le_pow (fuel + 1) 4 (by decide)
      omega
    · let c (j : ℕ) := guvStageChild par fuel k j xBits yBits
      let w (j : ℕ) := guvRecExtBitsAux par.inLen par.seedLen par.baseErrBits fuel
        (c j).k (c j).xBits (c j).yBits
      have hrun (j : ℕ) (r : List (GUVEvalCmd ⊕ ℕ)) (v : List (List Bool)) :
          ∃ s ≤ 3 * 4 ^ fuel - 1, (guvStackStep par)^[s] (.inl (c j) :: r, v) = (r, w j :: v) :=
        ih (c j).k (c j).xBits (c j).yBits r v
      obtain ⟨s0, hs0, hr0⟩ := hrun 0 (.inl (c 1) :: .inl (c 2) :: .inl (c 3) :: .inr k :: rest) vs
      obtain ⟨s1, hs1, hr1⟩ := hrun 1 (.inl (c 2) :: .inl (c 3) :: .inr k :: rest) (w 0 :: vs)
      obtain ⟨s2, hs2, hr2⟩ := hrun 2 (.inl (c 3) :: .inr k :: rest) (w 1 :: w 0 :: vs)
      obtain ⟨s3, hs3, hr3⟩ := hrun 3 (.inr k :: rest) (w 2 :: w 1 :: w 0 :: vs)
      refine ⟨1 + s3 + s2 + s1 + s0 + 1, ?_, ?_⟩
      · have := Nat.one_le_pow fuel 4 (by decide)
        rw [pow_succ']
        omega
      · rw [Function.iterate_add_apply, Function.iterate_one,
          show guvStackStep par (.inl ⟨fuel + 1, k, xBits, yBits⟩ :: rest, vs) =
            (.inl (c 0) :: .inl (c 1) :: .inl (c 2) :: .inl (c 3) :: .inr k :: rest, vs) by
            simp [guvStackStep, hk, c],
          Function.iterate_add_apply, hr0, Function.iterate_add_apply, hr1,
          Function.iterate_add_apply, hr2, Function.iterate_add_apply, hr3,
          Function.iterate_one, guvStackStep]
        simp only [guvRecExtBitsAux, hk, ↓reduceIte, guvFourStageExtBits, guvStepExtBits, w, c,
          guvStageChild]
private theorem polyTime_guvStageChild {α : Type} {enc : α ↪ List Bool}
    {par : α → GUVStackPar} {fuel' k : α → ℕ} {xBits yBits : α → List Bool}
    (hpar : ComputableInPolyTime par enc encGUVStackPar)
    (hfuel : ComputableInPolyTime fuel' enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hx : ComputableInPolyTime xBits enc encBits) (hy : ComputableInPolyTime yBits enc encBits)
    (j : ℕ) :
    ComputableInPolyTime (fun a => guvStageChild (par a) (fuel' a) (k a) j (xBits a) (yBits a))
      enc encGUVEvalCmd := by
  have hn := encGUVStackPar_inLen_polyTime hpar
  have hd := encGUVStackPar_seedLen_polyTime hpar
  have hℓ := encGUVStackPar_baseErrBits_polyTime hpar
  have hds := polyTime_guvStepSeedLen hn hd hℓ
  have hyj := bitsRowWithInput hds (const 0) (bitsDropWithInput hy (unary_mul' (const j) hds))
  have hkj := polyTime_guvStageK hn hℓ hk j
  have hdpv := polyTime_pvParamsNat_seedLen (k := fun a => guvStageK (par a).inLen
    (par a).baseErrBits (k a) j) (const 8) hn hℓ
  have hL := polyTime_guvHalfLen hn hkj hℓ
  have hz := polyTime_pvCondenserBits_pvParamsNat (const 8) hn hkj hℓ hx
    (bitsRowWithInput hdpv (const 0) hyj)
  exact encGUVEvalCmd_mk_polyTime hfuel (polyTime_guvSubK hn hkj hℓ)
    (bitsRowWithInput hn (const 0) (bitsRowWithInput hL (const 0) hz))
    (polyTime_guvBlockExtBits hn (unary_mul' (const 2) hd) hd (const 16) hℓ
      (bitsRowWithInput hn (const 0) (bitsRowWithInput hL (const 0) (bitsDropWithInput hz hL)))
      (bitsRowWithInput (polyTime_guvBlockSeedLen hn (unary_mul' (const 2) hd) hd (const 16) hℓ)
        (const 0) (bitsDropWithInput hyj hdpv)))
private theorem polyTime_guvStackStep :
    ComputableInPolyTime (fun q : GUVStackPar × List (GUVEvalCmd ⊕ ℕ) × List (List Bool) =>
        guvStackStep q.1 q.2)
      (encProd encGUVStackPar (encStackPair (encSum encGUVEvalCmd encUnary) encBits))
      (encStackPair (encSum encGUVEvalCmd encUnary) encBits) := by
  let encCmd := encSum encGUVEvalCmd encUnary
  let encSt := encStackPair encCmd encBits
  refine sumStackStep_polyTime guvStackStep (fun _ _ => rfl) ?_ ?_
  · have hpar := (fst (encProd encGUVStackPar encSt) encGUVEvalCmd).fst'
    have hrest := (fst (encProd encGUVStackPar encSt) encGUVEvalCmd).snd'.fst'
    have hvs := (fst (encProd encGUVStackPar encSt) encGUVEvalCmd).snd'.snd'
    have hc := snd (encProd encGUVStackPar encSt) encGUVEvalCmd
    have hfuel := encGUVEvalCmd_fuel_polyTime hc
    have hk := encGUVEvalCmd_k_polyTime hc
    have hx := encGUVEvalCmd_xBits_polyTime hc
    have hy := encGUVEvalCmd_yBits_polyTime hc
    have hcond := bool_or.comp ((unary_beq hfuel (const 0)).prod
      (unary_le' hk (unary_mul' (const 16) (encGUVStackPar_seedLen_polyTime hpar))))
    have hbase := hrest.prod ((cons encBits).comp ((polyTime_guvBaseExtBits
      (encGUVStackPar_inLen_polyTime hpar) (encGUVStackPar_seedLen_polyTime hpar)
      (encGUVStackPar_baseErrBits_polyTime hpar) hk hx hy).prod hvs))
    have hmk (j : ℕ) := (sumInl encGUVEvalCmd encUnary).comp
      (polyTime_guvStageChild hpar (unary_sub' hfuel (const 1)) hk hx hy j)
    have hcs := (cons encCmd).comp ((hmk 0).prod ((cons encCmd).comp ((hmk 1).prod
      ((cons encCmd).comp ((hmk 2).prod ((cons encCmd).comp ((hmk 3).prod
        ((cons encCmd).comp (((sumInr encGUVEvalCmd encUnary).comp hk).prod hrest)))))))))
    exact (ite' hcond hbase (hcs.prod hvs)).of_enc_eq fun q => congrArg encSt (by
      simp only [guvStackStep, Function.comp_apply, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq])
  · have hrest := (fst (encProd encGUVStackPar encSt) encUnary).snd'.fst'
    have hvs := (fst (encProd encGUVStackPar encSt) encUnary).snd'.snd'
    have hk := snd (encProd encGUVStackPar encSt) encUnary
    have hcomb := bitsRowWithInput (unary_div' (unary_add' hk (const 1)) (const 2)) (const 0)
      (bitsAppend (bitsAppend (bitsAppend (listGetDWithInput hvs (const 3) [])
        (listGetDWithInput hvs (const 2) [])) (listGetDWithInput hvs (const 1) []))
        (listGetDWithInput hvs (const 0) []))
    have hpop := hrest.prod ((cons encBits).comp (hcomb.prod (listDropWithInput hvs (const 4))))
    exact (ite' (unary_le' (const 4) (length_list' hvs)) hpop (hrest.prod hvs)).of_enc_eq fun q =>
      congrArg encSt (by
        rcases q with ⟨⟨_, _, vs⟩, k⟩
        rcases vs with _ | ⟨w3, _ | ⟨w2, _ | ⟨w1, _ | ⟨w0, tail⟩⟩⟩⟩ <;> simp [guvStackStep])
private theorem length_encGUVCmd_le {B : ℕ} {c : GUVEvalCmd ⊕ ℕ} (hc : guvCmdOk B c) :
    (encSum encGUVEvalCmd encUnary c).length ≤ 7 * B + 4 := by
  cases c with
  | inl e =>
    obtain ⟨hf, hk, hx, hy⟩ := hc
    simp only [encSum_inl, List.length_cons, encGUVEvalCmd_apply, encGUVEvalCmdFields,
      length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
    omega
  | inr k =>
    simp only [encSum_inr, List.length_cons, encUnary_apply, List.length_replicate]
    omega
private theorem guvStackStep_preserve (par : GUVStackPar) {C V B : ℕ}
    (hparB : par.inLen ≤ B ∧ par.seedLen ≤ B) {st : List (GUVEvalCmd ⊕ ℕ) × List (List Bool)}
    (hst : StackBounds C V (guvCmdOk B) (fun v : List Bool => v.length ≤ B) st) :
    StackBounds (C + 4) (V + 1) (guvCmdOk B) (fun v : List Bool => v.length ≤ B)
      (guvStackStep par st) := by
  refine StackBounds.step hst (Nat.le_add_right C 4) (fun _ h => h) (fun _ h => h)
    (fun _ => rfl) fun c rest vs hc hC hV hrest _ hvs hkeep hpush => ?_
  cases c with
  | inl e =>
    simp only [guvStackStep]
    split_ifs
    · exact hpush _ (by
        simp only [guvBaseExtBits, length_guvBlockExtBits]
        omega)
    · refine StackBounds.pushCmds (C' := C + 4) (cmds := [
        .inl (guvStageChild par (e.fuel - 1) e.k 0 e.xBits e.yBits),
        .inl (guvStageChild par (e.fuel - 1) e.k 1 e.xBits e.yBits),
        .inl (guvStageChild par (e.fuel - 1) e.k 2 e.xBits e.yBits),
        .inl (guvStageChild par (e.fuel - 1) e.k 3 e.xBits e.yBits),
        .inr e.k]) hC (by simp) hV (fun d hd => ?_) hrest hvs
      have hch (j : ℕ) :
          guvCmdOk B (.inl (guvStageChild par (e.fuel - 1) e.k j e.xBits e.yBits)) := by
        have hkj := guvStageK_le par.inLen par.baseErrBits e.k j
        refine ⟨Nat.sub_le_of_le_add (by omega), (Nat.sub_le _ _).trans
          ((Nat.sub_le _ _).trans (hkj.trans hc.2.1)), by simp [guvStageChild, hparB.1],
          by simp [guvStageChild, hparB.2]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;>
        first | exact hch 0 | exact hch 1 | exact hch 2 | exact hch 3 | exact hc.2.1
  | inr k =>
    rcases vs with _ | ⟨w3, _ | ⟨w2, _ | ⟨w1, _ | ⟨w0, tail⟩⟩⟩⟩ <;> try exact hkeep
    simp only [guvStackStep]
    refine ⟨by
      dsimp only
      omega, by
      dsimp only
      simp only [List.length_cons] at hV ⊢
      omega, hrest, List.forall_mem_cons.mpr ⟨by
        simp only [length_listRow]
        omega, fun v hv => hvs v (by simp [hv])⟩⟩
private theorem polyTime_guvExtBits_recBranch :
    ComputableInPolyTime (fun q : GUVExtQuery =>
        guvRecExtBitsAux q.inLen (guvSeedLen q.inLen q.errBits) (guvBaseErrBits q.inLen q.errBits)
          (guvLevel (guvSeedLen q.inLen q.errBits) (min q.minEnt q.inLen))
          q.minEnt q.xBits q.yBits)
      encGUVExtQuery encBits := by
  have hn := encGUVExtQuery_inLen_polyTime id'
  have hk := encGUVExtQuery_minEnt_polyTime id'
  have hℓ := encGUVExtQuery_errBits_polyTime id'
  have hx := encGUVExtQuery_xBits_polyTime id'
  have hy := encGUVExtQuery_yBits_polyTime id'
  have hd := polyTime_guvSeedLen hn hℓ
  let B₀ (q : GUVExtQuery) : ℕ :=
    (q.inLen + 1) + guvSeedLen q.inLen q.errBits + q.minEnt + q.xBits.length + q.yBits.length
  have hB₀ : PolyBounded (fun q : GUVExtQuery => (encGUVExtQuery q).length) B₀ := by
    have _ := hn.polyBounded
    have _ := hd.polyBounded
    have _ := hk.polyBounded
    have _ := hx.polyBounded_length
    have _ := hy.polyBounded_length
    dsimp only [B₀]
    growth_poly
  have h2pow (q : GUVExtQuery) :
      2 ^ guvLevel (guvSeedLen q.inLen q.errBits) (min q.minEnt q.inLen) ≤ q.inLen + 1 :=
    (two_pow_guvLevel_le _ (min q.minEnt q.inLen)).trans (by omega)
  have hrun := boundedStackRun_polyTime guvStackStep
    (encGUVStackPar_mk_polyTime hn hd (polyTime_guvBaseErrBits hn hℓ))
    (unary_mul' (const 3) (unary_mul' (unary_add' hn (const 1)) (unary_add' hn (const 1))))
    ((sumInl encGUVEvalCmd encUnary).comp
      (encGUVEvalCmd_mk_polyTime (polyTime_guvLevel hd (unary_min' hk hn)) hk hx hy))
    polyTime_guvStackStep (fun q _ _ c => guvCmdOk (B₀ q) c) (fun q _ v => v.length ≤ B₀ q)
    [] 0 (.const 4) (.const 0) hB₀ (.const 0) (.const 0) (.const 0) (.const 0)
    (by growth_poly : PolyBounded _ fun q => 7 * B₀ q + 4)
    (fun q => by
      have hlt := Nat.lt_two_pow_self (n := guvLevel (guvSeedLen q.inLen q.errBits)
        (min q.minEnt q.inLen))
      have h2 := h2pow q
      dsimp only [guvCmdOk, B₀, Function.comp_apply]
      exact ⟨by omega, by omega, by omega, by omega⟩)
    (fun q _ _ _ hc => (length_encGUVCmd_le hc).trans (by omega))
    (fun q _ _ hv => by simpa only [encBits_apply, zero_mul, zero_add] using hv)
    (fun q _ _ _ _ _ hst => guvStackStep_preserve _
      (by
        dsimp only [B₀]
        exact ⟨by omega, by omega⟩) hst)
  refine hrun.of_enc_eq fun q => congrArg encBits ?_
  have h4 : 4 ^ guvLevel (guvSeedLen q.inLen q.errBits) (min q.minEnt q.inLen) ≤
      (q.inLen + 1) * (q.inLen + 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm, pow_mul, sq]
    exact Nat.mul_le_mul (h2pow q) (h2pow q)
  exact (headD_iterate_of_run
    (guvStackStep ⟨q.inLen, guvSeedLen q.inLen q.errBits, guvBaseErrBits q.inLen q.errBits⟩)
    (guvStackStep_run _ _ q.minEnt q.xBits q.yBits [] []) (by omega) rfl).symm
/-- **Polynomial-time certificate for the explicit GUV09 optimal-seed strong seeded extractor**
`guvExtBits` on unary `(inLen, minEnt, errBits)` and raw input/seed bit lists (`GUVExtQuery`). -/
theorem computableInPolyTime_guvExtBits :
    ComputableInPolyTime (fun q : GUVExtQuery => guvExtBits q.toParams q.xBits q.yBits)
      encGUVExtQuery encBits := by
  have hn := encGUVExtQuery_inLen_polyTime id'
  have hk := encGUVExtQuery_minEnt_polyTime id'
  have hℓ := encGUVExtQuery_errBits_polyTime id'
  have hd := polyTime_guvSeedLen hn hℓ
  have hbase := polyTime_guvBaseExtBits hn hd hℓ hk (encGUVExtQuery_xBits_polyTime id')
    (encGUVExtQuery_yBits_polyTime id')
  exact (ite' (unary_le' hk (unary_mul' (const 16) hd)) hbase
    polyTime_guvExtBits_recBranch).of_enc_eq fun q => congrArg encBits (by
      simp only [guvExtBits, GUVExtQuery.toParams, GUVParams.seedLen, GUVParams.baseErrBits,
        decide_eq_true_eq]
      rfl)
/-! ### Non-vacuity and agreement witnesses -/
/-- Non-vacuity witness: concrete `PVCondenserQuery` round-trip and bit-for-bit agreement with
`pvCondenserBitString` on `pvParamsNat 8 16 10 2`. -/
private example :
    let p := pvParamsNat 8 16 10 2
    (PVCondenserQuery.ofParams p [] []).toParams = p ∧
      ∀ (x : BitString p.inLen) (y : BitString p.seedLen),
        pvCondenserBits (PVCondenserQuery.ofParams p (List.ofFn x) (List.ofFn y)).toParams
          (List.ofFn x) (List.ofFn y) = List.ofFn (pvCondenserBitString p x y) := by
  intro p
  obtain ⟨hr, hr5, _, _⟩ := pvParamsNat_isStrongLosslessCondenser (invAlpha := 8) (by decide)
    (n := 16) (k := 10) (by decide) 2
  refine ⟨PVCondenserQuery.toParams_ofParams p [] [], fun x y => ?_⟩
  rw [PVCondenserQuery.toParams_ofParams]
  exact pvCondenserBits_eq_pvCondenserBitString p hr ((by decide : 3 ≤ 5).trans hr5) x y
/-- Non-vacuity witness: concrete `GUVExtQuery` round-trip and bit-for-bit agreement with `guvExt`
on `(n = 16, k = 10, errBits = 2)`. -/
private example :
    let p : GUVParams := ⟨16, 10, 2⟩
    (GUVExtQuery.ofParams p [] []).toParams = p ∧
      ∀ (x : BitString p.inLen) (y : BitString p.seedLen),
        guvExtBits (GUVExtQuery.ofParams p (List.ofFn x) (List.ofFn y)).toParams
          (List.ofFn x) (List.ofFn y) = List.ofFn (guvExt p x y) :=
  ⟨rfl, guvExtBits_eq ⟨16, 10, 2⟩ (by decide)⟩
end Cslib.Probability
