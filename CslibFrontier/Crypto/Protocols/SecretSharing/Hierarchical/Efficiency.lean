/-
Copyright (c) 2026 Phillipp Schoppmann, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SpanProgram.EliminationSynthesis
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Protocols.SecretSharing.Hierarchical.PrimeField
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ZModLinAlg
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.LinearEquivalence
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.Synthesis
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Efficiency Certificates for Birkhoff Hierarchical Secret Sharing

This module supplies computable sharing and reconstruction algorithms together with efficiency
certificates for Tassa's Birkhoff-interpolation hierarchical secret-sharing scheme (Tassa, TCC 2004
/ *Journal of Cryptology*, 2007), completing the efficiency objective of #10772 on top of
`CslibFrontier/Crypto/Protocols/SecretSharing/Hierarchical/PrimeField.lean`.

## Scope

* **Uniform polynomial-time modular sharing (`ComputableInPolyTime`):** `descFactorialMod`,
  `birkhoffEntryNat`, `birkhoffShareNat`, and multi-party `birkhoffShareAllNat` evaluate Birkhoff
  shares modulo `q` in exact agreement with `linearShare (birkhoffMSP ...)`
  (`birkhoffShareNat_cast_eq_linearShare`, `birkhoffShareAllNat_getElem_cast`), with uniform
  multi-tape Turing-machine polynomial-time certificates (`computableInPolyTime_birkhoffShareNat`,
  `computableInPolyTime_birkhoffShareAllNat`) over standard binary encodings (no unary caller
  assumptions).
* **Uniform polynomial-time modular reconstruction over `ZMod p` (`ComputableInPolyTime`):**
  `birkhoffReconstructNat` solves the augmented Birkhoff linear system modulo `p` via the
  pivot-reduced elimination library `Cslib.Complexity.ZModLinAlg` (`vecListInsert`, `reduceVec`).
  Over any prime modulus `p`, every accepted coalition (and in particular every Pólya-satisfying
  coalition when `birkhoffPrimeBound (tailDim + 1) B < p`) recovers `secret % p`
  (`birkhoffReconstructNat_eq_mod_of_accepts`, `birkhoffReconstructNat_eq_mod_of_polya`), with a
  uniform multi-tape Turing-machine polynomial-time certificate
  (`computableInPolyTime_birkhoffReconstructNat`) over standard binary inputs `(p, k, entries)`.
* **Arbitrary-field elimination combiner and field-gate circuit bound:** over any `[Field F]
  [DecidableEq F]`, `birkhoffReconstruct` combines shares via `MonotoneSpanProgram.recombination`
  (no `Classical.choose`), recovering `secret` for every accepted or large-characteristic
  Pólya-satisfying coalition (`birkhoffReconstruct_linearShare_of_accepts`,
  `birkhoffReconstruct_linearShare_of_polya`), with a per-shape `fullInterpretation (k := 2)`
  field-gate circuit bound via `Cslib.Circuits.Synthesis.full_recombination`
  (`full_birkhoffReconstruct`; cf. #5293 for uniform bit-operation bounds over arbitrary encoded
  fields).
* **Citations:** Plain-prose references only (no registered cited headline or verified
  primary-source section/theorem locators claimed here).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.BirkhoffPartySpec`,
  `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.encBirkhoffPartySpec`: party `(point, level)`
  specification and its binary encoding.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.BirkhoffShareEntry`,
  `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.encBirkhoffShareEntry`: party `(point, level,
  share)` record and its binary encoding.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.descFactorialMod`,
  `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffEntryNat`,
  `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffShareNat`,
  `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffShareAllNat`: computable modular
  Birkhoff sharing primitives.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffReconstructNat`: computable uniform
  `ZMod p` Birkhoff secret reconstruction via `Cslib.Complexity.ZModLinAlg`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffReconstruct`: computable
  arbitrary-field secret combiner via `MonotoneSpanProgram.recombination`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffShareNat_cast_eq_linearShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffShareAllNat_getElem_cast`: exact
  agreement of `birkhoffShareNat` and `birkhoffShareAllNat` with `linearShare (birkhoffMSP ...)`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.computableInPolyTime_birkhoffShareNat`,
  `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.computableInPolyTime_birkhoffShareAllNat`:
  uniform multi-tape TM polynomial-time certificates for binary-encoded modular sharing.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffReconstructNat_eq_mod_of_accepts`,
  `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffReconstructNat_eq_mod_of_polya`:
  correctness of `birkhoffReconstructNat` for accepted and Pólya-satisfying coalitions modulo
  prime `p`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.computableInPolyTime_birkhoffReconstructNat`:
  uniform multi-tape TM polynomial-time certificate for binary-encoded `ZMod p` reconstruction.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffReconstruct_linearShare_of_accepts`,
  `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffReconstruct_linearShare_of_polya`,
  `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.full_birkhoffReconstruct`: arbitrary-field
  elimination reconstruction correctness and per-shape field-gate circuit bound.

## References

Plain-prose references (no primary-source section or theorem locators verified directly):

* T. Tassa, *Hierarchical Threshold Secret Sharing*, TCC 2004 / *Journal of Cryptology*, 2007.
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, 2023.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Hierarchical

open Cslib.Circuits Cslib.Complexity.ZModLinAlg Turing.MultiTapeTM

/-! ### Record types and binary encodings -/

/-- Public party specification `(point, level)` for computable modular Birkhoff sharing. -/
structure BirkhoffPartySpec where
  /-- Natural evaluation point `x` assigned to the party. -/
  point : ℕ
  /-- Derivative order (hierarchy level) `d` assigned to the party. -/
  level : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Party specification paired with a modular share for computable Birkhoff reconstruction. -/
structure BirkhoffShareEntry where
  /-- Natural evaluation point `x` assigned to the party. -/
  point : ℕ
  /-- Derivative order (hierarchy level) `d` assigned to the party. -/
  level : ℕ
  /-- Modular share value held by the party. -/
  share : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `BirkhoffPartySpec`. -/
enc_structure encBirkhoffPartySpec : BirkhoffPartySpec where
  point : encNat,
  level : encNat

/-- Binary encoding of `BirkhoffShareEntry`. -/
enc_structure encBirkhoffShareEntry : BirkhoffShareEntry where
  point : encNat,
  level : encNat,
  share : encNat

private structure DescFacPar where
  q : ℕ
  j : ℕ
  d : ℕ

private enc_structure encDescFacPar : DescFacPar where
  q : encNat,
  j : encNat,
  d : encNat

private structure SharePar where
  q : ℕ
  x : ℕ
  d : ℕ

private enc_structure encSharePar : SharePar where
  q : encNat,
  x : encNat,
  d : encNat

private structure ReconPar where
  p : ℕ
  indices : List ℕ

private enc_structure encReconPar : ReconPar where
  p : encNat,
  indices : (encList encUnary)

/-! ### Computable modular sharing and uniform polynomial-time TM certificates -/

/-- Computable modular descending factorial `j.descFactorial d mod q` (returning `0` when `q = 0`
or `j < d`), evaluated by a bounded fold over `List.range j`. -/
@[expose] def descFactorialMod (q j d : ℕ) : ℕ :=
  if q = 0 ∨ j < d then 0
  else
    (List.range j).foldl
      (fun acc t => if q = 0 then 0 else if t < d then acc * ((j - t) % q) % q else acc) (1 % q)

private theorem foldl_descFactorialMod_cast {q : ℕ} (hq : q ≠ 0) (j d : ℕ) :
    ∀ n acc : ℕ,
      (((List.range n).foldl
          (fun acc t => if q = 0 then 0 else if t < d then acc * ((j - t) % q) % q else acc)
          acc : ℕ) : ZMod q) =
        (acc : ZMod q) * (j.descFactorial (min n d) : ZMod q) := by
  intro n
  induction n with
  | zero =>
    intro acc
    simp
  | succ n ih =>
    intro acc
    let step : ℕ → ℕ → ℕ :=
      fun acc t => if q = 0 then 0 else if t < d then acc * ((j - t) % q) % q else acc
    change (((List.range (n + 1)).foldl step acc : ℕ) : ZMod q) = _
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hstep_eq : step ((List.range n).foldl step acc) n =
        if n < d then (List.range n).foldl step acc * ((j - n) % q) % q
        else (List.range n).foldl step acc := by
      simp only [step, hq, ↓reduceIte]
    rw [hstep_eq]
    split_ifs with hnd
    · rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, ih acc, mul_assoc,
        show min (n + 1) d = n + 1 by omega, show min n d = n by omega,
        Nat.descFactorial_succ, Nat.cast_mul, mul_comm ((j - n : ℕ) : ZMod q)]
    · rw [ih acc, show min (n + 1) d = d by omega, show min n d = d by omega]

/-- For every nonzero modulus `q`, `descFactorialMod q j d` casts to `j.descFactorial d` in
`ZMod q`. -/
theorem descFactorialMod_cast {q : ℕ} (hq : q ≠ 0) (j d : ℕ) :
    ((descFactorialMod q j d : ℕ) : ZMod q) = (j.descFactorial d : ZMod q) := by
  unfold descFactorialMod
  by_cases h : q = 0 ∨ j < d
  · rw [ite_eq_left_iff.mpr fun hnot => absurd h hnot]
    rcases h with rfl | hlt
    · exact absurd rfl hq
    · simp [Nat.descFactorial_of_lt hlt]
  · rw [ite_eq_right_iff.mpr fun hpos => absurd hpos h]
    push Not at h
    rw [foldl_descFactorialMod_cast hq j d j (1 % q), ZMod.natCast_mod, Nat.cast_one, one_mul,
      Nat.min_eq_right h.2]

/-- Uniform multi-tape TM polynomial-time certificate for `descFactorialMod` with binary `(q, d)`
and unary `j`. -/
@[fun_prop]
theorem computableInPolyTime_descFactorialMod {α : Type} {input : α ↪ List Bool}
    {q j d : α → ℕ}
    (hq : ComputableInPolyTime q input encNat)
    (hj : ComputableInPolyTime j input encUnary)
    (hd : ComputableInPolyTime d input encNat) :
    ComputableInPolyTime (fun a => descFactorialMod (q a) (j a) (d a)) input encNat := by
  have hj_bin : ComputableInPolyTime j input encNat := by polytime
  have hrange : ComputableInPolyTime (fun a => List.range (j a)) input (encList encUnary) :=
    ComputableInPolyTime.range.comp hj
  have hfold : ComputableInPolyTime
      (fun a => (List.range (j a)).foldl
        (fun acc t => if q a = 0 then 0 else if t < d a then acc * ((j a - t) % q a) % q a else acc)
        (1 % q a)) input encNat := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (encP := encDescFacPar) (encA := encUnary) (encL := encList encUnary) (encB := encNat)
      (par := fun a => ⟨q a, j a, d a⟩) (list := fun a => List.range (j a))
      (init := fun a => 1 % q a)
      (step := fun p acc t =>
        if p.q = 0 then 0 else if t < p.d then acc * ((p.j - t) % p.q) % p.q else acc)
      (by polytime) hrange (by polytime) (by polytime)
      (growth := fun a => (encNat (q a)).length) hq.polyBounded_length ?_
    intro a state value _
    split_ifs with hq0 _
    · simp [encNat_apply]
    · have hlt := Nat.mod_lt (state * ((j a - value) % q a)) (Nat.pos_of_ne_zero hq0)
      simp only [encNat_apply, Nat.size_eq_bits_len] at *
      exact (Nat.size_le_size hlt.le).trans (Nat.le_add_left _ _)
    · exact Nat.le_add_right _ _
  unfold descFactorialMod
  polytime

/-- Computable modular Birkhoff matrix entry `j.descFactorial d * x ^ (j - d) mod q`
(returning `0` when `q = 0`). -/
@[expose] def birkhoffEntryNat (q x d j : ℕ) : ℕ :=
  if q = 0 then 0 else descFactorialMod q j d * powMod q x (j - d) % q

/-- For every nonzero modulus `q`, `birkhoffEntryNat q x d j` casts to `birkhoffEntry (x : ZMod q)
d j`. -/
theorem birkhoffEntryNat_cast {q : ℕ} (hq : q ≠ 0) (x d j : ℕ) :
    ((birkhoffEntryNat q x d j : ℕ) : ZMod q) = birkhoffEntry (x : ZMod q) d j := by
  simp only [birkhoffEntryNat, hq, ↓reduceIte, birkhoffEntry, ZMod.natCast_mod, Nat.cast_mul,
    descFactorialMod_cast hq, natCast_powMod hq]

/-- Uniform multi-tape TM polynomial-time certificate for `birkhoffEntryNat` with binary `(q, x, d)`
and unary column index `j`. -/
@[fun_prop]
theorem computableInPolyTime_birkhoffEntryNat {α : Type} {input : α ↪ List Bool}
    {q x d j : α → ℕ}
    (hq : ComputableInPolyTime q input encNat)
    (hx : ComputableInPolyTime x input encNat)
    (hd : ComputableInPolyTime d input encNat)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => birkhoffEntryNat (q a) (x a) (d a) (j a)) input encNat := by
  have hj_bin : ComputableInPolyTime j input encNat := by polytime
  have hpow : ComputableInPolyTime (fun a => powMod (q a) (x a) (j a - d a)) input encNat :=
    computableInPolyTime_powMod hq hx (by polytime)
  unfold birkhoffEntryNat
  polytime

/-- Computable modular Birkhoff share evaluation on a polynomial coefficient list `[c₀, …, c_{k-1}]`
at natural point `x` and derivative level `d` modulo `q` (returning `0` if `q = 0`). -/
@[expose] def birkhoffShareNat (q : ℕ) (coeffs : List ℕ) (x d : ℕ) : ℕ :=
  coeffs.zipIdx.foldl (fun acc jc =>
    if q = 0 then 0 else (acc + jc.1 % q * birkhoffEntryNat q x d jc.2 % q) % q) 0

private theorem foldl_birkhoffShareNat_cast {q : ℕ} (hq : q ≠ 0) (x d : ℕ) :
    ∀ (l : List ℕ) (start acc : ℕ),
      (((l.zipIdx start).foldl (fun acc jc =>
          if q = 0 then 0 else (acc + jc.1 % q * birkhoffEntryNat q x d jc.2 % q) % q)
          acc : ℕ) : ZMod q) =
        (acc : ZMod q) +
          ∑ k : Fin l.length,
            (l[k.val] : ZMod q) * birkhoffEntry (x : ZMod q) d (start + k.val) := by
  intro l
  induction l with
  | nil =>
    intro start acc
    simp
  | cons c cs ih =>
    intro start acc
    rw [List.zipIdx_cons, List.foldl_cons, ih (start + 1)]
    rw [ite_eq_right_iff.mpr fun h0 => absurd h0 hq]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero, add_zero,
      Fin.val_succ, List.getElem_cons_succ]
    have hshift :
        (∑ k : Fin cs.length,
            (cs[k.val] : ZMod q) * birkhoffEntry (x : ZMod q) d (start + 1 + k.val)) =
          ∑ k : Fin cs.length,
            (cs[k.val] : ZMod q) * birkhoffEntry (x : ZMod q) d (start + (k.val + 1)) :=
      Finset.sum_congr rfl fun k _ => by rw [Nat.add_assoc, Nat.add_comm 1 k.val]
    rw [hshift, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
      birkhoffEntryNat_cast hq, add_assoc]

/-- `birkhoffShareNat` computes the exact `ZMod q` share assigned by `linearShare (birkhoffMSP ...)`
for every prime modulus `q`. -/
theorem birkhoffShareNat_cast_eq_linearShare {Party : Type*} {q tailDim : ℕ} [Fact q.Prime]
    (pt : Party → ℕ) (level : Party → ℕ) (r : Fin tailDim → ℕ) (secret : ℕ) (i : Party) :
    ((birkhoffShareNat q (secret :: List.ofFn r) (pt i) (level i) : ℕ) : ZMod q) =
      linearShare (birkhoffMSP tailDim (fun p => (pt p : ZMod q)) level)
        (fun j => (r j : ZMod q)) (secret : ZMod q) i ⟨0, Nat.zero_lt_one⟩ := by
  have hq : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  rw [birkhoffShareNat, foldl_birkhoffShareNat_cast hq, Nat.cast_zero, zero_add]
  simp only [linearShare, birkhoffMSP, Matrix.mulVec, dotProduct, zero_add]
  have hlen : (secret :: List.ofFn r).length = tailDim + 1 := by simp
  refine Finset.sum_bij (fun k _ => ⟨k.val, hlen ▸ k.isLt⟩) (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
    (fun k _ => ⟨⟨k.val, hlen.symm ▸ k.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun k _ => ?_)
  dsimp only
  rcases k with ⟨k, hk⟩
  cases k with
  | zero =>
    simp only [List.getElem_cons_zero]
    rw [show (⟨0, hlen ▸ hk⟩ : Fin (tailDim + 1)) = 0 from rfl, Fin.cons_zero, mul_comm]
  | succ k' =>
    simp only [List.getElem_cons_succ, List.getElem_ofFn]
    rw [show (⟨k' + 1, hlen ▸ hk⟩ : Fin (tailDim + 1)) = Fin.succ ⟨k', by omega⟩ from rfl,
      Fin.cons_succ, mul_comm]

/-- Uniform multi-tape TM polynomial-time certificate for `birkhoffShareNat` with standard binary
encodings `(q, coeffs, x, d)` (no unary caller assumptions). -/
@[fun_prop]
theorem computableInPolyTime_birkhoffShareNat {α : Type} {input : α ↪ List Bool}
    {q x d : α → ℕ} {coeffs : α → List ℕ}
    (hq : ComputableInPolyTime q input encNat)
    (hcoeffs : ComputableInPolyTime coeffs input (encList encNat))
    (hx : ComputableInPolyTime x input encNat)
    (hd : ComputableInPolyTime d input encNat) :
    ComputableInPolyTime (fun a => birkhoffShareNat (q a) (coeffs a) (x a) (d a)) input encNat := by
  have hzip : ComputableInPolyTime (fun a => (coeffs a).zipIdx) input
      (encList (encProd encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hcoeffs
  unfold birkhoffShareNat
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encSharePar) (encA := encProd encNat encUnary)
    (encL := encList (encProd encNat encUnary)) (encB := encNat)
    (par := fun a => ⟨q a, x a, d a⟩) (list := fun a => (coeffs a).zipIdx)
    (init := fun _ => 0)
    (step := fun p acc jc =>
      if p.q = 0 then 0 else (acc + jc.1 % p.q * birkhoffEntryNat p.q p.x p.d jc.2 % p.q) % p.q)
    (by polytime) hzip (.const 0) (by polytime)
    (growth := fun a => (encNat (q a)).length) hq.polyBounded_length ?_
  intro a state value _
  split_ifs with hq0
  · simp [encNat_apply]
  · have hlt := Nat.mod_lt
      (state + value.1 % q a * birkhoffEntryNat (q a) (x a) (d a) value.2 % q a)
      (Nat.pos_of_ne_zero hq0)
    simp only [encNat_apply, Nat.size_eq_bits_len] at *
    exact (Nat.size_le_size hlt.le).trans (Nat.le_add_left _ _)

/-- Computable multi-party modular Birkhoff dealer evaluating shares for every party specification
in `parties`. -/
@[expose] def birkhoffShareAllNat (q : ℕ) (coeffs : List ℕ) (parties : List BirkhoffPartySpec) :
    List ℕ :=
  parties.map fun s => birkhoffShareNat q coeffs s.point s.level

/-- Every entry of `birkhoffShareAllNat` casts to the corresponding `linearShare (birkhoffMSP ...)`
value in `ZMod q`. -/
theorem birkhoffShareAllNat_getElem_cast {q tailDim : ℕ} [Fact q.Prime]
    (parties : List BirkhoffPartySpec) (r : Fin tailDim → ℕ) (secret : ℕ)
    (i : Fin parties.length) :
    (((birkhoffShareAllNat q (secret :: List.ofFn r) parties)[i.val]'(by
        simp [birkhoffShareAllNat]) : ℕ) : ZMod q) =
      linearShare
        (birkhoffMSP tailDim (fun p : Fin parties.length => (parties[p.val].point : ZMod q))
          (fun p : Fin parties.length => parties[p.val].level))
        (fun j => (r j : ZMod q)) (secret : ZMod q) i ⟨0, Nat.zero_lt_one⟩ := by
  simp only [birkhoffShareAllNat, List.getElem_map]
  exact birkhoffShareNat_cast_eq_linearShare (fun p : Fin parties.length => parties[p.val].point)
    (fun p : Fin parties.length => parties[p.val].level) r secret i

/-- Uniform multi-tape TM polynomial-time certificate for multi-party modular sharing
`birkhoffShareAllNat` over standard binary encodings. -/
@[fun_prop]
theorem computableInPolyTime_birkhoffShareAllNat {α : Type} {input : α ↪ List Bool}
    {q : α → ℕ} {coeffs : α → List ℕ} {parties : α → List BirkhoffPartySpec}
    (hq : ComputableInPolyTime q input encNat)
    (hcoeffs : ComputableInPolyTime coeffs input (encList encNat))
    (hparties : ComputableInPolyTime parties input (encList encBirkhoffPartySpec)) :
    ComputableInPolyTime (fun a => birkhoffShareAllNat (q a) (coeffs a) (parties a))
      input (encList encNat) := by
  unfold birkhoffShareAllNat
  exact ComputableInPolyTime.mapWith
    (encP := encProd encNat (encList encNat)) (encA := encBirkhoffPartySpec) (encB := encNat)
    (f := fun p => birkhoffShareNat p.1.1 p.1.2 p.2.point p.2.level)
    (by polytime) (hq.prod hcoeffs) hparties

/-! ### Uniform polynomial-time `ZMod p` reconstruction via `ZModLinAlg` -/

/-- Computable uniform modular Birkhoff secret reconstruction over `ZMod p` using pivot-reduced
Gaussian elimination (`Cslib.Complexity.ZModLinAlg.vecListInsert` and `reduceVec`). For binary
threshold `k` and coalition entries `entries`, caps column count at `min k entries.length`
(equal to `k` for every Pólya-authorized coalition), reduces `e₀` augmented with `0`, and negates
the resulting augmentation coordinate modulo `p`. -/
def birkhoffReconstructNat (p k : ℕ) (entries : List BirkhoffShareEntry) : ℕ :=
  if p = 0 then 0
  else
    let indices := (entries.zipIdx.map Prod.snd).filter (· < k)
    let augRows := entries.map fun e =>
      (indices.map fun j => birkhoffEntryNat p e.point e.level j) ++ [e.share % p]
    let B := vecListInsert p [] augRows
    let target := 1 :: indices.map fun _ => 0
    let res := reduceVec p B target
    (p - res.reverse.headD 0) % p

private theorem map_snd_zipIdx_eq_range {α : Type*} :
    ∀ (l : List α) (s : ℕ), (l.zipIdx s).map Prod.snd = (List.range l.length).map (s + ·) := by
  intro l
  induction l with
  | nil =>
    intro s
    simp
  | cons a l ih =>
    intro s
    rw [List.zipIdx_cons, List.map_cons, ih (s + 1), List.length_cons, List.range_succ_eq_map,
      List.map_cons, add_zero, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    dsimp only [Function.comp_apply]
    omega

private theorem range_filter_lt (n k : ℕ) :
    (List.range n).filter (· < k) = List.range (min k n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih, List.filter_cons, List.filter_nil]
    by_cases h : n < k
    · simp only [decide_eq_true h, ite_true]
      rw [show min k (n + 1) = n + 1 by omega, show min k n = n by omega, List.range_succ]
    · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, List.append_nil]
      rw [show min k (n + 1) = min k n by omega]

private theorem indices_eq_range {α : Type*} (l : List α) {k : ℕ} (hk : k ≤ l.length) :
    ((l.zipIdx.map Prod.snd).filter (· < k)) = List.range k := by
  rw [map_snd_zipIdx_eq_range]
  have h0 : (List.range l.length).map (0 + ·) = List.range l.length := by simp
  rw [h0, range_filter_lt, Nat.min_eq_left hk]

private theorem of_firstNonzero_lt_zero {v : List ℕ} {piv : ℕ}
    (h : firstNonzero v = some piv) : ∀ j < piv, v.getD j 0 = 0 := by
  unfold firstNonzero at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨x, idx⟩, hfind, rfl⟩
  rw [List.find?_eq_some_iff_getElem] at hfind
  obtain ⟨_, i, hi, hget, hbefore⟩ := hfind
  simp only [List.length_zipIdx] at hi
  simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hget
  rcases hget with ⟨_, rfl⟩
  intro j hj
  have hfalse := hbefore j hj
  simp only [List.getElem_zipIdx, Nat.zero_add, Bool.not_eq_true', bne_eq_false_iff_eq] at hfalse
  rw [List.getD_eq_getElem _ _ (hj.trans hi)]
  exact hfalse

private theorem pivot_index_lt_of_sub_hyperplane {p k : ℕ} (hp : p.Prime)
    (c : Fin k → ZMod p) {vs : List (List ℕ)}
    (hvs_len : ∀ v ∈ vs, v.length = k + 1)
    (hvs_hyp : ∀ v ∈ vs,
      ∑ j : Fin k, toZModVec p (k + 1) v j.castSucc * c j =
        toZModVec p (k + 1) v (Fin.last k)) :
    ∀ pr ∈ vecListInsert p [] vs, pr.index < k := by
  let φ : (Fin (k + 1) → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun w => (∑ j : Fin k, w j.castSucc * c j) - w (Fin.last k)
      map_add' := fun a b => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]
        ring }
  let H := LinearMap.ker φ
  have hgen : ∀ (B : PivotBasis) (ws : List (List ℕ)),
      IsPivotBasis p (k + 1) B → (∀ pr ∈ B, pr.index < k) → spanOfBasis p (k + 1) B ≤ H →
      (∀ v ∈ ws, v.length = k + 1) → (∀ v ∈ ws, toZModVec p (k + 1) v ∈ H) →
      ∀ pr ∈ vecListInsert p B ws, pr.index < k := by
    intro B ws
    induction ws generalizing B with
    | nil => exact fun _ hBpiv _ _ _ => hBpiv
    | cons v ws ih =>
      intro hB hBpiv hBsub hlen hhyp
      have hvlen := hlen v (List.mem_cons_self ..)
      have hvH := hhyp v (List.mem_cons_self ..)
      have hB1_piv : ∀ pr ∈ insertBasis p B v, pr.index < k := by
        dsimp only [insertBasis]
        set r := reduceVec p B v
        cases hfn : firstNonzero r with
        | none => exact hBpiv
        | some piv =>
          rintro pr hpr
          rcases List.mem_append.mp hpr with hmem | hmem
          · exact hBpiv pr hmem
          · rw [List.mem_singleton.mp hmem]
            obtain ⟨hpiv_lt_r, hpiv_ne0⟩ := of_firstNonzero_eq_some hfn
            have hrlen : r.length = k + 1 := reduceVec_length (fun q hq => (hB.1 q hq).2.1) hvlen
            by_contra hnotlt
            have hpiv_eq : piv = k := Nat.le_antisymm
              (Nat.lt_succ_iff.mp (hrlen ▸ hpiv_lt_r : piv < k + 1)) (Nat.not_lt.mp hnotlt)
            have hrH : toZModVec p (k + 1) r ∈ H := by
              have hsub := hBsub (reduceVec_sub_mem_span hp.pos (fun q hq => (hB.1 q hq).2.1) hvlen)
              simpa only [sub_add_cancel] using H.add_mem hsub hvH
            have hr0 : ∀ j : Fin k, toZModVec p (k + 1) r j.castSucc = 0 := fun j => by
              rw [toZModVec_apply, Fin.val_castSucc,
                of_firstNonzero_lt_zero hfn j.val (hpiv_eq ▸ j.isLt), Nat.cast_zero]
            have hlast0 : (r.getD k 0 : ZMod p) = 0 := by
              simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, hr0, zero_mul, Finset.sum_const_zero,
                zero_sub, neg_eq_zero, toZModVec_apply, Fin.val_last] using LinearMap.mem_ker.mp hrH
            have hkr : k < r.length := hrlen ▸ Nat.lt_succ_self k
            have hltp : r.getD k 0 < p :=
              List.getD_eq_getElem _ _ hkr ▸ reduceVec_mem_lt hp.pos B v _ (List.getElem_mem hkr)
            have : NeZero p := ⟨hp.pos.ne'⟩
            exact hpiv_ne0 (hpiv_eq ▸ by
              simpa only [ZMod.val_natCast_of_lt hltp, ZMod.val_zero] using
                congrArg ZMod.val hlast0)
      exact ih (insertBasis p B v) (isPivotBasis_insertBasis hp hB hvlen) hB1_piv
        (spanOfBasis_insertBasis hp hB hvlen ▸ sup_le hBsub
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvH)))
        (fun u hu => hlen u (List.mem_cons_of_mem _ hu))
        (fun u hu => hhyp u (List.mem_cons_of_mem _ hu))
  exact hgen [] vs ⟨(fun _ h => by cases h), List.Pairwise.nil⟩ (fun _ h => by cases h)
    (by simp [spanOfBasis_nil]) hvs_len (fun v hv => sub_eq_zero.mpr (hvs_hyp v hv))

private theorem reduceVec_augRows_firstCoord {p k : ℕ} [Fact p.Prime] (c : Fin k → ZMod p)
    {augRows : List (List ℕ)} (hk : 0 < k)
    (hvs_len : ∀ v ∈ augRows, v.length = k + 1)
    (hvs_hyp : ∀ v ∈ augRows,
      ∑ j : Fin k, toZModVec p (k + 1) v j.castSucc * c j =
        toZModVec p (k + 1) v (Fin.last k))
    (hu_mem : Fin.snoc (fun j : Fin k => if j.val = 0 then (1 : ZMod p) else 0) (c ⟨0, hk⟩) ∈
      Submodule.span (ZMod p) {w | ∃ v ∈ augRows, w = toZModVec p (k + 1) v}) :
    (p - (reduceVec p (vecListInsert p [] augRows)
      (1 :: (List.range k).map fun _ => 0)).reverse.headD 0) % p = (c ⟨0, hk⟩).val := by
  have hp : p.Prime := Fact.out
  let B := vecListInsert p [] augRows
  let target : List ℕ := 1 :: (List.range k).map fun _ => 0
  let res := reduceVec p B target
  let u : Fin (k + 1) → ZMod p :=
    Fin.snoc (fun j : Fin k => if j.val = 0 then (1 : ZMod p) else 0) (c ⟨0, hk⟩)
  have hB_nil : IsPivotBasis p (k + 1) [] := ⟨(fun _ h => by cases h), List.Pairwise.nil⟩
  have hB : IsPivotBasis p (k + 1) B := isPivotBasis_vecListInsert hp hB_nil hvs_len
  have hB_piv : ∀ pr ∈ B, pr.index < k := pivot_index_lt_of_sub_hyperplane hp c hvs_len hvs_hyp
  have hu_B : u ∈ spanOfBasis p (k + 1) B := by
    rwa [spanOfBasis_vecListInsert hp hB_nil hvs_len, spanOfBasis_nil, bot_sup_eq]
  have htlen : target.length = k + 1 := by simp [target]
  have ht_head : ∀ j : Fin k, toZModVec p (k + 1) target j.castSucc = u j.castSucc := fun j => by
    rcases j with ⟨j, hj⟩
    cases j with
    | zero =>
      simp only [target, u, toZModVec_apply, Fin.val_castSucc, Fin.snoc_castSucc,
        List.getD_cons_zero, Nat.cast_one, ↓reduceIte]
    | succ j' =>
      have hlt : j' + 1 < target.length := htlen ▸ Nat.add_lt_add_right (by omega : j' < k) 1
      simp only [u, toZModVec_apply, Fin.val_castSucc, Fin.snoc_castSucc,
        List.getD_eq_getElem _ _ hlt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      simp [target]
  have ht_last : toZModVec p (k + 1) target (Fin.last k) = 0 := by
    have hlt : k < target.length := htlen ▸ Nat.lt_succ_self k
    rw [toZModVec_apply, Fin.val_last, List.getD_eq_getElem _ _ hlt]
    cases k with
    | zero => exact absurd hk (Nat.lt_irrefl 0)
    | succ k' => simp [target]
  let z := toZModVec p (k + 1) res - toZModVec p (k + 1) target + u
  have hz0 : z = 0 := eq_zero_of_mem_spanOfBasis_of_pivots_zero hB
    (Submodule.add_mem _ (reduceVec_sub_mem_span hp.pos (fun q hq => (hB.1 q hq).2.1) htlen) hu_B)
    fun pr hpr h => by
      have htu : toZModVec p (k + 1) target ⟨pr.index, h⟩ = u ⟨pr.index, h⟩ :=
        ht_head ⟨pr.index, hB_piv pr hpr⟩
      simp only [z, Pi.add_apply, Pi.sub_apply]
      rw [htu, toZModVec_apply, reduceVec_pivot_zero hp.pos hB htlen pr hpr]
      simp
  have hres_len : res.length = k + 1 := reduceVec_length (fun q hq => (hB.1 q hq).2.1) htlen
  have hkr : k < res.length := hres_len ▸ Nat.lt_succ_self k
  have hhead_rev : res.reverse.headD 0 = res.getD k 0 := by
    rw [List.headD_eq_head?_getD, List.head?_reverse, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega), Option.getD_some, List.getD_eq_getElem _ _ hkr]
    congr 1
    omega
  have hlast_eq : (res.getD k 0 : ZMod p) + c ⟨0, hk⟩ = 0 := by
    have h0 := congrFun hz0 (Fin.last k)
    simp only [z, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h0
    rw [ht_last, sub_zero, toZModVec_apply, Fin.val_last] at h0
    simpa only [u, Fin.snoc_last] using h0
  have hlt_p : res.getD k 0 < p :=
    List.getD_eq_getElem _ _ hkr ▸ reduceVec_mem_lt hp.pos B target _ (List.getElem_mem hkr)
  have hcast_out : (((p - res.reverse.headD 0) % p : ℕ) : ZMod p) = c ⟨0, hk⟩ := by
    rw [hhead_rev, ZMod.natCast_mod, Nat.cast_sub hlt_p.le, ZMod.natCast_self, zero_sub]
    exact add_eq_zero_iff_neg_eq.mp hlast_eq
  have hval := congrArg ZMod.val hcast_out
  rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos)] at hval

/-- Correctness of uniform `ZMod p` reconstruction `birkhoffReconstructNat` for any accepted
coalition `S` covered by a list `l` of length at least `tailDim + 1`. -/
theorem birkhoffReconstructNat_eq_mod_of_accepts {Party : Type*} {p tailDim : ℕ} [Fact p.Prime]
    {pt level : Party → ℕ} {S : Finset Party} {l : List Party}
    (hS : ∀ i ∈ S, i ∈ l) (hlen : tailDim + 1 ≤ l.length)
    (hacc : (birkhoffMSP tailDim (fun i => (pt i : ZMod p)) level).Accepts S)
    (r : Fin tailDim → ℕ) (secret : ℕ) :
    birkhoffReconstructNat p (tailDim + 1)
      (l.map fun i =>
        ⟨pt i, level i, birkhoffShareNat p (secret :: List.ofFn r) (pt i) (level i)⟩) =
      secret % p := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let P := birkhoffMSP tailDim (fun q => (pt q : ZMod p)) level
  let k : LinearKey P := fun j => (r j : ZMod p)
  let sh : Party → ℕ := fun i => birkhoffShareNat p (secret :: List.ofFn r) (pt i) (level i)
  let entries : List BirkhoffShareEntry := l.map fun i => ⟨pt i, level i, sh i⟩
  let row : Party → List ℕ := fun i =>
    (List.range (tailDim + 1)).map fun j => birkhoffEntryNat p (pt i) (level i) j
  let augRow : Party → List ℕ := fun i => row i ++ [sh i % p]
  have hind := indices_eq_range (k := tailDim + 1) entries (by simpa [entries] using hlen)
  change birkhoffReconstructNat p (tailDim + 1) entries = secret % p
  simp only [birkhoffReconstructNat, hp0, ↓reduceIte, hind, entries, List.map_map,
    Function.comp_def]
  let c : Fin (tailDim + 1) → ZMod p := Fin.cons (secret : ZMod p) k
  have hc0 : c ⟨0, Nat.succ_pos tailDim⟩ = (secret : ZMod p) := Fin.cons_zero _ _
  have haug_len : ∀ i, (augRow i).length = tailDim + 2 := fun i => by simp [augRow, row]
  have haug_cast (i : Party) (j : Fin (tailDim + 1)) :
      toZModVec p (tailDim + 2) (augRow i) j.castSucc =
        birkhoffEntry (pt i : ZMod p) (level i) j.val := by
    rw [toZModVec_apply, Fin.val_castSucc,
      List.getD_eq_getElem _ _ ((haug_len i).symm ▸ Nat.lt_succ_of_lt j.isLt)]
    simpa [augRow, row, List.getElem_append_left, j.isLt] using
      birkhoffEntryNat_cast hp0 (pt i) (level i) j.val
  have haug_last (i : Party) :
      toZModVec p (tailDim + 2) (augRow i) (Fin.last (tailDim + 1)) =
        linearShare P k (secret : ZMod p) i ⟨0, Nat.zero_lt_one⟩ := by
    rw [toZModVec_apply, Fin.val_last,
      List.getD_eq_getElem _ _ ((haug_len i).symm ▸ Nat.lt_succ_self _)]
    simpa [augRow, row, List.getElem_append_right] using
      birkhoffShareNat_cast_eq_linearShare (q := p) pt level r secret i
  obtain ⟨w, hw⟩ := (P.accepts_iff_exists_vecMul S).mp hacc
  have hu_eq :
      Fin.snoc (fun j : Fin (tailDim + 1) => if j.val = 0 then (1 : ZMod p) else 0)
        (c ⟨0, Nat.succ_pos tailDim⟩) =
        ∑ i : S, w i ⟨0, Nat.zero_lt_one⟩ • toZModVec p (tailDim + 2) (augRow i.val) := by
    ext a
    refine Fin.lastCases ?_ (fun j => ?_) a
    · rw [Fin.snoc_last, hc0, ← sum_dotProduct_linearShare_eq_secret P k (secret : ZMod p) w hw,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, haug_last]
      exact Fin.sum_univ_one fun x : Fin 1 => w i x * linearShare P k (secret : ZMod p) i.val x
    · have hj := (Finset.sum_apply j Finset.univ fun i : S =>
        Matrix.vecMul (w i) (P.matrix i.val)).symm.trans (congrFun hw j)
      have htarget : P.target j = if j.val = 0 then (1 : ZMod p) else 0 := by
        dsimp only [P, birkhoffMSP, MonotoneSpanProgram.target]
        simp only [Pi.single_apply, Fin.ext_iff, Fin.val_zero]
      rw [Fin.snoc_castSucc, ← htarget, ← hj, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, haug_cast]
      exact Fin.sum_univ_one fun x : Fin 1 =>
        w i x * birkhoffEntry (pt i.val : ZMod p) (level i.val) j.val
  simpa only [hc0, ZMod.val_natCast] using
    reduceVec_augRows_firstCoord (augRows := l.map augRow) c (Nat.succ_pos tailDim)
      (fun v hv => (List.mem_map.mp hv).elim fun i ⟨_, heq⟩ => heq ▸ haug_len i)
      (fun v hv => (List.mem_map.mp hv).elim fun i ⟨_, heq⟩ => heq ▸ by
        simp only [haug_cast, haug_last, linearShare, P, birkhoffMSP, Matrix.mulVec, dotProduct,
          c, k]
        rfl)
      (hu_eq.symm ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨augRow i.val, List.mem_map.mpr ⟨i.val, hS i.val i.property, rfl⟩, rfl⟩))

/-- Correctness of uniform `ZMod p` reconstruction `birkhoffReconstructNat` for any
Pólya-satisfying coalition covered by `l` whenever `p` is a prime exceeding
`birkhoffPrimeBound (tailDim + 1) B` (the coalition size lower bound `tailDim + 1 ≤ l.length` is
derived automatically from `hpolya`). -/
theorem birkhoffReconstructNat_eq_mod_of_polya {Party : Type*} {p tailDim B : ℕ} [Fact p.Prime]
    {pt level : Party → ℕ} {S : Finset Party} {l : List Party}
    (hS : ∀ i ∈ S, i ∈ l)
    (hinj : Set.InjOn (fun i => (pt i, level i)) S) (hB : ∀ i ∈ S, pt i ≤ B)
    (hmono : ∀ i ∈ S, ∀ j ∈ S, pt i < pt j → level i ≤ level j)
    (hbound : birkhoffPrimeBound (tailDim + 1) B < p)
    (hpolya : PolyaSatisfied (tailDim + 1) level S) (r : Fin tailDim → ℕ) (secret : ℕ) :
    birkhoffReconstructNat p (tailDim + 1)
      (l.map fun i =>
        ⟨pt i, level i, birkhoffShareNat p (secret :: List.ofFn r) (pt i) (level i)⟩) =
      secret % p := by
  classical
  have hlen : tailDim + 1 ≤ l.length := by
    have h1 := hpolya tailDim (Nat.lt_succ_self tailDim)
    have h2 : (S.filter fun i => level i ≤ tailDim).card ≤ S.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h3 : S.card ≤ l.toFinset.card :=
      Finset.card_le_card fun i hi => List.mem_toFinset.mpr (hS i hi)
    exact h1.trans (h2.trans (h3.trans (List.toFinset_card_le l)))
  exact birkhoffReconstructNat_eq_mod_of_accepts hS hlen
    (accepts_birkhoffMSP_charP_of_polya (F := ZMod p) hinj hB hmono hbound hpolya) r secret

/-- Uniform multi-tape TM polynomial-time certificate for `birkhoffReconstructNat` over standard
binary encodings `(p, k, entries)` (no unary caller assumptions). -/
@[fun_prop]
theorem computableInPolyTime_birkhoffReconstructNat {α : Type} {input : α ↪ List Bool}
    {p k : α → ℕ} {entries : α → List BirkhoffShareEntry}
    (hp : ComputableInPolyTime p input encNat)
    (hk : ComputableInPolyTime k input encNat)
    (hentries : ComputableInPolyTime entries input (encList encBirkhoffShareEntry)) :
    ComputableInPolyTime (fun a => birkhoffReconstructNat (p a) (k a) (entries a))
      input encNat := by
  let ind : α → List ℕ := fun a => ((entries a).zipIdx.map Prod.snd).filter (· < k a)
  have hind_raw : ComputableInPolyTime (fun a => (entries a).zipIdx.map Prod.snd) input
      (encList encUnary) :=
    (ComputableInPolyTime.map (encA := encProd encBirkhoffShareEntry encUnary) (encB := encUnary)
      (ComputableInPolyTime.snd _ _)).comp
      ((ComputableInPolyTime.zipIdx encBirkhoffShareEntry).comp hentries)
  have hind : ComputableInPolyTime ind input (encList encUnary) :=
    ComputableInPolyTime.filterWithInput hind_raw (by polytime)
  have hrow : ComputableInPolyTime
      (fun q : ReconPar × BirkhoffShareEntry =>
        (q.1.indices.map fun j => birkhoffEntryNat q.1.p q.2.point q.2.level j) ++
          [q.2.share % q.1.p])
      (encProd encReconPar encBirkhoffShareEntry) encZModVec := by
    have hleft : ComputableInPolyTime
        (fun q : ReconPar × BirkhoffShareEntry =>
          q.1.indices.map fun j => birkhoffEntryNat q.1.p q.2.point q.2.level j)
        (encProd encReconPar encBirkhoffShareEntry) (encList encNat) :=
      ComputableInPolyTime.mapWith
        (encIn := encProd encReconPar encBirkhoffShareEntry)
        (encP := encSharePar) (encA := encUnary) (encB := encNat)
        (par := fun q : ReconPar × BirkhoffShareEntry => ⟨q.1.p, q.2.point, q.2.level⟩)
        (list := fun q : ReconPar × BirkhoffShareEntry => q.1.indices)
        (f := fun s : SharePar × ℕ => birkhoffEntryNat s.1.q s.1.x s.1.d s.2)
        (by polytime) (by polytime) (by polytime)
    polytime
  let aug : α → List (List ℕ) := fun a => (entries a).map fun e =>
    ((ind a).map fun j => birkhoffEntryNat (p a) e.point e.level j) ++ [e.share % p a]
  have haug : ComputableInPolyTime aug input (encList encZModVec) :=
    ComputableInPolyTime.mapWith (encP := encReconPar) (encA := encBirkhoffShareEntry)
      (encB := encZModVec) (par := fun a => ⟨p a, ind a⟩) hrow (by polytime) hentries
  have hB : ComputableInPolyTime (fun a => vecListInsert (p a) [] (aug a)) input encPivotBasis :=
    computableInPolyTime_vecListInsert.comp (g := fun a => ((p a, []), aug a))
      ((hp.prod (ComputableInPolyTime.const (encOut := encPivotBasis) [])).prod haug)
  have htgt : ComputableInPolyTime (fun a => 1 :: (ind a).map fun _ => 0) input encZModVec := by
    have hzeros : ComputableInPolyTime (fun a => (ind a).map fun _ => 0) input (encList encNat) :=
      (ComputableInPolyTime.map (encA := encUnary) (encB := encNat) (.const 0)).comp hind
    polytime
  have hres : ComputableInPolyTime
      (fun a => reduceVec (p a) (vecListInsert (p a) [] (aug a)) (1 :: (ind a).map fun _ => 0))
      input encZModVec :=
    computableInPolyTime_reduceVec.comp ((hp.prod hB).prod htgt)
  unfold birkhoffReconstructNat
  dsimp only
  polytime

/-! ### Arbitrary-field elimination reconstruction and field-gate circuit bound -/

/-- Computable Gaussian-elimination secret combiner for `birkhoffMSP` over `Fin N` using
`MonotoneSpanProgram.recombination` (no `Classical.choose`). -/
@[expose] def birkhoffReconstruct {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    (tailDim : ℕ) (pt : Fin N → F) (level : Fin N → ℕ)
    (S : Finset (Fin N)) (shares : Fin N → F) : F :=
  ∑ i ∈ S, (birkhoffMSP tailDim pt level).recombination S i ⟨0, Nat.zero_lt_one⟩ * shares i

/-- Every accepted coalition over any `[Field F] [DecidableEq F]` recovers `secret` via computable
`birkhoffReconstruct`. -/
theorem birkhoffReconstruct_linearShare_of_accepts {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    {tailDim : ℕ} {pt : Fin N → F} {level : Fin N → ℕ} {S : Finset (Fin N)}
    (hacc : (birkhoffMSP tailDim pt level).Accepts S)
    (k : LinearKey (birkhoffMSP tailDim pt level)) (secret : F) :
    birkhoffReconstruct tailDim pt level S
      (fun i => linearShare (birkhoffMSP tailDim pt level) k secret i ⟨0, Nat.zero_lt_one⟩) =
      secret := by
  refine Eq.trans ?_
    (sum_recombination_dotProduct_linearShare (birkhoffMSP tailDim pt level) hacc k secret)
  rw [birkhoffReconstruct, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Fin.sum_univ_one fun x : Fin 1 =>
    (birkhoffMSP tailDim pt level).recombination S i.val x *
      linearShare (birkhoffMSP tailDim pt level) k secret i.val x).symm

/-- Every Pólya-satisfying coalition over a large-characteristic field recovers `secret` via
computable `birkhoffReconstruct`. -/
theorem birkhoffReconstruct_linearShare_of_polya {F : Type*} [Field F] [DecidableEq F]
    {p tailDim B N : ℕ} [CharP F p] {pt : Fin N → ℕ} {level : Fin N → ℕ} {S : Finset (Fin N)}
    (hinj : Set.InjOn (fun i => (pt i, level i)) S) (hB : ∀ i ∈ S, pt i ≤ B)
    (hmono : ∀ i ∈ S, ∀ j ∈ S, pt i < pt j → level i ≤ level j)
    (hp : birkhoffPrimeBound (tailDim + 1) B < p)
    (hpolya : PolyaSatisfied (tailDim + 1) level S)
    (k : LinearKey (birkhoffMSP tailDim (fun i => (pt i : F)) level)) (secret : F) :
    birkhoffReconstruct tailDim (fun i => (pt i : F)) level S
      (fun i => linearShare (birkhoffMSP tailDim (fun i => (pt i : F)) level) k secret i
        ⟨0, Nat.zero_lt_one⟩) =
      secret :=
  birkhoffReconstruct_linearShare_of_accepts
    (accepts_birkhoffMSP_charP_of_polya (F := F) hinj hB hmono hp hpolya) k secret

/-- Per-shape field-gate circuit bound for `birkhoffReconstruct` (cf. #5293; uniform bit-operation
Gaussian elimination over arbitrary encoded fields remains open there, while `ZMod p` is covered
uniformly by `computableInPolyTime_birkhoffReconstructNat`): for fixed `(N, tailDim, pt, level)`,
given coalition indicators `χ i ∈ src` (nonzero iff `i ∈ S`) and party shares `sh i ∈ src`,
`birkhoffReconstruct` is computed by a `fullInterpretation (k := 2)` circuit of at most
`kernelVecCost (tailDim + 1) (N + 1) + N * (2 * tailDim + 6) + 3` field gates. -/
theorem full_birkhoffReconstruct {F : Type*} [Field F] [DecidableEq F] {N N' : ℕ}
    {src : Set ((Fin N' → F) → F)} (tailDim : ℕ) (pt : Fin N → F) (level : Fin N → ℕ)
    (χ sh : Fin N → (Fin N' → F) → F) (hχ : ∀ i, χ i ∈ src) (hsh : ∀ i, sh i ∈ src) :
    Cslib.Circuits.Synthesis (Cslib.Circuits.fullInterpretation (k := 2)) src
      {fun x => birkhoffReconstruct tailDim pt level
        (Finset.univ.filter fun i => χ i x ≠ 0) (fun i => sh i x)}
      (Cslib.Circuits.kernelVecCost (tailDim + 1) (N + 1) + N * (2 * tailDim + 6) + 3) := by
  open Cslib.Circuits Cslib.Circuits.Synthesis in
  let M : (i : Fin N) → Fin 1 → Fin (tailDim + 1) → (Fin N' → F) → F :=
    fun i _ c _ => birkhoffEntry (pt i) (level i) c.val
  let build := Builder.start (fullInterpretation (k := 2)) src
  let build := build.add (family (I := fullInterpretation (k := 2)) (s := build.wires)
    (fun (p : Fin N × Fin (tailDim + 1)) => M p.1 0 p.2) (fun _ => 1)
    fun p => full_const (k := 2) (s := build.wires) (birkhoffEntry (pt p.1) (level p.1) p.2.val))
  have hM : ∀ (i : Fin N) (row : Fin 1) (c : Fin (tailDim + 1)), M i row c ∈ build.wires := by
    intro i row c
    rw [Fin.eq_zero row]
    exact Set.mem_union_right _ ⟨(i, c), rfl⟩
  synthesis_step build using full_recombination tailDim (fun _ => 1) M χ
  let msh : Fin N → (Fin N' → F) → F := fun i x => if χ i x ≠ 0 then sh i x else 0
  let build := build.add (family (I := fullInterpretation (k := 2)) (s := build.wires)
    msh (fun _ => 1) fun i =>
      full_binary_mem (fun a b : F => if a ≠ 0 then b else 0)
        (by synthesis_available) (by synthesis_available))
  let w : Fin N → (Fin N' → F) → F := fun i x =>
    (birkhoffMSP tailDim pt level).recombination (Finset.univ.filter fun j => χ j x ≠ 0) i
      ⟨0, Nat.zero_lt_one⟩
  have hw : ∀ i : Fin N, w i ∈ build.wires := fun i =>
    Set.mem_union_left _ (Set.mem_union_right _ ⟨⟨i, 0⟩, rfl⟩)
  let build := build.add (full_dot (s := build.wires) Finset.univ w msh
    (fun i _ => hw i) (fun i _ => Set.mem_union_right _ ⟨i, rfl⟩))
  refine build.finish ?_ ?_
  · rintro _ rfl
    refine Set.mem_union_right _ ?_
    have heq : (fun x => birkhoffReconstruct tailDim pt level
        (Finset.univ.filter fun i => χ i x ≠ 0) (fun i => sh i x)) =
        fun x => ∑ i : Fin N, w i x * msh i x := by
      funext x
      simp only [birkhoffReconstruct, w, msh, Finset.sum_filter, mul_ite, mul_zero]
    rw [heq]
    exact Set.mem_singleton _
  · dsimp +zetaDelta [Builder.add, Builder.start]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul, mul_one]
    have hmul : N * (2 * tailDim + 6) = N * (tailDim + 1) + N * (tailDim + 2) + N + 2 * N := by
      ring
    omega

/-! ### Concrete `ZMod 2251` end-to-end execution witness -/

/-- End-to-end execution witness over `ZMod 2251` (`birkhoffPrimeBound 3 5 = 2250 < 2251`) for the
two-level `(1, 3)` conjunctive hierarchical threshold on `Fin 5` (`lvl = ![0, 0, 1, 1, 1]`):
verifies concrete modular share generation (`birkhoffShareAllNat`), uniform modular reconstruction
(`birkhoffReconstructNat`), and field-level `birkhoffReconstruct` recovery on `{0, 2, 3}` from
`birkhoffShareNat` outputs. -/
private example :
    have : Fact (Nat.Prime 2251) := ⟨by norm_num⟩
    let pt : Fin 5 → ℕ := fun i => i.val + 1
    let lvl : Fin 5 → ℕ := ![0, 0, 1, 1, 1]
    birkhoffShareAllNat 2251 [4, 2, 5] [⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 1⟩, ⟨4, 1⟩, ⟨5, 1⟩] =
      [11, 28, 32, 42, 52] ∧
    birkhoffReconstructNat 2251 3 [⟨1, 0, 11⟩, ⟨3, 1, 32⟩, ⟨4, 1, 42⟩] = 4 ∧
    birkhoffReconstruct 2 (fun i => (pt i : ZMod 2251)) lvl ({0, 2, 3} : Finset (Fin 5))
      (fun i => (birkhoffShareNat 2251 (4 :: List.ofFn (![2, 5] : Fin 2 → ℕ)) (pt i) (lvl i) :
        ZMod 2251)) = 4 := by
  intro _ pt lvl
  have hbound : birkhoffPrimeBound 3 5 < 2251 := by
    norm_num [birkhoffPrimeBound, Fin.prod_univ_three]
  have hinj : Function.Injective fun i : Fin 5 => (pt i, lvl i) :=
    fun a b h => Fin.ext (Nat.add_right_cancel (Prod.mk.inj h).1)
  have hB : ∀ i : Fin 5, pt i ≤ 5 := fun i => i.isLt
  have hmono : ∀ i j : Fin 5, pt i < pt j → lvl i ≤ lvl j := fun i j hij => by
    have hlt : i.val < j.val := Nat.lt_of_add_lt_add_right hij
    fin_cases i <;> fin_cases j <;> simp [lvl] at hlt ⊢
  have hrec_nat : birkhoffReconstructNat 2251 3 [⟨1, 0, 11⟩, ⟨3, 1, 32⟩, ⟨4, 1, 42⟩] = 4 := by
    have hent : ([⟨1, 0, 11⟩, ⟨3, 1, 32⟩, ⟨4, 1, 42⟩] : List BirkhoffShareEntry) =
        ([0, 2, 3] : List (Fin 5)).map fun i =>
          ⟨pt i, lvl i, birkhoffShareNat 2251 (4 :: List.ofFn (![2, 5] : Fin 2 → ℕ)) (pt i)
            (lvl i)⟩ := by decide
    rw [hent]
    exact birkhoffReconstructNat_eq_mod_of_polya (S := ({0, 2, 3} : Finset (Fin 5)))
      (by decide) hinj.injOn (fun i _ => hB i) (fun i _ j _ h => hmono i j h) hbound
      (by decide) ![2, 5] 4
  have hrec : birkhoffReconstruct 2 (fun i => (pt i : ZMod 2251)) lvl ({0, 2, 3} : Finset (Fin 5))
      (fun i => (birkhoffShareNat 2251 (4 :: List.ofFn (![2, 5] : Fin 2 → ℕ)) (pt i) (lvl i) :
        ZMod 2251)) = 4 := by
    have hsh :
        (fun i => (birkhoffShareNat 2251 (4 :: List.ofFn (![2, 5] : Fin 2 → ℕ)) (pt i) (lvl i) :
          ZMod 2251)) =
        fun i => linearShare (birkhoffMSP 2 (fun p => (pt p : ZMod 2251)) lvl)
          (fun j => ((![2, 5] : Fin 2 → ℕ) j : ZMod 2251)) (4 : ZMod 2251) i ⟨0, Nat.zero_lt_one⟩ :=
      funext fun i => birkhoffShareNat_cast_eq_linearShare pt lvl ![2, 5] 4 i
    rw [hsh]
    exact birkhoffReconstruct_linearShare_of_polya hinj.injOn (fun i _ => hB i)
      (fun i _ j _ h => hmono i j h) hbound (by decide) _ 4
  exact ⟨by decide, hrec_nat, hrec⟩

end Cslib.Crypto.Protocols.SecretSharing.Hierarchical
