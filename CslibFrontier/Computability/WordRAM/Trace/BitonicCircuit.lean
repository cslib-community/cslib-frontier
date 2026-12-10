/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SortingCheck
public import CslibFrontier.Computability.WordRAM.Trace.BitonicMemory
public import CslibFrontier.Foundations.Data.BitString.BinaryOrder

/-!
# Boolean sorting of memory records

A timestamp uniquely identifies each record. The circuit sorts the full records according to
the canonical address/time permutation, even when memory payloads repeat. This lets a trace
checker compose sorting with checks on adjacent rows.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.Probe

open Circuits Circuits.Boolean BitonicSort BitString

private theorem ofFn_finArityEquiv {d : ℕ} {α : Type*} (v : Fin (2 ^ d) → α) :
    List.ofFn (v ∘ finArityEquiv d) = List.ofFn v :=
  (List.ofFn_congr (arity_eq_two_pow d).symm v).symm

/-- Prepend the address/time key, most significant bit first, to the caller's packed record
fields. Every payload bit travels with its key. -/
@[expose] def keyedRow {d v : ℕ} (w : ℕ) (rows : Fin (2 ^ d) → Probe)
    (payload : Fin (2 ^ d) → BitString v) (i : Fin (2 ^ d)) : BitString ((w + d) + v) :=
  Fin.append (highBits (w + d) (timeKey rows i)) (payload i)

/-- The Boolean circuit returns exactly the address/time permutation certified by the
chronological memory theorem, on every payload and every in-range address. -/
theorem eval_sort_keyedRows {d v : ℕ} (w : ℕ) (rows : Fin (2 ^ d) → Probe)
    (payload : Fin (2 ^ d) → BitString v) (ha : ∀ i, (rows i).address < 2 ^ w) :
    let key : Fin (w + d) → Fin ((w + d) + v) := Fin.castAdd v
    let R := keyedRow w rows payload
    (bitonicSortCircuit key d true).eval interpretation (packRows R) =
      packRows (R ∘ bitonicOrder d rows) := by
  let key : Fin (w + d) → Fin ((w + d) + v) := Fin.castAdd v
  let R := keyedRow w rows payload
  let X := packRows R
  let Y := BitString.block ((bitonicSortCircuit key d true).eval interpretation X)
  let K (r : BitString ((w + d) + v)) := toLex (r ∘ key)
  let T (i : Fin (2 ^ d)) : Fin (2 ^ (w + d)) := ⟨timeKey rows i, timeKey_lt rows i (ha i)⟩
  have hkey (i : Fin (2 ^ d)) : K (R i) = toLex (highBits (w + d) (T i).val) := by
    simp [K, R, keyedRow, key, T, Fin.append_comp_castAdd]
  let A := List.ofFn Y
  let D := List.ofFn (R ∘ bitonicOrder d rows)
  have hp : A.Perm (List.ofFn R) := by
    have h := bitonicSortCircuit_perm key d true X
    simpa only [A, Y, X, packRows, bitonicSortTraceCircuit.flatten,
      BitString.block_blocksEquiv_symm, ofFn_finArityEquiv] using h
  have hq : D.Perm (List.ofFn R) := by
    have h := (flatBitonicSort_perm (timeKey rows) d d le_rfl id).map R
    simpa only [D, bitonicOrder, List.map_ofFn, Function.comp_id] using h
  have hsorted : A.Pairwise (fun x y => K x ≤ K y) :=
    List.pairwise_ofFn.mpr fun _ _ hij => monotone_bitonicSortCircuit key d X (le_of_lt hij)
  have hd : D.Pairwise (fun x y => K x ≤ K y) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    simp only [Function.comp_apply, hkey]
    exact (strictMono_highBits _).monotone
      (show T (bitonicOrder d rows i) ≤ T (bitonicOrder d rows j) from
        monotone_flatBitonicSort (timeKey rows) d d le_rfl id (le_of_lt hij))
  have he : A = D := List.Perm.eq_of_pairwise (le := fun x y => K x ≤ K y) (by
    intro a b hA hD hab hba
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hp.subset hA)
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (hq.subset hD)
    have hh := le_antisymm hab hba
    simp only [hkey] at hh
    have htime : T i = T j := (strictMono_highBits _).injective hh
    exact congrArg R (timeKey_injective rows (congrArg Fin.val htime)))
    hsorted hd (hp.trans hq.symm)
  apply BitString.blocksEquiv.injective
  simp only [BitString.blocksEquiv_apply, packRows, bitonicSortTraceCircuit.flatten,
    BitString.block_blocksEquiv_symm]
  apply List.ofFn_injective
  exact he.trans (ofFn_finArityEquiv (R ∘ bitonicOrder d rows)).symm

end Cslib.WordRAM.Probe
