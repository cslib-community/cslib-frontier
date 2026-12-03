/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Equality
public import CslibFrontier.Computability.Circuit.Boolean.Sorting
public import CslibFrontier.Computability.Circuit.Frontier.Compiler.OpenBitNetwork
public import CslibFrontier.Computability.WordRAM.Trace.BitonicMemory
import Mathlib.Order.Fin.Tuple

/-!
# A trivalent Boolean sorting check for public memory records

A single-output circuit sorts the supplied records and tests equality with the claimed output.
A timestamp uniquely identifies each record. This makes its sorted output the canonical
address/time permutation, even when its memory payload repeats.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.Probe

open Circuits Circuits.Boolean BitonicSort

/-- High-bit-first encoding suitable for the Boolean comparator's lexicographic key order. -/
def highBits : (w : ℕ) → ℕ → BitString w
  | 0, _ => Fin.elim0
  | w + 1, x => if 2 ^ w ≤ x then Fin.cons true (highBits w (x - 2 ^ w))
    else Fin.cons false (highBits w x)

/-- Within the indicated width, the comparator's lexicographic order agrees with numeric
order on these words. -/
theorem strictMono_highBits (w : ℕ) :
    StrictMono (fun i : Fin (2 ^ w) => toLex (highBits w i.val)) := by
  induction w with
  | zero =>
    intro i j hij
    have := j.isLt
    omega
  | succ w ih =>
    intro i j hij
    have hlt : i.val < j.val := hij
    have hbound : j.val < 2 ^ w * 2 := j.isLt.trans_eq (pow_succ 2 w)
    change Pi.Lex (· < ·) (· < ·) (highBits (w + 1) i.val) (highBits (w + 1) j.val)
    rw [highBits, highBits]
    split_ifs with hi hj hj
    · apply (Fin.pi_lex_lt_cons_cons (fun {_} => (· < ·))).mpr
      exact Or.inr ⟨rfl, ih (a := ⟨i.val - 2 ^ w, by omega⟩)
        (b := ⟨j.val - 2 ^ w, by omega⟩) (by change i.val - 2 ^ w < j.val - 2 ^ w; omega)⟩
    · omega
    · exact (Fin.pi_lex_lt_cons_cons (fun {_} => (· < ·))).mpr (Or.inl (by decide))
    · exact (Fin.pi_lex_lt_cons_cons (fun {_} => (· < ·))).mpr (Or.inr ⟨rfl,
        ih (a := ⟨i.val, by omega⟩) (b := ⟨j.val, by omega⟩) hlt⟩)

/-- A Boolean relation checking that the second input vector is the sorted first vector. -/
def sortCheck {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) :
    let t := arity d * r
    Circuit signature (t + t) 1 :=
  let t := arity d * r
  (Formula.equalBits (Fin.castAdd t) (Fin.natAdd t)).toCircuit.comp
    ((bitonicSortCircuit key d true).parallel (Circuit.id signature t))

/-- Any fixed candidate output vector passes exactly when evaluation sorts to it. -/
theorem eval_sortCheck {k r : ℕ} (key : Fin k → Fin r) (d : ℕ)
    (x y : BitString (arity d * r)) :
    (sortCheck key d).eval interpretation (Fin.append x y) 0 = true ↔
      (bitonicSortCircuit key d true).eval interpretation x = y := by
  have hleft {n : ℕ} (a b : BitString n) : Fin.append a b ∘ Fin.castAdd n = a :=
    funext fun i => Fin.append_left a b i
  have hright {n : ℕ} (a b : BitString n) : Fin.append a b ∘ Fin.natAdd n = b :=
    funext fun i => Fin.append_right a b i
  simp only [sortCheck, Circuit.eval_comp, Formula.eval_toCircuit, Formula.eval_equalBits_iff,
    Circuit.eval_parallel, Circuit.id, Circuit.eval_wiring, hleft, hright, Function.comp_id]

/-- The checker adds six gates per claimed output bit and one constant to the sorter. -/
theorem size_sortCheck {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) :
    (sortCheck key d).size = (bitonicSortCircuit key d true).size + 6 * (arity d * r) + 1 := by
  simp [sortCheck, Circuit.id]
  omega

/-- Flatten a natural power-of-two row array into the input or output pins of the circuit. -/
def packRows {d r : ℕ} (rows : Fin (2 ^ d) → BitString r) : BitString (arity d * r) :=
  BitString.blocksEquiv.symm (rows ∘ finArityEquiv d)

private theorem ofFn_reindex {d : ℕ} {α : Type*} (v : Fin (2 ^ d) → α) :
    List.ofFn (v ∘ finArityEquiv d) = List.ofFn v := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [finArityEquiv]

/-- Prepend a numeric address/time key, with its most significant word bit first, to a
memory payload. Every bit of the payload travels in the same record. -/
def keyedRow {d v : ℕ} (w : ℕ) (rows : Fin (2 ^ d) → Probe) (payload : Fin (2 ^ d) → BitString v)
    (i : Fin (2 ^ d)) : BitString ((w + d) + v) :=
  Fin.append (highBits (w + d) (timeKey rows i)) (payload i)

private theorem timeKey_injective {d : ℕ} (rows : Fin (2 ^ d) → Probe) :
    Function.Injective (timeKey rows) := by
  intro i j h
  apply Fin.ext
  have hm := congrArg (· % 2 ^ d) h
  simpa [timeKey, Nat.add_mod, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hm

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
    simpa only [A, Y, X, packRows, BitString.block_blocksEquiv_symm, ofFn_reindex] using h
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
  simp only [BitString.blocksEquiv_apply, packRows, BitString.block_blocksEquiv_symm]
  apply List.ofFn_injective
  exact he.trans (ofFn_reindex (R ∘ bitonicOrder d rows)).symm

open Circuits.Frontier

/-- A fixed trivalent network checks the entire proposed sorted memory array. Its graph
depends only on the widths and row count. Over every commutative semiring the contraction is
the indicator of the unique address/time output, with the input payload transported intact. -/
theorem exists_trivalent_sort_check (R : Type*) [CommSemiring R] (d w v : ℕ) :
    let k := w + d
    let r := k + v
    let t := arity d * r
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R (Fin (t + t)) V E), N.Trivalent ∧
      N.volume ≤ 52 * t + 2 * (d * (d + 1) * 2 ^ d * (6 * k + 6 * r + 2)) + 13 ∧
      ∀ (rows : Fin (2 ^ d) → Probe) (payload : Fin (2 ^ d) → BitString v)
        (out : BitString t), (∀ i, (rows i).address < 2 ^ w) →
        N.contraction (Fin.append (packRows (keyedRow w rows payload)) out) =
          if packRows (keyedRow w rows payload ∘ bitonicOrder d rows) = out then 1 else 0 := by
  classical
  let k := w + d
  let r := k + v
  let t := arity d * r
  let key : Fin k → Fin r := Fin.castAdd v
  let C := sortCheck key d
  obtain ⟨V, E, _, _, _, N, htri, hvol, hc⟩ :=
    Compiler.exists_trivalent_openBitNetwork C interpretation R C.fanInAtMost_two
  refine ⟨V, E, inferInstance, inferInstance, inferInstance, N, htri, ?_, ?_⟩
  · have hs := four_mul_size_bitonicSortCircuit key d true
    have hle : 4 * (bitonicSortCircuit key d true).size ≤
        d * (d + 1) * 2 ^ d * (6 * k + 6 * r + 2) :=
      hs.le.trans (Nat.mul_le_mul_left _ (by split_ifs <;> omega))
    change N.volume ≤ 52 * t + 2 * (d * (d + 1) * 2 ^ d * (6 * k + 6 * r + 2)) + 13
    have hsize := size_sortCheck key d
    change N.volume ≤ 2 * (t + t) + 8 * (sortCheck key d).size + 5 at hvol
    change (sortCheck key d).size = (bitonicSortCircuit key d true).size + 6 * t + 1 at hsize
    omega
  · intro rows payload out ha
    rw [hc]
    have he := (eval_sortCheck key d (packRows (keyedRow w rows payload)) out).trans
      (Eq.congr_left (eval_sort_keyedRows w rows payload ha))
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact False.elim (h₂ (he.mp h₁))
    · exact False.elim (h₁ (he.mpr h₂))
    · rfl

end Cslib.WordRAM.Probe
