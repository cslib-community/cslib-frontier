/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.O2P
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for `O2P`

Concrete boundary and client checks for oblivious symmetric alternation (`O₂P`), including
separation of `IsO2PVerifier` from `IsS2PVerifier`, closure properties, inclusions, prefix
packing, and packed binary witness tables.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.O2P

open Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-- `V (x, w) = decide (x = w.take x.length)` is an `S₂P` verifier for `Set.univ` (each input `x`
uses witness `y = x`), but fails `IsO2PVerifier` because no single length-1 witness `y` matches
both `[true]` and `[false]`. -/
example :
    IsS2PVerifier encBits Polynomial.X 0 (fun p => decide (p.1 = p.2.take p.1.length)) Set.univ ∧
    ¬ IsO2PVerifier encBits Polynomial.X 0
        (fun p => decide (p.1 = p.2.take p.1.length)) Set.univ := by
  refine ⟨fun x => ⟨fun _ => ⟨x, by simp, fun z _ => by simp⟩, fun h => (h trivial).elim⟩,
    fun hO => ?_⟩
  obtain ⟨y, z, hy, hz, hspec⟩ := hO 1
  simp only [Polynomial.eval_X] at hy
  have ht := (hspec [true] rfl).1 trivial z hz
  have hf := (hspec [false] rfl).1 trivial z hz
  simp only [List.length_singleton, List.take_left' hy, decide_eq_true_eq] at ht hf
  exact absurd (ht.trans hf.symm) (by decide)

/-- Concrete `O₂P` membership, complement closure, inclusions into `S₂P` and `P/poly`, and
self-oblivious witness extraction on `{x | x.getD 0 false = true}`. -/
example :
    let A : Set (List Bool) := {x | x.getD 0 false = true}
    A ∈ O2P encBits ∧ Aᶜ ∈ O2P encBits ∧ A ∈ S2P encBits ∧ A ∈ PPolyOn encBits ∧
    ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
      ComputableInPolyTime V (encProd encBits encBits) encBool ∧
      ∃ w : List Bool, w.length = p.eval 2 ∧
        V ([true, false], w ++ w) = true ∧ V ([false, false], w ++ w) = false := by
  intro A
  have hP : A ∈ P encBits :=
    ⟨fun x => x.getD 0 false, by polytime, fun _ => Iff.rfl⟩
  have hO : A ∈ O2P encBits := P_subset_O2P hP
  obtain ⟨p, V, hV, hSO⟩ := exists_selfOblivious_of_mem_O2P hO
  obtain ⟨w, hw, hspec⟩ := hSO 2
  refine ⟨hO, compl_mem_O2P_iff.2 hO, O2P_subset_S2P hO, O2P_subset_PPolyOn hO,
    p, V, hV, w, hw,
    (hspec [true, false] rfl).1 rfl w hw,
    (hspec [false, false] rfl).2 (by decide) w hw⟩

/-- Many-one reduction closure (`PolyTimeReducible.mem_O2P`) and Gajulapalli–Li–Volkovich prefix
packing (`mem_O2P_of_mem_S2P_take`) on concrete languages. -/
example :
    ({true} : Set Bool) ∈ O2P encBool ∧
    {x : List Bool | x.take (min 1 x.length) ∈ ({x | x.getD 0 false = true} : Set (List Bool))} ∈
      O2P encBits := by
  have hA : ({x : List Bool | x.getD 0 false = true} : Set (List Bool)) ∈ O2P encBits :=
    P_subset_O2P ⟨fun x => x.getD 0 false, by polytime, fun _ => Iff.rfl⟩
  have hred : PolyTimeReducible encBool encBits ({true} : Set Bool)
      {x : List Bool | x.getD 0 false = true} :=
    ⟨fun b => [b], ComputableInPolyTime.of_eq fun _ => rfl, fun b => by cases b <;> simp⟩
  have hm : ComputableInPolyTime (fun n : ℕ => min 1 n) encUnary encUnary := by polytime
  refine ⟨hred.mem_O2P hA, mem_O2P_of_mem_S2P_take (O2P_subset_S2P hA) hm
    (fun n => Nat.min_le_right 1 n) (r := Polynomial.C 2) (fun n => ?_)⟩
  simp only [Polynomial.eval_C]
  exact Nat.pow_le_pow_right (by decide) (Nat.min_le_left 1 n)

/-- Concrete packed binary witness table check (`exists_packed_binary_witness`) on 2-bit strings:
packing witnesses `[true]` for `[true, false]` and `[false]` for `[false, true]` into a padded
length-6 table recovers both witnesses at their binary indices. -/
example :
    ∃ T : List Bool, T.length = 6 ∧
      (Cslib.BitString.listRow 1 (Cslib.BitString.binaryValue [true, false]) T).take 1 = [true] ∧
      (Cslib.BitString.listRow 1 (Cslib.BitString.binaryValue [false, true]) T).take 1 =
        [false] := by
  obtain ⟨T, hT, hspec⟩ := exists_packed_binary_witness
    (P := fun u => u = [true, false] ∨ u = [false, true])
    (R := fun u v => v = [u.getD 0 false]) (k := 2) (r := 4) (wLen := 1) (wRow := 1) (totalLen := 6)
    (by decide) le_rfl (by decide) fun u _ _ => ⟨[u.getD 0 false], rfl, rfl⟩
  exact ⟨T, hT, hspec [true, false] rfl (Or.inl rfl), hspec [false, true] rfl (Or.inr rfl)⟩

end CslibFrontierTests.Computability.Complexity.Classes.O2P
