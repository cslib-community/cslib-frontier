/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.BitGate
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import CslibFrontier.Tactic.PolyTime

/-!
# Executable looping colors for single-target gates

The looping split of a word permutation uses two matchings on the words. One flips the target
bit. The other pulls that flip back through the permutation. Two successive flips stay in one
color class. Given their composite permutation as a table, use bounded orbit scans to choose
the least indexed member of the two classes. Color a word by whether its class contains that
member. This deterministic choice changes color across either matching.

This is the coloring step of a switch constructor for #8457. The table is supplied explicitly.

## Main results

* `Cslib.bitGateLoopingColor_ne`: the computed colors differ across both matchings.
* `Cslib.computableInPolyTime_bitGateLoopingColor`: the bounded table scans take native
  polynomial time in the binary entries and query indices, including malformed inputs.

## References

* [V. E. Beneš, *Optimal rearrangeable multistage connecting networks*][Benes1964].
* [A. Waksman, *A permutation network*][Waksman1968].
-/

public section

namespace Cslib

open Cslib.Complexity.Graph.RotationCertificate
open Turing.MultiTapeTM

/-- Given an even-step table and two start indices, return whether the first start reaches the
least table index reached from either start. Both scans use the length of the table as their clock.
Search failure uses index zero, so this is total on raw tables and indices. -/
@[expose] def bitGateLoopingColor (table : List ℕ) (start partner : ℕ) : Bool :=
  let first := (List.range table.length).find? fun j =>
    orbitBool table.length table start j || orbitBool table.length table partner j
  orbitBool table.length table start (first.getD 0)

private theorem bitGateLoopingColor_ne_of_sameCycle {α : Type*} {N : ℕ}
    (p : Equiv.Perm α) (idx : α ≃ Fin N) (table : List ℕ) (hlen : table.length = N)
    (ht : ∀ a, table.getD (idx a).val 0 = (idx (p a)).val)
    {x y u v : α} (hx : p.SameCycle x v) (hy : p.SameCycle y u) (hxy : ¬p.SameCycle x y) :
    bitGateLoopingColor table (idx x).val (idx y).val ≠
      bitGateLoopingColor table (idx u).val (idx v).val := by
  let := Fintype.ofEquiv (Fin N) idx.symm
  have hc : Fintype.card α = table.length := (Fintype.card_congr idx).trans (by simp [hlen])
  let visit (a : α) := orbitBool table.length table (idx a).val
  have hvisit (a b : α) : visit a (idx b).val = true ↔ p.SameCycle a b := by
    simpa only [hc, Function.comp_apply, visit] using orbitBool_eq_true_iff_of_injective p
      (Fin.val_injective.comp idx.injective) table ht a b
  have hindex (r : ℕ) (hr : r < table.length) : ∃ a : α, (idx a).val = r :=
    ⟨idx.symm ⟨r, hlen ▸ hr⟩, congrArg Fin.val (idx.apply_symm_apply _)⟩
  have hsame {a b} (h : p.SameCycle a b) {r} (hr : r < table.length) : visit a r = visit b r := by
    obtain ⟨q, rfl⟩ := hindex r hr
    rw [Bool.eq_iff_iff, hvisit, hvisit]
    exact ⟨h.symm.trans, h.trans⟩
  let pick (a b : α) := (List.range table.length).find? fun r => visit a r || visit b r
  have hswap : pick x y = pick u v := List.find?_congr rfl fun r hr => by
    rw [hsame hx (List.mem_range.mp hr), hsame hy (List.mem_range.mp hr), Bool.or_comm]
  have hm : (idx x).val ∈ List.range table.length := List.mem_range.mpr (hlen.symm ▸ (idx x).isLt)
  cases he : pick x y with
  | none =>
    have hmiss := List.find?_eq_none.mp he _ hm
    rw [(hvisit x x).mpr .rfl, Bool.true_or] at hmiss
    exact False.elim (hmiss rfl)
  | some r =>
    have hr := List.mem_range.mp (List.mem_of_find?_eq_some he)
    have hpick := List.find?_some he
    simp only [Bool.or_eq_true] at hpick
    intro heq
    change visit x ((pick x y).getD 0) = visit u ((pick u v).getD 0) at heq
    rw [← hswap, he, Option.getD_some, ← hsame hy hr] at heq
    have hboth : ¬(visit x r = true ∧ visit y r = true) := by
      obtain ⟨q, rfl⟩ := hindex r hr
      rintro ⟨hqx, hqy⟩
      exact hxy (((hvisit x q).mp hqx).trans ((hvisit y q).mp hqy).symm)
    rcases hpick with h | h
    · exact hboth ⟨h, heq ▸ h⟩
    · exact hboth ⟨heq.symm ▸ h, h⟩

/-- The table of the target-bit flip followed by the pulled-back flip gives a looping coloring.
The same computed function differs on each input pair and on each pulled-back output pair,
as required by the single-target gate split. -/
theorem bitGateLoopingColor_ne {n N : ℕ} (π : Equiv.Perm (Fin n → ZMod 2)) (i : Fin n)
    (idx : (Fin n → ZMod 2) ≃ Fin N) (table : List ℕ) (hlen : table.length = N)
    (ht : ∀ w, table.getD (idx w).val 0 = (idx (π.symm (flipBit i (π (flipBit i w))))).val) :
    let c w := bitGateLoopingColor table (idx w).val (idx (flipBit i w)).val
    (∀ w, c (flipBit i w) ≠ c w) ∧ (∀ w, c (π.symm (flipBit i (π w))) ≠ c w) := by
  have ha : Function.Involutive (flipBit i) := bitGate_bitGate (h := fun _ => 1) (fun _ => rfl)
  let a := ha.toPerm (flipBit i)
  let b := π.trans (a.trans π.symm)
  let p : Equiv.Perm (Fin n → ZMod 2) := b * a
  have hb (w) : b (b w) = w := by
    change π.symm (flipBit i (π (π.symm (flipBit i (π w))))) = w
    rw [π.apply_symm_apply, ha _, π.symm_apply_apply]
  have hpa (w) : p (a w) = b w := congrArg b (ha w)
  have hpb (w) : p (a (b w)) = w := (hpa (b w)).trans (hb w)
  obtain ⟨c, hIn, hOut⟩ := exists_looping_coloring π i
  have hstep : c ∘ p = c := funext fun w =>
    (by decide : ∀ x y z : ZMod 2, x ≠ y → y ≠ z → x = z) _ _ _ (hOut (a w)) (hIn w)
  have hdisj (w) : ¬p.SameCycle w (a w) := by
    intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    apply hIn w
    change c (a w) = c w
    rw [← hk, Equiv.Perm.coe_pow]
    exact congrFun (Function.iterate_invariant hstep k) w
  constructor
  · intro w
    have hs : p.SameCycle w (a (a w)) := (ha w).symm.sameCycle p
    exact (bitGateLoopingColor_ne_of_sameCycle p idx table hlen ht hs .rfl (hdisj w)).symm
  · intro w
    have hs : p.SameCycle w (a (b w)) := by
      simpa only [hpb] using (Equiv.Perm.SameCycle.refl p (a (b w))).apply_left
    have ht' : p.SameCycle (a w) (b w) := by
      simpa only [hpa] using (Equiv.Perm.SameCycle.refl p (a w)).apply_right
    exact (bitGateLoopingColor_ne_of_sameCycle p idx table hlen ht hs ht' (hdisj w)).symm

attribute [local fun_prop] orbitBool_polyTime

/-- The search clock is the encoded table's length. Each scan has a native polynomial cost
in the framed table of binary indices and the two binary start indices. -/
theorem computableInPolyTime_bitGateLoopingColor :
    ComputableInPolyTime (fun x : List ℕ × (ℕ × ℕ) => bitGateLoopingColor x.1 x.2.1 x.2.2)
      (encProd (encList encNat) (encProd encNat encNat)) encBool := by
  let enc := encProd (encList encNat) (encProd encNat encNat)
  have hlist : ComputableInPolyTime (fun x : List ℕ × (ℕ × ℕ) => List.range x.1.length)
      enc (encList encNat) := ComputableInPolyTime.range_binary.comp (by polytime [enc])
  let query (x : List ℕ × (ℕ × ℕ)) (j : ℕ) :=
    orbitBool x.1.length x.1 x.2.1 j || orbitBool x.1.length x.1 x.2.2 j
  have hquery : ComputableInPolyTime (fun x : (List ℕ × (ℕ × ℕ)) × ℕ => query x.1 x.2)
      (encProd enc encNat) encBool := by polytime [enc, query]
  unfold bitGateLoopingColor
  exact orbitBool_polyTime (by polytime) (by polytime) (by polytime)
    ((ComputableInPolyTime.findWithInput (test := query) hlist hquery).optionGetDWithInput
      (ComputableInPolyTime.const 0))

end Cslib
