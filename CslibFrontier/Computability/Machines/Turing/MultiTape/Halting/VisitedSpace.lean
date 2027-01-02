/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Space
import CslibFrontier.Foundations.Computability.DistinctValues
import CslibFrontier.Foundations.Data.List.Blocks

/-!
# Clocked visited-space observation

The clocked simulator provides each work head's position at each step from zero through the
clock. Deduplicating those positions on each tape and adding their counts computes `simSpace`.

## Main results

* `Turing.MultiTapeTM.Universal.primrec_simSpace`: clocked visited space is primitive recursive
  uniformly in the description, input, and clock.
-/

public section

namespace Turing.MultiTapeTM.Universal

private theorem length_distinctHeadPositions (f : ℕ → ℤ) (n : ℕ) :
    (Nat.distinctValues (fun j => some (intEquivNatSumNat (f j))) n).length =
      ((Finset.range n).image f).card := by
  have heq : (Nat.distinctValues (fun j => some (intEquivNatSumNat (f j))) n).toFinset =
      ((Finset.range n).image f).image intEquivNatSumNat := by
    ext z
    simp only [List.mem_toFinset, Nat.mem_distinctValues, Option.some.injEq, Finset.mem_image,
      Finset.mem_range]
    exact ⟨fun ⟨j, hj, hz⟩ => ⟨f j, ⟨j, hj, rfl⟩, hz⟩,
      fun ⟨_, ⟨j, hj, rfl⟩, hz⟩ => ⟨j, hj, hz⟩⟩
  rw [← List.toFinset_card_of_nodup (Nat.nodup_distinctValues _ _), heq,
    Finset.card_image_of_injective _ intEquivNatSumNat.injective]

/-- Counting the distinct positions visited by each work-tape head through a supplied clock
is primitive recursive in the machine description, input, and clock. -/
theorem primrec_simSpace :
    Primrec fun ((d, x, t) : Desc × List ℕ × ℕ) => simSpace d x t := by
  have hstep : Primrec₂ fun (p : (Desc × List ℕ) × ℕ) (u : SCfg × List ℕ) =>
      stepOut p.1.1 p.1.2 u :=
    (primrec_stepOut.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂
  have hrun : Primrec fun p : (Desc × List ℕ) × ℕ => run p.1.1 p.1.2 p.2 :=
    (Primrec.fst.comp (Primrec.nat_iterate Primrec.snd
      (Primrec.pair (primrec_init.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const []))
      hstep)).of_eq fun _ => rfl
  have hclock : Primrec fun p : ((Desc × List ℕ × ℕ) × ℕ) × ℕ =>
      ((p.1.1.1, p.1.1.2.1), p.2) :=
    Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))) Primrec.snd
  have htape := (Primrec.list_getD Tape.blank).comp (primrec_scfg_workTapes.comp (hrun.comp hclock))
    (Primrec.snd.comp Primrec.fst)
  have hhead : Primrec₂ fun (p : (Desc × List ℕ × ℕ) × ℕ) (j : ℕ) =>
      intEquivNatSumNat (headAt p.1.1 p.1.2.1 j p.2) :=
    (primrec_tape_head.comp htape).to₂.of_eq fun _ _ => rfl
  have hcount : Primrec fun p : (Desc × List ℕ × ℕ) × ℕ =>
      (visited p.1.1 p.1.2.1 p.1.2.2 p.2).card :=
    (Primrec.list_length.comp ((Primrec.distinctValues (Primrec.option_some.comp₂ hhead)).comp
      Primrec.id (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).of_eq
      fun p => length_distinctHeadPositions (headAt p.1.1 p.1.2.1 · p.2) (p.1.2.2 + 1)
  refine (Primrec.list_sum (Primrec.list_map
    (Primrec.list_range.comp (primrec_desc_tapes.comp Primrec.fst)) hcount.to₂)).of_eq
      fun ⟨d, x, t⟩ => ?_
  exact List.sum_map_range_eq_sum_range d.tapes fun i => (visited d x t i).card

end Turing.MultiTapeTM.Universal
