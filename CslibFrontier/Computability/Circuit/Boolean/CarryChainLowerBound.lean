/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CarryChain
public import Cslib.Computability.Circuit.Complexity
import CslibFrontier.Computability.Circuit.Frontier.Compiler.Network
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Topology
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases

/-!
# A size lower bound for a carry chain and its zero cofactor

OpenGoat's Note 3 [OpenGoat2026CarryChain, §4] gives a graph argument for a monotone circuit
with two designated wires, namely the final carry and the carry-in-zero cofactor. FelixitoD's
formal proof of L-meta-98338 (open-goat/pequalnp-proofs #99852) uses circuit elimination. We adapt
the note's graph argument and extend the lower bound to all Boolean gate bases of fan-in at most
two. Size counts every gate,
including constants, and a native circuit designates both wires as outputs.

For each side input, follow its unique consumer until reaching a shared wire or an output.
The value of that first wire is the only information that the group of side inputs routed to it
can contribute to the outputs. A single flip from the neutral setting makes the output pair
agree on the flipped switch's colour. Two such flips are decided by the later switch. These
facts force the smaller label at each adjacent pair of switches to occur there at the edge of
its group. Counting the labels through their consumers gives the gate lower bound.

## Main results

* `Cslib.Circuits.Boolean.carryChainAndZero_le_size`: the joint output needs at least
  `3 * m - 1` gates of fan-in at most two.
* `Cslib.Circuits.Boolean.ecomplexity_carryChainAndZero`: this lower bound is attained over
  the monotone basis for every positive chain length.
-/

public section

namespace Cslib.Circuits.Boolean

private def sideColor {n : ℕ} (i : Fin n) : Bool := decide (i.val % 2 = 1)

/-- Side inputs are listed in deciding order: propagate, then generate, at each stage. -/
private def switchIndex {m : ℕ} (i : Fin (2 * m)) : Fin (2 * m + 1) :=
  ⟨if i.val % 2 = 0 then i.val + 2 else i.val, by
    have hi := i.isLt
    split <;> lia⟩

private def inputOfFlips (m : ℕ) (initial : Bool) (flips : Fin (2 * m) → Bool) :
    BitString (2 * m + 1) := fun i =>
  if h : i.val = 0 then initial
  else if hpar : i.val % 2 = 0 then !(flips ⟨i.val - 2, by
      have := i.isLt
      lia⟩)
  else flips ⟨i.val, by
    have := i.isLt
    lia⟩

private theorem inputOfFlips_zero (m : ℕ) (initial : Bool) (flips : Fin (2 * m) → Bool) :
    inputOfFlips m initial flips 0 = initial := by simp [inputOfFlips]

private theorem inputOfFlips_update_zero (m : ℕ) (initial : Bool) (flips : Fin (2 * m) → Bool) :
    Function.update (inputOfFlips m initial flips) 0 false = inputOfFlips m false flips := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp [inputOfFlips]
  · have hval : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [Function.update_of_ne hi, inputOfFlips, hval]

private theorem inputOfFlips_prefix (m : ℕ) (initial : Bool) (flips : Fin (2 * (m + 1)) → Bool) :
    inputOfFlips (m + 1) initial flips ∘ Fin.castAdd 2 =
      inputOfFlips m initial (flips ∘ Fin.castAdd 2) := by
  funext i
  simp only [Function.comp_apply, inputOfFlips, Fin.val_castAdd]
  split
  · rfl
  · split <;> rfl

private theorem carryChain_inputOfFlips_succ (m : ℕ) (x : Bool)
    (flips : Fin (2 * (m + 1)) → Bool) :
    carryChain (m + 1) (inputOfFlips (m + 1) x flips) =
      (flips (Fin.natAdd (2 * m) (1 : Fin 2)) ||
        (!flips (Fin.natAdd (2 * m) (0 : Fin 2)) &&
          carryChain m (inputOfFlips m x (flips ∘ Fin.castAdd 2)))) := by
  rw [carryChain_succ, inputOfFlips_prefix]
  have left : inputOfFlips (m + 1) x flips (Fin.natAdd (2 * m + 1) (0 : Fin 2)) =
      flips (Fin.natAdd (2 * m) (1 : Fin 2)) := by
    simp only [inputOfFlips, Fin.val_natAdd, Fin.val_zero, Nat.add_zero]
    rw [dite_eq_right (by lia), dite_eq_right (by lia)]
    rfl
  have right : inputOfFlips (m + 1) x flips (Fin.natAdd (2 * m + 1) (1 : Fin 2)) =
      !flips (Fin.natAdd (2 * m) (0 : Fin 2)) := by
    simp only [inputOfFlips, Fin.val_natAdd, Fin.val_one]
    rw [dite_eq_right (by lia), dite_eq_left (by lia)]
    apply congrArg (fun j => !flips j)
    apply Fin.ext
    simp only [Fin.val_natAdd, Fin.val_zero]
    lia
  rw [left, right]

private theorem carryChain_inputOfFlips_empty (m : ℕ) (x : Bool) :
    carryChain m (inputOfFlips m x (fun _ => false)) = x := by
  induction m with
  | zero => simp [inputOfFlips_zero]
  | succ m ih =>
    rw [carryChain_inputOfFlips_succ]
    exact ih

private theorem carryChain_inputOfFlips_last (m : ℕ) (x : Bool) (flips : Fin (2 * m) → Bool)
    (j : Fin (2 * m)) (hflip : flips j = true) (hlast : ∀ k, j < k → flips k = false) :
    carryChain m (inputOfFlips m x flips) = sideColor j := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    rw [carryChain_inputOfFlips_succ]
    let a := Fin.natAdd (2 * m) (1 : Fin 2)
    let b := Fin.natAdd (2 * m) (0 : Fin 2)
    have ha_val : a.val = 2 * m + 1 := rfl
    have hb_val : b.val = 2 * m := by simp [b]
    change (flips a || (!flips b && _)) = _
    by_cases ha : flips a = true
    · have he : j = a := by
        apply Fin.ext
        have hj : j.val < 2 * (m + 1) := j.isLt
        have hn : ¬ j < a := fun h => Bool.noConfusion (ha.symm.trans (hlast a h))
        change ¬ j.val < a.val at hn
        rw [ha_val] at hn ⊢
        lia
      subst j
      have hc : sideColor a = true := by
        simp only [sideColor, ha_val, decide_eq_true_eq]
        lia
      simp only [ha, Bool.true_or, hc]
    · have ha' : flips a = false := Bool.eq_false_of_not_eq_true ha
      rw [ha', Bool.false_or]
      by_cases hb : flips b = true
      · have he : j = b := by
          apply Fin.ext
          have hj : j.val < 2 * (m + 1) := j.isLt
          have hn : ¬ j < b := fun h => Bool.noConfusion (hb.symm.trans (hlast b h))
          change ¬ j.val < b.val at hn
          have ha_ne : j.val ≠ a.val := fun eq =>
            ha ((congrArg flips (Fin.ext eq)).symm.trans hflip)
          rw [hb_val] at hn ⊢
          rw [ha_val] at ha_ne
          lia
        subst j
        have hc : sideColor b = false := by
          simp only [sideColor, hb_val, decide_eq_false_iff_not]
          lia
        simp only [hb, Bool.not_true, Bool.false_and, hc]
      · have hb' : flips b = false := Bool.eq_false_of_not_eq_true hb
        rw [hb', Bool.not_false, Bool.true_and]
        have hj : j.val < 2 * m := by
          have hj : j.val < 2 * (m + 1) := j.isLt
          have ha_ne : j.val ≠ a.val := fun eq =>
            ha ((congrArg flips (Fin.ext eq)).symm.trans hflip)
          have hb_ne : j.val ≠ b.val := fun eq =>
            hb ((congrArg flips (Fin.ext eq)).symm.trans hflip)
          lia
        apply ih _ (j.castLT hj)
        · exact hflip
        · intro k hk
          exact hlast (Fin.castAdd 2 k) hk

private theorem carryChainAndZero_inputOfFlips_empty (m : ℕ) (x : Bool) :
    carryChainAndZero m (inputOfFlips m x (fun _ => false)) = ![x, false] := by
  simp only [carryChainAndZero, inputOfFlips_update_zero, carryChain_inputOfFlips_empty]

private theorem carryChainAndZero_inputOfFlips_last {m : ℕ} (x : Bool)
    (flips : Fin (2 * m) → Bool) (j : Fin (2 * m))
    (hflip : flips j = true) (hlast : ∀ k, j < k → flips k = false) :
    carryChainAndZero m (inputOfFlips m x flips) = fun _ => sideColor j := by
  rw [carryChainAndZero, inputOfFlips_update_zero,
    carryChain_inputOfFlips_last m x flips j hflip hlast,
    carryChain_inputOfFlips_last m false flips j hflip hlast]
  funext i
  fin_cases i <;> rfl

private theorem inputOfFlips_differences {m : ℕ} (x : Bool) (flips other : Fin (2 * m) → Bool)
    {i : Fin (2 * m + 1)} (h : inputOfFlips m x flips i ≠ inputOfFlips m x other i) :
    ∃ j : Fin (2 * m), i = switchIndex j ∧ flips j ≠ other j := by
  simp only [inputOfFlips] at h
  split at h
  · exact (h rfl).elim
  · rename_i hi
    split at h
    · rename_i hpar
      let j : Fin (2 * m) := ⟨i.val - 2, by
        have := i.isLt
        lia⟩
      refine ⟨j, Fin.ext ?_, fun he => h (congrArg Bool.not he)⟩
      simp only [switchIndex, j, Fin.val_mk]
      rw [ite_eq_left (by lia)]
      lia
    · rename_i hpar
      let j : Fin (2 * m) := ⟨i.val, by
        have := i.isLt
        lia⟩
      exact ⟨j, Fin.ext (by simp [switchIndex, j, hpar]), h⟩

end Cslib.Circuits.Boolean

namespace Cslib.Circuits.Boolean

open Cslib.Circuits.Frontier.Compiler

namespace Sharing

variable {σ : Signature} {n : ℕ} {c : Circuit σ n 2}

private def soleSlot (w : Signal c) (a : Slot c) : Prop :=
  ∀ t : Consumer c, consumed t = w ↔ t = .inl a

private theorem soleSlot_rank_lt (w : Signal c) {a : Slot c} (ha : soleSlot w a) :
    w.val.toNat < (Wire.gate a.val.1 : Wire n c.size).toNat := by
  have h := c.isOrdered_topology a.val.1 a.val.2
  change ((c.program.lines a.val.1).wires a.val.2).toNat < _ at h
  rw [show (c.program.lines a.val.1).wires a.val.2 = w.val from
    congrArg Subtype.val ((ha (.inl a)).2 rfl)] at h
  exact h

private theorem soleSlot_measure_lt (w : Signal c) {a : Slot c} (ha : soleSlot w a) :
    n + c.size - (Wire.gate a.val.1 : Wire n c.size).toNat <
      n + c.size - w.val.toNat := by
  have h := soleSlot_rank_lt w ha
  have hbound := (Wire.gate a.val.1 : Wire n c.size).toNat_lt
  lia

open Classical in
/-- Follow a wire so long as its only reader is a gate. -/
private noncomputable def firstBranch (w : Signal c) : Signal c :=
  if h : ∃ a, soleSlot w a then
    firstBranch ⟨.gate h.choose.val.1, h.choose.property⟩
  else w
termination_by n + c.size - w.val.toNat
decreasing_by exact soleSlot_measure_lt w h.choose_spec

private theorem firstBranch_of_soleSlot (w : Signal c) {a : Slot c} (ha : soleSlot w a) :
    firstBranch w = firstBranch (⟨.gate a.val.1, a.property⟩ : Signal c) := by
  rw [firstBranch]
  have h : ∃ a, soleSlot w a := ⟨a, ha⟩
  rw [dite_eq_left h]
  have eq : h.choose = a := Sum.inl.inj ((ha (.inl h.choose)).1
    ((h.choose_spec (.inl h.choose)).2 rfl))
  subst a
  rfl

private theorem firstBranch_of_not_soleSlot (w : Signal c) (h : ¬ ∃ a, soleSlot w a) :
    firstBranch w = w := by
  rw [firstBranch, dite_eq_right h]

private theorem firstBranch_terminal (w : Signal c) :
    ¬ ∃ a, soleSlot (firstBranch w) a := by
  refine (measure (fun w : Signal c => n + c.size - w.val.toNat)).wf.induction
    (C := fun w => ¬ ∃ a, soleSlot (firstBranch w) a) w ?_
  intro w ih
  by_cases h : ∃ a, soleSlot w a
  · obtain ⟨a, ha⟩ := h
    rw [firstBranch_of_soleSlot w ha]
    exact ih _ (soleSlot_measure_lt w ha)
  · rwa [firstBranch_of_not_soleSlot w h]

private def outputSignal (o : Fin 2) : Signal c := consumed (.inr o)

private theorem output_terminal (o : Fin 2) : ¬ ∃ a, soleSlot (outputSignal (c := c) o) a := by
  rintro ⟨a, ha⟩
  have he := (ha (.inr o)).1 rfl
  cases he

private theorem firstBranch_of_output (o : Fin 2) :
    firstBranch (outputSignal (c := c) o) = outputSignal o :=
  firstBranch_of_not_soleSlot _ (output_terminal o)

private theorem firstBranch_of_arg {g : Fin c.size} (hg : Reach c (.gate g))
    (a : Fin (σ.Arity (c.program.lines g).op)) :
    let v : Signal c := ⟨.gate g, hg⟩
    let w := consumed (.inl ⟨⟨g, a⟩, hg⟩)
    w = firstBranch w ∨ firstBranch w = firstBranch v := by
  dsimp only
  let t : Slot c := ⟨⟨g, a⟩, hg⟩
  let w := consumed (.inl t)
  by_cases h : ∃ s, soleSlot w s
  · obtain ⟨s, hs⟩ := h
    have eq : t = s := Sum.inl.inj ((hs (.inl t)).1 rfl)
    subst s
    exact Or.inr (firstBranch_of_soleSlot w hs)
  · exact Or.inl (firstBranch_of_not_soleSlot w h).symm

/-- A change confined to one branch group is invisible at any other branch up to that group’s
first shared wire. If the bit at the shared wire agrees, the change is invisible downstream too. -/
private theorem trace_eq_outside_branch {U : Type} (I : Interpretation σ U)
    (x y : Fin n → U) (z : Signal c) (k : ℕ)
    (inputs : ∀ i (hi : Reach c (.input i)), firstBranch ⟨.input i, hi⟩ ≠ z → x i = y i)
    (shared : z.val.toNat ≤ k → c.program.trace I x z.val = c.program.trace I y z.val)
    (w : Wire n c.size) (hw : Reach c w) (hwk : w.toNat ≤ k)
    (eligible : firstBranch ⟨w, hw⟩ = z → w = z.val) :
    c.program.trace I x w = c.program.trace I y w := by
  induction w using c.program.wire_induction with
  | input i =>
    by_cases he : Wire.input i = z.val
    · simpa only [he] using shared (he ▸ hwk)
    · simp only [Program.trace_input]
      exact inputs i hw (he ∘ eligible)
  | gate g ih =>
    by_cases he : Wire.gate g = z.val
    · simpa only [he] using shared (he ▸ hwk)
    · rw [Program.trace_gate, Program.trace_gate]
      congr 1
      funext a
      refine ih a (.arg a hw) ((c.isOrdered_topology g a).le.trans hwk) fun ha => ?_
      rcases firstBranch_of_arg hw a with h | h
      · exact congrArg Subtype.val (h.trans ha)
      · exact False.elim (he (eligible (h.symm.trans ha)))

private theorem eval_eq_of_branch {U : Type} (I : Interpretation σ U)
    (x y : Fin n → U) (z : Signal c)
    (inputs : ∀ i (hi : Reach c (.input i)), firstBranch ⟨.input i, hi⟩ ≠ z → x i = y i)
    (shared : c.program.trace I x z.val = c.program.trace I y z.val) :
    c.eval I x = c.eval I y := by
  funext o
  change c.program.trace I x (c.outputs o) = c.program.trace I y (c.outputs o)
  refine trace_eq_outside_branch I x y z (n + c.size) inputs (fun _ => shared)
    _ (.output o) (c.outputs o).toNat_lt.le fun he => ?_
  exact congrArg Subtype.val ((firstBranch_of_output o).symm.trans he)

private theorem trace_eq_of_later_branch {U : Type} (I : Interpretation σ U)
    (x y : Fin n → U) (z v : Signal c)
    (inputs : ∀ i (hi : Reach c (.input i)), firstBranch ⟨.input i, hi⟩ ≠ z → x i = y i)
    (later : v.val.toNat < z.val.toNat)
    (terminal : ¬ ∃ a, soleSlot v a) :
    c.program.trace I x v.val = c.program.trace I y v.val := by
  refine trace_eq_outside_branch I x y z v.val.toNat inputs
    (fun h => False.elim (not_le_of_gt later h)) v.val v.property le_rfl fun h => ?_
  exact congrArg Subtype.val ((firstBranch_of_not_soleSlot v terminal).symm.trans h)

private theorem reachableInput_of_mem_support {m : ℕ} (d : Circuit σ n m) {i : Fin n}
    (w : Wire n d.size) (hw : Reach d w) (hi : i ∈ d.program.wireSupport w) :
    Reach d (.input i) := by
  induction w using d.program.wire_induction with
  | input j =>
    rw [Program.wireSupport_input, Finset.mem_singleton] at hi
    rwa [hi]
  | gate g ih =>
    change i ∈ d.program.trace (supportInterpretation σ n) (fun j => {j}) (.gate g) at hi
    rw [Program.trace_gate] at hi
    obtain ⟨a, ha⟩ := Finset.mem_biUnion.mp hi
    exact ih a (.arg a hw) ha.2

private def mainOutput (c : Circuit σ n 2) : Circuit σ n 1 :=
  c.comapOutputs (fun _ => 0)

private theorem mainReach_to_reach {w : Wire n c.size} (h : Reach (mainOutput c) w) :
    Reach c w :=
  @Reach.rec _ _ _ (mainOutput c) (fun w _ => Reach c w)
    (fun _ => Reach.output (c := c) 0) (fun a _ ih => Reach.arg (c := c) a ih) _ h

private theorem mainReach_consumer (w : Signal c) (h : Reach (mainOutput c) w.val) :
    w = outputSignal 0 ∨ ∃ a : Slot c, consumed (.inl a) = w ∧
      Reach (mainOutput c) (.gate a.val.1) := by
  have aux := @Reach.casesOn _ _ _ (mainOutput c) (fun v _ =>
    v = c.outputs 0 ∨ ∃ a : Slot c, (consumed (.inl a)).val = v ∧
      Reach (mainOutput c) (.gate a.val.1)) _ h
    (fun _ => Or.inl rfl) (fun {g} a hg => Or.inr ⟨⟨⟨g, a⟩, mainReach_to_reach hg⟩, rfl, hg⟩)
  rcases aux with he | ⟨a, ha, hg⟩
  · exact Or.inl (Subtype.ext he)
  · exact Or.inr ⟨a, Subtype.ext ha, hg⟩

private theorem firstBranch_main (w : Signal c) (hw : Reach (mainOutput c) w.val) :
    Reach (mainOutput c) (firstBranch w).val := by
  refine (measure (fun w : Signal c => n + c.size - w.val.toNat)).wf.induction
    (C := fun w => Reach (mainOutput c) w.val → Reach (mainOutput c) (firstBranch w).val)
    w ?_ hw
  intro w ih hw
  by_cases h : ∃ a, soleSlot w a
  · obtain ⟨a, ha⟩ := h
    rw [firstBranch_of_soleSlot w ha]
    refine ih _ (soleSlot_measure_lt w ha) ?_
    rcases mainReach_consumer w hw with he | ⟨t, ht, hg⟩
    · rw [he] at ha
      exact False.elim (output_terminal 0 ⟨a, ha⟩)
    · have he : t = a := Sum.inl.inj ((ha (.inl t)).1 ht)
      subst a
      exact hg
  · rwa [firstBranch_of_not_soleSlot w h]

private abbrev Branch (c : Circuit σ n 2) := {w : Signal c // 2 ≤ fanout c w}

private theorem firstBranch_is_branch_or_output (w : Signal c)
    (hw : Reach (mainOutput c) w.val) :
    2 ≤ fanout c (firstBranch w) ∨ firstBranch w = outputSignal 0 := by
  let z := firstBranch w
  by_cases hz : 2 ≤ fanout c z
  · exact Or.inl hz
  · have hc : fanout c z = 1 := by
      have hp := fanout_pos z
      lia
    have hsub := (Nat.card_eq_one_iff_unique.mp hc).1
    rcases mainReach_consumer z (firstBranch_main w hw) with he | ⟨t, ht, hg⟩
    · exact Or.inr he
    · exfalso
      refine firstBranch_terminal w ⟨t, fun u => ⟨fun hu => ?_, fun h => h ▸ ht⟩⟩
      exact congrArg Subtype.val (hsub.elim ⟨u, hu⟩ ⟨.inl t, ht⟩)

private theorem card_branch_bound (hfan : c.FanInAtMost 2)
    (hreach : ∀ i, Reach c (.input i)) :
    n + Nat.card (Branch c) ≤ c.size + 2 := by
  let Gate := {g : Fin c.size // Reach c (.gate g)}
  have hsignal : n + Nat.card Gate ≤ Nat.card (Signal c) := by
    let embed (w : Fin n ⊕ Gate) : Signal c := match w with
      | .inl i => ⟨.input i, hreach i⟩
      | .inr g => ⟨.gate g.val, g.property⟩
    have hex : Function.Injective embed := by
      rintro (i | g) (j | h) he
      · exact congrArg Sum.inl (Wire.input.inj (congrArg Subtype.val he))
      · cases (show Wire.input i = Wire.gate h.val from congrArg Subtype.val he)
      · cases (show Wire.gate g.val = Wire.input j from congrArg Subtype.val he)
      · exact congrArg Sum.inr (Subtype.ext (Wire.gate.inj (congrArg Subtype.val he)))
    simpa only [Nat.card_sum, Nat.card_fin] using Nat.card_le_card_of_injective embed hex
  have hjunction : Nat.card (Signal c) + Nat.card (Branch c) ≤ Nat.card (Consumer c) := by
    rw [← Nat.card_sum, ← Nat.card_congr (junctionEquiv c)]
    refine Nat.card_le_card_of_injective (fun w : Signal c ⊕ Branch c => match w with
      | .inl z => (⟨z, ⟨0, fanout_pos z⟩⟩ : Junction c)
      | .inr z => ⟨z.val, ⟨1, z.property⟩⟩) ?_
    rintro (u | u) (v | v) he
    · exact congrArg Sum.inl (congrArg Sigma.fst he)
    · have he' := congrArg (fun w : Junction c => w.2.val) he
      exact (Nat.zero_ne_one he').elim
    · have he' := congrArg (fun w : Junction c => w.2.val) he
      exact (Nat.one_ne_zero he').elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg Sigma.fst he))
  have hslot : Nat.card (Slot c) ≤ Nat.card Gate * 2 := by
    have hfan := Program.fanInAtMost_iff.mp hfan
    let embed (a : Slot c) : Gate × Fin 2 :=
      (⟨a.val.1, a.property⟩, Fin.castLE (hfan a.val.1) a.val.2)
    have hex : Function.Injective embed := by
      rintro ⟨⟨g, a⟩, hg⟩ ⟨⟨g', a'⟩, hg'⟩ he
      obtain rfl : g = g' := congrArg (fun x : Gate × Fin 2 => x.1.val) he
      obtain rfl : a = a' := Fin.ext (congrArg (fun x : Gate × Fin 2 => x.2.val) he)
      rfl
    simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_injective embed hex
  have hgate : Nat.card Gate ≤ c.size := (Finite.card_subtype_le _).trans_eq (Nat.card_fin _)
  rw [show Nat.card (Consumer c) = Nat.card (Slot c) + 2 by
    rw [Nat.card_sum, Nat.card_fin]] at hjunction
  lia

end Sharing
end Cslib.Circuits.Boolean

namespace Cslib.Circuits.Boolean

private theorem sideColor_adjacent {n : ℕ} (j : Fin n) :
    sideColor j.castSucc ≠ sideColor j.succ := by
  simp only [sideColor, Fin.val_castSucc, Fin.val_succ, ne_eq, decide_eq_decide]
  lia

/-- Charge each adjacent pair to its lower label. At most one edge can enter and one can
leave a label: any other charged edge would put a higher, opposite-coloured label between two
of its occurrences. The maximum label receives no charge. -/
private theorem alternatingLabel_card {n : ℕ} (label : Fin (n + 1) → ℕ)
    (color : ∀ i j, label i = label j → sideColor i = sideColor j)
    (between : ∀ i j k, i < j → j < k → label i = label k → sideColor i ≠ sideColor j →
      label j < label i) :
    n + 2 ≤ 2 * (Finset.univ.image label).card := by
  classical
  let labels := Finset.univ.image label
  have mem (i : Fin (n + 1)) : label i ∈ labels := Finset.mem_image_of_mem _ (by simp)
  have hne : labels.Nonempty := ⟨label 0, mem 0⟩
  let top := labels.max' hne
  let charge (j : Fin n) : ℕ × Bool :=
    (min (label j.castSucc) (label j.succ), decide (label j.castSucc < label j.succ))
  have adj (j : Fin n) : label j.castSucc ≠ label j.succ :=
    fun h => sideColor_adjacent j (color _ _ h)
  have charge_left {j : Fin n} (h : label j.castSucc < label j.succ) :
      charge j = (label j.castSucc, true) := by
    simp [charge, h, min_eq_left h.le]
  have charge_right {j : Fin n} (h : label j.succ < label j.castSucc) :
      charge j = (label j.succ, false) := by
    simp [charge, not_lt_of_ge h.le, min_eq_right h.le]
  have inj : Function.Injective charge := by
    intro a b h
    wlog hab : a ≤ b generalizing a b
    · exact (this h.symm (le_of_not_ge hab)).symm
    by_contra hne
    have hab : a < b := lt_of_le_of_ne hab hne
    have hgap : a.succ ≤ b.castSucc := hab
    rcases (adj a).lt_or_gt with ha | ha <;> rcases (adj b).lt_or_gt with hb | hb
    · have eq : label a.castSucc = label b.castSucc :=
        congrArg Prod.fst ((charge_left ha).symm.trans (h.trans (charge_left hb)))
      have hmid : a.succ < b.castSucc := by
        refine lt_of_le_of_ne hgap fun he => ?_
        exact (adj a) (eq.trans (congrArg label he).symm)
      exact (not_lt_of_ge ha.le)
        (between _ _ _ (by simp) hmid eq (sideColor_adjacent a))
    · rw [charge_left ha, charge_right hb] at h
      exact Bool.noConfusion (congrArg Prod.snd h)
    · rw [charge_right ha, charge_left hb] at h
      exact Bool.noConfusion (congrArg Prod.snd h)
    · have eq : label a.succ = label b.succ :=
        congrArg Prod.fst ((charge_right ha).symm.trans (h.trans (charge_right hb)))
      have hmid : a.succ < b.castSucc := by
        refine lt_of_le_of_ne hgap fun he => ?_
        exact (adj b) ((congrArg label he).symm.trans eq)
      have hc : sideColor a.succ ≠ sideColor b.castSucc := by
        rw [color _ _ eq]
        exact (sideColor_adjacent b).symm
      exact (not_lt_of_ge (eq.le.trans hb.le))
        (between _ _ _ hmid (by simp) eq hc)
  have range : ∀ j, charge j ∈ (labels.erase top) ×ˢ (Finset.univ : Finset Bool) := by
    intro j
    rw [Finset.mem_product]
    refine ⟨?_, Finset.mem_univ _⟩
    rw [Finset.mem_erase]
    rcases (adj j).lt_or_gt with h | h
    · rw [charge_left h]
      exact ⟨ne_of_lt (h.trans_le (Finset.le_max' _ _ (mem j.succ))), mem j.castSucc⟩
    · rw [charge_right h]
      exact ⟨ne_of_lt (h.trans_le (Finset.le_max' _ _ (mem j.castSucc))), mem j.succ⟩
  have bound : n ≤ ((labels.erase top) ×ˢ (Finset.univ : Finset Bool)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card_of_injOn (s := Finset.univ) charge (fun j _ => range j) inj.injOn
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at bound
  have hcard : (labels.erase top).card + 1 = labels.card :=
    Finset.card_erase_add_one (Finset.max'_mem labels hne)
  change n + 2 ≤ 2 * labels.card
  calc
    _ ≤ (labels.erase top).card * 2 + 2 := Nat.add_le_add_right bound 2
    _ = _ := by
      rw [← hcard]
      lia

end Cslib.Circuits.Boolean

namespace Cslib.Circuits.Boolean

open Cslib.Circuits.Frontier.Compiler Sharing

/-- Computing both an `m`-stage carry chain and its carry-in-zero cofactor needs at least
`3 * m - 1` gates of fan-in at most two. This adapts OpenGoat Note 3, Section 4,
for native circuits and arbitrary Boolean gate interpretations. -/
theorem carryChainAndZero_le_size {σ : Signature} {I : Interpretation σ Bool} {m : ℕ}
    (c : Circuit σ (2 * m + 1) 2) (hfan : c.FanInAtMost 2)
    (hc : c.Computes I (carryChainAndZero m)) : 3 * m - 1 ≤ c.size := by
  classical
  by_cases hm : m = 0
  · simp [hm]
  have hreach (i : Fin (2 * m + 1)) : Reach (mainOutput c) (.input i) := by
    apply reachableInput_of_mem_support (mainOutput c) ((mainOutput c).outputs 0) (.output 0)
    refine (essentialAt_carryChain m i).mem_support ?_
    intro x y hxy
    have h := c.program.trace_congr I x y (c.outputs 0) hxy
    change c.eval I x 0 = c.eval I y 0 at h
    rw [hc x, hc y] at h
    exact h
  let root (i : Fin (2 * m)) : Signal c :=
    firstBranch ⟨.input (switchIndex i), mainReach_to_reach (hreach _)⟩
  let mask (s : Finset (Fin (2 * m))) (i : Fin (2 * m)) : Bool := decide (i ∈ s)
  let input (s : Finset (Fin (2 * m))) := inputOfFlips m true (mask s)
  let value (s : Finset (Fin (2 * m))) (z : Signal c) := c.program.trace I (input s) z.val
  have agrees {s t : Finset (Fin (2 * m))} {z : Signal c}
      (h : ∀ j, root j ≠ z → (j ∈ s ↔ j ∈ t)) :
      ∀ i (hi : Reach c (.input i)), firstBranch ⟨.input i, hi⟩ ≠ z → input s i = input t i := by
    intro i hi hi'
    by_contra hne
    obtain ⟨j, rfl, hj⟩ := inputOfFlips_differences true (mask s) (mask t) hne
    exact hj (by
      simpa only [mask, decide_eq_decide] using h j hi')
  have empty : c.eval I (input ∅) = ![true, false] := by
    rw [hc]
    rw [show input ∅ = inputOfFlips m true (fun _ => false) by simp [input, mask],
      carryChainAndZero_inputOfFlips_empty]
  have last (s : Finset (Fin (2 * m))) {j : Fin (2 * m)} (hj : j ∈ s)
      (hmax : ∀ i ∈ s, i ≤ j) : c.eval I (input s) = ![sideColor j, sideColor j] := by
    rw [hc]
    have hj' : mask s j = true := decide_eq_true hj
    have hmax' (k : Fin (2 * m)) (hk : j < k) : mask s k = false :=
      decide_eq_false (fun hs => not_le_of_gt hk (hmax k hs))
    exact (carryChainAndZero_inputOfFlips_last true (mask s) j hj' hmax').trans (by
      funext i
      fin_cases i <;> rfl)
  have one (j : Fin (2 * m)) : c.eval I (input {j}) = ![sideColor j, sideColor j] :=
    last {j} (Finset.mem_singleton_self j) (by simp)
  have two {i j : Fin (2 * m)} (hij : i < j) :
      c.eval I (input {i, j}) = ![sideColor j, sideColor j] :=
    last {i, j} (by simp) (fun k hk => by
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hij.le
      · exact (Finset.mem_singleton.mp hk).le)
  have flip (j : Fin (2 * m)) : value {j} (root j) ≠ value ∅ (root j) := by
    intro he
    have hev := eval_eq_of_branch I (input {j}) (input ∅) (root j)
      (agrees fun k hk => by simp [show k ≠ j from fun e => hk (congrArg root e)]) he
    rw [one, empty] at hev
    have h0 := congrFun hev 0
    have h1 := congrFun hev 1
    exact Bool.noConfusion (h0.symm.trans h1)
  have sameValue {i j : Fin (2 * m)} (h : root i = root j) :
      value {i} (root i) = value {j} (root i) := by
    have hi := flip i
    have hj := flip j
    rw [← h] at hj
    exact (Bool.eq_not_of_ne hi).trans (Bool.eq_not_of_ne hj).symm
  have groupColor {i j : Fin (2 * m)} (h : root i = root j) : sideColor i = sideColor j := by
    have he := eval_eq_of_branch I (input {i}) (input {j}) (root i) (agrees fun k hk => by
      have hi : k ≠ i := fun e => hk (congrArg root e)
      have hj : k ≠ j := fun e => hk ((congrArg root e).trans h.symm)
      simp [hi, hj]) (sameValue h)
    rw [one, one] at he
    exact congrFun he 0
  have ordered {i j k : Fin (2 * m)} (hij : i < j) (hjk : j < k)
      (h : root i = root k) (hcolor : sideColor i ≠ sideColor j) :
      (root j).val.toNat < (root i).val.toNat := by
    by_contra hn
    have hne : root i ≠ root j := fun he => hcolor (groupColor he)
    have hlt : (root i).val.toNat < (root j).val.toNat := lt_of_le_of_ne (le_of_not_gt hn)
      fun e => hne (Subtype.ext (Wire.toNat_injective e))
    have hterminal := firstBranch_terminal (⟨.input (switchIndex i),
      mainReach_to_reach (hreach (switchIndex i))⟩ : Signal c)
    have remove {u : Fin (2 * m)} : value {u, j} (root i) = value {u} (root i) := by
      refine trace_eq_of_later_branch I (input {u, j}) (input {u}) (root j) (root i)
        (agrees fun k hk => ?_) hlt hterminal
      have hj : k ≠ j := fun e => hk (congrArg root e)
      simp [Finset.mem_insert, hj]
    have heValue : value {i, j} (root i) = value {k, j} (root i) :=
      remove.trans ((sameValue h).trans remove.symm)
    have he := eval_eq_of_branch I (input {i, j}) (input {k, j}) (root i) (agrees fun u hu => by
      have hi : u ≠ i := fun e => hu (congrArg root e)
      have hk : u ≠ k := fun e => hu ((congrArg root e).trans h.symm)
      simp [hi, hk]) heValue
    rw [two hij, Finset.pair_comm, two hjk] at he
    exact hcolor ((groupColor h).trans (congrFun he 0).symm)
  let n := 2 * m - 1
  have hn : n + 1 = 2 * m := by
    dsimp [n]
    lia
  let label (i : Fin (n + 1)) := (root (Fin.cast hn i)).val.toNat
  have recover {i j : Fin (n + 1)} (he : label i = label j) :
      root (Fin.cast hn i) = root (Fin.cast hn j) := Subtype.ext (Wire.toNat_injective he)
  have hlabels := alternatingLabel_card label
    (fun i j h => groupColor (recover h))
    (fun i j k hij hjk h hcolor => ordered hij hjk (recover h) hcolor)
  let _ : Fintype (Branch c) := Fintype.ofFinite _
  let branches := Finset.univ.image fun b : Branch c => b.val.val.toNat
  have hsub :
      (Finset.univ.image label) ⊆ insert (outputSignal (c := c) 0).val.toNat branches := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    let w : Signal c := ⟨.input (switchIndex (Fin.cast hn i)),
      mainReach_to_reach (hreach _)⟩
    rcases firstBranch_is_branch_or_output w (hreach _) with hb | ho
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ
        (⟨firstBranch w, hb⟩ : Branch c)))
    · exact Finset.mem_insert.mpr (Or.inl (congrArg (fun v : Signal c => v.val.toNat) ho))
  have hcard : (Finset.univ.image label).card ≤ Nat.card (Branch c) + 1 := by
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ branches.card + 1 := Finset.card_insert_le _ _
      _ ≤ _ := Nat.add_le_add_right (by
        simpa only [branches, Finset.card_univ, Nat.card_eq_fintype_card] using
          (Finset.card_image_le (s := (Finset.univ : Finset (Branch c)))
            (f := fun b : Branch c => b.val.val.toNat))) 1
  have hbound := card_branch_bound hfan fun i => mainReach_to_reach (hreach i)
  lia

/-- The least size of a circuit in the monotone basis jointly computing the carry chain
and its zero cofactor is `3 * m - 1` for every positive chain length. -/
theorem ecomplexity_carryChainAndZero (m : ℕ) (hm : 0 < m) :
    ecomplexity Monotone.interpretation (carryChainAndZero m) = ↑(3 * m - 1 : ℕ) := by
  refine le_antisymm ?_ (le_ecomplexity_iff.mpr fun c hc => ?_)
  · obtain ⟨c, hc, hsize, -⟩ := exists_circuit_carryChainAndZero m hm
    simpa only [hsize] using ecomplexity_le_of_computes c hc
  · exact_mod_cast carryChainAndZero_le_size c
      (c.fanInAtMost_of_arity_le Monotone.arity_le_two) hc

end Cslib.Circuits.Boolean
