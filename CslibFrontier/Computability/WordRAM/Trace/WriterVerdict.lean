/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.WriterCommandMemory
public import CslibFrontier.Computability.WordRAM.Trace.WriterProgram
public import CslibFrontier.Computability.WordRAM.Trace.ObservedStream
import CslibFrontier.Computability.WordRAM.Trace.StreamTapeBounds
import CslibFrontier.Computability.WordRAM.Trace.StreamTapeVerdict
import Mathlib.Tactic.FinCases

/-!
# The native writer verdict on a public execution

The program starts at PC zero with the observed command wires installed.
The value it returns is the success bit of the list decoder, including when
the command stream is malformed.

## Main results

* `writer_initial_fit` bounds all forty initial registers from the tape layout.
* `native_writer_verdict` runs the compiled writer through its final halt.
* `native_writer_halted` identifies all written bits on successful decoding.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean Jobs Jobs.Writer BinaryChoice PublicControl RowAdjacency
open OutputBuses PublicBuses PublicWiring PublicClock EventOutput Probe

/-- The fixed assembly enters at PC zero with the three structured register banks initialized. -/
abbrev writerInitial (r w n t : ℕ) : Registers 40 :=
  ⟨0, (StreamPipeline.initial w n (commandSource r w t 0) (outputWidth w)
    (writerInput r w t) (writerBase r w t) t (fun _ => 0)).regs⟩

/-- Space for both the writer tape and the final bit reads at the same base. -/
abbrev WriterFits (r w n t : ℕ) : Prop :=
  Fits w (writerBase r w t + max ((t + 2) * (n / 8) + 1) (StreamPipeline.bitCount w n t))

private theorem sqrt_fits {r w n t : ℕ} (hn : 4096 ≤ n) (h : WriterFits r w n t) :
    Fits w n.sqrt := h.of_le (by
  have := maxRecord_half n hn
  have : n / 8 ≤ (t + 2) * (n / 8) := Nat.le_mul_of_pos_left _ (by omega)
  omega)

private theorem event_width_fit (w n : ℕ) (hn : 4096 ≤ n) (hwidth : Fits w n.sqrt) :
    Fits w (outputWidth w) := by
  have hw : 6 < w :=
    (Nat.pow_lt_pow_iff_right (by decide)).mp ((Nat.le_sqrt.mpr hn).trans_lt hwidth)
  have hp : 2 ^ (w - 2) * 2 ^ 2 = 2 ^ w := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hsmall : w - 2 < 2 ^ (w - 2) := Nat.lt_two_pow_self
  change ((w + 1) + w) + 1 + 3 < 2 ^ w
  omega

/-- Every initial register of the actual native writer fits the chosen word width. -/
theorem writer_initial_fit {r w n t : ℕ} (hn : 4096 ≤ n)
    (h : WriterFits r w n t) : ∀ i, Fits w ((writerInitial r w n t).regs i) := by
  have hwidth := sqrt_fits hn h
  have hb := h.of_le (Nat.le_add_right (writerBase r w t) _)
  have hc : n / 8 ≤ (t + 2) * (n / 8) := Nat.le_mul_of_pos_left _ (by omega)
  have hchunk : Fits w (writerBase r w t + n / 8) := h.of_le
    (Nat.add_le_add_left (hc.trans ((Nat.le_add_right ..).trans (le_max_left ..))) _)
  have hreserve : Fits w (StreamPipeline.bitCount w n t) := h.of_le
    ((le_max_right ..).trans (Nat.le_add_left ..))
  have hout : Fits w (outputWidth w) := event_width_fit w n hn hwidth
  have hsource : Fits w (commandSource r w t 0) := hb.of_le (by
    unfold writerBase writerInput
    omega)
  have hin : Fits w (writerInput r w t) := hb.of_le (Nat.le_add_right ..)
  have ht : Fits w t := hb.of_le (by unfold writerBase; omega)
  have hsize := maxRecord_half n hn
  have hconst : Fits w 3 := hwidth.of_le (Nat.le_sqrt.mpr (by omega))
  have hzero : Fits w 0 := hconst.of_le (by decide)
  have hone : Fits w 1 := hconst.of_le (by decide)
  have htwo : Fits w 2 := hconst.of_le (by decide)
  have hcap : Fits w (n / 8) := hchunk.of_le (Nat.le_add_left ..)
  have hlength : Fits w (1 + headerWidth n + n.sqrt) := hcap.of_le (by omega)
  have hheader : Fits w (headerWidth n) := hcap.of_le (by omega)
  intro i
  simp only [StreamPipeline.initial, Data.banks, SlotInstaller.initial, initialTape,
    initialWriter, FinalRead.initial]
  fin_cases i <;> assumption

/-- Run the native writer from the observed command bits. Its halt value is one
exactly when decoding the commands succeeds. -/
theorem native_writer_verdict (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) (z : JobPath r)
    (hz : observed emit addr sel cmp family alu w p t s advice xs y = some z)
    (dst : Fin 23) (hn : 4096 ≤ n) (h : WriterFits r w n t) :
    let bits := physicalOutputs emit addr sel cmp family alu w p t s advice xs y
    let commands := bits ∘ writerSourceIndex r w t
    let bound : Fits w (writerBase r w t) := h.of_le (Nat.le_add_right _ _)
    let hb : writerInput r w t ≤ 2 ^ (w + 1) :=
      (Nat.le_add_right _ _).trans (bound.mono (Nat.le_succ w)).le
    let mem := writerMemory r w t hb commands
    ∃ result : Data 40,
      runRand w (erase (writerInstructions dst)) (writerTicks w n t)
        (.running ((writerInitial r w n t).attach mem)) =
        pure (.halted (Jobs.decode n.sqrt z.commands).isSome.toNat result) := by
  intro bits commands bound hb mem
  let input := writerInput r w t
  let base := writerBase r w t
  obtain ⟨tape, htape, hlit, _⟩ := install_writerMemory emit addr sel cmp family alu w t
    p s advice xs y bound
  let slots := physicalSlots emit addr sel cmp family alu w p t s advice xs y
  have hlen : slots.length = t :=
    physicalSlots_length emit addr sel cmp family alu w p t s advice xs y
  have hstream := initialTape_verdict n base input slots tape.mem
    (by rw [hlen]; exact le_rfl) (by simpa only [hlen] using hlit)
  rw [hlen, ← observed_commands_of_slots emit addr sel cmp family alu w p t s advice xs y z hz]
    at hstream
  let written := tapeData t (initialTape n base input t tape.mem)
  have hwrite := writeTapeCode_initialized w n base input t tape.mem dst hn (le_refl _)
    (by rw [Nat.add_assoc]; exact h.of_le (Nat.add_le_add_left (le_max_left ..) _))
  obtain ⟨result, hrun, hv, _⟩ := StreamPipeline.exec_of_phases w n
    (commandSource r w t 0) (outputWidth w) input base t mem dst tape
    (written.set dst (tapeVerdict written)) htape hwrite
    (fun _ => h.of_le (Nat.add_le_add_left (le_max_right ..) _))
  refine ⟨result, ?_⟩
  rw [← hstream]
  rw [Data.set_regs, Function.update_self] at hv
  rw [← hv]
  simpa only [writerInitial, Registers.attach, StreamPipeline.initial, Data.banks,
    SlotInstaller.initial, initialTape, initialWriter, FinalRead.initial, Nat.zero_add] using
    run_writer dst (sqrt_fits hn h) hrun

/-- When decoding succeeds the same program returns one and its output cells
hold all bits of the reserved stream. No assumption on the original halt is needed. -/
theorem native_writer_halted (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) (z : JobPath r)
    (hz : observed emit addr sel cmp family alu w p t s advice xs y = some z)
    (dst : Fin 23) (js : List (List Bool)) (hn : 4096 ≤ n) (h : WriterFits r w n t)
    (ha : Jobs.decode n.sqrt z.commands = some js) :
    let bits := physicalOutputs emit addr sel cmp family alu w p t s advice xs y
    let commands := bits ∘ writerSourceIndex r w t
    let bound : Fits w (writerBase r w t) := h.of_le (Nat.le_add_right _ _)
    let hb : writerInput r w t ≤ 2 ^ (w + 1) :=
      (Nat.le_add_right _ _).trans (bound.mono (Nat.le_succ w)).le
    let mem := writerMemory r w t hb commands
    ∃ result : Data 40,
      runRand w (erase (writerInstructions dst)) (writerTicks w n t)
        (.running ((writerInitial r w n t).attach mem)) =
        pure (.halted 1 result) ∧
      ∀ i : Fin (StreamPipeline.bitCount w n t),
        result.mem (writerBase r w t + i.val) = (writer w n t js i).toNat := by
  intro bits commands bound hb mem
  obtain ⟨result, hr, hv, hout⟩ :=
    observed_pipeline emit addr sel cmp family alu w p t s advice xs y z hz n 0
      (writerInput r w t) (writerBase r w t) mem dst js hn le_rfl le_rfl h
      (fun i j => by rw [Nat.zero_add]; exact writerMemory_command hb bits i j)
      (fun a h => writerMemory_zero_at hb commands a ((Nat.le_add_right _ _).trans h)) ha
  refine ⟨result, ?_, fun i => (hout i).1⟩
  rw [← hv]
  simpa only [writerInitial, Registers.attach, StreamPipeline.initial, Data.banks,
    SlotInstaller.initial, initialTape, initialWriter, FinalRead.initial, Nat.zero_add] using
    run_writer_of_lt (n := n) (t := t) dst hr (Nat.lt_succ_self _)

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
