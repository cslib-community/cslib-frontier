/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.StreamReadback
public import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
import Mathlib.Data.Nat.Bitwise

/-!
# Fixed read slots in a public memory trace

A single memory checker consumes the chronological probes of the original run and
the final reads of its reserved output cells. The appended read values are individual
Boolean wires, which can be connected directly to the private processor inputs.

## Main results

* `eval_augmentedReadCheck_of_replay` identifies the memory tested by the final read slots.
* `size_augmentedReadCheck` gives the exact overhead over the longer trace checker.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  wiring the smaller clock][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open Circuits Circuits.Boolean Probe BitString

/-- One probe row reads a fixed address and takes its low bit from the appended claims. -/
@[expose] def readRowPins {a w u n : ℕ} (addr : Fin n → Fin (2 ^ a)) (i : Fin n) :
    Fin ((a + (w + 1)) + 1) → Fin (u * ((a + (w + 1)) + 1) + n) ⊕ Bool :=
  Fin.cons (.inr false) (Fin.append (fun j => .inr (highBits a (addr i) j))
    (fun j => if j = Fin.last w then .inl (Fin.natAdd _ i) else .inr false))

/-- Keep the chronological rows and append one read row per fixed address. -/
@[expose] def readTracePins {a w u n : ℕ} (addr : Fin n → Fin (2 ^ a)) :
    Fin ((u + n) * ((a + (w + 1)) + 1)) → Fin (u * ((a + (w + 1)) + 1) + n) ⊕ Bool :=
  BitString.blocksEquiv.symm
    (Fin.append (fun i j => .inl (Fin.castAdd n (finProdFinEquiv (i, j))))
      (readRowPins addr))

/-- Keep the writer's chronological probes, append one read at each reserved address,
and test the entire sequence from the same fixed advice memory. The last inputs
claim the individual bits delivered to the private processors. -/
@[expose] def augmentedReadCheck (a w u n : ℕ) (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1))))
    (addr : Fin n → Fin (2 ^ a)) : Circuit signature (u * ((a + (w + 1)) + 1) + n) 1 :=
  (adviceTraceCheck a (w + 1) (u + n) advice).comp
    (substituteCircuit (readTracePins addr))

private theorem readHigh_eq_bit {w : ℕ} (b : Bool) :
    (readHigh (fun j : Fin (w + 1) => if j = Fin.last w then b else false) : ℕ) = b.toNat := by
  have h : b.toNat < 2 ^ (w + 1) := by
    cases b
    · exact Nat.two_pow_pos (w + 1)
    · change 1 < 2 ^ (w + 1)
      rw [pow_succ]
      have hw := Nat.two_pow_pos w
      omega
  let v : Fin (2 ^ (w + 1)) := ⟨b.toNat, h⟩
  have hv : (fun j : Fin (w + 1) => if j = Fin.last w then b else false) = highBits _ v := by
    funext j
    change (if j = Fin.last w then b else false) = highBits _ b.toNat j
    rw [highBits_apply_testBit h]
    by_cases hj : j = Fin.last w
    · subst j
      cases b <;> simp [Bool.toNat, Fin.rev]
    · cases b
      · simp [hj, Bool.toNat]
      · rw [ite_eq_right hj, eq_comm, Bool.eq_false_iff]
        change ¬Nat.testBit 1 (j.rev : ℕ) = true
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
        simp only [Fin.ext_iff, Fin.val_last] at hj
        simp only [Fin.rev]
        omega
  rw [hv, readHigh_highBits]

private theorem readRow_value {a w u n : ℕ} (addr : Fin n → Fin (2 ^ a))
    (i : Fin n) (x : BitString (u * ((a + (w + 1)) + 1) + n)) :
    Probe.readProbe a (w + 1) (substitute (readRowPins addr i) x) =
      .read (addr i) (x (Fin.natAdd _ i)).toNat := by
  have ha : (readHigh (highBits a (addr i)) : ℕ) = addr i :=
    congrArg Fin.val (readHigh_highBits (addr i))
  have hb : (fun j => Sum.elim x id
      (if j = Fin.last w then .inl (Fin.natAdd _ i) else .inr false)) =
      fun j => if j = Fin.last w then x (Fin.natAdd _ i) else false := by
    funext j
    split <;> rfl
  simp only [Probe.readProbe, substitute, readRowPins, Fin.cons_zero, Fin.cons_succ,
    Fin.append_left, Fin.append_right, Sum.elim_inr, id_eq, Bool.false_eq_true, ↓reduceIte, ha]
  rw [hb, readHigh_eq_bit]

private theorem readTrace_probes {a w u n : ℕ} (base : ℕ) (hfit : base + n ≤ 2 ^ a)
    (xs : BitString (u * ((a + (w + 1)) + 1))) (ys : BitString n) :
    let addr (i : Fin n) : Fin (2 ^ a) := ⟨base + i, by have := i.isLt; omega⟩
    List.ofFn (Probe.readProbe a (w + 1) ∘ BitString.block
        (substitute (readTracePins addr) (Fin.append xs ys))) =
      List.ofFn (Probe.readProbe a (w + 1) ∘ BitString.block xs) ++ streamReads base ys := by
  intro addr
  rw [streamReads, ← List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.append_left]
    apply congrArg (Probe.readProbe a (w + 1))
    funext k
    simp only [BitString.block, substitute, readTracePins, BitString.blocksEquiv_symm_apply,
      Equiv.symm_apply_apply, Fin.append_left, Sum.elim_inl]
  · rw [Function.comp_apply, Fin.append_right]
    have hrow :
        BitString.block (substitute (readTracePins addr) (Fin.append xs ys)) (Fin.natAdd u j) =
          substitute (readRowPins (u := u) (w := w) addr j) (Fin.append xs ys) := by
      funext k
      simp only [BitString.block, substitute, readTracePins, BitString.blocksEquiv_symm_apply,
        Equiv.symm_apply_apply, Fin.append_right]
    rw [hrow, readRow_value, Fin.append_right]

/-- With no address wraparound, acceptance means that replay succeeds and each final read
agrees with the resulting memory. -/
theorem eval_augmentedReadCheck_of_replay {a w u n base : ℕ}
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (hfit : base + n ≤ 2 ^ a)
    (xs : BitString (u * ((a + (w + 1)) + 1))) (ys : BitString n) :
    let addr (i : Fin n) : Fin (2 ^ a) := ⟨base + i, by have := i.isLt; omega⟩
    (augmentedReadCheck a w u n advice addr).eval interpretation (Fin.append xs ys) 0 = true ↔
      ∃ mem, replayMemory (List.ofFn (Probe.readProbe a (w + 1) ∘ BitString.block xs))
        (adviceMemory advice) = some mem ∧ ∀ i : Fin n, mem (base + i) = (ys i).toNat := by
  simp only [augmentedReadCheck, Circuit.eval_comp, eval_substituteCircuit, eval_adviceTraceCheck]
  rw [readTrace_probes base hfit, replayMemory_append]
  cases h : replayMemory (List.ofFn (Probe.readProbe a (w + 1) ∘ BitString.block xs))
      (adviceMemory advice) with
  | none => simp
  | some mem => simp [isSome_replayMemory_streamReads_iff]

/-- Fixed addresses and Boolean output claims add only the two shared constants to
the single memory checker for the longer chronological trace. -/
theorem size_augmentedReadCheck (a w u n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (addr : Fin n → Fin (2 ^ a)) :
    (augmentedReadCheck a w u n advice addr).size =
      (traceCheck (Nat.clog 2 (advice.length + (u + n))) a (w + 1)).size + 4 := by
  rw [augmentedReadCheck, Circuit.size_comp, size_adviceTraceCheck, size_substituteCircuit]
  omega

end Cslib.WordRAM.RegisterTrace.Jobs
