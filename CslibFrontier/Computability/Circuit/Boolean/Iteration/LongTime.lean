/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.Batch
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.InputTime
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.LabelCircuit
public import CslibFrontier.Foundations.Combinatorics.FunctionalGraph
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Synthesis

/-!
# Long input times at additive cost

Binary powering iterates for an `m`-bit input time with `m` fixed-power circuits
(`variable_time`). For long times this is wasteful: the state after `T` steps is the state after
a time below `2 * 2 ^ n`, namely `T` itself or `2 ^ n` plus `T - 2 ^ n` modulo the cycle length
(`FunctionalGraph.iterate_normalizedTime`). The cycle length is part of the canonical label, the
reduction streams through the time bits at `O(n)` gates per bit, and only `n + 3` time bits remain
for binary powering (`compressedTime`). This gives a circuit of size at most
`200000 * (n + 1) * powerBudget n s (2 ^ n) L + 80 * m * (n + 1)`, additive in the time width
(`variable_time_additive`), and `400000 * (n + 1) * optimizedBudget n s (2 ^ n) + 80 * m * (n + 1)`
balanced (`variable_time_additive_optimized`). Together with `variable_time_optimized` this gives
the minimum of the two bounds.

The circuits are native De Morgan circuits: every NOT, AND and OR gate and every constant is
charged, while wiring and fanout are free. They exist for each `m` and `L`; nothing here bounds
the time to construct them.

## Main definitions

* `Cslib.Circuits.Boolean.Iteration.compressedTime`: a short time with the same state.

## Main results

* `Cslib.Circuits.Boolean.Iteration.toNat_compressedTime`: it is the normalized time.
* `Cslib.Circuits.Boolean.Iteration.variable_time_additive`,
  `Cslib.Circuits.Boolean.Iteration.variable_time_additive_optimized`: long input times.

* `Cslib.Circuits.Boolean.Iteration.batched_long_time_optimized`: independent long times
  with one label per input and shared powering after compression (original result).

## References

* Adapted from lean/Proofs/LongTime.lean in
  [S. Schlesinger,
  *Square-root circuit bounds for iterated functions*][Schlesinger2026IteratedFunctions], whose
  bound is `33000000 * (n + 1) * optimizedBudget n s (2 ^ n) + 200 * m * (n + 1)`.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.Iteration

open FunctionalGraph

variable {n m a : ℕ}

/-- Compare the time with the `m`-bit encoding of `2 ^ n`. When `n < m`, times below
that cutoff are returned directly. At or above it the result is `2 ^ n` plus the excess
modulo the cycle length `ell`, in `n + 3` bits. -/
def compressedTime (n : ℕ) (ell : BitVec (n + 3)) (bits : BitString m) : BitVec (n + 3) :=
  periodicTimeIndex (2 ^ n) ell bits ((BitString.equivBitVec bits).ult (BitVec.ofNat m (2 ^ n)))

/-- With the cycle length of `x`, the compressed time is the normalized time. -/
theorem toNat_compressedTime (f : BitString n → BitString n) (x : BitString n)
    (bits : BitString m) (hnm : n < m) :
    (compressedTime n (BitVec.ofNat (n + 3) (cycleLength f x)) bits).toNat =
      normalizedTime f x (BitString.equivBitVec bits).toNat := by
  have h8 : 2 ^ (n + 3) = 8 * 2 ^ n := by rw [pow_add]; ring
  have hNm : 2 ^ n < 2 ^ m := Nat.pow_lt_pow_right (by decide) hnm
  have hl := cycleLength_le_two_pow f x
  have hp := cycleLength_pos f x
  have hell := toNat_ofNat_cycleLength f x
  have hcard : Fintype.card (BitString n) = 2 ^ n := by simp
  simp only [compressedTime, normalizedTime, BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hNm, hcard]
  split_ifs with ht
  · simp only [ht, decide_true, periodicTimeIndex, ↓reduceIte, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by lia : (BitString.equivBitVec bits).toNat < 2 ^ (n + 3))]
  · rw [decide_eq_false ht, toNat_periodicTimeIndex_long _ _ _ (le_of_not_gt ht) (by lia)
      (by lia) (by lia), hell]

/-- Compressing an available time with an available cycle length: one streaming remainder over
the time bits, one modular difference, one addition, one comparison and one selection. -/
private theorem synthesis_compressedTime (s : Set (BooleanFunction a))
    (ell : BitString a → BitVec (n + 3))
    (bits : BitString a → BitString m) (hl : wordWires ell ⊆ s) (hb : ∀ j, (fun x => bits x j) ∈ s)
    (hc : ∀ b : Bool, (fun _ : BitString a => b) ∈ s) :
    Synthesis interpretation s (wordWires fun x => compressedTime n (ell x) (bits x))
      (m * (22 * (n + 3) + 3) + 50 * (n + 4) ^ 2 + 16 * (n + 3) + 1 + (5 * m + 2)) := by
  let short := fun x => (BitString.equivBitVec (bits x)).ult (BitVec.ofNat m (2 ^ n))
  have hword : wordWires (fun x => BitString.equivBitVec (bits x)) ⊆ s := by
    rintro _ ⟨i, rfl⟩
    simpa only [BitString.getLsbD_equivBitVec] using hb i
  let b := Synthesis.Builder.start interpretation s
  synthesis_step b using
    Synthesis.word_ult (fun x => BitString.equivBitVec (bits x)) (fun _ => BitVec.ofNat m (2 ^ n))
  synthesis_step b using synthesis_periodicTimeIndex b.wires (2 ^ n) ell bits short
  exact b.finish (by synthesis_available)
    (by dsimp +zetaDelta [Synthesis.Builder.add, Synthesis.Builder.start]; lia)

/-- The gate count of the long-time construction: constants, the label circuit, the time
compression and binary powering over `n + 3` time bits. -/
private def longTimeBudget (n s m L : ℕ) : ℕ :=
  2 + 60000 * powerBudget n s (2 ^ n) L +
    (m * (22 * (n + 3) + 3) + 50 * (n + 4) ^ 2 + 16 * (n + 3) + 1 + (5 * m + 2)) +
    (n + 3) * (40000 * powerBudget n s (2 ^ n) L + 4 * n)

/-- Prepare the state and short time together. This part can be replicated independently
of whether the downstream powers share a dictionary. -/
private theorem compress_time_circuit (c : Circuit signature n n) (m L : ℕ)
    (hnm : n < m) (hL : 0 < L) (hLN : L ≤ 2 ^ n) :
    ∃ pre : Circuit signature (n + m) (n + (n + 3)),
      (∀ z, inputTimeIterate (c.eval interpretation) (n + 3) (pre.eval interpretation z) =
        inputTimeIterate (c.eval interpretation) m z) ∧
      pre.size ≤ 2 + 60000 * powerBudget n c.size (2 ^ n) L +
        (m * (22 * (n + 3) + 3) + 50 * (n + 4) ^ 2 + 16 * (n + 3) + 1 + (5 * m + 2)) := by
  let f := c.eval interpretation
  let init := fun z : BitString (n + m) => fun i : Fin n => z (Fin.castAdd m i)
  let bits := fun z : BitString (n + m) => fun j : Fin m => z (Fin.natAdd n j)
  let b := (Synthesis.Builder.start interpretation (inputs (n + m))).add
    ((Synthesis.const false).union (Synthesis.const true))
  have hc (bit : Bool) : (fun _ : BitString (n + m) => bit) ∈ b.wires := by
    cases bit <;> synthesis_available
  obtain ⟨labels, hl, hls⟩ := cycle_label_circuit c L hL hLN
  have hlabels : Synthesis interpretation b.wires (wires fun z => canonicalLabel f (init z))
      labels.size := by
    refine (Synthesis.circuit (I := interpretation) (s := b.wires) labels (fun i z => init z i)
      (by synthesis_available)).mono Set.Subset.rfl ?_ le_rfl
    rintro _ ⟨bit, rfl⟩
    exact ⟨bit, funext fun z => by
      change labels.eval interpretation (init z) bit = _
      rw [hl]⟩
  let b := b.add hlabels
  let ell := fun z => labelLength (canonicalLabel f (init z))
  have hlength : wordWires ell ⊆ b.wires := by
    rintro _ ⟨i, rfl⟩
    simp only [ell, labelLength, BitString.getLsbD_equivBitVec]
    synthesis_available
  synthesis_step b using synthesis_compressedTime b.wires ell bits
  let time := fun z => compressedTime n (ell z) (bits z)
  let pack := fun z => Fin.append (init z) (fun i : Fin (n + 3) => (time z).getLsbD i.val)
  have hp : wires pack ⊆ b.wires := by
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      simp only [pack, Fin.append_left]
      exact Or.inl (Or.inl (Or.inl ⟨Fin.castAdd m i, rfl⟩))
    | right i =>
      simp only [pack, Fin.append_right]
      exact Or.inr ⟨i, rfl⟩
  obtain ⟨out, ho, hs⟩ := (b.finish hp le_rfl).exists_circuit_outputs
  refine ⟨out, fun z => ?_, hs.trans ?_⟩
  · rw [ho z]
    simp only [inputTimeIterate, pack, Fin.append_left, Fin.append_right,
      BitString.equivBitVec_getLsbD, time, ell, canonicalLabel, labelLength_labelBits]
    rw [toNat_compressedTime f _ _ hnm, iterate_normalizedTime]
  · dsimp +zetaDelta [Synthesis.Builder.add, Synthesis.Builder.start]
    omega

/-- **Long input times**, for times wider than the state: some circuit of size at most
`longTimeBudget n c.size m L` iterates `c` for a number of steps given by `m > n` input bits. -/
private theorem long_time_circuit (c : Circuit signature n n) (m L : ℕ) (hnm : n < m) (hL : 0 < L)
    (hLN : L ≤ 2 ^ n) :
    ∃ out : Circuit signature (n + m) n,
      out.Computes interpretation (inputTimeIterate (c.eval interpretation) m) ∧
      out.size ≤ longTimeBudget n c.size m L := by
  obtain ⟨pre, hp, hs⟩ := compress_time_circuit c m L hnm hL hLN
  obtain ⟨power, hc, hb⟩ := variable_time c (n + 3) L hL hLN
  refine ⟨power.comp pre, fun z => ?_, ?_⟩
  · rw [Circuit.eval_comp, hc, hp]
  · rw [Circuit.size_comp]
    exact Nat.add_le_add hs hb

private theorem longTimeBudget_le (n s m L : ℕ) :
    longTimeBudget n s m L ≤
      200000 * (n + 1) * powerBudget n s (2 ^ n) L + 80 * m * (n + 1) := by
  set B := powerBudget n s (2 ^ n) L
  have hb : (n + 1) ^ 3 ≤ B := cube_le_powerBudget n s (2 ^ n) L
  have hfour := Nat.pow_le_pow_left (show n + 4 ≤ 4 * (n + 1) by omega) 2
  have hpoly : 2 + 50 * (n + 4) ^ 2 + 16 * (n + 3) + 1 + 2 + (n + 3) * (4 * n) ≤ 1000 * B := by
    nlinarith [Nat.zero_le (n ^ 3)]
  unfold longTimeBudget
  nlinarith

/-- **Long input times.** For every `0 < L ≤ 2 ^ n`, some circuit of size at most
`200000 * (n + 1) * powerBudget n c.size (2 ^ n) L + 80 * m * (n + 1)` iterates `c` for a number
of steps given by `m` input bits. The cost of the time bits is additive. -/
theorem variable_time_additive (c : Circuit signature n n) (m L : ℕ) (hL : 0 < L)
    (hLN : L ≤ 2 ^ n) :
    ∃ out : Circuit signature (n + m) n,
      out.Computes interpretation (inputTimeIterate (c.eval interpretation) m) ∧
      out.size ≤ 200000 * (n + 1) * powerBudget n c.size (2 ^ n) L + 80 * m * (n + 1) := by
  by_cases hnm : n < m
  · obtain ⟨out, ho, hs⟩ := long_time_circuit c m L hnm hL hLN
    exact ⟨out, ho, hs.trans (longTimeBudget_le n c.size m L)⟩
  · obtain ⟨out, ho, hs⟩ := variable_time c m L hL hLN
    set B := powerBudget n c.size (2 ^ n) L
    have hb : (n + 1) ^ 3 ≤ B := cube_le_powerBudget n c.size (2 ^ n) L
    have hm : m ≤ n := by omega
    exact ⟨out, ho, hs.trans (by
      nlinarith [Nat.mul_le_mul_right (40000 * B) hm, Nat.mul_le_mul_right (4 * n) hm,
        Nat.zero_le (n ^ 3)])⟩

/-- **Square-root long input times.** Some circuit of size at most
`400000 * (n + 1) * optimizedBudget n c.size (2 ^ n) + 80 * m * (n + 1)` iterates `c` for a
number of steps given by `m` input bits. -/
theorem variable_time_additive_optimized (c : Circuit signature n n) (m : ℕ) :
    ∃ out : Circuit signature (n + m) n,
      out.Computes interpretation (inputTimeIterate (c.eval interpretation) m) ∧
      (out.size : ℝ) ≤ 400000 * (n + 1) * optimizedBudget n c.size (2 ^ n) + 80 * m * (n + 1) := by
  obtain ⟨L, hL, hLN, hopt⟩ := exists_powerBudget_le_optimizedBudget n c.size (2 ^ n) le_rfl
  obtain ⟨out, ho, hs⟩ := variable_time_additive c m L hL hLN
  refine ⟨out, ho, ?_⟩
  have h := mul_le_mul_of_nonneg_left hopt (show 0 ≤ 200000 * (n + 1 : ℝ) by positivity)
  cast_nlinarith

/-- Independent times wider than the state. Each input pays for its own cycle label and
streamed reduction. Only the shortened times feed the shared batched powering circuit,
so the gate cost depending on `m` is linear in `r * m * (n + 1)`. -/
theorem batched_long_time_optimized (c : Circuit signature n n) (r m : ℕ)
    (hnm : n < m) (hr : 0 < r) (hrN : r ≤ 2 ^ n) :
    ∃ out : Circuit signature (r * (n + m)) (r * n),
      out.Computes interpretation (blockMap (inputTimeIterate (c.eval interpretation) m) r) ∧
      (out.size : ℝ) ≤
        r * (2 + 120000 * optimizedBudget n c.size (2 ^ n) +
          (m * (22 * (n + 3) + 3) + 50 * (n + 4) ^ 2 + 16 * (n + 3) + 1 + (5 * m + 2) : ℕ)) +
        (n + 3 : ℝ) * (200000 * optimizedBatchBudget n c.size (2 ^ n) r + 4 * (r * n)) := by
  obtain ⟨L, hL, hLN, hopt⟩ := exists_powerBudget_le_optimizedBudget n c.size (2 ^ n) le_rfl
  obtain ⟨pre, hp, hs⟩ := compress_time_circuit c m L hnm hL hLN
  obtain ⟨power, hc, hb⟩ := batched_variable_time_optimized c r (n + 3) hr hrN
  refine ⟨power.comp (pre.replicate r), fun z => ?_, ?_⟩
  · rw [Circuit.eval_comp, hc, Circuit.eval_replicate]
    funext i
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [blockMap_apply, blockMap_apply, block_blockMap]
    exact congrFun (hp (BitString.block z j)) i
  · rw [Circuit.size_comp, Circuit.size_replicate, Nat.cast_add, Nat.cast_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)) ?_
    · cast_linarith only [hopt, hs]
    · simpa only [Nat.cast_add, Nat.cast_ofNat] using hb

end Cslib.Circuits.Boolean.Iteration
